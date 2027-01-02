; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "checking-states")
(include-book "../editions")
(include-book "../evaluation/evaluation")

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/omaps/delete" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ liveness
  :parents (borrow-checking)
  :short "The environments of borrow checking,
          and which origins may matter later."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variable is <i>live</i> at a point if it may be used after the point
     with the value that it has there.
     Its origins are live then.
     Only the rules of Polonius need this,
     and only where ways come together (see @(tsee borrow-state-combine)).")
   (xdoc::p
    "The functions here go through a construct backward:
     from what is live after it they compute what is live before it.
     A mention of a local is a use of all its origins,
     also if only a part of it is mentioned, or assigned,
     or what it refers to.
     Only the assignment of a whole local makes it not live before.
     What an operand has given to a temporary is added by the rules
     of borrow checking, where the operand is checked.")
   (xdoc::p
    "A name that the construct itself binds is not among the results:
     before the construct there is no such local,
     so it has no flows and no loans."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::defoption typed-place-option
  typed-place
  :short "Fixtype of optional typed places."
  :pred typed-place-optionp)

(fty::defomap typed-place-map
  :short "Fixtype of maps from names to typed places."
  :key-type string
  :val-type typed-place
  :pred typed-place-mapp)

(fty::defprod jump-target
  :short "Fixtype of the loops and labeled blocks around a construct."
  :long
  (xdoc::topstring
   (xdoc::p
    "There are: the label, or the empty string if there is none;
     whether it is a labeled block, which a @('break') without a label
     does not leave;
     its node;
     the number of scopes that are open around it;
     the place for its value;
     and the origins that are live after it,
     and at the start of an iteration."))
  ((label string)
   (block bool)
   (node nat-list)
   (depth nat)
   (destination typed-place)
   (live origin-set)
   (live-at-start origin-set))
  :pred jump-targetp)

(fty::defoption jump-target-option
  jump-target
  :short "Fixtype of optional loops or labeled blocks around a construct."
  :pred jump-target-optionp)

(fty::deflist jump-target-list
  :short "Fixtype of lists of loops and labeled blocks around a construct,
          innermost first."
  :elt-type jump-target
  :true-listp t
  :elementp-of-nil nil
  :pred jump-target-listp)

(fty::defprod borrow-env
  :short "Fixtype of the environments of borrow checking."
  :long
  (xdoc::topstring
   (xdoc::p
    "These do not change in a function:")
   (xdoc::ul
    (xdoc::li
     "the declarations of the crate, the version of rustc,
      and the types that have values (see @(tsee matching-env));")
    (xdoc::li
     "the edition and the rules;")
    (xdoc::li
     "for each loop, a state that includes
      what may be the case at the start of an iteration;")
    (xdoc::li
     "the place for the value that the function returns;")
    (xdoc::li
     "and the origins of the caller."))
   (xdoc::p
    "The others depend on the construct:")
   (xdoc::ul
    (xdoc::li
     "the node of the construct;")
    (xdoc::li
     "the locals in scope, with what each name stands for;")
    (xdoc::li
     "the loops and labeled blocks around it;")
    (xdoc::li
     "the number of scopes that are open,
      and the scope for the temporaries;")
    (xdoc::li
     "and the origins that are live after the construct.")))
  ((matching matching-env)
   (edition edition)
   (rules borrow-rules)
   (loops loop-state-map)
   (result typed-place)
   (callers origin-set)
   (node nat-list)
   (locals typed-place-map)
   (targets jump-target-list)
   (depth nat)
   (scope nat)
   (live origin-set))
  :pred borrow-envp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Environments.

(define borrow-env-part ((index natp) (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment of a part of a construct, given its number."
  (b* (((borrow-env env) env))
    (change-borrow-env env :node (cons (lnfix index) env.node))))

(define borrow-env-live ((live origin-setp) (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment with other origins that are live after."
  (change-borrow-env env :live live))

(define borrow-env-declarations ((env borrow-envp))
  :returns (declarations typing-envp)
  :short "The declarations of the crate."
  (matching-env->declarations (borrow-env->matching env)))

(define borrow-env-version ((env borrow-envp))
  :returns (version versionp)
  :short "The version of rustc."
  (matching-env->version (borrow-env->matching env)))

(define borrow-env-enter-scope ((env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment in a new scope,
          to which the temporaries then belong."
  (b* (((borrow-env env) env))
    (change-borrow-env env
                       :depth (1+ env.depth)
                       :scope env.depth)))

(define borrow-env-local ((name stringp) (env borrow-envp))
  :returns (place? typed-place-optionp)
  :short "What a name stands for, if it is that of a local."
  (b* ((name (acl2::str-fix name))
       (locals (borrow-env->locals env)))
    (and (omap::assoc name locals)
         (omap::lookup name locals))))

(define borrow-env-enter-target ((target jump-targetp) (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment in a loop or a labeled block."
  (b* (((borrow-env env) env))
    (change-borrow-env env :targets (cons target env.targets))))

(define jump-target-list-find ((label stringp) (targets jump-target-listp))
  :returns (target? jump-target-optionp)
  :short "The loop or labeled block that a @('break') leaves,
          or that a @('continue') continues:
          see @(tsee breakable-list-target)."
  (b* (((when (endp targets)) nil)
       ((jump-target target) (car targets))
       (label (acl2::str-fix label))
       ((when (if (equal label "")
                  (not target.block)
                (equal target.label label)))
        (jump-target-fix (car targets))))
    (jump-target-list-find label (cdr targets)))
  :measure (acl2-count targets))

(define typed-place-map-hide ((names string-listp) (locals typed-place-mapp))
  :returns (new-locals typed-place-mapp)
  :short "Leave out some names, which other locals have."
  (if (endp names)
      (typed-place-map-fix locals)
    (omap::delete (acl2::str-fix (car names))
                  (typed-place-map-hide (cdr names) locals)))
  :verify-guards :after-returns)

(define borrow-env-hide ((names string-listp) (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment where some names are those of other locals."
  (b* (((borrow-env env) env))
    (change-borrow-env env :locals (typed-place-map-hide names env.locals))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Liveness.

(define live-with-local ((name stringp) (env borrow-envp))
  :returns (live origin-setp)
  :short "What is live before a use of a local."
  (b* (((borrow-env env) env)
       (place? (borrow-env-local name env)))
    (typed-place-option-case
     place?
     :some (set::union (typed-place->variable-origins place?.val) env.live)
     :none env.live)))

(define live-before-assigned-local ((name stringp) (env borrow-envp))
  :returns (live origin-setp)
  :short "What is live before the assignment of a local,
          or of what its name stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "A parameter that has the origins of the caller is not left out,
     since these matter anyway."))
  (b* (((borrow-env env) env)
       (place? (borrow-env-local name env)))
    (typed-place-option-case
     place?
     :some (if (typed-place-whole-variable-p place?.val)
               (set::difference env.live
                                (typed-place->variable-origins place?.val))
             (live-with-local name env))
     :none env.live)))

(define live-before-break ((label stringp) (env borrow-envp))
  :returns (live origin-setp)
  :short "What is live before a @('break'), after its value is known."
  (b* ((target? (jump-target-list-find label (borrow-env->targets env))))
    (jump-target-option-case target?
                             :some (jump-target->live target?.val)
                             :none nil)))

(define live-before-continue ((label stringp) (env borrow-envp))
  :returns (live origin-setp)
  :short "What is live before a @('continue')."
  (b* ((target? (jump-target-list-find label (borrow-env->targets env))))
    (jump-target-option-case target?
                             :some (jump-target->live-at-start target?.val)
                             :none nil)))

(define borrow-env-enter-loop-backward ((label rust$::lifetime-optionp)
                                        (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment of the block of a loop, for going backward."
  :long
  (xdoc::topstring
   (xdoc::p
    "What is live at the start of an iteration is what is used
     on some way from there, before it is assigned on that way.
     A way that goes on with another iteration adds nothing to this.
     So at the end of the block, and at a @('continue'),
     we take nothing to be live,
     and the result for the start is right."))
  (b* (((borrow-env env) env)
       (target (make-jump-target :label (label-name label)
                                 :block nil
                                 :node env.node
                                 :depth env.depth
                                 :destination env.result
                                 :live env.live
                                 :live-at-start nil)))
    (borrow-env-live nil (borrow-env-enter-target target env))))

(defines live-before
  :short "What is live before a construct,
          given what is live after it, which is in the environment."
  :flag-local nil
  :ruler-extenders :all

  (define live-before-expression ((expr rust$::expressionp) (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::expression-count expr)
    (b* (((borrow-env env) env))
      (rust$::expression-case
       expr
       :path-expression (live-with-local (path-local-name expr.path) env)
       :borrow-expression (live-before-expression expr.expression env)
       :dereference-expression (live-before-expression expr.expression env)
       :negation-expression (live-before-expression expr.expression env)
       :type-cast-expression (live-before-expression expr.expression env)
       :grouped-expression (live-before-expression expr.expression env)
       :tuple-indexing-expression (live-before-expression expr.expression env)
       :field-expression (live-before-expression expr.expression env)
       :arithmetic-or-logical-expression
       (b* ((live (live-before-expression expr.right env)))
         (live-before-expression expr.left (borrow-env-live live env)))
       :comparison-expression
       (b* ((live (live-before-expression expr.right env)))
         (live-before-expression expr.left (borrow-env-live live env)))
       :lazy-boolean-expression
       (b* ((live (set::union (live-before-expression expr.right env)
                              env.live)))
         (live-before-expression expr.left (borrow-env-live live env)))
       :index-expression
       (b* ((live (live-before-expression expr.index env)))
         (live-before-expression expr.expression (borrow-env-live live env)))
       :assignment-expression
       (b* ((live (live-before-assigned expr.left env)))
         (live-before-expression expr.right (borrow-env-live live env)))
       :compound-assignment-expression
       (b* ((live (live-before-expression expr.left env)))
         (live-before-expression expr.right (borrow-env-live live env)))
       :array-expression
       (b* (((mv listp elements) (expression-array-elements expr))
            ((when listp) (live-before-expression-list elements env))
            ((mv repeatp element &) (expression-array-repeat expr)))
         (if repeatp
             (live-before-expression element env)
           env.live))
       :tuple-expression (live-before-expression-list expr.elements env)
       :struct-expr-struct
       (b* ((live (rust$::expression-option-case
                   expr.base
                   :some (live-before-expression expr.base.val env)
                   :none env.live)))
         (live-before-struct-expr-field-list expr.fields
                                             (borrow-env-live live env)))
       :call-expression (live-before-expression-list expr.arguments env)
       :continue-expression (live-before-continue (label-name expr.label) env)
       :break-expression
       (b* ((live (live-before-break (label-name expr.label) env)))
         (rust$::expression-option-case
          expr.expression
          :some (live-before-expression expr.expression.val
                                        (borrow-env-live live env))
          :none live))
       :return-expression
       (rust$::expression-option-case
        expr.expression
        :some (live-before-expression expr.expression.val
                                      (borrow-env-live nil env))
        :none nil)
       :block-expression (live-before-block expr.block env)
       :label-block-expression
       (b* ((target (make-jump-target :label (rust$::lifetime->name expr.label)
                                      :block t
                                      :node env.node
                                      :depth env.depth
                                      :destination env.result
                                      :live env.live
                                      :live-at-start nil)))
         (live-before-block expr.block (borrow-env-enter-target target env)))
       :infinite-loop-expression
       (live-before-block expr.block
                          (borrow-env-enter-loop-backward expr.label env))
       :predicate-loop-expression
       (b* ((inner-env (borrow-env-enter-loop-backward expr.label env))
            (names (conditions-binding-names expr.conditions))
            (live (live-before-block expr.block
                                     (borrow-env-hide names inner-env))))
         (live-before-conditions expr.conditions
                                 (borrow-env-live (set::union live env.live)
                                                  inner-env)))
       :if-expression
       (b* ((names (conditions-binding-names expr.conditions))
            (live1 (live-before-block expr.block (borrow-env-hide names env)))
            (live2 (rust$::expression-option-case
                    expr.else
                    :some (live-before-expression expr.else.val env)
                    :none env.live)))
         (live-before-conditions expr.conditions
                                 (borrow-env-live (set::union live1 live2)
                                                  env)))
       :match-expression
       (b* ((live (live-before-match-arm-list expr.arms env)))
         (live-before-expression expr.scrutinee (borrow-env-live live env)))
       :otherwise env.live)))

  (define live-before-expression-list ((exprs rust$::expression-listp)
                                       (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::expression-list-count exprs)
    :short "What is live before some expressions,
            which are evaluated one after another."
    (b* (((when (endp exprs)) (borrow-env->live env))
         (live (live-before-expression-list (cdr exprs) env)))
      (live-before-expression (car exprs) (borrow-env-live live env))))

  (define live-before-struct-expr-field
    ((field rust$::struct-expr-fieldp) (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::struct-expr-field-count field)
    :short "What is live before a field of a struct expression."
    (rust$::struct-expr-field-case
     field
     :shorthand (live-with-local (rust$::identifier->name field.name) env)
     :identifier (live-before-expression field.expression env)
     :tuple-index (live-before-expression field.expression env)))

  (define live-before-struct-expr-field-list
    ((fields rust$::struct-expr-field-listp) (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::struct-expr-field-list-count fields)
    :short "What is live before the fields of a struct expression."
    (b* (((when (endp fields)) (borrow-env->live env))
         (live (live-before-struct-expr-field-list (cdr fields) env)))
      (live-before-struct-expr-field (car fields) (borrow-env-live live env))))

  (define live-before-assigned ((expr rust$::expressionp) (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::expression-count expr)
    :short "What is live before an assignment to a place,
            after the new value is known."
    (rust$::expression-case
     expr
     :path-expression (live-before-assigned-local (path-local-name expr.path)
                                                  env)
     :grouped-expression (live-before-assigned expr.expression env)
     :dereference-expression (live-before-expression expr.expression env)
     :tuple-indexing-expression (live-before-expression expr.expression env)
     :field-expression (live-before-expression expr.expression env)
     :index-expression
     (b* ((live (live-before-expression expr.index env)))
       (live-before-expression expr.expression (borrow-env-live live env)))
     :otherwise (borrow-env->live env)))

  (define live-before-conditions ((conditions rust$::conditionsp)
                                  (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::conditions-count conditions)
    :short "What is live before the condition of an @('if') or a @('while')."
    (rust$::conditions-case
     conditions
     :expression (live-before-expression conditions.expression env)
     :let-chain
     (b* ((lets conditions.conditions))
       (if (and (consp lets)
                (rust$::let-chain-condition-case (car lets) :let))
           (live-before-expression
            (rust$::let-chain-condition-let->scrutinee (car lets))
            env)
         (borrow-env->live env)))))

  (define live-before-match-arm ((arm rust$::match-armp) (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::match-arm-count arm)
    :short "What is live before an arm of a @('match'), if it is tried."
    (b* (((rust$::match-arm arm) arm)
         (names (binding-list-names (pattern-bindings arm.pattern)))
         (env (borrow-env-hide names env))
         (live (live-before-expression arm.body env)))
      (rust$::conditions-option-case
       arm.guard
       :some (live-before-conditions arm.guard.val (borrow-env-live live env))
       :none live)))

  (define live-before-match-arm-list ((arms rust$::match-arm-listp)
                                      (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::match-arm-list-count arms)
    :short "What is live before some arms of a @('match') are tried."
    (if (endp arms)
        nil
      (set::union (live-before-match-arm (car arms) env)
                  (live-before-match-arm-list (cdr arms) env))))

  (define live-before-block ((block rust$::block-expressionp)
                             (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::block-expression-count block)
    (b* ((stmts (block-statements block))
         (tail? (block-tail block))
         (names (statement-list-binding-names stmts))
         (live (rust$::expression-option-case
                tail?
                :some (live-before-expression tail?.val
                                              (borrow-env-hide names env))
                :none (borrow-env->live env))))
      (live-before-statement-list stmts (borrow-env-live live env))))

  (define live-before-statement-list ((stmts rust$::statement-listp)
                                      (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::statement-list-count stmts)
    :short "What is live before some statements."
    (b* (((when (endp stmts)) (borrow-env->live env))
         (names (statement-list-binding-names (list (car stmts))))
         (live (live-before-statement-list (cdr stmts)
                                           (borrow-env-hide names env))))
      (live-before-statement (car stmts) (borrow-env-live live env))))

  (define live-before-statement ((stmt rust$::statementp) (env borrow-envp))
    :returns (live origin-setp)
    :measure (rust$::statement-count stmt)
    (rust$::statement-case
     stmt
     :let-statement (rust$::expression-option-case
                     stmt.expression
                     :some (live-before-expression stmt.expression.val env)
                     :none (borrow-env->live env))
     :expression-statement (live-before-expression stmt.expression env)
     :otherwise (borrow-env->live env)))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual live-before))

(define live-before-rest-of-block ((stmts rust$::statement-listp)
                                   (tail? rust$::expression-optionp)
                                   (env borrow-envp))
  :returns (live origin-setp)
  :short "What is live before the last statements of a block,
          with its tail, if there is one,
          given the environment after the statements before them."
  (b* ((names (statement-list-binding-names stmts))
       (live (rust$::expression-option-case
              tail?
              :some (live-before-expression tail?.val
                                            (borrow-env-hide names env))
              :none (borrow-env->live env))))
    (live-before-statement-list stmts (borrow-env-live live env))))
