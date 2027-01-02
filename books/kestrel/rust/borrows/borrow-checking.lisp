; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "liveness")
(include-book "../types/adjusted-typing")

(include-book "std/util/define-sk" :dir :system)

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          type-listp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ borrow-checking-judgment
  :parents (borrow-checking)
  :short "The judgment of borrow checking."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for an adjusted crate with its typings
     (see @(see typing-of-adjusted-crates)).
     Each function of the crate is checked by itself:
     of the functions that it calls, only the signatures matter.")
   (xdoc::p
    "The functions here go through a function of the crate once,
     in the order in which the interpreter evaluates it
     (see @(see interpreter)),
     and do with the state of borrow checking (see @(tsee checking-state))
     what the evaluation does with the memory.
     Where the interpreter takes one way, they take all.
     As in rustc, every pattern may fail to match,
     and every condition may be true or false.")
   (xdoc::p
    "An expression is checked with the place that gets its value,
     which is a local or a temporary.
     The branches of an @('if'), the arms of a @('match'),
     the tail of a block, and the @('break')s of a loop
     put their value into the place for the whole.
     So nothing is a use of the value in between:
     @('{ let z = 1u8; &z };') is accepted, since nothing uses the value.")
   (xdoc::p
    "A loop is gone through once,
     from a state that must include what may be the case
     at the start of any iteration.
     These states are given (see @(tsee function-borrows-checked-p)).
     The result has the states that arrive there."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions.

(define expression-static-place-p ((expr rust$::expressionp) (env borrow-envp))
  :returns (yes/no booleanp)
  :short "Check if an expression is a place expression:
          see @(tsee expression-local-place-p)."
  :measure (rust$::expression-count expr)
  (rust$::expression-case
   expr
   :path-expression (b* ((place? (borrow-env-local (path-local-name expr.path)
                                                   env)))
                      (typed-place-option-case place? :some))
   :dereference-expression t
   :field-expression t
   :tuple-indexing-expression t
   :index-expression t
   :grouped-expression (expression-static-place-p expr.expression env)
   :otherwise nil))

(define stype-written-p ((stype rust$::typep))
  :returns (yes/no booleanp)
  :short "Check if the program writes a type,
          as opposed to one that elaboration has added,
          if it is one that can have references."
  :long
  (xdoc::topstring
   (xdoc::p
    "A type that elaboration adds has no span."))
  (b* ((irr (rust$::irr-node-info)))
    (rust$::type-case
     stype
     :parenthesized-type (not (equal stype.info irr))
     :tuple-type (not (equal stype.info irr))
     :reference-type (not (equal stype.info irr))
     :array-type (not (equal stype.info irr))
     :otherwise nil)))

(define place-use-promoted-statically-p ((use place-usep)
                                         (type typep)
                                         (env borrow-envp))
  :returns (yes/no booleanp)
  :short "Check if the temporary for an expression in a place context
          is promoted, given its use and its type."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee place-use-promoted-p) takes the value in the temporary,
     but only to see if it is an array of length 0.
     The type says this too."))
  (b* ((val (type-case type
                       :array (if (equal type.length 0)
                                  (val-array nil)
                                (val-unit))
                       :otherwise (val-unit))))
    (place-use-promoted-p use val (borrow-env-declarations env))))

(define borrow-env-temporary ((type typep) (env borrow-envp))
  :returns (p typed-placep)
  :short "The temporary for the value of the construct of an environment."
  (typed-place-of-variable (stack-variable-temporary (borrow-env->node env))
                           type
                           (place-mutability-mutable)
                           nil))

(define borrow-env-live-with ((p typed-placep)
                              (live origin-setp)
                              (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment of a construct whose value goes to a place
          that is used later, where some other origins are live too."
  (borrow-env-live (set::union (typed-place->variable-origins p)
                               (origin-set-fix live))
                   env))

(define typed-place-list-origins ((places typed-place-listp))
  :returns (origins origin-listp)
  :short "The origins of some places, in their order."
  (if (endp places)
      nil
    (append (typed-place->origins (car places))
            (typed-place-list-origins (cdr places))))
  :prepwork
  ((defrulel true-listp-when-origin-listp
     (implies (origin-listp x)
              (true-listp x)))))

(define operand-temporaries ((typings adjusted-typing-listp)
                             (index natp)
                             (env borrow-envp))
  :returns (temporaries typed-place-listp)
  :short "The temporaries for some operands, which have typings:
          they are parts of the construct of the environment,
          from an index on."
  (if (endp typings)
      nil
    (cons (borrow-env-temporary (adjusted-typing->type (car typings))
                                (borrow-env-part index env))
          (operand-temporaries (cdr typings) (1+ (lnfix index)) env))))

(define checking-use-temporaries ((temporaries typed-place-listp)
                                  (node nat-listp)
                                  (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A use of some temporaries."
  (if (endp temporaries)
      (checking-state-fix cs)
    (checking-use-temporaries
     (cdr temporaries)
     node
     (checking-use-variable (typed-place-variable (car temporaries)) node cs))))

(define checking-add-temporary ((p typed-placep)
                                (promoted booleanp)
                                (ext extension-optionp)
                                (env borrow-envp)
                                (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "Let the storage of a temporary end with its scope,
          unless it is promoted."
  (if promoted
      (checking-state-fix cs)
    (checking-add-storage (typed-place-variable p)
                          (extension-temporary-scope ext
                                                     (borrow-env->scope env))
                          cs)))

(define checking-store-elements ((temporaries typed-place-listp)
                                 (p typed-placep)
                                 (env borrow-envp)
                                 (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A place gets an array whose elements are in some temporaries."
  :long
  (xdoc::topstring
   (xdoc::p
    "All the elements have the same origins."))
  (b* (((borrow-env env) env))
    (checking-store-elements-aux temporaries
                                 p
                                 env.rules
                                 env.node
                                 (checking-renew p env.rules cs)))
  :prepwork
  ((define checking-store-elements-aux ((temporaries typed-place-listp)
                                        (p typed-placep)
                                        (rules borrow-rulesp)
                                        (node nat-listp)
                                        (cs checking-statep))
     :returns (new-cs checking-statep)
     :parents (checking-store-elements)
     :short "The flows from the elements into the array."
     (b* (((when (endp temporaries)) (checking-state-fix cs))
          ((typed-place p) p)
          (origins (typed-place->origins (car temporaries)))
          (flows (type-flows p.type origins p.origins nil)))
       (checking-store-elements-aux (cdr temporaries)
                                    p
                                    rules
                                    node
                                    (checking-flows flows rules node cs))))))

(define checking-take-other-fields ((index natp)
                                    (count natp)
                                    (given true-listp)
                                    (types type-listp)
                                    (p typed-placep)
                                    (node nat-listp)
                                    (cs checking-statep))
  :returns (new-cs checking-statep)
  :hooks nil
  :short "The base of a struct expression gives the fields
          that the expression does not give."
  (b* (((when (zp count)) (checking-state-fix cs))
       (index (lnfix index))
       (cs (if (member-equal index given)
               cs
             (checking-take (typed-place-field nil "" index types p)
                            node
                            cs))))
    (checking-take-other-fields (1+ index)
                                (1- count)
                                given
                                types
                                p
                                node
                                cs)))

(define struct-expr-field-list-indices
  ((fields rust$::struct-expr-field-listp) (declared fieldsp))
  :returns (indices true-listp)
  :short "The indices of the fields that a struct expression gives."
  (if (endp fields)
      nil
    (cons (struct-expr-field-index (car fields) declared)
          (struct-expr-field-list-indices (cdr fields) declared))))

(define checking-store-result ((result typep)
                               (arguments typed-place-listp)
                               (p typed-placep)
                               (env borrow-envp)
                               (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A place gets the result of a call,
          given the temporaries for the arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the type of the result has references,
     then there is one reference in the types of the parameters,
     and all those of the result have its lifetime.
     So the loans of the one of the arguments go to each of the others.")
   (xdoc::p
    "A call whose result is of a type without values does not return."))
  (b* (((borrow-env env) env)
       ((matching-env matching) env.matching)
       ((unless (type-inhabited-p result t matching.inhabited))
        (checking-stop cs))
       (count (type-references result))
       ((when (equal count 0))
        (checking-store nil p env.rules env.node cs))
       (origins (typed-place-list-origins arguments))
       ((unless (consp origins))
        (checking-error (borrow-error-kind-unsupported) env.node cs)))
    (checking-store (repeat count (car origins)) p env.rules env.node cs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Points.

(define checking-state-at ((point borrow-point-optionp) (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "Go on from another point."
  (change-checking-state cs :point point))

(define checking-arrive-in ((point borrow-point-optionp)
                            (live origin-setp)
                            (env borrow-envp)
                            (cs checking-statep))
  :returns (new-cs checking-statep)
  :hooks ((:fix :omit (live)))
  :short "Another way comes to the current point:
          see @(tsee checking-arrive).
          The origins of the caller are always live."
  (b* (((borrow-env env) env))
    (checking-arrive point (set::union env.callers live) env.rules cs)))

(define borrow-point-option-end-scope ((point borrow-point-optionp))
  :returns (new-point borrow-point-optionp)
  :short "The end of the innermost scope, if control reaches the point."
  (borrow-point-option-case point
                            :some (borrow-point-end-scope point.val)
                            :none nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bindings.

(define place-binding-local ((binding place-bindingp)
                             (written booleanp)
                             (env borrow-envp))
  :returns (p typed-placep)
  :short "The local that a pattern binds, which is the construct
          of the environment or a part of it."
  (b* (((place-binding binding) binding)
       (var (make-stack-variable-local :name binding.name
                                       :node (borrow-env->node env))))
    (typed-place-of-variable
     var
     (binding-type binding.ref binding.mut (typed-place->type binding.place))
     (if (and binding.mut (not binding.ref))
         (place-mutability-mutable)
       (place-mutability-immutable-variable))
     written)))

(define borrow-env-bind ((bindings place-binding-listp)
                         (written booleanp)
                         (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment with the locals that a pattern binds."
  (b* (((when (endp bindings)) (borrow-env-fix env))
       ((place-binding binding) (car bindings))
       (local (place-binding-local binding written env))
       ((borrow-env env) env))
    (borrow-env-bind (cdr bindings)
                     written
                     (change-borrow-env env
                                        :locals (omap::update binding.name
                                                              local
                                                              env.locals)))))

(define static-way-list-bindings ((ways static-way-listp))
  :returns (bindings place-binding-listp)
  :short "The bindings of the first of some ways of matching,
          which bind the same names with the same types."
  (and (consp ways)
       (static-way->bindings (car ways))))

(define borrow-env-bind-pattern ((pattern rust$::patternp)
                                 (type typep)
                                 (written booleanp)
                                 (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment with the locals that a pattern binds,
          given the type of what it matches."
  :long
  (xdoc::topstring
   (xdoc::p
    "Which place the pattern matches makes no difference for the locals."))
  (b* ((place (borrow-env-temporary type env))
       (ways (static-pattern-ways pattern place (borrow-env->matching env))))
    (borrow-env-bind (static-way-list-bindings ways) written env)))

(define checking-bind ((binding place-bindingp)
                       (scope natp)
                       (written booleanp)
                       (env borrow-envp)
                       (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A local that a pattern binds gets its value."
  (b* (((borrow-env env) env)
       ((place-binding binding) binding)
       (local (place-binding-local binding written env))
       (cs (checking-add-storage (typed-place-variable local) scope cs)))
    (if binding.ref
        (checking-borrow binding.place
                         binding.mut
                         nil
                         local
                         env.rules
                         env.node
                         cs)
      (checking-copy-or-move binding.place local env.rules env.node cs))))

(define checking-bind-list ((bindings place-binding-listp)
                            (scope natp)
                            (written booleanp)
                            (env borrow-envp)
                            (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "The locals that a pattern binds get their values."
  (if (endp bindings)
      (checking-state-fix cs)
    (checking-bind-list (cdr bindings)
                        scope
                        written
                        env
                        (checking-bind (car bindings) scope written env cs))))

(define checking-ways ((ways static-way-listp)
                       (scope natp)
                       (written booleanp)
                       (env borrow-envp)
                       (cs checking-statep))
  :returns (mv (new-cs checking-statep) (fails borrow-point-optionp))
  :short "A pattern is matched, without a guard."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ways of matching are tried one after another.
     Each may fail after its tests, as far as rustc knows.
     The result has the point after the bindings,
     where all the ways come together,
     and the point where all have failed.
     The locals get their storage in the scope given.
     What is live is for the first of the two points."))
  (b* (((borrow-env env) env)
       ((checking-state cs) cs)
       ((when (endp ways)) (mv (checking-stop cs) cs.point))
       ((static-way way) (car ways))
       (cs (checking-tests way.tests env.node cs))
       (before (checking-state->point cs))
       (cs (checking-bind-list way.bindings scope written env cs))
       (bound (checking-state->point cs))
       ((mv cs fails) (checking-ways (cdr ways)
                                     scope
                                     written
                                     env
                                     (checking-state-at before cs))))
    (mv (checking-arrive-in bound env.live env cs)
        fails))
  :verify-guards :after-returns)

(define checking-pattern ((ways static-way-listp)
                          (scope natp)
                          (written booleanp)
                          (env borrow-envp)
                          (cs checking-statep))
  :returns (mv (new-cs checking-statep) (fails borrow-point-optionp))
  :short "A pattern is matched (see @(tsee checking-ways)).
          It is an error if it has no ways of matching."
  (b* ((cs (checking-error-unless (consp ways)
                                  (borrow-error-kind-unsupported)
                                  (borrow-env->node env)
                                  cs)))
    (checking-ways ways scope written env cs)))

;;;;;;;;;;;;;;;;;;;;

; Guards.

(define guard-reference ((name stringp) (type typep) (env borrow-envp))
  :returns (p typed-placep)
  :short "The variable for a name that a pattern binds,
          while the guard is evaluated:
          a reference to what the name stands for, of the given type."
  (b* ((node (cons 1 (borrow-env->node env))))
    (typed-place-of-variable (make-stack-variable-local :name name :node node)
                             (make-type-reference :mut nil :type type)
                             (place-mutability-immutable-variable)
                             nil)))

(define place-binding-guard-reference ((binding place-bindingp)
                                       (env borrow-envp))
  :returns (p typed-placep)
  :short "The reference for a name in a guard:
          to the place that it is bound to,
          or, if it is bound by reference, to its local."
  (b* (((place-binding binding) binding)
       (type (typed-place->type binding.place)))
    (guard-reference binding.name
                     (binding-type binding.ref binding.mut type)
                     env)))

(define borrow-env-bind-guard ((bindings place-binding-listp)
                               (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment of a guard."
  (b* (((when (endp bindings)) (borrow-env-fix env))
       ((place-binding binding) (car bindings))
       (reference (place-binding-guard-reference binding env))
       ((borrow-env env) env))
    (borrow-env-bind-guard
     (cdr bindings)
     (change-borrow-env env
                        :locals (omap::update
                                 binding.name
                                 (typed-place-dereference reference)
                                 env.locals)))))

(define checking-bind-guard ((bindings place-binding-listp)
                             (scope natp)
                             (env borrow-envp)
                             (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "The names in a guard get what they stand for.
          A local that is bound by reference gets its value already here."
  (b* (((when (endp bindings)) (checking-state-fix cs))
       ((borrow-env env) env)
       (binding (car bindings))
       ((place-binding binding) binding)
       (reference (place-binding-guard-reference binding env))
       (local (place-binding-local binding nil env))
       (cs (if binding.ref
               (checking-bind binding scope nil env cs)
             cs))
       (target (if binding.ref local binding.place))
       (cs (checking-borrow target nil nil reference env.rules env.node cs)))
    (checking-bind-guard (cdr bindings) scope env cs)))

(define checking-bind-after-guard ((bindings place-binding-listp)
                                   (scope natp)
                                   (env borrow-envp)
                                   (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "After the guard holds, the references for the names that are
          bound by value are used, and their locals get their values."
  (b* (((when (endp bindings)) (checking-state-fix cs))
       (binding (car bindings))
       (node (borrow-env->node env))
       (reference (place-binding-guard-reference binding env))
       (cs (if (place-binding->ref binding)
               cs
             (b* ((cs (checking-use-variable (typed-place-variable reference)
                                             node
                                             cs)))
               (checking-bind binding scope nil env cs)))))
    (checking-bind-after-guard (cdr bindings) scope env cs)))

(define place-binding-list-guard-origins ((bindings place-binding-listp)
                                          (env borrow-envp))
  :returns (origins origin-setp)
  :short "The origins of the references for the names in a guard."
  (if (endp bindings)
      nil
    (set::union (typed-place->variable-origins
                 (place-binding-guard-reference (car bindings) env))
                (place-binding-list-guard-origins (cdr bindings) env)))
  :verify-guards :after-returns)

(define guard-loans-place ((env borrow-envp))
  :returns (p typed-placep)
  :short "The variable that has the loans of what a guard may not change."
  (typed-place-of-variable
   (stack-variable-temporary (cons 2 (borrow-env->node env)))
   (make-type-reference :mut nil :type (type-unit))
   (place-mutability-mutable)
   nil))

(define checking-guard-loans ((places static-place-setp)
                              (env borrow-envp)
                              (cs checking-statep))
  :returns (new-cs checking-statep)
  :hooks ((:fix :omit (places)))
  :short "The loans of the places that a guard may not change are made."
  :long
  (xdoc::topstring
   (xdoc::p
    "Their variable gets a new value, also in each iteration of a loop.
     As in rustc, to make such a loan is no conflict with any other one,
     also not with that of a binding by @('ref mut')
     that the pattern has made already."))
  (b* ((p (guard-loans-place env))
       (cs (checking-renew p (borrow-env->rules env) cs)))
    (checking-guard-loans-aux places
                              (typed-place-variable p)
                              (borrow-env->node env)
                              cs))
  :prepwork
  ((define checking-guard-loans-aux ((places static-place-setp)
                                     (var stack-variablep)
                                     (node nat-listp)
                                     (cs checking-statep))
     :returns (new-cs checking-statep)
     :hooks ((:fix :omit (places)))
     :parents (checking-guard-loans)
     :short "The variable gets the loans."
     (b* (((when (set::emptyp places)) (checking-state-fix cs))
          (place (set::head places))
          (cs (checking-use-place place node cs))
          (loan (make-loan-borrow :place place :kind (loan-kind-guard)))
          (borrows (borrow-state-add-loan
                    (make-origin-variable :variable var :index 0)
                    loan
                    (checking-state-borrows cs))))
       (checking-guard-loans-aux (set::tail places)
                                 var
                                 node
                                 (checking-state-change-borrows borrows
                                                                cs))))))

(define match-arm-list-guarded-places ((arms rust$::match-arm-listp)
                                       (p typed-placep)
                                       (env matching-envp))
  :returns (places static-place-setp)
  :short "The places that the guards of a @('match') may not change."
  (if (endp arms)
      nil
    (set::union (static-way-list-guarded-places
                 (static-pattern-ways (rust$::match-arm->pattern (car arms))
                                      p
                                      env))
                (match-arm-list-guarded-places (cdr arms) p env)))
  :verify-guards :after-returns)

(define match-arm-list-unguarded-ways ((arms rust$::match-arm-listp)
                                       (p typed-placep)
                                       (env matching-envp))
  :returns (ways static-way-listp)
  :short "The ways of matching of the arms of a @('match') without a guard."
  (b* (((when (endp arms)) nil)
       ((rust$::match-arm arm) (car arms))
       (rest (match-arm-list-unguarded-ways (cdr arms) p env)))
    (if arm.guard
        rest
      (append (static-pattern-ways arm.pattern p env) rest)))
  :prepwork
  ((defrulel true-listp-when-static-way-listp
     (implies (static-way-listp x)
              (true-listp x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Loops.

(define checking-loop-start ((live origin-setp)
                             (env borrow-envp)
                             (cs checking-statep))
  :returns (new-cs checking-statep)
  :hooks ((:fix :omit (live)))
  :short "The start of an iteration of the loop of the environment."
  :long
  (xdoc::topstring
   (xdoc::p
    "The state is the one that is given for the loop,
     with what is the case when control reaches the loop,
     which should be included in it.
     The result records this."))
  (b* (((borrow-env env) env)
       ((checking-state cs) cs)
       ((unless cs.point) (checking-state-fix cs))
       (given (if (omap::assoc env.node env.loops)
                  (omap::lookup env.node env.loops)
                (borrow-state-empty)))
       (borrows (borrow-state-join given (checking-state-borrows cs)))
       (borrows (borrow-state-combine (set::union env.callers live)
                                      env.rules
                                      borrows))
       (cs (checking-state-change-borrows borrows cs))
       (loops (checking-state->loops cs)))
    (change-checking-state cs
                           :loops (omap::update env.node borrows loops))))

(define checking-loop-again ((live origin-setp)
                             (env borrow-envp)
                             (cs checking-statep))
  :returns (new-cs checking-statep)
  :hooks ((:fix :omit (live)))
  :short "The end of an iteration of the loop of the environment,
          where the @('continue')s of the loop arrive too."
  :long
  (xdoc::topstring
   (xdoc::p
    "What is the case here is added to what is recorded for the loop.
     Then control does not go on here."))
  (b* (((borrow-env env) env)
       (live (set::union env.callers live))
       (cs (checking-land (make-jump :node env.node :continue t)
                          live
                          env.rules
                          cs))
       ((checking-state cs) cs)
       ((unless cs.point) (checking-state-fix cs))
       (before (if (omap::assoc env.node cs.loops)
                   (omap::lookup env.node cs.loops)
                 (borrow-state-empty)))
       (borrows (borrow-state-combine
                 live
                 env.rules
                 (borrow-state-join before (checking-state-borrows cs)))))
    (change-checking-state cs
                           :point nil
                           :loops (omap::update env.node borrows cs.loops))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Statements.

(define let-statement-type ((stmt rust$::statementp) (env borrow-envp))
  :guard (rust$::statement-case stmt :let-statement)
  :returns (mv (okp booleanp) (type typep) (written booleanp))
  :short "The type of a @('let'), and whether the program writes it."
  (b* (((rust$::let-statement stmt) stmt)
       ((typing-env declarations) (borrow-env-declarations env)))
    (rust$::type-option-case
     stmt.type
     :some (b* ((type (denoted-type stmt.type.val
                                    declarations.structs
                                    declarations.enums))
                ((when (fty::reserrp type)) (mv nil (type-unit) nil)))
             (mv t type (stype-written-p stmt.type.val)))
     :none (mv nil (type-unit) nil))))

(define borrow-env-after-statement ((stmt rust$::statementp)
                                    (env borrow-envp))
  :returns (new-env borrow-envp)
  :short "The environment with the locals that a statement binds,
          given that of the statement."
  (b* (((unless (rust$::statement-case stmt :let-statement))
        (borrow-env-fix env))
       ((rust$::let-statement stmt) stmt)
       ((mv & type written) (let-statement-type stmt env)))
    (borrow-env-bind-pattern (pattern-of-no-top-alt stmt.pattern)
                             type
                             written
                             env)))

(define pattern-simple-binding-p ((pattern rust$::pattern-no-top-altp))
  :returns (yes/no booleanp)
  :short "Check if a pattern is a name that is bound by value,
          also in parentheses."
  :measure (rust$::pattern-no-top-alt-count pattern)
  (rust$::pattern-no-top-alt-case
   pattern
   :identifier-pattern (and (not pattern.ref)
                            (rust$::pattern-no-top-alt-option-case
                             pattern.subpattern
                             :none))
   :grouped-pattern
   (b* ((alternatives (rust$::pattern->alternatives pattern.pattern)))
     (and (consp alternatives)
          (endp (cdr alternatives))
          (pattern-simple-binding-p (car alternatives))))
   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment on the parts of a function.

(defrulel true-listp-when-static-place-listp
  (implies (static-place-listp x)
           (true-listp x)))

(defines borrow-check-expressions
  :short "Go through expressions, and through what they consist of."
  :long
  (xdoc::topstring
   (xdoc::p
    "The functions correspond to those of the interpreter
     (see @(tsee interpret-expressions)).
     The environment is that of the construct
     (see @(tsee borrow-env)).
     The parts of a construct are numbered as in its typing
     (see @(tsee adjusted-typing)).")
   (xdoc::p
    "An expression in a value context has the place for its value.
     That the value is then used is for the construct around it to say."))
  :flag-local nil
  :ruler-extenders :all
  :hints (("Goal" :in-theory (enable len)))

  ;;;;;;;;;;;;;;;;;;;;

  (define borrow-check-expression ((expr rust$::expressionp)
                                   (typing adjusted-typingp)
                                   (dest typed-placep)
                                   (ext extension-optionp)
                                   (env borrow-envp)
                                   (cs checking-statep))
    :returns (new-cs checking-statep)
    :measure (two-nats-measure (rust$::expression-count expr) 1)
    :short "An expression in a value context."
    (b* (((borrow-env env) env)
         ((adjusted-typing typing) typing)
         ((adjusted-typing p0) (adjusted-part 0 typing.parts))
         ((adjusted-typing p1) (adjusted-part 1 typing.parts))
         (p2 (adjusted-part 2 typing.parts))
         (env0 (borrow-env-part 0 env))
         (env1 (borrow-env-part 1 env))
         (env2 (borrow-env-part 2 env))
         (ext-part (extension-of-part ext))
         ((when (expression-literal-val expr))
          (checking-store nil dest env.rules env.node cs))
         ((when (expression-static-place-p expr env))
          (b* (((mv p cs) (borrow-check-place expr
                                              typing
                                              ext
                                              (place-use-other)
                                              env
                                              cs)))
            (checking-copy-or-move p dest env.rules env.node cs))))
      (rust$::expression-case
       expr

       :path-expression (checking-store nil dest env.rules env.node cs)

       :grouped-expression
       (borrow-check-expression expr.expression
                                (adjusted-part 0 typing.parts)
                                dest
                                ext
                                env0
                                cs)

       :borrow-expression
       (b* (((when expr.raw)
             (checking-error (borrow-error-kind-unsupported) env.node cs))
            (outer-ext (extension-of-borrowed ext))
            (inner-ext (if expr.and-and
                           (extension-of-borrowed outer-ext)
                         outer-ext))
            ((mv p cs) (borrow-check-place
                        expr.expression
                        (adjusted-part 0 typing.parts)
                        inner-ext
                        (make-place-use-borrow :mut expr.mut
                                               :operand expr.expression)
                        env0
                        cs))
            ((unless expr.and-and)
             (checking-borrow p expr.mut nil dest env.rules env.node cs))
            (inner (borrow-env-temporary
                    (make-type-reference :mut expr.mut :type p0.type)
                    env1))
            (promoted (borrow-constant-p expr.mut
                                         expr.expression
                                         (borrow-env-declarations env)))
            (cs (checking-borrow p expr.mut nil inner env.rules env.node cs))
            (cs (checking-add-temporary inner promoted outer-ext env cs))
            (inner (change-typed-place inner :no-loan promoted)))
         (checking-borrow inner nil nil dest env.rules env.node cs))

       :negation-expression
       (b* ((cs (borrow-check-expression expr.expression
                                         (adjusted-part 0 typing.parts)
                                         (borrow-env-temporary p0.type env0)
                                         nil
                                         env0
                                         cs)))
         (checking-store nil dest env.rules env.node cs))

       :arithmetic-or-logical-expression
       (b* ((live (live-before-expression expr.right env1))
            (cs (borrow-check-expression expr.left
                                         (adjusted-part 0 typing.parts)
                                         (borrow-env-temporary p0.type env0)
                                         nil
                                         (borrow-env-live live env0)
                                         cs))
            (cs (borrow-check-expression expr.right
                                         (adjusted-part 1 typing.parts)
                                         (borrow-env-temporary p1.type env1)
                                         nil
                                         env1
                                         cs)))
         (checking-store nil dest env.rules env.node cs))

       :comparison-expression
       (b* ((live (live-before-expression expr.right env1))
            (cs (borrow-check-expression expr.left
                                         (adjusted-part 0 typing.parts)
                                         (borrow-env-temporary p0.type env0)
                                         nil
                                         (borrow-env-live live env0)
                                         cs))
            (cs (borrow-check-expression expr.right
                                         (adjusted-part 1 typing.parts)
                                         (borrow-env-temporary p1.type env1)
                                         nil
                                         env1
                                         cs)))
         (checking-store nil dest env.rules env.node cs))

       :lazy-boolean-expression
       (b* ((andp (rust$::lazy-boolean-operator-case expr.operator
                                                     :and t
                                                     :or nil))
            (live (live-before-expression expr.right env1))
            ((mv cs fails)
             (borrow-check-operand-condition expr.left
                                             (adjusted-part 0 typing.parts)
                                             (if andp live env.live)
                                             (if andp env.live live)
                                             env0
                                             cs))
            (holds (checking-state->point cs))
            (cs (checking-state-at (if andp holds fails) cs))
            (cs (checking-enter-scope cs))
            (cs (borrow-check-expression expr.right
                                         (adjusted-part 1 typing.parts)
                                         dest
                                         nil
                                         (borrow-env-enter-scope env1)
                                         cs))
            (cs (checking-exit-scope cs))
            (right (checking-state->point cs))
            (cs (checking-state-at (if andp fails holds) cs))
            (cs (checking-store nil dest env.rules env.node cs)))
         (checking-arrive-in right env.live env cs))

       :type-cast-expression
       (b* ((operand (borrow-env-temporary p0.type env0))
            (cs (borrow-check-expression expr.expression
                                         (adjusted-part 0 typing.parts)
                                         operand
                                         ext-part
                                         env0
                                         cs))
            (cs (checking-use-variable (typed-place-variable operand)
                                       env.node
                                       cs))
            (cast (change-typed-place (borrow-env-temporary typing.type env1)
                                      :written t))
            (cs (checking-store (typed-place->origins operand)
                                cast
                                env.rules
                                env.node
                                cs)))
         (checking-store (typed-place->origins cast)
                         dest
                         env.rules
                         env.node
                         cs))

       :assignment-expression
       (b* ((value (borrow-env-temporary p1.type env1))
            (live (live-before-assigned expr.left env0))
            (cs (borrow-check-expression expr.right
                                         (adjusted-part 1 typing.parts)
                                         value
                                         nil
                                         (borrow-env-live-with value live env1)
                                         cs))
            ((mv p cs)
             (borrow-check-place expr.left
                                 (adjusted-part 0 typing.parts)
                                 nil
                                 (place-use-other)
                                 (borrow-env-live-with value env.live env0)
                                 cs))
            (cs (checking-assign value p env.rules env.node cs)))
         (checking-store nil dest env.rules env.node cs))

       :compound-assignment-expression
       (b* ((value (borrow-env-temporary p1.type env1))
            (live (live-before-expression expr.left env0))
            (cs (borrow-check-expression expr.right
                                         (adjusted-part 1 typing.parts)
                                         value
                                         nil
                                         (borrow-env-live live env1)
                                         cs))
            ((mv p cs) (borrow-check-place expr.left
                                           (adjusted-part 0 typing.parts)
                                           nil
                                           (place-use-other)
                                           env0
                                           cs))
            (place (typed-place->place p))
            (cs (checking-take p env.node cs))
            (cs (checking-mutable p env.node cs))
            (cs (checking-access place (access-kind-write) t env.node cs)))
         (checking-store nil dest env.rules env.node cs))

       :tuple-expression
       (b* ((cs (borrow-check-operand-list expr.elements
                                           typing.parts
                                           0
                                           ext-part
                                           env
                                           cs))
            (temporaries (operand-temporaries typing.parts 0 env))
            (cs (checking-use-temporaries temporaries env.node cs)))
         (checking-store (typed-place-list-origins temporaries)
                         dest
                         env.rules
                         env.node
                         cs))

       :array-expression
       (b* (((mv listp elements) (expression-array-elements expr))
            (temporaries (operand-temporaries typing.parts 0 env))
            ((when listp)
             (b* ((cs (borrow-check-operand-list elements
                                                 typing.parts
                                                 0
                                                 ext-part
                                                 env
                                                 cs))
                  (cs (checking-use-temporaries temporaries env.node cs)))
               (checking-store-elements temporaries dest env cs)))
            ((mv repeatp element &) (expression-array-repeat expr))
            ((unless repeatp)
             (checking-error (borrow-error-kind-unsupported) env.node cs))
            (cs (borrow-check-expression element
                                         (adjusted-part 0 typing.parts)
                                         (borrow-env-temporary p0.type env0)
                                         nil
                                         env0
                                         cs))
            (cs (checking-use-temporaries temporaries env.node cs)))
         (checking-store-elements temporaries dest env cs))

       :struct-expr-struct
       (b* (((mv found & fields)
             (path-in-expression-item expr.path (borrow-env-declarations env)))
            ((when (or (not found) expr.et-cetera))
             (checking-error (borrow-error-kind-unsupported) env.node cs))
            (live (rust$::expression-option-case
                   expr.base
                   :some (live-before-expression expr.base.val env0)
                   :none env.live))
            (cs (borrow-check-struct-expr-field-list
                 expr.fields
                 (rest typing.parts)
                 1
                 ext-part
                 (borrow-env-live live env)
                 cs)))
         (rust$::expression-option-case
          expr.base
          :none (checking-store nil dest env.rules env.node cs)
          :some
          (b* (((mv p cs) (borrow-check-place expr.base.val
                                              (adjusted-part 0 typing.parts)
                                              nil
                                              (place-use-other)
                                              env0
                                              cs))
               (types (fields-types fields))
               (given (struct-expr-field-list-indices expr.fields fields))
               (cs (checking-take-other-fields 0
                                               (len types)
                                               given
                                               types
                                               p
                                               env.node
                                               cs)))
            (checking-store nil dest env.rules env.node cs))))

       :call-expression
       (b* ((declarations (borrow-env-declarations env))
            ((mv found & result) (call-signature expr.function declarations))
            ((unless found)
             (checking-error (borrow-error-kind-unsupported) env.node cs))
            (arguments (operand-temporaries typing.parts 0 env))
            ((when (eq (callee-kind expr.function declarations) :constructor))
             (b* ((cs (borrow-check-operand-list
                       expr.arguments
                       typing.parts
                       0
                       (extension-of-constructor-argument
                        ext
                        (borrow-env-version env))
                       env
                       cs))
                  (cs (checking-use-temporaries arguments env.node cs)))
               (checking-store nil dest env.rules env.node cs)))
            ((mv reserved cs) (borrow-check-argument-list expr.arguments
                                                          typing.parts
                                                          0
                                                          env
                                                          cs))
            (cs (checking-activate reserved env.node cs))
            (cs (checking-use-temporaries arguments env.node cs)))
         (checking-store-result result arguments dest env cs))

       :break-expression
       (b* ((target? (jump-target-list-find (label-name expr.label)
                                            env.targets)))
         (jump-target-option-case
          target?
          :none (checking-error (borrow-error-kind-unsupported) env.node cs)
          :some
          (b* (((jump-target target) target?.val)
               (cs (rust$::expression-option-case
                    expr.expression
                    :none (checking-store nil
                                          target.destination
                                          env.rules
                                          env.node
                                          cs)
                    :some (borrow-check-expression
                           expr.expression.val
                           (adjusted-part 0 typing.parts)
                           target.destination
                           nil
                           (borrow-env-live target.live env0)
                           cs))))
            (checking-jump (make-jump :node target.node :continue nil)
                           target.depth
                           cs))))

       :continue-expression
       (b* ((target? (jump-target-list-find (label-name expr.label)
                                            env.targets)))
         (jump-target-option-case
          target?
          :none (checking-error (borrow-error-kind-unsupported) env.node cs)
          :some (b* (((jump-target target) target?.val))
                  (checking-jump (make-jump :node target.node :continue t)
                                 target.depth
                                 cs))))

       :return-expression
       (checking-stop
        (rust$::expression-option-case
         expr.expression
         :none cs
         :some (borrow-check-expression expr.expression.val
                                        (adjusted-part 0 typing.parts)
                                        env.result
                                        nil
                                        (borrow-env-live nil env0)
                                        cs)))

       :block-expression
       (borrow-check-block expr.block
                           (adjusted-part 0 typing.parts)
                           dest
                           ext
                           env0
                           cs)

       :label-block-expression
       (b* ((target (make-jump-target
                     :label (rust$::lifetime->name expr.label)
                     :block t
                     :node env.node
                     :depth env.depth
                     :destination dest
                     :live env.live
                     :live-at-start nil))
            (cs (borrow-check-block expr.block
                                    (adjusted-part 0 typing.parts)
                                    dest
                                    ext
                                    (borrow-env-enter-target target env0)
                                    cs)))
         (checking-land (make-jump :node env.node :continue nil)
                        (set::union env.callers env.live)
                        env.rules
                        cs))

       :infinite-loop-expression
       (b* ((live-at-start (live-before-expression expr env))
            (target (make-jump-target :label (label-name expr.label)
                                      :block nil
                                      :node env.node
                                      :depth env.depth
                                      :destination dest
                                      :live env.live
                                      :live-at-start live-at-start))
            (inner-env (borrow-env-live live-at-start
                                        (borrow-env-enter-scope
                                         (borrow-env-enter-target target
                                                                  env0))))
            (cs (checking-loop-start live-at-start env cs))
            (cs (checking-enter-scope cs))
            (cs (borrow-check-block expr.block
                                    (adjusted-part 0 typing.parts)
                                    (borrow-env-temporary p0.type env1)
                                    nil
                                    inner-env
                                    cs))
            (cs (checking-exit-scope cs))
            (cs (checking-loop-again live-at-start env cs)))
         (checking-land (make-jump :node env.node :continue nil)
                        (set::union env.callers env.live)
                        env.rules
                        cs))

       :predicate-loop-expression
       (b* ((live-at-start (live-before-expression expr env))
            (target (make-jump-target :label (label-name expr.label)
                                      :block nil
                                      :node env.node
                                      :depth env.depth
                                      :destination dest
                                      :live env.live
                                      :live-at-start live-at-start))
            (loop-env (borrow-env-enter-scope
                       (borrow-env-enter-target target env)))
            (body-env (borrow-env-bind-conditions expr.conditions
                                                  p0.type
                                                  0
                                                  loop-env))
            (body-env (borrow-env-live live-at-start
                                       (borrow-env-part 1 body-env)))
            (cs (checking-loop-start live-at-start env cs))
            (cs (checking-enter-scope cs))
            ((mv cs fails)
             (borrow-check-conditions expr.conditions
                                      (adjusted-part 0 typing.parts)
                                      env.depth
                                      (live-before-block expr.block body-env)
                                      env.live
                                      (borrow-env-part 0 loop-env)
                                      cs))
            (cs (borrow-check-block expr.block
                                    (adjusted-part 1 typing.parts)
                                    (borrow-env-temporary p1.type env2)
                                    nil
                                    body-env
                                    cs))
            (cs (checking-exit-scope cs))
            (cs (checking-loop-again live-at-start env cs))
            (cs (checking-state-at (borrow-point-option-end-scope fails) cs))
            (cs (checking-store nil dest env.rules env.node cs)))
         (checking-land (make-jump :node env.node :continue nil)
                        (set::union env.callers env.live)
                        env.rules
                        cs))

       :if-expression
       (b* ((inner-env (change-borrow-env
                        (borrow-env-enter-scope env)
                        :scope (if (temporaries-end-early-p env.edition)
                                   env.depth
                                 env.scope)))
            (then-env (borrow-env-bind-conditions expr.conditions
                                                  p0.type
                                                  0
                                                  inner-env))
            (then-env (change-borrow-env then-env :scope env.depth))
            (then-env (borrow-env-part 1 then-env))
            (live-then (live-before-block expr.block then-env))
            (live-else (rust$::expression-option-case
                        expr.else
                        :some (live-before-expression expr.else.val env2)
                        :none env.live))
            (cs (checking-enter-scope cs))
            ((mv cs fails)
             (borrow-check-conditions expr.conditions
                                      (adjusted-part 0 typing.parts)
                                      env.depth
                                      live-then
                                      live-else
                                      (borrow-env-part 0 inner-env)
                                      cs))
            (cs (borrow-check-block expr.block
                                    (adjusted-part 1 typing.parts)
                                    dest
                                    ext-part
                                    then-env
                                    cs))
            (cs (checking-exit-scope cs))
            (then (checking-state->point cs))
            (cs (checking-state-at (borrow-point-option-end-scope fails) cs))
            (cs (rust$::expression-option-case
                 expr.else
                 :none (checking-store nil dest env.rules env.node cs)
                 :some
                 (b* ((cs (checking-enter-scope cs))
                      (cs (borrow-check-expression
                           expr.else.val
                           p2
                           dest
                           ext-part
                           (borrow-env-enter-scope env2)
                           cs)))
                   (checking-exit-scope cs)))))
         (checking-arrive-in then env.live env cs))

       :match-expression
       (b* ((live (live-before-match-arm-list expr.arms env))
            ((mv p cs) (borrow-check-place
                        expr.scrutinee
                        (adjusted-part 0 typing.parts)
                        nil
                        (make-place-use-match
                         :patterns (match-arm-list-patterns expr.arms)
                         :scrutinee expr.scrutinee)
                        (borrow-env-live live env0)
                        cs))
            (cs (checking-use-variable (typed-place-variable p) env.node cs))
            (guarded (match-arm-list-guarded-places expr.arms
                                                    p
                                                    env.matching))
            (may-fail (static-way-list-may-fail-p
                       (match-arm-list-unguarded-ways expr.arms
                                                      p
                                                      env.matching))))
         (borrow-check-match-arm-list expr.arms
                                      (rest typing.parts)
                                      1
                                      p
                                      may-fail
                                      guarded
                                      dest
                                      ext-part
                                      nil
                                      env
                                      cs))

       :otherwise
       (checking-error (borrow-error-kind-unsupported) env.node cs))))

  ;;;;;;;;;;;;;;;;;;;;

  (define borrow-check-operand-list ((exprs rust$::expression-listp)
                                     (typings adjusted-typing-listp)
                                     (index natp)
                                     (ext extension-optionp)
                                     (env borrow-envp)
                                     (cs checking-statep))
    :returns (new-cs checking-statep)
    :measure (two-nats-measure (rust$::expression-list-count exprs) 0)
    :short "Some operands, one after another, each in a temporary.
            They are parts of the construct of the environment."
    (b* (((when (endp exprs)) (checking-state-fix cs))
         (index (lnfix index))
         (typing (adjusted-part 0 typings))
         (operand-env (borrow-env-part index env))
         (temporary (borrow-env-temporary (adjusted-typing->type typing)
                                          operand-env))
         (env (borrow-env-live-with temporary (borrow-env->live env) env))
         (live (live-before-expression-list (cdr exprs) env))
         (cs (borrow-check-expression (car exprs)
                                      typing
                                      temporary
                                      ext
                                      (borrow-env-live live operand-env)
                                      cs)))
      (borrow-check-operand-list (cdr exprs)
                                 (cdr typings)
                                 (1+ index)
                                 ext
                                 env
                                 cs)))

  (define borrow-check-argument-list ((exprs rust$::expression-listp)
                                      (typings adjusted-typing-listp)
                                      (index natp)
                                      (env borrow-envp)
                                      (cs checking-statep))
    :returns (mv (reserved static-place-listp) (new-cs checking-statep))
    :measure (two-nats-measure (rust$::expression-list-count exprs) 0)
    :short "The arguments of a call of a function,
            with the places that they have reserved for the call."
    (b* (((when (endp exprs)) (mv nil (checking-state-fix cs)))
         (index (lnfix index))
         (typing (adjusted-part 0 typings))
         (argument-env (borrow-env-part index env))
         (temporary (borrow-env-temporary (adjusted-typing->type typing)
                                          argument-env))
         (env (borrow-env-live-with temporary (borrow-env->live env) env))
         (live (live-before-expression-list (cdr exprs) env))
         ((mv place? cs) (borrow-check-argument (car exprs)
                                                typing
                                                temporary
                                                (borrow-env-live live
                                                                 argument-env)
                                                cs))
         ((mv reserved cs) (borrow-check-argument-list (cdr exprs)
                                                       (cdr typings)
                                                       (1+ index)
                                                       env
                                                       cs)))
      (mv (append place? reserved) cs)))

  (define borrow-check-argument ((expr rust$::expressionp)
                                 (typing adjusted-typingp)
                                 (dest typed-placep)
                                 (env borrow-envp)
                                 (cs checking-statep))
    :returns (mv (reserved static-place-listp) (new-cs checking-statep))
    :measure (two-nats-measure (rust$::expression-count expr) 2)
    :short "An argument of a call of a function.
            If it is a mutable borrow, then it only reserves its place."
    (b* (((borrow-env env) env)
         ((adjusted-typing typing) typing)
         ((unless (and (rust$::expression-case expr :borrow-expression)
                       (rust$::borrow-expression->mut expr)
                       (not (rust$::borrow-expression->and-and expr))
                       (not (rust$::borrow-expression->raw expr))))
          (mv nil (borrow-check-expression expr typing dest nil env cs)))
         ((rust$::borrow-expression expr) expr)
         ((mv p cs) (borrow-check-place
                     expr.expression
                     (adjusted-part 0 typing.parts)
                     nil
                     (make-place-use-borrow :mut t :operand expr.expression)
                     (borrow-env-part 0 env)
                     cs)))
      (mv (list (typed-place->place p))
          (checking-borrow p t t dest env.rules env.node cs))))

  (define borrow-check-struct-expr-field-list
    ((fields rust$::struct-expr-field-listp)
     (typings adjusted-typing-listp)
     (index natp)
     (ext extension-optionp)
     (env borrow-envp)
     (cs checking-statep))
    :returns (new-cs checking-statep)
    :measure (two-nats-measure (rust$::struct-expr-field-list-count fields) 0)
    :short "The fields of a struct expression, each in a temporary."
    (b* (((when (endp fields)) (checking-state-fix cs))
         (index (lnfix index))
         (typing (adjusted-part 0 typings))
         (live (live-before-struct-expr-field-list (cdr fields) env))
         (cs (borrow-check-struct-expr-field
              (car fields)
              typing
              ext
              (borrow-env-live live (borrow-env-part index env))
              cs)))
      (borrow-check-struct-expr-field-list (cdr fields)
                                           (cdr typings)
                                           (1+ index)
                                           ext
                                           env
                                           cs)))

  (define borrow-check-struct-expr-field ((field rust$::struct-expr-fieldp)
                                          (typing adjusted-typingp)
                                          (ext extension-optionp)
                                          (env borrow-envp)
                                          (cs checking-statep))
    :returns (new-cs checking-statep)
    :measure (two-nats-measure (rust$::struct-expr-field-count field) 0)
    :short "A field of a struct expression."
    (b* (((borrow-env env) env)
         (dest (borrow-env-temporary (adjusted-typing->type typing) env)))
      (rust$::struct-expr-field-case
       field
       :shorthand
       (b* ((place? (borrow-env-local (rust$::identifier->name field.name)
                                      env)))
         (typed-place-option-case
          place?
          :some (checking-copy-or-move place?.val dest env.rules env.node cs)
          :none (checking-error (borrow-error-kind-unsupported) env.node cs)))
       :identifier
       (borrow-check-expression field.expression typing dest ext env cs)
       :tuple-index
       (borrow-check-expression field.expression typing dest ext env cs))))

  ;;;;;;;;;;;;;;;;;;;;

  (define borrow-check-place ((expr rust$::expressionp)
                              (typing adjusted-typingp)
                              (ext extension-optionp)
                              (use place-usep)
                              (env borrow-envp)
                              (cs checking-statep))
    :returns (mv (p typed-placep) (new-cs checking-statep))
    :measure (two-nats-measure (rust$::expression-count expr)
                               (if (expression-static-place-p expr env) 0 2))
    :short "An expression in a place context, with the place that it is."
    :long
    (xdoc::topstring
     (xdoc::p
      "A place is not read here, but where it is used.
       The base of an index is used after the index is evaluated,
       and nothing protects it before."))
    (b* (((borrow-env env) env)
         ((adjusted-typing typing) typing)
         (p0 (adjusted-part 0 typing.parts))
         (env0 (borrow-env-part 0 env))
         ((unless (expression-static-place-p expr env))
          (b* ((temporary (borrow-env-temporary typing.type env))
               (cs (borrow-check-expression
                    expr
                    typing
                    temporary
                    ext
                    (borrow-env-live-with temporary env.live env)
                    cs))
               (promoted (place-use-promoted-statically-p use
                                                          typing.type
                                                          env)))
            (mv (change-typed-place temporary :no-loan promoted)
                (checking-add-temporary temporary promoted ext env cs)))))
      (rust$::expression-case
       expr

       :path-expression
       (b* ((place? (borrow-env-local (path-local-name expr.path) env)))
         (mv (typed-place-option-case place?
                                      :some place?.val
                                      :none (borrow-env-temporary typing.type
                                                                  env))
             (checking-state-fix cs)))

       :grouped-expression
       (borrow-check-place expr.expression p0 ext use env0 cs)

       :dereference-expression
       (b* (((mv p cs) (borrow-check-place expr.expression
                                           p0
                                           (extension-of-base ext)
                                           (place-use-other)
                                           env0
                                           cs)))
         (mv (typed-place-dereference p) cs))

       :field-expression
       (b* (((mv p cs) (borrow-check-place expr.expression
                                           p0
                                           (extension-of-base ext)
                                           use
                                           env0
                                           cs))
            (fields (type-struct-fields (typed-place->type p) env))
            (name (rust$::path-ident-segment-case
                   expr.name
                   :identifier (rust$::identifier->name
                                expr.name.identifier)
                   :otherwise ""))
            (index (or (fields-named-index name fields) 0)))
         (mv (typed-place-field nil "" index (fields-types fields) p)
             cs))

       :tuple-indexing-expression
       (b* (((mv p cs) (borrow-check-place expr.expression
                                           p0
                                           (extension-of-base ext)
                                           use
                                           env0
                                           cs))
            (type (typed-place->type p))
            (types (type-case type
                              :tuple type.elements
                              :otherwise (fields-types
                                          (type-struct-fields type env))))
            (index (or (tuple-index-value expr.index) 0)))
         (mv (typed-place-field nil "" index types p)
             cs))

       :index-expression
       (b* ((env1 (borrow-env-part 1 env))
            (live (live-before-expression expr.index env1))
            ((mv p cs) (borrow-check-place expr.expression
                                           p0
                                           (extension-of-base ext)
                                           use
                                           (borrow-env-live live env0)
                                           cs))
            ((adjusted-typing p1) (adjusted-part 1 typing.parts))
            (cs (borrow-check-expression expr.index
                                         (adjusted-part 1 typing.parts)
                                         (borrow-env-temporary p1.type env1)
                                         nil
                                         (borrow-env-live-with p env.live env1)
                                         cs))
            (cs (checking-use-place (typed-place->place p) env.node cs)))
         (mv (typed-place-element (static-step-any-element) p)
             cs))

       :otherwise
       (mv (borrow-env-temporary typing.type env)
           (checking-error (borrow-error-kind-unsupported) env.node cs)))))

  ;;;;;;;;;;;;;;;;;;;;

  (define borrow-check-operand-condition ((expr rust$::expressionp)
                                          (typing adjusted-typingp)
                                          (live-if-holds origin-setp)
                                          (live-if-fails origin-setp)
                                          (env borrow-envp)
                                          (cs checking-statep))
    :returns (mv (new-cs checking-statep) (fails borrow-point-optionp))
    :measure (two-nats-measure (rust$::expression-count expr) 3)
    :short "A boolean expression that control depends on,
            in a scope for its temporaries."
    (b* (((mv cs fails)
          (borrow-check-condition-expression expr
                                             typing
                                             live-if-holds
                                             live-if-fails
                                             (borrow-env-enter-scope env)
                                             (checking-enter-scope cs))))
      (mv (checking-exit-scope cs)
          (borrow-point-option-end-scope fails))))

  (define borrow-check-condition-expression ((expr rust$::expressionp)
                                             (typing adjusted-typingp)
                                             (live-if-holds origin-setp)
                                             (live-if-fails origin-setp)
                                             (env borrow-envp)
                                             (cs checking-statep))
    :returns (mv (new-cs checking-statep) (fails borrow-point-optionp))
    :measure (two-nats-measure (rust$::expression-count expr) 2)
    :short "A boolean expression that control depends on.
            The state after is for the way where it is true;
            the other result is the point where it is false."
    (b* (((adjusted-typing typing) typing)
         (p0 (adjusted-part 0 typing.parts))
         (env0 (borrow-env-part 0 env))
         (env1 (borrow-env-part 1 env))
         (live-if-holds (origin-set-fix live-if-holds))
         (live-if-fails (origin-set-fix live-if-fails))
         (live (set::union live-if-holds live-if-fails))
         ((when (rust$::expression-case expr :grouped-expression))
          (borrow-check-condition-expression
           (rust$::grouped-expression->expression expr)
           p0
           live-if-holds
           live-if-fails
           env0
           cs))
         ((when (and (rust$::expression-case expr :negation-expression)
                     (rust$::negation-operator-case
                      (rust$::negation-expression->operator expr)
                      :not)))
          (b* (((mv cs fails) (borrow-check-condition-expression
                               (rust$::negation-expression->expression expr)
                               p0
                               live-if-fails
                               live-if-holds
                               env0
                               cs)))
            (mv (checking-state-at fails cs)
                (checking-state->point cs))))
         ((when (rust$::expression-case expr :lazy-boolean-expression))
          (b* (((rust$::lazy-boolean-expression expr) expr)
               (andp (rust$::lazy-boolean-operator-case expr.operator
                                                        :and t
                                                        :or nil))
               (live-right (live-before-expression expr.right
                                                   (borrow-env-live live env1)))
               ((mv cs fails-left)
                (borrow-check-operand-condition
                 expr.left
                 p0
                 (if andp live-right live-if-holds)
                 (if andp live-if-fails live-right)
                 env0
                 cs))
               (holds-left (checking-state->point cs))
               (cs (checking-state-at (if andp holds-left fails-left) cs))
               ((mv cs fails)
                (borrow-check-operand-condition expr.right
                                                (adjusted-part 1 typing.parts)
                                                live-if-holds
                                                live-if-fails
                                                env1
                                                cs))
               ((unless andp)
                (mv (checking-arrive-in holds-left live-if-holds env cs)
                    fails))
               (holds (checking-state->point cs))
               (cs (checking-arrive-in fails-left
                                       live-if-fails
                                       env
                                       (checking-state-at fails cs))))
            (mv (checking-state-at holds cs)
                (checking-state->point cs))))
         (cs (borrow-check-expression expr
                                      typing
                                      (borrow-env-temporary typing.type env)
                                      nil
                                      (borrow-env-live live env)
                                      cs)))
      (mv cs (checking-state->point cs))))

  (define borrow-check-conditions ((conditions rust$::conditionsp)
                                   (typing adjusted-typingp)
                                   (scope natp)
                                   (live-if-holds origin-setp)
                                   (live-if-fails origin-setp)
                                   (env borrow-envp)
                                   (cs checking-statep))
    :returns (mv (new-cs checking-statep) (fails borrow-point-optionp))
    :measure (two-nats-measure (rust$::conditions-count conditions) 0)
    :short "The condition of an @('if') or a @('while').
            The locals that a @('let') binds are in the scope given."
    (b* (((borrow-env env) env)
         (live-if-holds (origin-set-fix live-if-holds))
         (live-if-fails (origin-set-fix live-if-fails)))
      (rust$::conditions-case
       conditions
       :expression
       (borrow-check-operand-condition conditions.expression
                                       typing
                                       live-if-holds
                                       live-if-fails
                                       env
                                       cs)
       :let-chain
       (b* (((mv okp pattern scrutinee) (conditions-let conditions))
            ((unless okp)
             (mv (checking-error (borrow-error-kind-unsupported) env.node cs)
                 nil))
            ((mv p cs)
             (borrow-check-place
              scrutinee
              typing
              nil
              (make-place-use-match :patterns (list pattern)
                                    :scrutinee scrutinee)
              (borrow-env-live (set::union live-if-holds live-if-fails) env)
              cs))
            (cs (checking-use-variable (typed-place-variable p) env.node cs)))
         (checking-pattern (static-pattern-ways pattern p env.matching)
                           scope
                           nil
                           (borrow-env-live live-if-holds env)
                           cs)))))

  ;;;;;;;;;;;;;;;;;;;;

  (define borrow-check-match-arm-list ((arms rust$::match-arm-listp)
                                       (typings adjusted-typing-listp)
                                       (index natp)
                                       (p typed-placep)
                                       (may-fail booleanp)
                                       (guarded static-place-setp)
                                       (dest typed-placep)
                                       (ext extension-optionp)
                                       (ends borrow-point-optionp)
                                       (env borrow-envp)
                                       (cs checking-statep))
    :returns (new-cs checking-statep)
    :measure (two-nats-measure (rust$::match-arm-list-count arms) 0)
    :short "The arms of a @('match'), which are tried one after another.
            The ends of the arms before come together in @('ends')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Where all arms have failed, if they may
       (see @(tsee static-way-list-may-fail-p)),
       rustc takes the whole scrutinee as used."))
    (b* (((borrow-env env) env)
         ((when (endp arms))
          (b* ((cs (if may-fail
                       (checking-use-place (typed-place->place p) env.node cs)
                     cs)))
            (checking-arrive-in ends env.live env (checking-stop cs))))
         (index (lnfix index))
         (arm-env (borrow-env-part index env))
         (live-next (live-before-match-arm-list (cdr arms) env))
         (live-next (if (or may-fail (consp (cdr arms)))
                        (set::union (typed-place->variable-origins p)
                                    live-next)
                      live-next))
         ((mv cs next) (borrow-check-match-arm (car arms)
                                               (adjusted-part 0 typings)
                                               p
                                               guarded
                                               dest
                                               ext
                                               live-next
                                               arm-env
                                               cs))
         (ends (borrow-point-option-join ends (checking-state->point cs))))
      (borrow-check-match-arm-list (cdr arms)
                                   (cdr typings)
                                   (1+ index)
                                   p
                                   may-fail
                                   guarded
                                   dest
                                   ext
                                   ends
                                   env
                                   (checking-state-at next cs))))

  (define borrow-check-match-arm ((arm rust$::match-armp)
                                  (typing adjusted-typingp)
                                  (p typed-placep)
                                  (guarded static-place-setp)
                                  (dest typed-placep)
                                  (ext extension-optionp)
                                  (live-next origin-setp)
                                  (env borrow-envp)
                                  (cs checking-statep))
    :returns (mv (new-cs checking-statep) (next borrow-point-optionp))
    :measure (two-nats-measure (rust$::match-arm-count arm) 0)
    :short "An arm of a @('match'), with the point where the next arm is tried."
    (b* (((borrow-env env) env)
         ((rust$::match-arm arm) arm)
         ((adjusted-typing typing) typing)
         (ways (static-pattern-ways arm.pattern p env.matching))
         (body-env (borrow-env-bind (static-way-list-bindings ways) nil env))
         (body-env (borrow-env-part 0 (borrow-env-enter-scope body-env)))
         (live-body (live-before-expression arm.body body-env))
         ((mv cs next)
          (rust$::conditions-option-case
           arm.guard
           :none
           (b* (((mv cs next) (checking-pattern ways
                                                env.depth
                                                nil
                                                (borrow-env-live live-body env)
                                                (checking-enter-scope cs))))
             (mv cs (borrow-point-option-end-scope next)))
           :some
           (b* (((unless (and (rust$::conditions-case arm.guard.val :expression)
                              (consp ways)))
                 (mv (checking-error (borrow-error-kind-unsupported)
                                     env.node
                                     cs)
                     nil)))
             (borrow-check-guarded-ways
              ways
              (rust$::conditions-expression->expression arm.guard.val)
              (adjusted-part 1 typing.parts)
              guarded
              live-body
              (set::union (typed-place->variable-origins p)
                          (set::union (live-before-match-arm arm env)
                                      (origin-set-fix live-next)))
              nil
              env
              cs))))
         (cs (borrow-check-expression arm.body
                                      (adjusted-part 0 typing.parts)
                                      dest
                                      ext
                                      body-env
                                      cs)))
      (mv (checking-exit-scope cs) next)))

  (define borrow-check-guarded-ways ((ways static-way-listp)
                                     (guard rust$::expressionp)
                                     (typing adjusted-typingp)
                                     (guarded static-place-setp)
                                     (live-body origin-setp)
                                     (live-next origin-setp)
                                     (bodies borrow-point-optionp)
                                     (env borrow-envp)
                                     (cs checking-statep))
    :returns (mv (new-cs checking-statep) (next borrow-point-optionp))
    :measure (two-nats-measure (rust$::expression-count guard)
                               (+ 4 (len ways)))
    :short "The ways in which an arm with a guard can match,
            which are tried one after another."
    :long
    (xdoc::topstring
     (xdoc::p
      "The state after is for the start of the body, in the scope of the arm,
       where all the ways come together.
       The other result is the point where the next arm is tried.")
     (xdoc::p
      "For each way, the names in the guard get what they stand for,
       and loans are made of the places that the guard may not change.
       After the guard holds, these loans are used,
       and the locals get their values.
       The next way is tried after the tests, or after the guard is false."))
    (b* (((borrow-env env) env)
         ((checking-state cs) cs)
         ((when (endp ways))
          (mv (checking-arrive-in bodies
                                  (origin-set-fix live-body)
                                  env
                                  (checking-stop cs))
              cs.point))
         (live-body (origin-set-fix live-body))
         (live-next (origin-set-fix live-next))
         ((static-way way) (car ways))
         (cs (checking-tests way.tests env.node cs))
         (after-tests (checking-state->point cs))
         (cs (checking-enter-scope cs))
         (cs (checking-bind-guard way.bindings env.depth env cs))
         (cs (checking-guard-loans (static-place-set-fix guarded) env cs))
         (guard-env (borrow-env-enter-scope
                     (borrow-env-part 1 (borrow-env-bind-guard way.bindings
                                                               env))))
         (live-holds (set::union
                      (place-binding-list-guard-origins way.bindings env)
                      live-body))
         ((mv cs fails) (borrow-check-operand-condition guard
                                                        typing
                                                        live-holds
                                                        live-next
                                                        guard-env
                                                        cs))
         (loans (guard-loans-place env))
         (cs (checking-use-variable (typed-place-variable loans) env.node cs))
         (cs (checking-bind-after-guard way.bindings env.depth env cs))
         (bodies (borrow-point-option-join bodies
                                           (checking-state->point cs)))
         (cs (checking-state-at (borrow-point-option-end-scope fails) cs))
         (cs (checking-arrive-in after-tests live-next env cs)))
      (borrow-check-guarded-ways (cdr ways)
                                 guard
                                 typing
                                 guarded
                                 live-body
                                 live-next
                                 bodies
                                 env
                                 cs)))

  ;;;;;;;;;;;;;;;;;;;;

  (define borrow-check-block ((block rust$::block-expressionp)
                              (typing adjusted-typingp)
                              (dest typed-placep)
                              (ext extension-optionp)
                              (env borrow-envp)
                              (cs checking-statep))
    :returns (new-cs checking-statep)
    :measure (two-nats-measure (rust$::block-expression-count block) 0)
    :short "A block."
    (b* (((borrow-env env) env)
         ((adjusted-typing typing) typing)
         (tail? (block-tail block))
         (inner-env (change-borrow-env env :depth (1+ env.depth)))
         (cs (checking-enter-scope cs))
         ((mv inner-env cs)
          (borrow-check-statement-list (block-statements block)
                                       (rest typing.parts)
                                       1
                                       tail?
                                       env.depth
                                       inner-env
                                       cs))
         (cs (rust$::expression-option-case
              tail?
              :none (checking-store nil dest env.rules env.node cs)
              :some
              (b* ((early (temporaries-end-early-p env.edition))
                   (tail-env (if early
                                 (borrow-env-enter-scope inner-env)
                               inner-env))
                   (cs (if early (checking-enter-scope cs) cs))
                   (cs (borrow-check-expression tail?.val
                                                (adjusted-part 0 typing.parts)
                                                dest
                                                (extension-of-part ext)
                                                (borrow-env-part 0 tail-env)
                                                cs)))
                (if early (checking-exit-scope cs) cs)))))
      (checking-exit-scope cs)))

  (define borrow-check-statement-list ((stmts rust$::statement-listp)
                                       (typings adjusted-typing-listp)
                                       (index natp)
                                       (tail? rust$::expression-optionp)
                                       (scope natp)
                                       (env borrow-envp)
                                       (cs checking-statep))
    :returns (mv (new-env borrow-envp) (new-cs checking-statep))
    :measure (two-nats-measure (rust$::statement-list-count stmts) 0)
    :short "Some statements of a block, one after another,
            with the environment after them.
            The locals that they bind are in the scope given."
    (b* (((when (endp stmts))
          (mv (borrow-env-fix env) (checking-state-fix cs)))
         (index (lnfix index))
         (stmt-env (borrow-env-part index env))
         (next-env (change-borrow-env
                    env
                    :locals (borrow-env->locals
                             (borrow-env-after-statement (car stmts)
                                                         stmt-env))))
         (live (live-before-rest-of-block (cdr stmts) tail? next-env))
         (cs (borrow-check-statement (car stmts)
                                     (adjusted-part 0 typings)
                                     scope
                                     (borrow-env-live live stmt-env)
                                     cs)))
      (borrow-check-statement-list (cdr stmts)
                                   (cdr typings)
                                   (1+ index)
                                   tail?
                                   scope
                                   next-env
                                   cs)))

  (define borrow-check-statement ((stmt rust$::statementp)
                                  (typing adjusted-typingp)
                                  (scope natp)
                                  (env borrow-envp)
                                  (cs checking-statep))
    :returns (new-cs checking-statep)
    :measure (two-nats-measure (rust$::statement-count stmt) 0)
    :short "A statement.
            The locals that a @('let') binds are in the scope given."
    :long
    (xdoc::topstring
     (xdoc::p
      "As in rustc, a @('let') uses the value that its pattern matches.
       If the pattern is a name, the value goes to the local directly,
       and the @('let') uses the local:
       @('let x = { let z = 1u8; &z };') is an error,
       also if @('x') is not used after that."))
    (b* (((borrow-env env) env)
         ((adjusted-typing typing) typing)
         ((adjusted-typing p0) (adjusted-part 0 typing.parts))
         (part-env (borrow-env-part 0 (borrow-env-enter-scope env))))
      (rust$::statement-case
       stmt

       :empty (checking-state-fix cs)

       :let-statement
       (b* (((mv okp type written) (let-statement-type stmt env))
            ((unless (and okp
                          (rust$::expression-option-case stmt.expression :some)
                          (rust$::block-expression-option-case stmt.else
                                                               :none)))
             (checking-error (borrow-error-kind-unsupported) env.node cs))
            (expr (rust$::expression-option-some->val stmt.expression))
            (pattern (pattern-of-no-top-alt stmt.pattern))
            (ext (extension-of-let scope stmt.pattern))
            (cs (checking-enter-scope cs))
            ((when (pattern-simple-binding-p stmt.pattern))
             (b* ((source (borrow-env-temporary type env))
                  (bindings (static-way-list-bindings
                             (static-pattern-ways pattern
                                                  source
                                                  env.matching)))
                  ((unless (consp bindings))
                   (checking-error (borrow-error-kind-unsupported)
                                   env.node
                                   cs))
                  (local (place-binding-local (car bindings) written env))
                  (var (typed-place-variable local))
                  (cs (checking-add-storage var scope cs))
                  (cs (borrow-check-expression
                       expr
                       (adjusted-part 0 typing.parts)
                       local
                       ext
                       (borrow-env-live-with local env.live part-env)
                       cs))
                  (cs (checking-use-variable var env.node cs)))
               (checking-exit-scope cs)))
            ((mv p cs) (borrow-check-place
                        expr
                        (adjusted-part 0 typing.parts)
                        ext
                        (make-place-use-match :patterns (list pattern)
                                              :scrutinee expr)
                        part-env
                        cs))
            (p (change-typed-place p :type type))
            (cs (checking-use-variable (typed-place-variable p) env.node cs))
            ((mv cs &) (checking-pattern (static-pattern-ways pattern
                                                              p
                                                              env.matching)
                                         scope
                                         written
                                         env
                                         cs)))
         (checking-exit-scope cs))

       :expression-statement
       (b* ((cs (checking-enter-scope cs))
            (cs (borrow-check-expression stmt.expression
                                         (adjusted-part 0 typing.parts)
                                         (borrow-env-temporary p0.type env)
                                         nil
                                         part-env
                                         cs)))
         (checking-exit-scope cs))

       :otherwise
       (checking-error (borrow-error-kind-unsupported) env.node cs))))

  ;;;;;;;;;;;;;;;;;;;;

  :prepwork
  ((define type-struct-fields ((type typep) (env borrow-envp))
     :returns (fields fieldsp)
     :parents (borrow-check-expressions)
     :short "The fields of a struct type."
     (type-case type
                :struct (b* (((mv & fields)
                              (env-struct type.name
                                          (borrow-env-declarations env))))
                          fields)
                :otherwise (fields-unit)))

   (define borrow-env-bind-conditions ((conditions rust$::conditionsp)
                                       (type typep)
                                       (index natp)
                                       (env borrow-envp))
     :returns (new-env borrow-envp)
     :parents (borrow-check-expressions)
     :short "The environment of the block that conditions guard:
             with the locals that the pattern of a @('let') binds,
             given the type of its scrutinee
             and the number of the conditions as a part of the construct."
     (b* (((mv okp pattern &) (conditions-let conditions))
          ((unless okp) (borrow-env-fix env))
          (new-env (borrow-env-bind-pattern pattern
                                            type
                                            nil
                                            (borrow-env-part index env))))
       (change-borrow-env env :locals (borrow-env->locals new-env)))))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions.

(define borrow-check-parameter ((param rust$::function-paramp)
                                (type typep)
                                (first natp)
                                (env borrow-envp)
                                (cs checking-statep))
  :returns (mv (new-env borrow-envp) (new-cs checking-statep))
  :short "A parameter of a function gets its value,
          whose references have the origins of the caller from a number on."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the parameter is a name, then the local has the origins of the caller,
     also after it is assigned.
     With any other pattern, as in rustc,
     there is a variable without a name that has them,
     and the locals that the pattern binds have origins of their own."))
  (b* (((borrow-env env) env)
       ((unless (rust$::function-param-case param :function-param-pattern))
        (mv (borrow-env-fix env)
            (checking-error (borrow-error-kind-unsupported) env.node cs)))
       (param-pattern (rust$::function-param-pattern->pattern param))
       (pattern (pattern-of-no-top-alt param-pattern))
       (source (typed-place-of-parameter (stack-variable-temporary env.node)
                                         type
                                         first
                                         (place-mutability-mutable)))
       (ways (static-pattern-ways pattern source env.matching))
       (bindings (static-way-list-bindings ways))
       ((unless (and (pattern-simple-binding-p param-pattern)
                     (consp bindings)))
        (b* (((mv cs &) (checking-pattern ways 0 nil env cs)))
          (mv (borrow-env-bind bindings nil env)
              cs)))
       ((place-binding binding) (car bindings))
       (local (typed-place-of-parameter
               (make-stack-variable-local :name binding.name :node env.node)
               type
               first
               (if binding.mut
                   (place-mutability-mutable)
                 (place-mutability-immutable-variable)))))
    (mv (change-borrow-env env
                           :locals (omap::update binding.name
                                                 local
                                                 env.locals))
        (checking-state-fix cs))))

(define borrow-check-parameter-list ((params rust$::function-param-listp)
                                     (types type-listp)
                                     (index natp)
                                     (first natp)
                                     (env borrow-envp)
                                     (cs checking-statep))
  :returns (mv (new-env borrow-envp) (new-cs checking-statep))
  :short "The parameters of a function get their values."
  (b* (((when (or (endp params) (endp types)))
        (mv (borrow-env-fix env) (checking-state-fix cs)))
       ((mv param-env cs) (borrow-check-parameter (car params)
                                                  (car types)
                                                  first
                                                  (borrow-env-part index env)
                                                  cs)))
    (borrow-check-parameter-list (cdr params)
                                 (cdr types)
                                 (1+ (lnfix index))
                                 (+ (lnfix first)
                                    (type-references (car types)))
                                 (change-borrow-env
                                  env
                                  :locals (borrow-env->locals param-env))
                                 cs))
  :measure (acl2-count params))

(define borrow-check-function ((item rust$::itemp)
                               (typing adjusted-typingp)
                               (loops loop-state-mapp)
                               (matching matching-envp)
                               (edition editionp)
                               (rules borrow-rulesp))
  :guard (rust$::item-case item :function)
  :returns (result checking-statep)
  :hooks nil
  :short "Go through a function, given a state for each of its loops."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has the errors, and for each loop the state
     that the given one must include.
     The body of the function is its part number 0,
     and the parameters are the next ones.
     The outermost scope is that of the parameters,
     and the next one is for the temporaries.
     They end when the function returns, and then nothing is used any more:
     what the caller gets may have no loans of variables of the function,
     which is an error already when it gets such a loan."))
  (b* (((rust$::function item) item)
       ((matching-env matching) matching)
       ((typing-env declarations) matching.declarations)
       (unsupported (make-checking-state
                     :point nil
                     :jumps nil
                     :loops nil
                     :errors (list (make-borrow-error
                                    :kind (borrow-error-kind-unsupported)
                                    :node nil))))
       ((unless (rust$::block-expression-option-case item.body :some))
        unsupported)
       (body (rust$::block-expression-option-some->val item.body))
       (return-type (denoted-return-type item.return-type
                                         declarations.structs
                                         declarations.enums))
       ((when (fty::reserrp return-type)) unsupported)
       (types (function-param-list-types item.parameters
                                         declarations.structs
                                         declarations.enums))
       ((when (fty::reserrp types)) unsupported)
       (count (type-list-references types))
       (result (typed-place-of-result return-type))
       (env (make-borrow-env :matching matching
                             :edition edition
                             :rules rules
                             :loops loops
                             :result result
                             :callers (origin-list-set (caller-origins 0 count))
                             :node nil
                             :locals nil
                             :targets nil
                             :depth 2
                             :scope 1
                             :live nil))
       (point (make-borrow-point :borrows (borrow-state-initial count)
                                 :scopes (list nil nil)))
       (cs (make-checking-state :point point
                                :jumps nil
                                :loops nil
                                :errors nil))
       ((mv env cs) (borrow-check-parameter-list item.parameters
                                                 types
                                                 1
                                                 0
                                                 env
                                                 cs)))
    (borrow-check-block body typing result nil (borrow-env-part 0 env) cs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment.

(define loop-state-map-included-p ((loops1 loop-state-mapp)
                                   (loops2 loop-state-mapp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if each loop of a map has a state
          that is included in the one that another map has for it."
  (b* (((when (omap::emptyp loops1)) t)
       ((mv node borrows) (omap::head loops1)))
    (and (omap::assoc node loops2)
         (borrow-state-included-p borrows (omap::lookup node loops2))
         (loop-state-map-included-p (omap::tail loops1) loops2))))

(define function-borrows-checked-p ((item rust$::itemp)
                                    (typing adjusted-typingp)
                                    (loops loop-state-mapp)
                                    (matching matching-envp)
                                    (edition editionp)
                                    (rules borrow-rulesp))
  :guard (rust$::item-case item :function)
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check a function, given a state for each of its loops:
          there are no errors,
          and each of these states includes what may be the case
          at the start of any iteration."
  (b* (((checking-state result) (borrow-check-function item
                                                       typing
                                                       loops
                                                       matching
                                                       edition
                                                       rules)))
    (and (endp result.errors)
         (loop-state-map-included-p result.loops loops))))

(define-sk function-borrow-checks-p ((item rust$::itemp)
                                     (typing adjusted-typingp)
                                     (matching matching-envp)
                                     (edition editionp)
                                     (rules borrow-rulesp))
  :guard (rust$::item-case item :function)
  :returns (yes/no booleanp)
  :short "The judgment of borrow checking for a function."
  (exists (loops)
          (and (loop-state-mapp loops)
               (function-borrows-checked-p item
                                           typing
                                           loops
                                           matching
                                           edition
                                           rules))))

(define item-list-borrow-checks-p ((items rust$::item-listp)
                                   (typings adjusted-typing-listp)
                                   (matching matching-envp)
                                   (edition editionp)
                                   (rules borrow-rulesp))
  :returns (yes/no booleanp)
  :hooks nil
  :verify-guards nil
  :short "The judgment of borrow checking for some items,
          of which only the functions matter."
  (or (endp items)
      (and (or (not (rust$::item-case (car items) :function))
               (function-borrow-checks-p (rust$::item-fix (car items))
                                         (adjusted-part 0 typings)
                                         matching
                                         edition
                                         rules))
           (item-list-borrow-checks-p (cdr items)
                                      (cdr typings)
                                      matching
                                      edition
                                      rules))))

(define crate-matching-env ((crate rust$::cratep) (version versionp))
  :returns (matching? matching-env-optionp)
  :short "What the tests of patterns in a crate depend on,
          if the signatures of the crate are valid."
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) nil))
    (make-matching-env :declarations (crate-env crate sigs nil)
                       :version version
                       :inhabited (crate-inhabited-adts sigs)))
  :guard-hints (("Goal" :in-theory (enable signaturesp-when-result-not-error))))

(define crate-borrow-checks-p ((crate rust$::cratep)
                               (typings adjusted-typing-listp)
                               (version versionp)
                               (edition editionp)
                               (rules borrow-rulesp))
  :returns (yes/no booleanp)
  :hooks nil
  :verify-guards nil
  :short "The judgment of borrow checking for an adjusted crate
          with the typings of its items."
  (b* ((matching? (crate-matching-env crate version)))
    (and matching?
         (item-list-borrow-checks-p (rust$::crate->items crate)
                                    typings
                                    matching?
                                    edition
                                    rules))))
