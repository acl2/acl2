; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "adjustments")
(include-book "pattern-checker-correctness")

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftypes adjusted-typings
  (fty::defprod adjusted-typing
    :short "Fixtype of the typings of the nodes of an adjusted tree."
    :long
    (xdoc::topstring
     (xdoc::p
      "The typing of an expression, a statement, a block, or a match arm
       of an adjusted crate has its type, whether it diverges,
       and the typings of its parts
       (see @(tsee adjusted-expression-typing-p)).
       Unlike the typing of a node of an elaborated crate
       (see @(tsee node-typing)),
       it does not have the @('break')s that leave the node:
       the environment gives the type of their values."))
    ((type type)
     (diverges bool)
     (parts adjusted-typing-list))
    :pred adjusted-typingp
    :measure (two-nats-measure (acl2-count x) 1))
  (fty::deflist adjusted-typing-list
    :short "Fixtype of lists of typings of nodes of adjusted trees."
    :elt-type adjusted-typing
    :true-listp t
    :elementp-of-nil nil
    :pred adjusted-typing-listp
    :measure (two-nats-measure (acl2-count x) 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ typing-of-adjusted-crates
  :parents (type-system)
  :short "A judgment of typing for adjusted crates,
          for proving type soundness."
  :long
  (xdoc::topstring
   (xdoc::p
    "An adjusted crate has its implicit dereferences written
     (see @(see adjustments)),
     so its typing needs no expected types,
     no automatic dereferences, and no merging of types:
     the only coercions are those that do not change a value
     (see @(tsee implicitly-coercible-p)).
     This judgment gives each expression
     the type of the values that it may have when it runs,
     and requires no more than what keeps a run from getting stuck:
     it accepts crates that rustc rejects,
     such as one with an array @('[s; 2]')
     where the type of @('s') is not @('Copy').")
   (xdoc::p
    "It divides type soundness into two claims.
     The first is about the static semantics:
     a crate with typings (see @(tsee crate-typing-p))
     and valid patterns (see @(tsee crate-patterns-p))
     adjusts to a crate with adjusted typings,
     which @(tsee crate-adjusted-typings) gives
     (proved in @(see adjustments-correctness)).
     The second is about the dynamic semantics:
     a run of a crate with adjusted typings does not get stuck
     (proved in @(see type-soundness)).")
   (xdoc::p
    "What a typing is to mean for a run is as follows.
     If the evaluation of an expression ends with a value,
     then the expression does not diverge, by its typing,
     and the value has the type of the typing.
     If the evaluation of an expression as a place ends with a place,
     then the expression does not diverge,
     and the place has the type.
     The type @('!') has no values.
     The value of a @('break') or of a @('return')
     has the type that the environment gives for it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Coercions.

(define implicitly-coercible-p ((from typep) (to typep))
  :returns (yes/no booleanp)
  :short "Check if a type coerces to a type without a dereference."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the coercions that an adjusted crate does not write,
     since they do not change the value:
     from @('!') to any type, from a type to itself,
     and from @('&mut T') to @('&T')."))
  (and (coercible-p from to)
       (equal (coercion-deref-count from to) 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Typings of parts.

(define default-adjusted-typing ()
  :returns (typing adjusted-typingp)
  :short "The typing for a part that a tree does not have:
          of the unit type, like the value of a block without a tail."
  (make-adjusted-typing :type (type-unit) :diverges nil :parts nil))

(define adjusted-part ((index natp) (parts adjusted-typing-listp))
  :returns (typing adjusted-typingp)
  :short "The typing of a part, given its index,
          or the default one if there is none."
  (cond ((endp parts) (default-adjusted-typing))
        ((zp index) (adjusted-typing-fix (car parts)))
        (t (adjusted-part (1- index) (cdr parts))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define adjusted-typing-no-value-p ((typing adjusted-typingp))
  :returns (yes/no booleanp)
  :short "Check if an expression with a typing has no value:
          it diverges, or it is of type @('!')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A place of type @('!'), such as @('*r') for an @('r') of type @('&!'),
     need not diverge by its typing.
     But the operations on a place first follow the references to it
     (see @(tsee place-pointer)),
     and no pointer points to a place of type @('!'),
     so nothing comes after them."))
  (or (adjusted-typing->diverges typing)
      (type-case (adjusted-typing->type typing) :never)))

(define adjusted-typing-list-any-no-value-p ((typings adjusted-typing-listp))
  :returns (yes/no booleanp)
  :short "Check if one of some expressions with typings has no value."
  (and (consp typings)
       (or (adjusted-typing-no-value-p (car typings))
           (adjusted-typing-list-any-no-value-p (cdr typings)))))

(define adjusted-typing-list-all-no-value-p ((typings adjusted-typing-listp))
  :returns (yes/no booleanp)
  :short "Check if each of some expressions with typings has no value."
  (or (endp typings)
      (and (adjusted-typing-no-value-p (car typings))
           (adjusted-typing-list-all-no-value-p (cdr typings)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(define patterns-cover-type-p ((patterns rust$::pattern-listp)
                               (type typep)
                               (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if some patterns have a type and are exhaustive for it,
          at a place that holds a valid value."
  :long
  (xdoc::topstring
   (xdoc::p
    "When a crate runs, the place that patterns are matched with
     holds a value of its type, or the run has undefined behavior.
     So this is weaker than the judgment on patterns,
     which also considers places that may hold invalid data
     (see @(tsee expression-valid-place-p)).")
   (xdoc::p
    "Exhaustiveness is about all the values of a type.
     It is executed by the search of the checker of patterns
     for a value that no pattern matches (see @(tsee patterns-witness))."))
  (and (pattern-list-typing-p patterns type env)
       (mbe :logic
            (patterns-exhaustive-p patterns type t env)
            :exec
            (b* ((inh (crate-inhabited-adts (typing-env->sigs env)))
                 ((mv found &) (patterns-witness patterns type t env inh)))
              (not found))))
  :guard-hints (("Goal" :cases ((patterns-exhaustive-p patterns type t env))
                        :in-theory (enable scrutinee-valid-p))))

(define adjusted-conditions-env ((conditions rust$::conditionsp)
                                 (type typep)
                                 (env typing-envp))
  :returns (new-env typing-envp)
  :short "The environment of the block that conditions guard:
          with the locals that the pattern of a @('let') binds,
          given the type of its scrutinee."
  (rust$::conditions-case
   conditions
   :expression (typing-env-fix env)
   :let-chain
   (b* ((lets conditions.conditions)
        ((unless (and (consp lets)
                      (rust$::let-chain-condition-case (car lets) :let)))
         (typing-env-fix env)))
     (env-add-locals (pattern-binding-types
                      (rust$::let-chain-condition-let->pattern (car lets))
                      type
                      env)
                     env))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Divergence.

(define adjusted-expression-diverges-p ((expr rust$::expressionp)
                                        (parts adjusted-typing-listp))
  :returns (yes/no booleanp)
  :short "Check if the evaluation of an expression never ends
          with a value or a place, given the typings of its parts."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is so when a part that is always evaluated has no value;
     when both branches of an @('if') or all arms of a @('match') have none;
     and when the expression jumps.
     The parts are those of @(tsee adjusted-expression-typing-p).
     The type of the expression does not count here:
     an expression of type @('!') has no value in any case
     (see @(tsee adjusted-typing-no-value-p)).
     For a labeled block this considers only the block, not its @('break')s."))
  (b* ((p0 (adjusted-typing-no-value-p (adjusted-part 0 parts)))
       (p1 (adjusted-typing-no-value-p (adjusted-part 1 parts)))
       (p2 (adjusted-typing-no-value-p (adjusted-part 2 parts))))
    (rust$::expression-case
     expr
     :borrow-expression p0
     :dereference-expression p0
     :negation-expression p0
     :arithmetic-or-logical-expression (or p0 p1)
     :comparison-expression (or p0 p1)
     :lazy-boolean-expression p0
     :type-cast-expression p0
     :assignment-expression (or p0 p1)
     :compound-assignment-expression (or p0 p1)
     :grouped-expression (adjusted-typing->diverges (adjusted-part 0 parts))
     :array-expression (adjusted-typing-list-any-no-value-p parts)
     :index-expression (or p0 p1)
     :tuple-expression (adjusted-typing-list-any-no-value-p parts)
     :tuple-indexing-expression p0
     :struct-expr-struct
     (or (and (rust$::expression-option-case expr.base :some)
              p0)
         (adjusted-typing-list-any-no-value-p (rest parts)))
     :call-expression (adjusted-typing-list-any-no-value-p parts)
     :field-expression p0
     :continue-expression t
     :break-expression t
     :return-expression t
     :block-expression p0
     :label-block-expression p0
     :if-expression
     (or p0
         (and (rust$::expression-option-case expr.else :some)
              p1
              p2))
     :match-expression (or p0
                           (adjusted-typing-list-all-no-value-p (rest parts)))
     :otherwise nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(defines adjusted-expression-typing
  :short "The judgment of typing for the expressions, the blocks,
          and the statements of adjusted crates."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each function relates a tree, in an environment,
     to its typing (see @(tsee adjusted-typing)).
     The typings of the parts are those of the subexpressions, blocks,
     statements, match arms, and conditions, in the order of the tree,
     but the base of a struct expression comes before its fields,
     the tail of a block before its statements,
     and the body of a match arm before its guard.
     A struct expression without a base and a block without a tail
     have some typing in its place, which does not matter.")
   (xdoc::p
    "The environment is that of typing.
     The expected type of a loop or of a labeled block in it
     (see @(tsee breakable)) is here
     the type of the values of the @('break')s that leave it.
     That of a @('loop') is the type of the loop,
     and that of a @('while') is the unit type.
     A labeled block also has the value of its block.
     So if a labeled block diverges, by its typing,
     its block has no value, and the type of its @('break')s is @('!'):
     no @('break') of it is ever evaluated.")
   (xdoc::p
    "A typing says that a tree diverges only if its parts imply it
     (see @(tsee adjusted-expression-diverges-p)).
     A block has any type if one of its statements diverges."))
  :flag-local nil

  (define adjusted-expression-typing-p ((expr rust$::expressionp)
                                        (typing adjusted-typingp)
                                        (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::expression-count expr)
    (b* (((adjusted-typing typing) typing)
         ((adjusted-typing p0) (adjusted-part 0 typing.parts))
         ((adjusted-typing p1) (adjusted-part 1 typing.parts))
         ((adjusted-typing p2) (adjusted-part 2 typing.parts))
         ((unless (implies typing.diverges
                           (adjusted-expression-diverges-p expr
                                                           typing.parts)))
          nil))
      (rust$::expression-case
       expr
       :literal-expression (equal (literal-type expr.literal) typing.type)
       :path-expression
       (equal (path-expression-value-type expr.path env) typing.type)
       :borrow-expression
       (b* ((ref-type (make-type-reference :mut expr.mut :type p0.type)))
         (and (not expr.raw)
              (adjusted-expression-typing-p expr.expression p0 env)
              (equal typing.type
                     (if expr.and-and
                         (make-type-reference :mut nil :type ref-type)
                       ref-type))))
       :dereference-expression
       (and (adjusted-expression-typing-p expr.expression p0 env)
            (type-case p0.type
                       :reference (equal typing.type p0.type.type)
                       :otherwise nil))
       :negation-expression
       (and (adjusted-expression-typing-p expr.expression p0 env)
            (equal (negation-type expr.operator p0.type) typing.type))
       :arithmetic-or-logical-expression
       (and (adjusted-expression-typing-p expr.left p0 env)
            (adjusted-expression-typing-p expr.right p1 env)
            (equal (arithmetic-or-logical-type expr.operator p0.type p1.type)
                   typing.type))
       :comparison-expression
       (and (adjusted-expression-typing-p expr.left p0 env)
            (adjusted-expression-typing-p expr.right p1 env)
            (comparison-operands-p p0.type p1.type)
            (type-case typing.type :bool))
       :lazy-boolean-expression
       (and (adjusted-expression-typing-p expr.left p0 env)
            (implicitly-coercible-p p0.type (type-bool))
            (adjusted-expression-typing-p expr.right p1 env)
            (implicitly-coercible-p p1.type (type-bool))
            (type-case typing.type :bool))
       :type-cast-expression
       (and (adjusted-expression-typing-p expr.expression p0 env)
            (cast-allowed-p p0.type typing.type)
            (or (not (type-case p0.type :reference))
                (implicitly-coercible-p p0.type typing.type))
            (equal (denoted-type expr.type
                                 (typing-env->structs env)
                                 (typing-env->enums env))
                   typing.type))
       :assignment-expression
       (and (adjusted-expression-typing-p expr.left p0 env)
            (adjusted-expression-typing-p expr.right p1 env)
            (implicitly-coercible-p p1.type p0.type)
            (equal typing.type (type-unit)))
       :compound-assignment-expression
       (and (adjusted-expression-typing-p expr.left p0 env)
            (adjusted-expression-typing-p expr.right p1 env)
            (arithmetic-or-logical-type expr.operator p0.type p1.type)
            (equal typing.type (type-unit)))
       :grouped-expression
       (and (adjusted-expression-typing-p expr.expression p0 env)
            (equal typing.type p0.type))
       :array-expression
       (type-case
        typing.type
        :array
        (rust$::array-elements-option-case
         expr.elements
         :none (and (equal typing.type.length 0)
                    (endp typing.parts))
         :some
         (b* ((elements expr.elements.val))
           (rust$::array-elements-case
            elements
            :list
            (and (equal typing.type.length (len elements.elements))
                 (adjusted-expression-list-typing-p
                  elements.elements
                  typing.parts
                  (type-copies elements.elements typing.type.type)
                  env))
            :repeat
            (b* ((length? (array-length-literal-value
                           elements.length-operand)))
              (and length?
                   (not (literal-value-too-large-p length?))
                   (equal typing.type.length (array-length-of-value length?))
                   (equal (len typing.parts) 1)
                   (adjusted-expression-typing-p elements.repeat-operand
                                                 p0
                                                 env)
                   (implicitly-coercible-p p0.type typing.type.type))))))
        :otherwise nil)
       :index-expression
       (and (adjusted-expression-typing-p expr.expression p0 env)
            (type-case p0.type
                       :array (equal typing.type p0.type.type)
                       :otherwise nil)
            (adjusted-expression-typing-p expr.index p1 env)
            (equal p1.type (type-integer (integer-type-usize))))
       :tuple-expression
       (type-case typing.type
                  :tuple (adjusted-expression-list-typing-p
                          expr.elements
                          typing.parts
                          typing.type.elements
                          env)
                  :otherwise nil)
       :tuple-indexing-expression
       (and (adjusted-expression-typing-p expr.expression p0 env)
            (not (type-case p0.type :reference))
            (equal (type-autoderef-tuple-index p0.type
                                               (tuple-index-value expr.index)
                                               env)
                   typing.type))
       :struct-expr-struct
       (b* (((mv found item-type fields)
             (path-in-expression-item expr.path env)))
         (and found
              (not expr.et-cetera)
              (equal typing.type item-type)
              (adjusted-struct-expr-field-list-typing-p expr.fields
                                                        (rest typing.parts)
                                                        fields
                                                        env)
              (rust$::expression-option-case
               expr.base
               :some
               (and (type-case item-type :struct)
                    (adjusted-expression-typing-p expr.base.val p0 env)
                    (implicitly-coercible-p p0.type item-type))
               :none
               (subsetp-equal (fields-keys fields)
                              (struct-expr-field-list-keys expr.fields)))))
       :call-expression
       (b* (((mv found params result) (call-signature expr.function env)))
         (and found
              (equal typing.type result)
              (adjusted-expression-list-typing-p expr.arguments
                                                 typing.parts
                                                 params
                                                 env)))
       :field-expression
       (b* (((unless (rust$::path-ident-segment-case expr.name :identifier))
             nil)
            (name (rust$::identifier->name
                   (rust$::path-ident-segment-identifier->identifier
                    expr.name))))
         (and (adjusted-expression-typing-p expr.expression p0 env)
              (not (type-case p0.type :reference))
              (equal (type-autoderef-field p0.type name env) typing.type)))
       :continue-expression
       (b* (((mv found target)
             (breakable-list-target (label-name expr.label)
                                    (typing-env->breakables env))))
         (and found
              (not (label-kind-case (breakable->kind target) :block))
              (type-case typing.type :never)))
       :break-expression
       (b* (((mv found target)
             (breakable-list-target (label-name expr.label)
                                    (typing-env->breakables env)))
            (type? (breakable->expected target)))
         (and found
              (type-option-case type? :some)
              (rust$::expression-option-case
               expr.expression
               :some (and (adjusted-expression-typing-p expr.expression.val
                                                        p0
                                                        env)
                          (implicitly-coercible-p
                           p0.type
                           (type-option-some->val type?)))
               :none (equal (type-unit) type?))
              (type-case typing.type :never)))
       :return-expression
       (b* ((return-type (typing-env->return-type env)))
         (and (rust$::expression-option-case
               expr.expression
               :some (and (adjusted-expression-typing-p expr.expression.val
                                                        p0
                                                        env)
                          (implicitly-coercible-p p0.type return-type))
               :none (equal (type-unit) return-type))
              (type-case typing.type :never)))
       :block-expression
       (and (adjusted-block-typing-p expr.block p0 env)
            (equal typing.type p0.type))
       :infinite-loop-expression
       (adjusted-block-typing-p expr.block
                                p0
                                (env-enter-breakable (label-name expr.label)
                                                     (label-kind-loop)
                                                     typing.type
                                                     env))
       :predicate-loop-expression
       (b* ((env1 (env-enter-breakable (label-name expr.label)
                                       (label-kind-while)
                                       (type-unit)
                                       env)))
         (and (adjusted-conditions-typing-p expr.conditions p0 env1)
              (adjusted-block-typing-p
               expr.block
               p1
               (adjusted-conditions-env expr.conditions p0.type env1))
              (equal typing.type (type-unit))))
       :label-block-expression
       (b* ((label (rust$::lifetime->name expr.label))
            (break-type (if typing.diverges (type-never) typing.type)))
         (and (not (equal label ""))
              (adjusted-block-typing-p expr.block
                                       p0
                                       (env-enter-breakable label
                                                            (label-kind-block)
                                                            break-type
                                                            env))
              (implicitly-coercible-p p0.type typing.type)))
       :if-expression
       (and (adjusted-conditions-typing-p expr.conditions p0 env)
            (adjusted-block-typing-p
             expr.block
             p1
             (adjusted-conditions-env expr.conditions p0.type env))
            (implicitly-coercible-p p1.type typing.type)
            (rust$::expression-option-case
             expr.else
             :some (and (adjusted-expression-typing-p expr.else.val p2 env)
                        (implicitly-coercible-p p2.type typing.type))
             :none (equal typing.type (type-unit))))
       :match-expression
       (and (adjusted-expression-typing-p expr.scrutinee p0 env)
            (adjusted-match-arm-list-typing-p expr.arms
                                              (rest typing.parts)
                                              p0.type
                                              typing.type
                                              env)
            (patterns-cover-type-p (match-arm-list-unguarded-patterns
                                    expr.arms)
                                   p0.type
                                   env))
       :otherwise nil)))

  (define adjusted-expression-list-typing-p ((exprs rust$::expression-listp)
                                             (typings adjusted-typing-listp)
                                             (types type-listp)
                                             (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::expression-list-count exprs)
    :short "Check the typings of some expressions,
            each coerced to one of some types."
    (if (endp exprs)
        (and (endp typings)
             (endp types))
      (and (consp typings)
           (consp types)
           (adjusted-expression-typing-p (car exprs) (car typings) env)
           (implicitly-coercible-p (adjusted-typing->type (car typings))
                                   (car types))
           (adjusted-expression-list-typing-p (cdr exprs)
                                              (cdr typings)
                                              (cdr types)
                                              env))))

  (define adjusted-struct-expr-field-typing-p
    ((field rust$::struct-expr-fieldp)
     (typing adjusted-typingp)
     (item-fields fieldsp)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-expr-field-count field)
    :short "Check the typing of a field of a struct expression:
            that of its expression, or of the local that it names."
    (b* (((adjusted-typing typing) typing)
         (type? (struct-expr-field-type field item-fields)))
      (and type?
           (implicitly-coercible-p typing.type (type-option-some->val type?))
           (rust$::struct-expr-field-case
            field
            :shorthand
            (and (not typing.diverges)
                 (equal (typed-local-list-lookup
                         (rust$::identifier->name field.name)
                         (typing-env->locals env))
                        typing.type))
            :identifier
            (adjusted-expression-typing-p field.expression typing env)
            :tuple-index
            (adjusted-expression-typing-p field.expression typing env)))))

  (define adjusted-struct-expr-field-list-typing-p
    ((fields rust$::struct-expr-field-listp)
     (typings adjusted-typing-listp)
     (item-fields fieldsp)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-expr-field-list-count fields)
    (if (endp fields)
        (endp typings)
      (and (consp typings)
           (adjusted-struct-expr-field-typing-p (car fields)
                                                (car typings)
                                                item-fields
                                                env)
           (adjusted-struct-expr-field-list-typing-p (cdr fields)
                                                     (cdr typings)
                                                     item-fields
                                                     env))))

  (define adjusted-match-arm-typing-p ((arm rust$::match-armp)
                                       (typing adjusted-typingp)
                                       (scrutinee-type typep)
                                       (type typep)
                                       (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::match-arm-count arm)
    :short "Check the typing of an arm of a @('match'),
            which has the type of its body,
            and whose body is coerced to a type."
    (b* (((rust$::match-arm arm) arm)
         ((adjusted-typing typing) typing)
         ((adjusted-typing body) (adjusted-part 0 typing.parts))
         ((adjusted-typing guard) (adjusted-part 1 typing.parts))
         (env1 (env-add-locals (pattern-binding-types arm.pattern
                                                      scrutinee-type
                                                      env)
                               env)))
      (and (pattern-typing-p arm.pattern scrutinee-type env)
           (rust$::conditions-option-case
            arm.guard
            :some (rust$::conditions-case
                   arm.guard.val
                   :expression
                   (and (adjusted-expression-typing-p arm.guard.val.expression
                                                      guard
                                                      env1)
                        (implicitly-coercible-p guard.type (type-bool)))
                   :let-chain nil)
            :none t)
           (adjusted-expression-typing-p arm.body body env1)
           (implicitly-coercible-p body.type type)
           (equal typing.type body.type)
           (implies typing.diverges
                    (adjusted-typing-no-value-p body)))))

  (define adjusted-match-arm-list-typing-p ((arms rust$::match-arm-listp)
                                            (typings adjusted-typing-listp)
                                            (scrutinee-type typep)
                                            (type typep)
                                            (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::match-arm-list-count arms)
    (if (endp arms)
        (endp typings)
      (and (consp typings)
           (adjusted-match-arm-typing-p (car arms)
                                        (car typings)
                                        scrutinee-type
                                        type
                                        env)
           (adjusted-match-arm-list-typing-p (cdr arms)
                                             (cdr typings)
                                             scrutinee-type
                                             type
                                             env))))

  (define adjusted-conditions-typing-p ((conditions rust$::conditionsp)
                                        (typing adjusted-typingp)
                                        (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::conditions-count conditions)
    :short "Check the typing of the condition of an @('if') or a @('while'),
            which is that of its expression or of its scrutinee."
    (rust$::conditions-case
     conditions
     :expression
     (and (adjusted-expression-typing-p conditions.expression typing env)
          (implicitly-coercible-p (adjusted-typing->type typing)
                                  (type-bool)))
     :let-chain
     (b* ((lets conditions.conditions)
          ((unless (and (consp lets)
                        (endp (cdr lets))
                        (rust$::let-chain-condition-case (car lets) :let)))
           nil)
          (let-condition (car lets)))
       (and (adjusted-expression-typing-p
             (rust$::let-chain-condition-let->scrutinee let-condition)
             typing
             env)
            (pattern-typing-p (rust$::let-chain-condition-let->pattern
                               let-condition)
                              (adjusted-typing->type typing)
                              env)))))

  (define adjusted-block-typing-p ((block rust$::block-expressionp)
                                   (typing adjusted-typingp)
                                   (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::block-expression-count block)
    (b* (((adjusted-typing typing) typing)
         (stmts (block-statements block))
         (tail? (block-tail block))
         (tail (adjusted-part 0 typing.parts))
         (stmt-typings (rest typing.parts))
         (stmts-diverge (adjusted-typing-list-any-no-value-p stmt-typings)))
      (and (adjusted-statement-list-typing-p stmts stmt-typings env)
           (rust$::expression-option-case
            tail?
            :some (adjusted-expression-typing-p tail?.val
                                                tail
                                                (statement-list-env stmts
                                                                    env))
            :none t)
           (or stmts-diverge
               (implicitly-coercible-p
                (rust$::expression-option-case
                 tail?
                 :some (adjusted-typing->type tail)
                 :none (type-unit))
                typing.type))
           (implies typing.diverges
                    (or stmts-diverge
                        (and (rust$::expression-option-case tail? :some)
                             (adjusted-typing-no-value-p tail)))))))

  (define adjusted-statement-list-typing-p ((stmts rust$::statement-listp)
                                            (typings adjusted-typing-listp)
                                            (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::statement-list-count stmts)
    (if (endp stmts)
        (endp typings)
      (and (consp typings)
           (adjusted-statement-typing-p (car stmts) (car typings) env)
           (adjusted-statement-list-typing-p (cdr stmts)
                                             (cdr typings)
                                             (statement-list-env
                                              (list (car stmts))
                                              env)))))

  (define adjusted-statement-typing-p ((stmt rust$::statementp)
                                       (typing adjusted-typingp)
                                       (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::statement-count stmt)
    (b* (((adjusted-typing typing) typing)
         ((adjusted-typing p0) (adjusted-part 0 typing.parts)))
      (and (equal typing.type (type-unit))
           (rust$::statement-case
            stmt
            :empty (not typing.diverges)
            :item nil
            :let-statement
            (b* (((unless (and (rust$::type-option-case stmt.type :some)
                               (rust$::expression-option-case stmt.expression
                                                              :some)
                               (rust$::block-expression-option-case stmt.else
                                                                    :none)))
                  nil)
                 (type (denoted-type (rust$::type-option-some->val stmt.type)
                                     (typing-env->structs env)
                                     (typing-env->enums env)))
                 ((when (fty::reserrp type)) nil))
              (and (adjusted-expression-typing-p
                    (rust$::expression-option-some->val stmt.expression)
                    p0
                    env)
                   (implicitly-coercible-p p0.type type)
                   (pattern-no-top-alt-typing-p stmt.pattern type env)
                   (patterns-cover-type-p
                    (list (pattern-of-no-top-alt stmt.pattern))
                    type
                    env)
                   (implies typing.diverges
                            (adjusted-typing-no-value-p p0))))
            :expression-statement
            (and (adjusted-expression-typing-p stmt.expression p0 env)
                 (implies typing.diverges
                          (adjusted-typing-no-value-p p0)))))))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions, items, and crates.

(define adjusted-function-typing-p ((item rust$::itemp)
                                    (typing adjusted-typingp)
                                    (env typing-envp))
  :guard (rust$::item-case item :function)
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check the typing of a function of an adjusted crate:
          the typing of its body, with its parameters as locals."
  :long
  (xdoc::topstring
   (xdoc::p
    "The patterns of the parameters have their types and are irrefutable,
     as in the elaborated crate, since adjusting does not change them."))
  (b* ((body? (rust$::function->body item))
       ((unless (rust$::block-expression-option-case body? :some)) nil)
       (return-type (denoted-return-type (rust$::function->return-type item)
                                         (typing-env->structs env)
                                         (typing-env->enums env)))
       ((when (fty::reserrp return-type)) nil)
       (params (rust$::function->parameters item))
       ((mv okp env1) (function-param-list-env params env))
       ((unless okp) nil)
       (env1 (change-typing-env env1
                                :return-type return-type
                                :breakables nil)))
    (and (mbe :logic
              (function-param-list-patterns-p params env)
              :exec
              (not (check-function-param-list-patterns
                    params
                    env
                    (crate-inhabited-adts (typing-env->sigs env)))))
         (adjusted-block-typing-p (rust$::block-expression-option-some->val
                                   body?)
                                  typing
                                  env1)
         (implicitly-coercible-p (adjusted-typing->type typing)
                                 return-type)))
  :guard-hints
  (("Goal" :cases ((function-param-list-patterns-p
                    (rust$::function->parameters item)
                    env)))))

(define adjusted-item-list-typing-p ((items rust$::item-listp)
                                     (typings adjusted-typing-listp)
                                     (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check the typings of the items of an adjusted crate:
          the items that are not functions have some typing,
          which does not matter."
  (if (endp items)
      (endp typings)
    (and (consp typings)
         (or (not (rust$::item-case (car items) :function))
             (adjusted-function-typing-p (car items) (car typings) env))
         (adjusted-item-list-typing-p (cdr items) (cdr typings) env))))

(define adjusted-crate-typing-p ((crate rust$::cratep)
                                 (typings adjusted-typing-listp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "The judgment of typing for adjusted crates."
  :long
  (xdoc::topstring
   (xdoc::p
    "This relates an adjusted crate to the typings of its items, in order.
     The signatures, and the fields of the structs and of the variants,
     are valid as in the elaborated crate (see @(tsee crate-typing-p)),
     since adjusting does not change them."))
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) nil)
       (env (crate-env crate sigs nil)))
    (and (adts-valid-p (append (typing-env->structs env)
                               (typing-env->enums env))
                       sigs)
         (adjusted-item-list-typing-p (rust$::crate->items crate)
                                      typings
                                      env))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The typings of what adjusting writes around an expression.

(define adjusted-typing-wrap ((typing adjusted-typingp))
  :returns (new-typing adjusted-typingp)
  :short "The typing of a tree around another one that has the same value:
          an expression in parentheses (see @(tsee expression-group)),
          a block as an expression (see @(tsee block-as-expression)),
          and a block with only a tail (see @(tsee expression-as-block))."
  (change-adjusted-typing typing :parts (list (adjusted-typing-fix typing))))

(define adjusted-typing-deref ((count natp)
                               (expr rust$::expressionp)
                               (typing adjusted-typingp))
  :returns (new-typing adjusted-typingp)
  :short "The typing of some dereferences of an expression with a typing
          (see @(tsee expression-deref))."
  (adjusted-typing-deref-loop count
                              (if (rust$::expression-case
                                   expr
                                   :type-cast-expression)
                                  (adjusted-typing-wrap typing)
                                typing))
  :prepwork
  ((define adjusted-typing-deref-loop ((count natp) (typing adjusted-typingp))
     :returns (new-typing adjusted-typingp)
     (b* (((when (zp count)) (adjusted-typing-fix typing))
          (sub (adjusted-typing-deref-loop (1- count) typing))
          (type (adjusted-typing->type sub)))
       (make-adjusted-typing :type (type-case type
                                              :reference type.type
                                              :otherwise type)
                             :diverges (adjusted-typing-no-value-p sub)
                             :parts (list sub)))
     :verify-guards :after-returns
     :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))))

(define adjusted-typing-coerce ((expr rust$::expressionp)
                                (typing adjusted-typingp)
                                (from typep)
                                (to typep))
  :returns (new-typing adjusted-typingp)
  :short "The typing of the coercion of an expression with a typing
          (see @(tsee expression-coerce))."
  (b* ((count (coercion-deref-count from to))
       ((when (equal count 0)) (adjusted-typing-fix typing))
       (place (adjusted-typing-deref count expr typing)))
    (make-adjusted-typing
     :type (make-type-reference :mut (and (type-case to :reference)
                                          (type-reference->mut to))
                                :type (adjusted-typing->type place))
     :diverges (adjusted-typing-no-value-p place)
     :parts (list place))))

(define adjusted-typing-autoderef ((expr rust$::expressionp)
                                   (typing adjusted-typingp)
                                   (type typep))
  :returns (new-typing adjusted-typingp)
  :short "The typing of an expression with a typing
          whose field or element is accessed
          (see @(tsee expression-autoderef))."
  (b* ((depth (type-reference-depth type)))
    (if (equal depth 0)
        (adjusted-typing-fix typing)
      (adjusted-typing-wrap (adjusted-typing-deref depth expr typing)))))

(define adjusted-typing-block-coerce ((block rust$::block-expressionp)
                                      (typing adjusted-typingp)
                                      (from typep)
                                      (to typep))
  :returns (new-typing adjusted-typingp)
  :short "The typing of the coercion of a block with a typing
          that must remain a block (see @(tsee block-coerce))."
  (if (equal (coercion-deref-count from to) 0)
      (adjusted-typing-fix typing)
    (adjusted-typing-wrap
     (adjusted-typing-coerce (block-as-expression block)
                             (adjusted-typing-wrap typing)
                             from
                             to))))

(define adjusted-typing-else-coerce ((expr rust$::expressionp)
                                     (typing adjusted-typingp)
                                     (from typep)
                                     (to typep))
  :returns (new-typing adjusted-typingp)
  :short "The typing of the coercion of what follows @('else')
          with a typing (see @(tsee else-coerce))."
  (if (equal (coercion-deref-count from to) 0)
      (adjusted-typing-fix typing)
    (adjusted-typing-wrap
     (adjusted-typing-wrap
      (adjusted-typing-coerce expr typing from to)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The typings of an adjusted crate.

(defines expression-adjusted-typing
  :short "The typings of the adjustments
          of expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "These have the parameters of the functions that adjust the trees
     (see @(tsee expression-adjust)), and follow them:
     they give the typing that the result of the adjustment has
     (see @(tsee adjusted-expression-typing-p)).
     An adjusted expression has the type
     that @(tsee expression-adjusted-type) gives.")
   (xdoc::p
    "A labeled block diverges when it does in the elaborated crate,
     where no @('break') leaves it then, or only ones of type @('!').
     Any other tree diverges when its parts imply it."))
  :flag-local nil
  :ruler-extenders :all

  (define expression-adjusted-typing ((expr rust$::expressionp)
                                      (typing node-typingp)
                                      (hint type-optionp)
                                      (targets break-target-listp)
                                      (env typing-envp))
    :returns (new-typing adjusted-typingp)
    :measure (rust$::expression-count expr)
    (b* ((type (node-typing->type typing))
         (parts (node-typing->parts typing))
         (p0 (part-0 parts))
         (p1 (part-1 parts))
         (type0 (node-typing->type p0))
         (type1 (node-typing->type p1))
         (hint (type-option-fix hint))
         (new-type (type-with-hint type hint))
         (new-parts
          (rust$::expression-case
           expr
           :borrow-expression
           (list (expression-adjusted-typing
                  expr.expression
                  p0
                  (if expr.and-and
                      (expected-referent (expected-referent hint))
                    (expected-referent hint))
                  targets
                  env))
           :dereference-expression
           (list (expression-adjusted-typing expr.expression
                                             p0
                                             nil
                                             targets
                                             env))
           :negation-expression
           (list (expression-adjusted-typing expr.expression
                                             p0
                                             nil
                                             targets
                                             env))
           :arithmetic-or-logical-expression
           (list (expression-adjusted-typing expr.left p0 nil targets env)
                 (expression-adjusted-typing expr.right p1 nil targets env))
           :comparison-expression
           (list (expression-adjusted-typing expr.left p0 nil targets env)
                 (expression-adjusted-typing expr.right p1 nil targets env))
           :lazy-boolean-expression
           (list (expression-adjusted-typing expr.left p0 nil targets env)
                 (expression-adjusted-typing expr.right p1 nil targets env))
           :type-cast-expression
           (list (adjusted-typing-coerce
                  expr.expression
                  (expression-adjusted-typing expr.expression
                                              p0
                                              nil
                                              targets
                                              env)
                  type0
                  type))
           :assignment-expression
           (list (expression-adjusted-typing expr.left p0 nil targets env)
                 (adjusted-typing-coerce
                  expr.right
                  (expression-adjusted-typing expr.right p1 nil targets env)
                  type1
                  type0))
           :compound-assignment-expression
           (list (expression-adjusted-typing expr.left p0 nil targets env)
                 (expression-adjusted-typing expr.right p1 nil targets env))
           :grouped-expression
           (list (expression-adjusted-typing expr.expression
                                             p0
                                             hint
                                             targets
                                             env))
           :array-expression
           (b* ((elem (type-case type :array type.type :otherwise type)))
             (rust$::array-elements-option-case
              expr.elements
              :none nil
              :some
              (b* ((elements expr.elements.val))
                (rust$::array-elements-case
                 elements
                 :list (expression-list-adjusted-typings
                        elements.elements
                        parts
                        (type-copies elements.elements elem)
                        targets
                        env)
                 :repeat (list (adjusted-typing-coerce
                                elements.repeat-operand
                                (expression-adjusted-typing
                                 elements.repeat-operand
                                 p0
                                 nil
                                 targets
                                 env)
                                type0
                                elem))))))
           :index-expression
           (list (adjusted-typing-autoderef
                  expr.expression
                  (expression-adjusted-typing expr.expression
                                              p0
                                              nil
                                              targets
                                              env)
                  type0)
                 (expression-adjusted-typing expr.index p1 nil targets env))
           :tuple-expression
           (expression-list-adjusted-typings
            expr.elements
            parts
            (type-case type :tuple type.elements :otherwise nil)
            targets
            env)
           :tuple-indexing-expression
           (list (adjusted-typing-autoderef
                  expr.expression
                  (expression-adjusted-typing expr.expression
                                              p0
                                              nil
                                              targets
                                              env)
                  type0))
           :struct-expr-struct
           (b* (((mv & & item-fields) (path-in-expression-item expr.path env)))
             (cons (rust$::expression-option-case
                    expr.base
                    :some (expression-adjusted-typing
                           expr.base.val
                           (part-0 (node-typing-list-suffix expr.fields parts))
                           nil
                           targets
                           env)
                    :none (default-adjusted-typing))
                   (struct-expr-field-list-adjusted-typings
                    expr.fields
                    (node-typing-list-prefix expr.fields parts)
                    item-fields
                    targets
                    env)))
           :call-expression
           (b* (((mv & params &) (call-signature expr.function env)))
             (expression-list-adjusted-typings expr.arguments
                                               parts
                                               params
                                               targets
                                               env))
           :field-expression
           (list (adjusted-typing-autoderef
                  expr.expression
                  (expression-adjusted-typing expr.expression
                                              p0
                                              nil
                                              targets
                                              env)
                  type0))
           :break-expression
           (b* (((mv & target)
                 (break-target-list-lookup (label-name expr.label) targets))
                (to (break-target->type target)))
             (rust$::expression-option-case
              expr.expression
              :some
              (b* ((hint (expression-usable-hint expr.expression.val
                                                 p0
                                                 (break-target->hint target)
                                                 to)))
                (list (adjusted-typing-coerce
                       expr.expression.val
                       (expression-adjusted-typing expr.expression.val
                                                   p0
                                                   hint
                                                   targets
                                                   env)
                       (expression-adjusted-type expr.expression.val p0 hint)
                       to)))
              :none nil))
           :return-expression
           (rust$::expression-option-case
            expr.expression
            :some (list (adjusted-typing-coerce
                         expr.expression.val
                         (expression-adjusted-typing expr.expression.val
                                                     p0
                                                     nil
                                                     targets
                                                     env)
                         type0
                         (typing-env->return-type env)))
            :none nil)
           :block-expression
           (list (block-adjusted-typing expr.block p0 hint targets env))
           :infinite-loop-expression
           (list (block-adjusted-typing
                  expr.block
                  p0
                  nil
                  (break-target-list-enter (label-name expr.label)
                                           (label-kind-loop)
                                           p0
                                           hint
                                           new-type
                                           targets)
                  env))
           :predicate-loop-expression
           (b* ((targets (break-target-list-enter (label-name expr.label)
                                                  (label-kind-while)
                                                  p1
                                                  nil
                                                  type
                                                  targets)))
             (list (conditions-adjusted-typing expr.conditions p0 targets env)
                   (block-adjusted-typing expr.block p1 nil targets env)))
           :label-block-expression
           (list (block-adjusted-typing
                  expr.block
                  p0
                  hint
                  (break-target-list-enter
                   (rust$::lifetime->name expr.label)
                   (label-kind-block)
                   (change-node-typing
                    p0
                    :escapes (node-typing-list-escapes
                              (node-typing->parts p0)))
                   hint
                   new-type
                   targets)
                  env))
           :if-expression
           (b* ((p2 (part-0 (cddr parts)))
                (hint1 (usable-hint (type-with-hint type1 hint)
                                    hint
                                    new-type)))
             (list* (conditions-adjusted-typing expr.conditions p0 targets env)
                    (adjusted-typing-block-coerce
                     expr.block
                     (block-adjusted-typing expr.block p1 hint1 targets env)
                     (type-with-hint type1 hint1)
                     new-type)
                    (rust$::expression-option-case
                     expr.else
                     :some
                     (b* ((hint2 (expression-usable-hint expr.else.val
                                                         p2
                                                         hint
                                                         new-type)))
                       (list (adjusted-typing-else-coerce
                              expr.else.val
                              (expression-adjusted-typing expr.else.val
                                                          p2
                                                          hint2
                                                          targets
                                                          env)
                              (expression-adjusted-type expr.else.val
                                                        p2
                                                        hint2)
                              new-type)))
                     :none nil)))
           :match-expression
           (cons (expression-adjusted-typing expr.scrutinee p0 nil targets env)
                 (match-arm-list-adjusted-typings expr.arms
                                                  (cdr parts)
                                                  hint
                                                  new-type
                                                  targets
                                                  env))
           :otherwise nil)))
      (make-adjusted-typing
       :type (expression-adjusted-type expr typing hint)
       :diverges (if (rust$::expression-case expr :label-block-expression)
                     (node-typing->diverges typing)
                   (adjusted-expression-diverges-p expr new-parts))
       :parts new-parts)))

  (define expression-list-adjusted-typings ((exprs rust$::expression-listp)
                                            (typings node-typing-listp)
                                            (types type-listp)
                                            (targets break-target-listp)
                                            (env typing-envp))
    :returns (new-typings adjusted-typing-listp)
    :measure (rust$::expression-list-count exprs)
    (b* (((when (endp exprs)) nil)
         (typing (part-0 typings))
         (from (node-typing->type typing)))
      (cons (adjusted-typing-coerce
             (car exprs)
             (expression-adjusted-typing (car exprs) typing nil targets env)
             from
             (if (consp types) (car types) from))
            (expression-list-adjusted-typings
             (cdr exprs)
             (and (consp typings) (cdr typings))
             (and (consp types) (cdr types))
             targets
             env))))

  (define struct-expr-field-adjusted-typing
    ((field rust$::struct-expr-fieldp)
     (typing node-typingp)
     (item-fields fieldsp)
     (targets break-target-listp)
     (env typing-envp))
    :returns (new-typing adjusted-typingp)
    :measure (rust$::struct-expr-field-count field)
    (b* ((from (node-typing->type typing))
         (type? (struct-expr-field-type field item-fields))
         (to (type-option-case type? :some type?.val :none from)))
      (rust$::struct-expr-field-case
       field
       :shorthand (adjusted-typing-coerce
                   (local-path-expression field.name)
                   (make-adjusted-typing :type from :diverges nil :parts nil)
                   from
                   to)
       :identifier (adjusted-typing-coerce
                    field.expression
                    (expression-adjusted-typing field.expression
                                                typing
                                                nil
                                                targets
                                                env)
                    from
                    to)
       :tuple-index (adjusted-typing-coerce
                     field.expression
                     (expression-adjusted-typing field.expression
                                                 typing
                                                 nil
                                                 targets
                                                 env)
                     from
                     to))))

  (define struct-expr-field-list-adjusted-typings
    ((fields rust$::struct-expr-field-listp)
     (typings node-typing-listp)
     (item-fields fieldsp)
     (targets break-target-listp)
     (env typing-envp))
    :returns (new-typings adjusted-typing-listp)
    :measure (rust$::struct-expr-field-list-count fields)
    (if (endp fields)
        nil
      (cons (struct-expr-field-adjusted-typing (car fields)
                                               (part-0 typings)
                                               item-fields
                                               targets
                                               env)
            (struct-expr-field-list-adjusted-typings
             (cdr fields)
             (and (consp typings) (cdr typings))
             item-fields
             targets
             env))))

  (define match-arm-adjusted-typing ((arm rust$::match-armp)
                                     (typing node-typingp)
                                     (hint type-optionp)
                                     (type typep)
                                     (targets break-target-listp)
                                     (env typing-envp))
    :returns (new-typing adjusted-typingp)
    :measure (rust$::match-arm-count arm)
    (b* (((rust$::match-arm arm) arm)
         (parts (node-typing->parts typing))
         (guardp (rust$::conditions-option-case arm.guard :some))
         (body-typing (if guardp (part-1 parts) (part-0 parts)))
         (hint (expression-usable-hint arm.body body-typing hint type))
         (body (adjusted-typing-coerce
                arm.body
                (expression-adjusted-typing arm.body
                                            body-typing
                                            hint
                                            targets
                                            env)
                (expression-adjusted-type arm.body body-typing hint)
                type)))
      (make-adjusted-typing
       :type (adjusted-typing->type body)
       :diverges (adjusted-typing-no-value-p body)
       :parts (rust$::conditions-option-case
               arm.guard
               :some (list body
                           (conditions-adjusted-typing arm.guard.val
                                                       (part-0 parts)
                                                       targets
                                                       env))
               :none (list body)))))

  (define match-arm-list-adjusted-typings ((arms rust$::match-arm-listp)
                                           (typings node-typing-listp)
                                           (hint type-optionp)
                                           (type typep)
                                           (targets break-target-listp)
                                           (env typing-envp))
    :returns (new-typings adjusted-typing-listp)
    :measure (rust$::match-arm-list-count arms)
    (if (endp arms)
        nil
      (cons (match-arm-adjusted-typing (car arms)
                                       (part-0 typings)
                                       hint
                                       type
                                       targets
                                       env)
            (match-arm-list-adjusted-typings
             (cdr arms)
             (and (consp typings) (cdr typings))
             hint
             type
             targets
             env))))

  (define conditions-adjusted-typing ((conditions rust$::conditionsp)
                                      (typing node-typingp)
                                      (targets break-target-listp)
                                      (env typing-envp))
    :returns (new-typing adjusted-typingp)
    :measure (rust$::conditions-count conditions)
    (rust$::conditions-case
     conditions
     :expression (expression-adjusted-typing conditions.expression
                                             typing
                                             nil
                                             targets
                                             env)
     :let-chain
     (b* ((lets conditions.conditions)
          ((unless (and (consp lets)
                        (endp (cdr lets))
                        (rust$::let-chain-condition-case (car lets) :let)))
           (default-adjusted-typing)))
       (expression-adjusted-typing
        (rust$::let-chain-condition-let->scrutinee (car lets))
        typing
        nil
        targets
        env))))

  (define block-adjusted-typing ((block rust$::block-expressionp)
                                 (typing node-typingp)
                                 (hint type-optionp)
                                 (targets break-target-listp)
                                 (env typing-envp))
    :returns (new-typing adjusted-typingp)
    :measure (rust$::block-expression-count block)
    (b* ((parts (node-typing->parts typing))
         (stmts (block-statements block))
         (stmt-typings (statement-list-adjusted-typings
                        stmts
                        (node-typing-list-prefix stmts parts)
                        targets
                        env))
         (stmts-diverge (adjusted-typing-list-any-no-value-p stmt-typings))
         (type (type-with-hint (node-typing->type typing) hint))
         (tail? (block-tail block)))
      (rust$::expression-option-case
       tail?
       :none (make-adjusted-typing
              :type type
              :diverges stmts-diverge
              :parts (cons (default-adjusted-typing) stmt-typings))
       :some
       (b* ((tail-typing (part-0 (node-typing-list-suffix stmts parts)))
            (hint (expression-usable-hint tail?.val tail-typing hint type))
            (tail (adjusted-typing-coerce
                   tail?.val
                   (expression-adjusted-typing tail?.val
                                               tail-typing
                                               hint
                                               targets
                                               env)
                   (expression-adjusted-type tail?.val tail-typing hint)
                   type)))
         (make-adjusted-typing
          :type type
          :diverges (or stmts-diverge (adjusted-typing-no-value-p tail))
          :parts (cons tail stmt-typings))))))

  (define statement-list-adjusted-typings ((stmts rust$::statement-listp)
                                           (typings node-typing-listp)
                                           (targets break-target-listp)
                                           (env typing-envp))
    :returns (new-typings adjusted-typing-listp)
    :measure (rust$::statement-list-count stmts)
    (if (endp stmts)
        nil
      (cons (statement-adjusted-typing (car stmts)
                                       (part-0 typings)
                                       targets
                                       env)
            (statement-list-adjusted-typings
             (cdr stmts)
             (and (consp typings) (cdr typings))
             targets
             env))))

  (define statement-adjusted-typing ((stmt rust$::statementp)
                                     (typing node-typingp)
                                     (targets break-target-listp)
                                     (env typing-envp))
    :returns (new-typing adjusted-typingp)
    :measure (rust$::statement-count stmt)
    (b* ((p0 (part-0 (node-typing->parts typing))))
      (rust$::statement-case
       stmt
       :let-statement
       (b* (((unless (and (rust$::type-option-case stmt.type :some)
                          (rust$::expression-option-case stmt.expression
                                                         :some)))
             (default-adjusted-typing))
            (type (denoted-type (rust$::type-option-some->val stmt.type)
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type)) (default-adjusted-typing))
            (init (rust$::expression-option-some->val stmt.expression))
            (sub (adjusted-typing-coerce
                  init
                  (expression-adjusted-typing init p0 nil targets env)
                  (node-typing->type p0)
                  type)))
         (make-adjusted-typing :type (type-unit)
                               :diverges (adjusted-typing-no-value-p sub)
                               :parts (list sub)))
       :expression-statement
       (b* ((sub (expression-adjusted-typing stmt.expression
                                             p0
                                             nil
                                             targets
                                             env)))
         (make-adjusted-typing :type (type-unit)
                               :diverges (adjusted-typing-no-value-p sub)
                               :parts (list sub)))
       :otherwise (default-adjusted-typing))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual expression-adjusted-typing))

(define item-list-adjusted-typings ((items rust$::item-listp)
                                    (typings node-typing-listp)
                                    (env typing-envp))
  :returns (new-typings adjusted-typing-listp)
  :short "The typings of the items of an adjusted crate
          (see @(tsee item-list-adjust))."
  (b* (((when (endp items)) nil)
       (item (rust$::item-fix (car items)))
       (rest (item-list-adjusted-typings (cdr items)
                                         (and (consp typings) (cdr typings))
                                         env))
       ((unless (rust$::item-case item :function))
        (cons (default-adjusted-typing) rest))
       (body? (rust$::function->body item))
       ((unless (rust$::block-expression-option-case body? :some))
        (cons (default-adjusted-typing) rest))
       (type (denoted-return-type (rust$::function->return-type item)
                                  (typing-env->structs env)
                                  (typing-env->enums env)))
       ((when (fty::reserrp type)) (cons (default-adjusted-typing) rest))
       (env1 (change-typing-env env :return-type type)))
    (cons (block-adjusted-typing (rust$::block-expression-option-some->val
                                  body?)
                                 (part-0 typings)
                                 nil
                                 nil
                                 env1)
          rest)))

(define crate-adjusted-typings ((crate rust$::cratep)
                                (typings node-typing-listp))
  :returns (new-typings adjusted-typing-listp)
  :short "The typings of the adjustment of a crate,
          given the typings of the items of the crate."
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) nil))
    (item-list-adjusted-typings (rust$::crate->items crate)
                                typings
                                (crate-env crate sigs nil))))
