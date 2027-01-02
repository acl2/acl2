; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "interpreter")
(include-book "matching-soundness")
(include-book "../types/adjustments-correctness")

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type,
; and an option that is not nil is a value of its type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error
                          typep-when-type-optionp
                          stopp-when-stop-optionp
                          not-reserrp-when-typep)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ type-soundness
  :parents (dynamic-semantics)
  :short "A run of a well-typed crate does not get stuck."
  :long
  (xdoc::topstring
   (xdoc::p
    "Let an elaborated crate have typings (see @(tsee crate-typing-p)),
     valid patterns (see @(tsee crate-patterns-p)),
     and a valid @('main') (see @(tsee main-function-valid-p)).
     Then a run of its adjusted crate (see @(tsee crate-adjust))
     ends with the unit value, with a panic, or with undefined behavior,
     or it runs out of fuel;
     it does not get stuck
     (see @(tsee outcome-of-run-p-of-well-typed-crate)).
     This holds for the versions and the editions of Rust that we model,
     with and without overflow checks.
     So evaluation has a rule wherever typing allows a crate to get to.")
   (xdoc::p
    "Undefined behavior is possible because typing does not check borrows:
     a well-typed crate may read a dangling reference,
     which the borrow checker of rustc rejects.
     That @('main') is valid is a hypothesis
     because a library is well typed without it and cannot run.")
   (xdoc::p
    "The proof has two halves.
     The adjusted crate is well typed by a simpler judgment
     (see @(see adjustments-correctness)).
     Here we prove that a run of a crate that is well typed by that judgment
     does not get stuck
     (see @(tsee interpret-crate-when-adjusted-crate-typing-p)).")
   (xdoc::p
    "For this we keep a type for each allocation that the run ever made.
     Evaluation adds types and changes none.
     An expression that ends with a value gives one of its type,
     and it does not diverge, by its typing;
     the value of a @('break') or of a @('return')
     has the type that its target expects;
     and each live allocation holds a value of its type
     (see @(tsee eval-state-of-types-p)),
     unless the run ended with a panic or undefined behavior."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; How a run may stop.

(define stop-of-run-p ((stop stopp))
  :returns (yes/no booleanp)
  :short "Check if a stop is one that a run of a well-typed crate may have:
          a panic, undefined behavior, or the end of the fuel."
  (or (stop-ends-run-p stop)
      (stop-case stop :out-of-fuel)))

(local
 (define stop-of-types-p ((stop stopp)
                          (env typing-envp)
                          (alloc-types type-listp)
                          (sigs signaturesp))
   :returns (yes/no booleanp)
   ; The value of a break or of a return has the type that its target expects,
   ; and no stop is stuck.
   (stop-case
    stop
    :return (val-of-type-p stop.value
                           (typing-env->return-type env)
                           alloc-types
                           sigs)
    :break (b* (((mv found target)
                 (breakable-list-target stop.label
                                        (typing-env->breakables env)))
                (type? (breakable->expected target)))
             (and found
                  type?
                  (val-of-type-p stop.value type? alloc-types sigs)))
    :continue (b* (((mv found target)
                    (breakable-list-target stop.label
                                           (typing-env->breakables env))))
                (and found
                     (not (label-kind-case (breakable->kind target) :block))))
    :stuck nil
    :otherwise t)))

; After a stop that ends the run, nothing is said of the state.

(local
 (define stop-result-p ((stop stopp)
                        (st eval-statep)
                        (env typing-envp)
                        (alloc-types type-listp)
                        (sigs signaturesp))
   :returns (yes/no booleanp)
   (and (stop-of-types-p stop env alloc-types sigs)
        (or (stop-ends-run-p stop)
            (eval-state-of-types-p st alloc-types sigs)))))

;;;;;;;;;;;;;;;;;;;;

; The results of the functions of the interpreter.

(local
 (define expression-result-p ((outcome expression-outcomep)
                              (st eval-statep)
                              (type typep)
                              (env typing-envp)
                              (alloc-types type-listp)
                              (sigs signaturesp))
   :returns (yes/no booleanp)
   (expression-outcome-case
    outcome
    :value (and (val-of-type-p outcome.value type alloc-types sigs)
                (eval-state-of-types-p st alloc-types sigs))
    :stop (stop-result-p outcome.stop st env alloc-types sigs))))

(local
 (define place-result-p ((outcome place-outcomep)
                         (st eval-statep)
                         (type typep)
                         (env typing-envp)
                         (alloc-types type-listp)
                         (declarations typing-envp))
   :returns (yes/no booleanp)
   (b* ((sigs (typing-env->sigs declarations)))
     (place-outcome-case
      outcome
      :place (and (place-of-type-p outcome.place type alloc-types declarations)
                  (eval-state-of-types-p st alloc-types sigs))
      :stop (stop-result-p outcome.stop st env alloc-types sigs)))))

(local
 (define expression-list-result-p ((outcome expression-list-outcomep)
                                   (st eval-statep)
                                   (types type-listp)
                                   (env typing-envp)
                                   (alloc-types type-listp)
                                   (sigs signaturesp))
   :returns (yes/no booleanp)
   (expression-list-outcome-case
    outcome
    :values (and (val-list-of-types-p outcome.values types alloc-types sigs)
                 (eval-state-of-types-p st alloc-types sigs))
    :stop (stop-result-p outcome.stop st env alloc-types sigs))))

(local
 (define struct-expr-field-list-result-p
   ((outcome expression-list-outcomep)
    (st eval-statep)
    (exprs rust$::struct-expr-field-listp)
    (fields fieldsp)
    (env typing-envp)
    (alloc-types type-listp)
    (sigs signaturesp))
   :returns (yes/no booleanp)
   (expression-list-outcome-case
    outcome
    :values (and (struct-expr-field-vals-of-types-p exprs
                                                    outcome.values
                                                    fields
                                                    alloc-types
                                                    sigs)
                 (eval-state-of-types-p st alloc-types sigs))
    :stop (stop-result-p outcome.stop st env alloc-types sigs))))

(local
 (define condition-result-p ((outcome condition-outcomep)
                             (st eval-statep)
                             (new-env typing-envp)
                             (env typing-envp)
                             (alloc-types type-listp)
                             (sigs signaturesp))
   :returns (yes/no booleanp)
   (condition-outcome-case
    outcome
    :holds (and (local-map-of-types-p outcome.locals
                                      (typing-env->locals new-env)
                                      alloc-types
                                      sigs)
                (eval-state-of-types-p st alloc-types sigs))
    :fails (eval-state-of-types-p st alloc-types sigs)
    :stop (stop-result-p outcome.stop st env alloc-types sigs))))

(local
 (define statement-result-p ((outcome statement-outcomep)
                             (st eval-statep)
                             (new-env typing-envp)
                             (env typing-envp)
                             (alloc-types type-listp)
                             (sigs signaturesp))
   :returns (yes/no booleanp)
   (statement-outcome-case
    outcome
    :locals (and (local-map-of-types-p outcome.locals
                                       (typing-env->locals new-env)
                                       alloc-types
                                       sigs)
                 (eval-state-of-types-p st alloc-types sigs))
    :stop (stop-result-p outcome.stop st env alloc-types sigs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The typing of the function that is called, and of the arm of a candidate.

(local
 (define item-list-function-typing ((name stringp)
                                    (items rust$::item-listp)
                                    (typings adjusted-typing-listp))
   :returns (typing adjusted-typingp)
   :hooks nil
   (b* (((when (endp items)) (default-adjusted-typing))
        (item (car items))
        ((when (and (rust$::item-case item :function)
                    (equal (rust$::identifier->name
                            (rust$::function->name item))
                           (acl2::str-fix name))))
         (adjusted-part 0 typings)))
     (item-list-function-typing name (cdr items) (rest typings)))))

(local
 (define callee-typing ((function rust$::expressionp)
                        (items rust$::item-listp)
                        (typings adjusted-typing-listp))
   :returns (typing adjusted-typingp)
   :hooks nil
   (b* (((mv okp path) (expression-path function))
        (names? (path-in-expression-names path))
        ((unless (and okp
                      names?
                      (path-names-case names? :name)))
         (default-adjusted-typing)))
     (item-list-function-typing (path-names-name->name names?)
                                items
                                typings))))

(local
 (define match-arm-list-typing-of ((arm rust$::match-armp)
                                   (arms rust$::match-arm-listp)
                                   (typings adjusted-typing-listp))
   :returns (typing adjusted-typingp)
   :hooks nil
   (cond ((endp arms) (default-adjusted-typing))
         ((equal (rust$::match-arm-fix arm)
                 (rust$::match-arm-fix (car arms)))
          (adjusted-part 0 typings))
         (t (match-arm-list-typing-of arm (cdr arms) (rest typings))))))

; The environment of typing for the body of a function.

(local
 (define function-return-type ((item rust$::itemp) (env typing-envp))
   :guard (rust$::item-case item :function)
   :returns (type typep)
   (b* ((type (denoted-return-type (rust$::function->return-type item)
                                   (typing-env->structs env)
                                   (typing-env->enums env))))
     (if (fty::reserrp type) (type-unit) type))))

(local
 (define env-of-function-body ((item rust$::itemp) (env typing-envp))
   :guard (rust$::item-case item :function)
   :returns (new-env typing-envp)
   (b* (((mv & env1)
         (function-param-list-env (rust$::function->parameters item) env)))
     (change-typing-env env1
                        :return-type (function-return-type item env)
                        :breakables nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The types of the allocations after each function of the interpreter.
; Each function has the control of that of the interpreter,
; and is the scheme of the induction.

(local
 (defines run-alloc-types
   :flag-local nil
   :verify-guards nil
   :ignore-ok t
   :irrelevant-formals-ok t
   :ruler-extenders :all
   :hints (("Goal" :in-theory (enable nfix)))

   (define expression-alloc-types ((expr rust$::expressionp)
                                   (typing adjusted-typingp)
                                   (tenv typing-envp)
                                   (typings adjusted-typing-listp)
                                   (ext extension-optionp)
                                   (env eval-envp)
                                   (st eval-statep)
                                   (at type-listp)
                                   (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel (expression-parts-size expr) 1)
     (b* (((eval-env env) env)
          ((when (expression-literal-val expr)) (type-list-fix at))
          ((when (expression-local-place-p expr env.locals))
           (place-alloc-types expr
                              typing
                              tenv
                              typings
                              ext
                              (place-use-other)
                              env
                              st
                              at
                              fuel))
          (type (adjusted-typing->type typing))
          (parts (adjusted-typing->parts typing))
          (p0 (adjusted-part 0 parts))
          (p1 (adjusted-part 1 parts))
          (p2 (adjusted-part 2 parts)))
       (rust$::expression-case
        expr
        :grouped-expression
        (expression-alloc-types expr.expression
                                p0
                                tenv
                                typings
                                ext
                                env
                                st
                                at
                                fuel)
        :borrow-expression
        (b* ((outer-ext (extension-of-borrowed ext))
             (inner-ext (if expr.and-and
                            (extension-of-borrowed outer-ext)
                          outer-ext))
             (use (make-place-use-borrow :mut expr.mut
                                         :operand expr.expression))
             ((when expr.raw) (type-list-fix at))
             (at (place-alloc-types expr.expression
                                    p0
                                    tenv
                                    typings
                                    inner-ext
                                    use
                                    env
                                    st
                                    at
                                    fuel))
             ((mv operand st)
              (interpret-place expr.expression inner-ext use env st fuel))
             ((unless (place-outcome-case operand :place)) at)
             ((mv stop? &)
              (place-pointer (place-outcome-place->place operand)
                             st
                             env.declarations))
             ((when (or stop? (not expr.and-and))) at))
          (alloc-types-add (make-type-reference
                            :mut expr.mut
                            :type (adjusted-typing->type p0))
                           at))
        :negation-expression
        (expression-alloc-types expr.expression
                                p0
                                tenv
                                typings
                                nil
                                env
                                st
                                at
                                fuel)
        :type-cast-expression
        (expression-alloc-types expr.expression
                                p0
                                tenv
                                typings
                                (extension-of-part ext)
                                env
                                st
                                at
                                fuel)
        :arithmetic-or-logical-expression
        (b* ((at (expression-alloc-types expr.left
                                         p0
                                         tenv
                                         typings
                                         nil
                                         env
                                         st
                                         at
                                         fuel))
             ((mv left st) (interpret-expression expr.left nil env st fuel))
             ((when (expression-outcome-case left :stop)) at))
          (expression-alloc-types expr.right
                                  p1
                                  tenv
                                  typings
                                  nil
                                  env
                                  st
                                  at
                                  fuel))
        :comparison-expression
        (b* ((at (expression-alloc-types expr.left
                                         p0
                                         tenv
                                         typings
                                         nil
                                         env
                                         st
                                         at
                                         fuel))
             ((mv left st) (interpret-expression expr.left nil env st fuel))
             ((when (expression-outcome-case left :stop)) at))
          (expression-alloc-types expr.right
                                  p1
                                  tenv
                                  typings
                                  nil
                                  env
                                  st
                                  at
                                  fuel))
        :lazy-boolean-expression
        (b* (((mv scope st) (eval-state-enter-scope st))
             (env1 (change-eval-env env :scope scope))
             (at (expression-alloc-types expr.left
                                         p0
                                         tenv
                                         typings
                                         nil
                                         env1
                                         st
                                         at
                                         fuel))
             ((mv left st) (interpret-expression expr.left nil env1 st fuel))
             (st (eval-state-exit-scope st))
             ((unless (and (expression-outcome-case left :value)
                           (val-case (expression-outcome-value->value left)
                                     :bool)))
              at)
             (value (val-bool->value (expression-outcome-value->value left)))
             ((when (rust$::lazy-boolean-operator-case expr.operator
                                                       :or value
                                                       :and (not value)))
              at)
             ((mv scope st) (eval-state-enter-scope st)))
          (expression-alloc-types expr.right
                                  p1
                                  tenv
                                  typings
                                  nil
                                  (change-eval-env env :scope scope)
                                  st
                                  at
                                  fuel))
        :assignment-expression
        (b* ((at (expression-alloc-types expr.right
                                         p1
                                         tenv
                                         typings
                                         nil
                                         env
                                         st
                                         at
                                         fuel))
             ((mv right st) (interpret-expression expr.right nil env st fuel))
             ((when (expression-outcome-case right :stop)) at))
          (place-alloc-types expr.left
                             p0
                             tenv
                             typings
                             nil
                             (place-use-other)
                             env
                             st
                             at
                             fuel))
        :compound-assignment-expression
        (b* ((at (expression-alloc-types expr.right
                                         p1
                                         tenv
                                         typings
                                         nil
                                         env
                                         st
                                         at
                                         fuel))
             ((mv right st) (interpret-expression expr.right nil env st fuel))
             ((when (expression-outcome-case right :stop)) at))
          (place-alloc-types expr.left
                             p0
                             tenv
                             typings
                             nil
                             (place-use-other)
                             env
                             st
                             at
                             fuel))
        :tuple-expression
        (expression-list-alloc-types expr.elements
                                     parts
                                     (type-tuple->elements type)
                                     tenv
                                     typings
                                     (extension-of-part ext)
                                     env
                                     st
                                     at
                                     fuel)
        :array-expression
        (b* (((mv listp exprs) (expression-array-elements expr))
             ((when listp)
              (expression-list-alloc-types exprs
                                           parts
                                           (type-copies
                                            exprs
                                            (type-array->type type))
                                           tenv
                                           typings
                                           (extension-of-part ext)
                                           env
                                           st
                                           at
                                           fuel))
             ((mv repeatp repeated &) (expression-array-repeat expr))
             ((unless repeatp) (type-list-fix at)))
          (expression-alloc-types repeated p0 tenv typings nil env st at fuel))
        :struct-expr-struct
        (b* (((when expr.et-cetera) (type-list-fix at))
             ((mv & & fields) (path-in-expression-item expr.path tenv))
             (at (struct-expr-field-list-alloc-types expr.fields
                                                     (rest parts)
                                                     fields
                                                     tenv
                                                     typings
                                                     (extension-of-part ext)
                                                     env
                                                     st
                                                     at
                                                     fuel))
             ((mv outcome st)
              (interpret-struct-expr-field-list expr.fields
                                                (extension-of-part ext)
                                                env
                                                st
                                                fuel))
             ((when (expression-list-outcome-case outcome :stop)) at))
          (rust$::expression-option-case
           expr.base
           :none at
           :some (place-alloc-types expr.base.val
                                    p0
                                    tenv
                                    typings
                                    nil
                                    (place-use-other)
                                    env
                                    st
                                    at
                                    fuel)))
        :call-expression
        (b* (((mv & params &) (call-signature expr.function tenv))
             ((when (eq (callee-kind expr.function env.declarations)
                        :constructor))
              (b* (((mv okp &) (expression-path expr.function))
                   ((unless okp) (type-list-fix at)))
                (expression-list-alloc-types
                 expr.arguments
                 parts
                 params
                 tenv
                 typings
                 (extension-of-constructor-argument ext env.version)
                 env
                 st
                 at
                 fuel)))
             ((mv found item) (callee-function expr.function env.items))
             ((unless found) (type-list-fix at))
             (at (expression-list-alloc-types expr.arguments
                                              parts
                                              params
                                              tenv
                                              typings
                                              nil
                                              env
                                              st
                                              at
                                              fuel))
             ((mv arguments st)
              (interpret-expression-list expr.arguments nil env st fuel))
             ((when (expression-list-outcome-case arguments :stop)) at))
          (function-alloc-types
           item
           (expression-list-outcome-values->values arguments)
           (callee-typing expr.function env.items typings)
           typings
           env
           st
           at
           fuel))
        :break-expression
        (rust$::expression-option-case
         expr.expression
         :none (type-list-fix at)
         :some (expression-alloc-types expr.expression.val
                                       p0
                                       tenv
                                       typings
                                       nil
                                       env
                                       st
                                       at
                                       fuel))
        :return-expression
        (rust$::expression-option-case
         expr.expression
         :none (type-list-fix at)
         :some (expression-alloc-types expr.expression.val
                                       p0
                                       tenv
                                       typings
                                       nil
                                       env
                                       st
                                       at
                                       fuel))
        :block-expression
        (block-alloc-types expr.block p0 tenv typings ext env st at fuel)
        :label-block-expression
        (block-alloc-types expr.block
                           p0
                           (env-enter-breakable
                            (rust$::lifetime->name expr.label)
                            (label-kind-block)
                            (if (adjusted-typing->diverges typing)
                                (type-never)
                              type)
                            tenv)
                           typings
                           ext
                           env
                           st
                           at
                           fuel)
        :infinite-loop-expression
        (infinite-loop-alloc-types expr.label
                                   expr.block
                                   p0
                                   type
                                   tenv
                                   typings
                                   env
                                   st
                                   at
                                   fuel)
        :predicate-loop-expression
        (predicate-loop-alloc-types expr.label
                                    expr.conditions
                                    p0
                                    expr.block
                                    p1
                                    tenv
                                    typings
                                    env
                                    st
                                    at
                                    fuel)
        :if-expression
        (b* (((mv scope st) (eval-state-enter-scope st))
             (condition-scope (if (temporaries-end-early-p env.edition)
                                  scope
                                env.scope))
             (env1 (change-eval-env env :scope condition-scope))
             (at (condition-alloc-types expr.conditions
                                        p0
                                        tenv
                                        typings
                                        scope
                                        env1
                                        st
                                        at
                                        fuel))
             ((mv condition st)
              (interpret-condition expr.conditions scope env1 st fuel)))
          (condition-outcome-case
           condition
           :stop at
           :holds (block-alloc-types expr.block
                                     p1
                                     (adjusted-conditions-env
                                      expr.conditions
                                      (adjusted-typing->type p0)
                                      tenv)
                                     typings
                                     (extension-of-part ext)
                                     (change-eval-env env
                                                      :locals condition.locals
                                                      :scope scope)
                                     st
                                     at
                                     fuel)
           :fails
           (rust$::expression-option-case
            expr.else
            :none at
            :some (b* ((st (eval-state-exit-scope st))
                       ((mv scope st) (eval-state-enter-scope st)))
                    (expression-alloc-types expr.else.val
                                            p2
                                            tenv
                                            typings
                                            (extension-of-part ext)
                                            (change-eval-env env :scope scope)
                                            st
                                            at
                                            fuel)))))
        :match-expression
        (b* ((use (make-place-use-match
                   :patterns (match-arm-list-patterns expr.arms)
                   :scrutinee expr.scrutinee))
             (at (place-alloc-types expr.scrutinee
                                    p0
                                    tenv
                                    typings
                                    nil
                                    use
                                    env
                                    st
                                    at
                                    fuel))
             ((mv scrutinee st)
              (interpret-place expr.scrutinee nil use env st fuel))
             ((unless (place-outcome-case scrutinee :place)) at)
             ((mv stop? candidates)
              (match-candidates expr.arms
                                (place-outcome-place->place scrutinee)
                                st
                                env.declarations))
             ((when stop?) at))
          (match-candidate-list-alloc-types candidates
                                            expr.arms
                                            (rest parts)
                                            (adjusted-typing->type p0)
                                            type
                                            tenv
                                            typings
                                            (extension-of-part ext)
                                            env
                                            st
                                            at
                                            fuel))
        :otherwise (type-list-fix at))))

   (define expression-list-alloc-types ((exprs rust$::expression-listp)
                                        (parts adjusted-typing-listp)
                                        (types type-listp)
                                        (tenv typing-envp)
                                        (typings adjusted-typing-listp)
                                        (ext extension-optionp)
                                        (env eval-envp)
                                        (st eval-statep)
                                        (at type-listp)
                                        (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel (rust$::expression-list-count exprs) 0)
     (b* (((when (endp exprs)) (type-list-fix at))
          (at (expression-alloc-types (car exprs)
                                      (adjusted-part 0 parts)
                                      tenv
                                      typings
                                      ext
                                      env
                                      st
                                      at
                                      fuel))
          ((mv first st) (interpret-expression (car exprs) ext env st fuel))
          ((when (expression-outcome-case first :stop)) at))
       (expression-list-alloc-types (cdr exprs)
                                    (rest parts)
                                    (rest types)
                                    tenv
                                    typings
                                    ext
                                    env
                                    st
                                    at
                                    fuel)))

   (define struct-expr-field-list-alloc-types
     ((exprs rust$::struct-expr-field-listp)
      (parts adjusted-typing-listp)
      (fields fieldsp)
      (tenv typing-envp)
      (typings adjusted-typing-listp)
      (ext extension-optionp)
      (env eval-envp)
      (st eval-statep)
      (at type-listp)
      (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel
                                   (rust$::struct-expr-field-list-count exprs)
                                   0)
     (b* (((when (endp exprs)) (type-list-fix at))
          (expr (struct-expr-field-value (car exprs)))
          (at (expression-alloc-types expr
                                      (adjusted-part 0 parts)
                                      tenv
                                      typings
                                      ext
                                      env
                                      st
                                      at
                                      fuel))
          ((mv first st) (interpret-expression expr ext env st fuel))
          ((when (expression-outcome-case first :stop)) at))
       (struct-expr-field-list-alloc-types (cdr exprs)
                                           (rest parts)
                                           fields
                                           tenv
                                           typings
                                           ext
                                           env
                                           st
                                           at
                                           fuel)))

   (define place-alloc-types ((expr rust$::expressionp)
                              (typing adjusted-typingp)
                              (tenv typing-envp)
                              (typings adjusted-typing-listp)
                              (ext extension-optionp)
                              (use place-usep)
                              (env eval-envp)
                              (st eval-statep)
                              (at type-listp)
                              (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure
               fuel
               (expression-parts-size expr)
               (if (expression-local-place-p expr (eval-env->locals env)) 0 2))
     (b* (((eval-env env) env)
          ((unless (expression-local-place-p expr env.locals))
           (b* ((at (expression-alloc-types expr
                                            typing
                                            tenv
                                            typings
                                            ext
                                            env
                                            st
                                            at
                                            fuel))
                ((mv outcome &) (interpret-expression expr ext env st fuel)))
             (if (expression-outcome-case outcome :value)
                 (alloc-types-add (adjusted-typing->type typing) at)
               at)))
          (parts (adjusted-typing->parts typing))
          (p0 (adjusted-part 0 parts))
          (p1 (adjusted-part 1 parts)))
       (rust$::expression-case
        expr
        :grouped-expression
        (place-alloc-types expr.expression
                           p0
                           tenv
                           typings
                           ext
                           use
                           env
                           st
                           at
                           fuel)
        :dereference-expression
        (place-alloc-types expr.expression
                           p0
                           tenv
                           typings
                           (extension-of-base ext)
                           (place-use-other)
                           env
                           st
                           at
                           fuel)
        :field-expression
        (if (rust$::path-ident-segment-case expr.name :identifier)
            (place-alloc-types expr.expression
                               p0
                               tenv
                               typings
                               (extension-of-base ext)
                               use
                               env
                               st
                               at
                               fuel)
          (type-list-fix at))
        :tuple-indexing-expression
        (place-alloc-types expr.expression
                           p0
                           tenv
                           typings
                           (extension-of-base ext)
                           use
                           env
                           st
                           at
                           fuel)
        :index-expression
        (b* ((at (place-alloc-types expr.expression
                                    p0
                                    tenv
                                    typings
                                    (extension-of-base ext)
                                    use
                                    env
                                    st
                                    at
                                    fuel))
             ((mv operand st)
              (interpret-place expr.expression
                               (extension-of-base ext)
                               use
                               env
                               st
                               fuel))
             ((when (place-outcome-case operand :stop)) at))
          (expression-alloc-types expr.index
                                  p1
                                  tenv
                                  typings
                                  nil
                                  env
                                  st
                                  at
                                  fuel))
        :otherwise (type-list-fix at))))

   (define condition-alloc-types ((conditions rust$::conditionsp)
                                  (typing adjusted-typingp)
                                  (tenv typing-envp)
                                  (typings adjusted-typing-listp)
                                  (scope natp)
                                  (env eval-envp)
                                  (st eval-statep)
                                  (at type-listp)
                                  (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel (rust$::conditions-count conditions) 0)
     (rust$::conditions-case
      conditions
      :expression
      (b* (((mv scope st) (eval-state-enter-scope st)))
        (expression-alloc-types conditions.expression
                                typing
                                tenv
                                typings
                                nil
                                (change-eval-env env :scope scope)
                                st
                                at
                                fuel))
      :let-chain
      (b* (((mv okp pattern scrutinee) (conditions-let conditions))
           ((unless okp) (type-list-fix at))
           (use (make-place-use-match :patterns (list pattern)
                                      :scrutinee scrutinee))
           (at (place-alloc-types scrutinee
                                  typing
                                  tenv
                                  typings
                                  nil
                                  use
                                  env
                                  st
                                  at
                                  fuel))
           ((mv place st) (interpret-place scrutinee nil use env st fuel))
           ((when (place-outcome-case place :stop)) at))
        (condition-pattern-alloc-types pattern
                                       (adjusted-typing->type typing)
                                       (place-outcome-place->place place)
                                       st
                                       at
                                       (eval-env->declarations env)))))

   (define match-candidate-list-alloc-types
     ((candidates match-candidate-listp)
      (arms rust$::match-arm-listp)
      (parts adjusted-typing-listp)
      (scrutinee-type typep)
      (type typep)
      (tenv typing-envp)
      (typings adjusted-typing-listp)
      (ext extension-optionp)
      (env eval-envp)
      (st eval-statep)
      (at type-listp)
      (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel
                                   (match-candidate-list-size candidates)
                                   (len candidates))
     (b* (((when (endp candidates)) (type-list-fix at))
          ((eval-env env) env)
          ((match-candidate candidate) (car candidates))
          ((rust$::match-arm arm) candidate.arm)
          (arm-parts (adjusted-typing->parts
                      (match-arm-list-typing-of candidate.arm arms parts)))
          (body (adjusted-part 0 arm-parts))
          (guard-typing (adjusted-part 1 arm-parts))
          (locals (pattern-binding-types arm.pattern scrutinee-type tenv))
          (tenv1 (env-add-locals locals tenv))
          ((mv scope st) (eval-state-enter-scope st)))
       (rust$::conditions-option-case
        arm.guard
        :none
        (b* (((mv stop? map st)
              (bindings-allocate candidate.way scope env.locals st)))
          (match-body-alloc-types stop?
                                  arm.body
                                  body
                                  tenv1
                                  typings
                                  ext
                                  (change-eval-env env
                                                   :locals map
                                                   :scope scope)
                                  st
                                  (bindings-alloc-types candidate.way
                                                        locals
                                                        at)
                                  fuel))
        :some
        (b* (((unless (rust$::conditions-case arm.guard.val :expression))
              (type-list-fix at))
             (guard (rust$::conditions-expression->expression arm.guard.val))
             (refs (pattern-binding-list-by-ref t candidate.way))
             (values (pattern-binding-list-by-ref nil candidate.way))
             (at (bindings-alloc-types refs locals at))
             ((mv stop? map st)
              (bindings-allocate refs scope env.locals st))
             ((when stop?) at)
             ((mv guard-scope st) (eval-state-enter-scope st))
             (env1 (change-eval-env env
                                    :locals (bindings-places values map)
                                    :scope guard-scope))
             (at (expression-alloc-types guard
                                         guard-typing
                                         tenv1
                                         typings
                                         nil
                                         env1
                                         st
                                         at
                                         fuel))
             ((mv outcome st) (interpret-expression guard nil env1 st fuel))
             (st (eval-state-exit-scope st))
             ((unless (and (expression-outcome-case outcome :value)
                           (val-case (expression-outcome-value->value outcome)
                                     :bool)))
              at)
             ((when (val-bool->value
                     (expression-outcome-value->value outcome)))
              (b* (((mv stop? map st)
                    (bindings-allocate values scope map st)))
                (match-body-alloc-types stop?
                                        arm.body
                                        body
                                        tenv1
                                        typings
                                        ext
                                        (change-eval-env env
                                                         :locals map
                                                         :scope scope)
                                        st
                                        (bindings-alloc-types values
                                                              locals
                                                              at)
                                        fuel))))
          (match-candidate-list-alloc-types (cdr candidates)
                                            arms
                                            parts
                                            scrutinee-type
                                            type
                                            tenv
                                            typings
                                            ext
                                            env
                                            (eval-state-exit-scope st)
                                            at
                                            fuel)))))

   (define match-body-alloc-types ((stop? stop-optionp)
                                   (body rust$::expressionp)
                                   (typing adjusted-typingp)
                                   (tenv typing-envp)
                                   (typings adjusted-typing-listp)
                                   (ext extension-optionp)
                                   (env eval-envp)
                                   (st eval-statep)
                                   (at type-listp)
                                   (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel (expression-parts-size body) 2)
     (b* (((when (stop-option-fix stop?)) (type-list-fix at)))
       (expression-alloc-types body
                               typing
                               tenv
                               typings
                               ext
                               env
                               st
                               at
                               fuel)))

   (define infinite-loop-alloc-types ((label rust$::lifetime-optionp)
                                      (block rust$::block-expressionp)
                                      (typing adjusted-typingp)
                                      (type typep)
                                      (tenv typing-envp)
                                      (typings adjusted-typing-listp)
                                      (env eval-envp)
                                      (st eval-statep)
                                      (at type-listp)
                                      (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel 0 0)
     (b* (((when (zp fuel)) (type-list-fix at))
          (fuel (1- fuel))
          ((mv scope st) (eval-state-enter-scope st))
          (env1 (change-eval-env env :scope scope))
          (tenv1 (env-enter-breakable (label-name label)
                                      (label-kind-loop)
                                      type
                                      tenv))
          (at (block-alloc-types block
                                 typing
                                 tenv1
                                 typings
                                 nil
                                 env1
                                 st
                                 at
                                 fuel))
          ((mv outcome st) (interpret-block block nil env1 st fuel))
          (st (eval-state-exit-scope st))
          ((when (loop-outcome-after label outcome)) at))
       (infinite-loop-alloc-types label
                                  block
                                  typing
                                  type
                                  tenv
                                  typings
                                  env
                                  st
                                  at
                                  fuel)))

   (define predicate-loop-alloc-types ((label rust$::lifetime-optionp)
                                       (conditions rust$::conditionsp)
                                       (typing0 adjusted-typingp)
                                       (block rust$::block-expressionp)
                                       (typing1 adjusted-typingp)
                                       (tenv typing-envp)
                                       (typings adjusted-typing-listp)
                                       (env eval-envp)
                                       (st eval-statep)
                                       (at type-listp)
                                       (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel 0 0)
     (b* (((when (zp fuel)) (type-list-fix at))
          (fuel (1- fuel))
          ((mv scope st) (eval-state-enter-scope st))
          (env1 (change-eval-env env :scope scope))
          (tenv1 (env-enter-breakable (label-name label)
                                      (label-kind-while)
                                      (type-unit)
                                      tenv))
          (at (condition-alloc-types conditions
                                     typing0
                                     tenv1
                                     typings
                                     scope
                                     env1
                                     st
                                     at
                                     fuel))
          ((mv condition st)
           (interpret-condition conditions scope env1 st fuel))
          ((unless (condition-outcome-case condition :holds))
           (b* ((outcome? (condition-outcome-case
                           condition
                           :stop (loop-outcome-after
                                  label
                                  (expression-outcome-stop condition.stop))
                           :otherwise (expression-outcome-value (val-unit))))
                ((when outcome?) at)
                (st (eval-state-exit-scope st)))
             (predicate-loop-alloc-types label
                                         conditions
                                         typing0
                                         block
                                         typing1
                                         tenv
                                         typings
                                         env
                                         st
                                         at
                                         fuel)))
          (env2 (change-eval-env env1
                                 :locals (condition-outcome-holds->locals
                                          condition)))
          (at (block-alloc-types block
                                 typing1
                                 (adjusted-conditions-env
                                  conditions
                                  (adjusted-typing->type typing0)
                                  tenv1)
                                 typings
                                 nil
                                 env2
                                 st
                                 at
                                 fuel))
          ((mv outcome st) (interpret-block block nil env2 st fuel))
          (st (eval-state-exit-scope st))
          ((when (loop-outcome-after label outcome)) at))
       (predicate-loop-alloc-types label
                                   conditions
                                   typing0
                                   block
                                   typing1
                                   tenv
                                   typings
                                   env
                                   st
                                   at
                                   fuel)))

   (define block-alloc-types ((block rust$::block-expressionp)
                              (typing adjusted-typingp)
                              (tenv typing-envp)
                              (typings adjusted-typing-listp)
                              (ext extension-optionp)
                              (env eval-envp)
                              (st eval-statep)
                              (at type-listp)
                              (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel
                                   (rust$::block-expression-count block)
                                   0)
     (b* (((eval-env env) env)
          (parts (adjusted-typing->parts typing))
          (stmts (block-statements block))
          (tail? (block-tail block))
          ((mv scope st) (eval-state-enter-scope st))
          (at (statement-list-alloc-types stmts
                                          (rest parts)
                                          tenv
                                          typings
                                          scope
                                          env
                                          st
                                          at
                                          fuel))
          ((mv statements st) (interpret-statement-list stmts
                                                        scope
                                                        env
                                                        st
                                                        fuel))
          ((when (statement-outcome-case statements :stop)) at))
       (rust$::expression-option-case
        tail?
        :none at
        :some
        (b* (((mv tail-scope st) (if (temporaries-end-early-p env.edition)
                                     (eval-state-enter-scope st)
                                   (mv env.scope st))))
          (expression-alloc-types tail?.val
                                  (adjusted-part 0 parts)
                                  (statement-list-env stmts tenv)
                                  typings
                                  (extension-of-part ext)
                                  (change-eval-env
                                   env
                                   :locals (statement-outcome-locals->locals
                                            statements)
                                   :scope tail-scope)
                                  st
                                  at
                                  fuel)))))

   (define statement-list-alloc-types ((stmts rust$::statement-listp)
                                       (parts adjusted-typing-listp)
                                       (tenv typing-envp)
                                       (typings adjusted-typing-listp)
                                       (scope natp)
                                       (env eval-envp)
                                       (st eval-statep)
                                       (at type-listp)
                                       (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel (rust$::statement-list-count stmts) 0)
     (b* (((when (endp stmts)) (type-list-fix at))
          (at (statement-alloc-types (car stmts)
                                     (adjusted-part 0 parts)
                                     tenv
                                     typings
                                     scope
                                     env
                                     st
                                     at
                                     fuel))
          ((mv first st) (interpret-statement (car stmts) scope env st fuel))
          ((when (statement-outcome-case first :stop)) at))
       (statement-list-alloc-types (cdr stmts)
                                   (rest parts)
                                   (statement-list-env (list (car stmts)) tenv)
                                   typings
                                   scope
                                   (change-eval-env
                                    env
                                    :locals (statement-outcome-locals->locals
                                             first))
                                   st
                                   at
                                   fuel)))

   (define statement-alloc-types ((stmt rust$::statementp)
                                  (typing adjusted-typingp)
                                  (tenv typing-envp)
                                  (typings adjusted-typing-listp)
                                  (scope natp)
                                  (env eval-envp)
                                  (st eval-statep)
                                  (at type-listp)
                                  (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel (rust$::statement-count stmt) 0)
     (b* (((eval-env env) env)
          (p0 (adjusted-part 0 (adjusted-typing->parts typing))))
       (rust$::statement-case
        stmt
        :let-statement
        (rust$::expression-option-case
         stmt.expression
         :none (type-list-fix at)
         :some
         (b* (((unless (rust$::block-expression-option-case stmt.else :none))
               (type-list-fix at))
              (type (denoted-type (rust$::type-option-some->val stmt.type)
                                  (typing-env->structs env.declarations)
                                  (typing-env->enums env.declarations)))
              ((mv temporaries st) (eval-state-enter-scope st))
              (ext (extension-of-let scope stmt.pattern))
              (use (make-place-use-match
                    :patterns (list (pattern-of-no-top-alt stmt.pattern))
                    :scrutinee stmt.expression.val))
              (env1 (change-eval-env env :scope temporaries))
              (at (place-alloc-types stmt.expression.val
                                     p0
                                     tenv
                                     typings
                                     ext
                                     use
                                     env1
                                     st
                                     at
                                     fuel))
              ((mv place st)
               (interpret-place stmt.expression.val ext use env1 st fuel))
              ((when (place-outcome-case place :stop)) at))
           (statement-pattern-alloc-types stmt.pattern
                                          type
                                          (place-outcome-place->place place)
                                          st
                                          at
                                          env.declarations)))
        :expression-statement
        (b* (((mv temporaries st) (eval-state-enter-scope st)))
          (expression-alloc-types stmt.expression
                                  p0
                                  tenv
                                  typings
                                  nil
                                  (change-eval-env env :scope temporaries)
                                  st
                                  at
                                  fuel))
        :otherwise (type-list-fix at))))

   (define function-alloc-types ((item rust$::itemp)
                                 (vals val-listp)
                                 (typing adjusted-typingp)
                                 (typings adjusted-typing-listp)
                                 (env eval-envp)
                                 (st eval-statep)
                                 (at type-listp)
                                 (fuel natp))
     :returns (new-at type-listp)
     :measure (interpreter-measure fuel 0 0)
     (b* (((eval-env env) env)
          ((when (zp fuel)) (type-list-fix at))
          (fuel (1- fuel))
          ((unless (rust$::item-case item :function)) (type-list-fix at))
          (params (rust$::function->parameters item))
          (body? (rust$::function->body item))
          (types (function-param-list-types
                  params
                  (typing-env->structs env.declarations)
                  (typing-env->enums env.declarations)))
          ((mv scope st) (eval-state-enter-scope st))
          (at (parameters-alloc-types params
                                      types
                                      vals
                                      scope
                                      nil
                                      st
                                      at
                                      env.declarations))
          ((mv stop? locals st) (parameters-allocate params
                                                     vals
                                                     scope
                                                     nil
                                                     st
                                                     env.declarations))
          ((when stop?) at)
          ((mv temporaries st) (eval-state-enter-scope st)))
       (rust$::block-expression-option-case
        body?
        :none at
        :some (block-alloc-types
               body?.val
               typing
               (env-of-function-body item env.declarations)
               typings
               nil
               (change-eval-env env :locals locals :scope temporaries)
               st
               at
               fuel))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The crate that runs, which stays the same in the whole run.

(local
 (define program-typed-p ((typings adjusted-typing-listp)
                          (items rust$::item-listp)
                          (declarations typing-envp))
   :returns (yes/no booleanp)
   :hooks nil
   (and (signatures-fields-valid-p (typing-env->sigs declarations))
        (not (typing-env->locals declarations))
        (equal (item-list-signatures items
                                     (typing-env->structs declarations)
                                     (typing-env->enums declarations))
               (typing-env->sigs declarations))
        (adjusted-item-list-typing-p items typings declarations))))

; An environment of typing with the items of another one.

(local
 (define same-items-p ((env typing-envp) (declarations typing-envp))
   :returns (yes/no booleanp)
   (and (equal (typing-env->sigs env) (typing-env->sigs declarations))
        (equal (typing-env->structs env) (typing-env->structs declarations))
        (equal (typing-env->enums env) (typing-env->enums declarations)))))

; What each claim supposes of the environments, the state, and the types of
; the allocations before.

(local
 (define run-typed-p ((tenv typing-envp)
                      (typings adjusted-typing-listp)
                      (env eval-envp)
                      (st eval-statep)
                      (at type-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* (((eval-env env) env)
        (sigs (typing-env->sigs env.declarations)))
     (and (program-typed-p typings env.items env.declarations)
          (same-items-p tenv env.declarations)
          (local-map-of-types-p env.locals (typing-env->locals tenv) at sigs)
          (eval-state-of-types-p st at sigs)))))

;;;;;;;;;;;;;;;;;;;;

; The claims.

(local
 (define expression-claim-p ((expr rust$::expressionp)
                             (typing adjusted-typingp)
                             (tenv typing-envp)
                             (typings adjusted-typing-listp)
                             (ext extension-optionp)
                             (env eval-envp)
                             (st eval-statep)
                             (at type-listp)
                             (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-expression expr ext env st fuel))
        (new-at
         (expression-alloc-types expr typing tenv typings ext env st at fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-expression-typing-p expr typing tenv))
              (and (expression-result-p outcome
                                        new-st
                                        (adjusted-typing->type typing)
                                        tenv
                                        new-at
                                        (typing-env->sigs
                                         (eval-env->declarations env)))
                   (implies (expression-outcome-case outcome :value)
                            (not (adjusted-typing->diverges typing))))))))

(local
 (define place-claim-p ((expr rust$::expressionp)
                        (typing adjusted-typingp)
                        (tenv typing-envp)
                        (typings adjusted-typing-listp)
                        (ext extension-optionp)
                        (use place-usep)
                        (env eval-envp)
                        (st eval-statep)
                        (at type-listp)
                        (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-place expr ext use env st fuel))
        (new-at
         (place-alloc-types expr typing tenv typings ext use env st at fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-expression-typing-p expr typing tenv))
              (and (place-result-p outcome
                                   new-st
                                   (adjusted-typing->type typing)
                                   tenv
                                   new-at
                                   (eval-env->declarations env))
                   (implies (place-outcome-case outcome :place)
                            (not (adjusted-typing->diverges typing))))))))

(local
 (define expression-list-claim-p ((exprs rust$::expression-listp)
                                  (parts adjusted-typing-listp)
                                  (types type-listp)
                                  (tenv typing-envp)
                                  (typings adjusted-typing-listp)
                                  (ext extension-optionp)
                                  (env eval-envp)
                                  (st eval-statep)
                                  (at type-listp)
                                  (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-expression-list exprs ext env st fuel))
        (new-at (expression-list-alloc-types exprs
                                             parts
                                             types
                                             tenv
                                             typings
                                             ext
                                             env
                                             st
                                             at
                                             fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-expression-list-typing-p exprs parts types tenv))
              (and (expression-list-result-p outcome
                                             new-st
                                             types
                                             tenv
                                             new-at
                                             (typing-env->sigs
                                              (eval-env->declarations env)))
                   (implies (expression-list-outcome-case outcome :values)
                            (not (adjusted-typing-list-any-no-value-p
                                  parts))))))))

(local
 (define struct-expr-field-list-claim-p
   ((exprs rust$::struct-expr-field-listp)
    (parts adjusted-typing-listp)
    (fields fieldsp)
    (tenv typing-envp)
    (typings adjusted-typing-listp)
    (ext extension-optionp)
    (env eval-envp)
    (st eval-statep)
    (at type-listp)
    (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st)
         (interpret-struct-expr-field-list exprs ext env st fuel))
        (new-at (struct-expr-field-list-alloc-types exprs
                                                    parts
                                                    fields
                                                    tenv
                                                    typings
                                                    ext
                                                    env
                                                    st
                                                    at
                                                    fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-struct-expr-field-list-typing-p exprs
                                                             parts
                                                             fields
                                                             tenv))
              (and (struct-expr-field-list-result-p outcome
                                                    new-st
                                                    exprs
                                                    fields
                                                    tenv
                                                    new-at
                                                    (typing-env->sigs
                                                     (eval-env->declarations
                                                      env)))
                   (implies (expression-list-outcome-case outcome :values)
                            (not (adjusted-typing-list-any-no-value-p
                                  parts))))))))

(local
 (define condition-claim-p ((conditions rust$::conditionsp)
                            (typing adjusted-typingp)
                            (tenv typing-envp)
                            (typings adjusted-typing-listp)
                            (scope natp)
                            (env eval-envp)
                            (st eval-statep)
                            (at type-listp)
                            (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-condition conditions
                                                  scope
                                                  env
                                                  st
                                                  fuel))
        (new-at (condition-alloc-types conditions
                                       typing
                                       tenv
                                       typings
                                       scope
                                       env
                                       st
                                       at
                                       fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-conditions-typing-p conditions typing tenv))
              (and (condition-result-p outcome
                                       new-st
                                       (adjusted-conditions-env
                                        conditions
                                        (adjusted-typing->type typing)
                                        tenv)
                                       tenv
                                       new-at
                                       (typing-env->sigs
                                        (eval-env->declarations env)))
                   (implies (not (condition-outcome-case outcome :stop))
                            (not (adjusted-typing-no-value-p typing))))))))

(local
 (define match-candidate-list-claim-p ((candidates match-candidate-listp)
                                       (arms rust$::match-arm-listp)
                                       (parts adjusted-typing-listp)
                                       (scrutinee-type typep)
                                       (type typep)
                                       (tenv typing-envp)
                                       (typings adjusted-typing-listp)
                                       (ext extension-optionp)
                                       (env eval-envp)
                                       (st eval-statep)
                                       (at type-listp)
                                       (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st)
         (interpret-match-candidate-list candidates ext env st fuel))
        (new-at (match-candidate-list-alloc-types candidates
                                                  arms
                                                  parts
                                                  scrutinee-type
                                                  type
                                                  tenv
                                                  typings
                                                  ext
                                                  env
                                                  st
                                                  at
                                                  fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-match-arm-list-typing-p arms
                                                     parts
                                                     scrutinee-type
                                                     type
                                                     tenv)
                   (match-candidate-list-of-types-p candidates
                                                    arms
                                                    scrutinee-type
                                                    at
                                                    tenv)
                   (match-candidate-list-some-unguarded-p candidates))
              (and (expression-result-p outcome
                                        new-st
                                        type
                                        tenv
                                        new-at
                                        (typing-env->sigs
                                         (eval-env->declarations env)))
                   (implies (expression-outcome-case outcome :value)
                            (not (adjusted-typing-list-all-no-value-p
                                  parts))))))))

; Here the environments have the locals of the arm,
; unless making them stopped.

(local
 (define match-body-claim-p ((stop? stop-optionp)
                             (body rust$::expressionp)
                             (typing adjusted-typingp)
                             (tenv typing-envp)
                             (typings adjusted-typing-listp)
                             (ext extension-optionp)
                             (env eval-envp)
                             (st eval-statep)
                             (at type-listp)
                             (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st)
         (interpret-match-body stop? body ext env st fuel))
        (new-at (match-body-alloc-types stop?
                                        body
                                        typing
                                        tenv
                                        typings
                                        ext
                                        env
                                        st
                                        at
                                        fuel)))
     (implies (and (if (stop-option-fix stop?)
                       (stop-ends-run-p stop?)
                     (run-typed-p tenv typings env st at))
                   (adjusted-expression-typing-p body typing tenv))
              (and (expression-result-p outcome
                                        new-st
                                        (adjusted-typing->type typing)
                                        tenv
                                        new-at
                                        (typing-env->sigs
                                         (eval-env->declarations env)))
                   (implies (expression-outcome-case outcome :value)
                            (not (adjusted-typing->diverges typing))))))))

(local
 (define infinite-loop-claim-p ((label rust$::lifetime-optionp)
                                (block rust$::block-expressionp)
                                (typing adjusted-typingp)
                                (type typep)
                                (tenv typing-envp)
                                (typings adjusted-typing-listp)
                                (env eval-envp)
                                (st eval-statep)
                                (at type-listp)
                                (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-infinite-loop label block env st fuel))
        (new-at (infinite-loop-alloc-types label
                                           block
                                           typing
                                           type
                                           tenv
                                           typings
                                           env
                                           st
                                           at
                                           fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-block-typing-p
                    block
                    typing
                    (env-enter-breakable (label-name label)
                                         (label-kind-loop)
                                         type
                                         tenv)))
              (expression-result-p outcome
                                   new-st
                                   type
                                   tenv
                                   new-at
                                   (typing-env->sigs
                                    (eval-env->declarations env)))))))

(local
 (define predicate-loop-claim-p ((label rust$::lifetime-optionp)
                                 (conditions rust$::conditionsp)
                                 (typing0 adjusted-typingp)
                                 (block rust$::block-expressionp)
                                 (typing1 adjusted-typingp)
                                 (tenv typing-envp)
                                 (typings adjusted-typing-listp)
                                 (env eval-envp)
                                 (st eval-statep)
                                 (at type-listp)
                                 (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st)
         (interpret-predicate-loop label conditions block env st fuel))
        (new-at (predicate-loop-alloc-types label
                                            conditions
                                            typing0
                                            block
                                            typing1
                                            tenv
                                            typings
                                            env
                                            st
                                            at
                                            fuel))
        (env1 (env-enter-breakable (label-name label)
                                   (label-kind-while)
                                   (type-unit)
                                   tenv)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-conditions-typing-p conditions typing0 env1)
                   (adjusted-block-typing-p
                    block
                    typing1
                    (adjusted-conditions-env conditions
                                             (adjusted-typing->type typing0)
                                             env1)))
              (expression-result-p outcome
                                   new-st
                                   (type-unit)
                                   tenv
                                   new-at
                                   (typing-env->sigs
                                    (eval-env->declarations env)))))))

(local
 (define block-claim-p ((block rust$::block-expressionp)
                        (typing adjusted-typingp)
                        (tenv typing-envp)
                        (typings adjusted-typing-listp)
                        (ext extension-optionp)
                        (env eval-envp)
                        (st eval-statep)
                        (at type-listp)
                        (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-block block ext env st fuel))
        (new-at
         (block-alloc-types block typing tenv typings ext env st at fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-block-typing-p block typing tenv))
              (and (expression-result-p outcome
                                        new-st
                                        (adjusted-typing->type typing)
                                        tenv
                                        new-at
                                        (typing-env->sigs
                                         (eval-env->declarations env)))
                   (implies (expression-outcome-case outcome :value)
                            (not (adjusted-typing->diverges typing))))))))

(local
 (define statement-list-claim-p ((stmts rust$::statement-listp)
                                 (parts adjusted-typing-listp)
                                 (tenv typing-envp)
                                 (typings adjusted-typing-listp)
                                 (scope natp)
                                 (env eval-envp)
                                 (st eval-statep)
                                 (at type-listp)
                                 (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-statement-list stmts
                                                       scope
                                                       env
                                                       st
                                                       fuel))
        (new-at (statement-list-alloc-types stmts
                                            parts
                                            tenv
                                            typings
                                            scope
                                            env
                                            st
                                            at
                                            fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-statement-list-typing-p stmts parts tenv))
              (and (statement-result-p outcome
                                       new-st
                                       (statement-list-env stmts tenv)
                                       tenv
                                       new-at
                                       (typing-env->sigs
                                        (eval-env->declarations env)))
                   (implies (statement-outcome-case outcome :locals)
                            (not (adjusted-typing-list-any-no-value-p
                                  parts))))))))

(local
 (define statement-claim-p ((stmt rust$::statementp)
                            (typing adjusted-typingp)
                            (tenv typing-envp)
                            (typings adjusted-typing-listp)
                            (scope natp)
                            (env eval-envp)
                            (st eval-statep)
                            (at type-listp)
                            (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((mv outcome new-st) (interpret-statement stmt scope env st fuel))
        (new-at (statement-alloc-types stmt
                                       typing
                                       tenv
                                       typings
                                       scope
                                       env
                                       st
                                       at
                                       fuel)))
     (implies (and (run-typed-p tenv typings env st at)
                   (adjusted-statement-typing-p stmt typing tenv))
              (and (statement-result-p outcome
                                       new-st
                                       (statement-list-env (list stmt) tenv)
                                       tenv
                                       new-at
                                       (typing-env->sigs
                                        (eval-env->declarations env)))
                   (implies (statement-outcome-case outcome :locals)
                            (not (adjusted-typing-no-value-p typing))))))))

; A call has a value of the return type, or stops in a way
; that does not depend on where the call is.

(local
 (define function-claim-p ((item rust$::itemp)
                           (vals val-listp)
                           (typing adjusted-typingp)
                           (typings adjusted-typing-listp)
                           (env eval-envp)
                           (st eval-statep)
                           (at type-listp)
                           (fuel natp))
   :returns (yes/no booleanp)
   :hooks nil
   :verify-guards nil
   (b* (((eval-env env) env)
        (sigs (typing-env->sigs env.declarations))
        ((mv outcome new-st) (interpret-function item vals env st fuel))
        (new-at
         (function-alloc-types item vals typing typings env st at fuel)))
     (implies (and (program-typed-p typings env.items env.declarations)
                   (rust$::item-case item :function)
                   (adjusted-function-typing-p item typing env.declarations)
                   (val-list-of-types-p vals
                                        (function-param-list-types
                                         (rust$::function->parameters item)
                                         (typing-env->structs env.declarations)
                                         (typing-env->enums env.declarations))
                                        at
                                        sigs)
                   (eval-state-of-types-p st at sigs))
              (expression-outcome-case
               outcome
               :value (and (val-of-type-p outcome.value
                                          (function-return-type
                                           item
                                           env.declarations)
                                          new-at
                                          sigs)
                           (eval-state-of-types-p new-st new-at sigs))
               :stop (and (stop-of-run-p outcome.stop)
                          (or (stop-ends-run-p outcome.stop)
                              (eval-state-of-types-p new-st
                                                     new-at
                                                     sigs))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Evaluation only adds allocations.

(defrulel alloc-types-extend-p-of-new-allocations
  (implies (alloc-types-extend-p at old)
           (and (alloc-types-extend-p (alloc-types-add type at) old)
                (alloc-types-extend-p (bindings-alloc-types way locals at) old)
                (alloc-types-extend-p (statement-pattern-alloc-types
                                       no-top-alt
                                       type
                                       place
                                       st
                                       at
                                       declarations)
                                      old)
                (alloc-types-extend-p (condition-pattern-alloc-types
                                       pattern
                                       type
                                       place
                                       st
                                       at
                                       declarations)
                                      old)
                (alloc-types-extend-p (parameters-alloc-types params
                                                              types
                                                              vals
                                                              scope
                                                              map
                                                              st
                                                              at
                                                              declarations)
                                      old))))

(local
 (defthm-run-alloc-types-flag
   (defthm alloc-types-extend-p-of-expression-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (expression-alloc-types expr
                                       typing
                                       tenv
                                       typings
                                       ext
                                       env
                                       st
                                       at
                                       fuel)
               old))
     :flag expression-alloc-types)
   (defthm alloc-types-extend-p-of-expression-list-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (expression-list-alloc-types exprs
                                            parts
                                            types
                                            tenv
                                            typings
                                            ext
                                            env
                                            st
                                            at
                                            fuel)
               old))
     :flag expression-list-alloc-types)
   (defthm alloc-types-extend-p-of-struct-expr-field-list-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (struct-expr-field-list-alloc-types exprs
                                                   parts
                                                   fields
                                                   tenv
                                                   typings
                                                   ext
                                                   env
                                                   st
                                                   at
                                                   fuel)
               old))
     :flag struct-expr-field-list-alloc-types)
   (defthm alloc-types-extend-p-of-place-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (place-alloc-types expr
                                  typing
                                  tenv
                                  typings
                                  ext
                                  use
                                  env
                                  st
                                  at
                                  fuel)
               old))
     :flag place-alloc-types)
   (defthm alloc-types-extend-p-of-condition-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (condition-alloc-types conditions
                                      typing
                                      tenv
                                      typings
                                      scope
                                      env
                                      st
                                      at
                                      fuel)
               old))
     :flag condition-alloc-types)
   (defthm alloc-types-extend-p-of-match-candidate-list-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (match-candidate-list-alloc-types candidates
                                                 arms
                                                 parts
                                                 scrutinee-type
                                                 type
                                                 tenv
                                                 typings
                                                 ext
                                                 env
                                                 st
                                                 at
                                                 fuel)
               old))
     :flag match-candidate-list-alloc-types)
   (defthm alloc-types-extend-p-of-match-body-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (match-body-alloc-types stop?
                                       body
                                       typing
                                       tenv
                                       typings
                                       ext
                                       env
                                       st
                                       at
                                       fuel)
               old))
     :flag match-body-alloc-types)
   (defthm alloc-types-extend-p-of-infinite-loop-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (infinite-loop-alloc-types label
                                          block
                                          typing
                                          type
                                          tenv
                                          typings
                                          env
                                          st
                                          at
                                          fuel)
               old))
     :flag infinite-loop-alloc-types)
   (defthm alloc-types-extend-p-of-predicate-loop-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (predicate-loop-alloc-types label
                                           conditions
                                           typing0
                                           block
                                           typing1
                                           tenv
                                           typings
                                           env
                                           st
                                           at
                                           fuel)
               old))
     :flag predicate-loop-alloc-types)
   (defthm alloc-types-extend-p-of-block-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (block-alloc-types block typing tenv typings ext env st at fuel)
               old))
     :flag block-alloc-types)
   (defthm alloc-types-extend-p-of-statement-list-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (statement-list-alloc-types stmts
                                           parts
                                           tenv
                                           typings
                                           scope
                                           env
                                           st
                                           at
                                           fuel)
               old))
     :flag statement-list-alloc-types)
   (defthm alloc-types-extend-p-of-statement-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (statement-alloc-types stmt
                                      typing
                                      tenv
                                      typings
                                      scope
                                      env
                                      st
                                      at
                                      fuel)
               old))
     :flag statement-alloc-types)
   (defthm alloc-types-extend-p-of-function-alloc-types
     (implies (alloc-types-extend-p at old)
              (alloc-types-extend-p
               (function-alloc-types item vals typing typings env st at fuel)
               old))
     :flag function-alloc-types)
   :hints (("Goal"
            :expand
            ((expression-alloc-types expr
                                     typing
                                     tenv
                                     typings
                                     ext
                                     env
                                     st
                                     at
                                     fuel)
             (expression-list-alloc-types exprs
                                          parts
                                          types
                                          tenv
                                          typings
                                          ext
                                          env
                                          st
                                          at
                                          fuel)
             (struct-expr-field-list-alloc-types exprs
                                                 parts
                                                 fields
                                                 tenv
                                                 typings
                                                 ext
                                                 env
                                                 st
                                                 at
                                                 fuel)
             (place-alloc-types expr
                                typing
                                tenv
                                typings
                                ext
                                use
                                env
                                st
                                at
                                fuel)
             (condition-alloc-types conditions
                                    typing
                                    tenv
                                    typings
                                    scope
                                    env
                                    st
                                    at
                                    fuel)
             (match-candidate-list-alloc-types candidates
                                               arms
                                               parts
                                               scrutinee-type
                                               type
                                               tenv
                                               typings
                                               ext
                                               env
                                               st
                                               at
                                               fuel)
             (:free (stop?)
                    (match-body-alloc-types stop?
                                            body
                                            typing
                                            tenv
                                            typings
                                            ext
                                            env
                                            st
                                            at
                                            fuel))
             (infinite-loop-alloc-types label
                                        block
                                        typing
                                        type
                                        tenv
                                        typings
                                        env
                                        st
                                        at
                                        fuel)
             (predicate-loop-alloc-types label
                                         conditions
                                         typing0
                                         block
                                         typing1
                                         tenv
                                         typings
                                         env
                                         st
                                         at
                                         fuel)
             (block-alloc-types block typing tenv typings ext env st at fuel)
             (statement-list-alloc-types stmts
                                         parts
                                         tenv
                                         typings
                                         scope
                                         env
                                         st
                                         at
                                         fuel)
             (statement-alloc-types stmt
                                    typing
                                    tenv
                                    typings
                                    scope
                                    env
                                    st
                                    at
                                    fuel)
             (function-alloc-types item
                                   vals
                                   typing
                                   typings
                                   env
                                   st
                                   at
                                   fuel))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The type ! has no values, and no pointer points to a place of it.

(defrulel val-of-type-p-when-never
  (implies (equal (type-kind type) :never)
           (not (val-of-type-p val type alloc-types sigs)))
  :expand (val-of-type-p val type alloc-types sigs))

(defrulel pointer-of-type-p-when-never
  (implies (equal (type-kind type) :never)
           (not (pointer-of-type-p pointer type alloc-types sigs)))
  :enable (pointer-of-type-p type-with-values-p type-inhabited-p))

(defrulel place-pointer-stops-when-never
  (b* (((mv stop? &) (place-pointer place st declarations)))
    (implies (and (place-of-type-p place type alloc-types declarations)
                  (equal (type-kind type) :never)
                  (eval-state-of-types-p st
                                         alloc-types
                                         (typing-env->sigs declarations)))
             stop?))
  :use place-pointer-of-type)

; The coercions that are not written keep values, and places.

(defrulel type-deref-count-under-zero
  (implies (type-deref-chain-has-p from to)
           (equal (equal (type-deref-count from to) 0)
                  (equal (type-fix from) (type-fix to))))
  :expand ((type-deref-count from to)
           (type-deref-chain-has-p from to)))

(defrulel type-erase-mut-of-references
  (implies (and (equal (type-kind type1) :reference)
                (equal (type-kind type2) :reference))
           (equal (equal (type-erase-mut type1) (type-erase-mut type2))
                  (equal (type-erase-mut (type-reference->type type1))
                         (type-erase-mut (type-reference->type type2)))))
  :expand ((type-erase-mut type1)
           (type-erase-mut type2)))

(defrulel implicitly-coercible-p-cases
  (implies (implicitly-coercible-p from to)
           (or (equal (type-kind from) :never)
               (equal (type-erase-mut from) (type-erase-mut to))))
  :rule-classes nil
  :enable (implicitly-coercible-p coercible-p coercion-deref-count))

(defrulel val-of-type-p-when-implicitly-coercible-p
  (implies (and (val-of-type-p val from old sigs)
                (implicitly-coercible-p from to)
                (alloc-types-extend-p alloc-types old))
           (val-of-type-p val to alloc-types sigs))
  :use (implicitly-coercible-p-cases
        (:instance val-of-type-p-when-same-type-erase-mut
                   (type1 from)
                   (type2 to))))

(defrulel type-kind-never-when-implicitly-coercible-p
  (implies (and (implicitly-coercible-p from to)
                (equal (type-kind to) :never))
           (equal (equal (type-kind from) :never)
                  t))
  :use (implicitly-coercible-p-cases
        (:instance type-kind-of-type-erase-mut (type from))
        (:instance type-kind-of-type-erase-mut (type to)))
  :disable type-kind-of-type-erase-mut)

; The unit type and bool.

(defrulel val-of-type-p-when-unit
  (implies (and (equal val (val-unit))
                (equal type (type-unit)))
           (val-of-type-p val type alloc-types sigs))
  :use val-of-type-p-of-val-unit)

(defrulel val-of-type-p-when-bool
  (implies (equal (type-kind type) :bool)
           (equal (val-of-type-p val type alloc-types sigs)
                  (equal (val-kind val) :bool)))
  :expand (val-of-type-p val type alloc-types sigs))

(defrulel val-kind-bool-when-implicitly-coercible-p
  (implies (and (val-of-type-p val from alloc-types sigs)
                (implicitly-coercible-p from (type-bool)))
           (equal (val-kind val) :bool))
  :use (:instance val-of-type-p-when-implicitly-coercible-p
                  (to (type-bool))
                  (old alloc-types)))

(defrulel place-of-type-p-when-implicitly-coercible-p
  (implies (and (implicitly-coercible-p from to)
                (not (equal (type-kind from) :never))
                (place-of-type-p place from alloc-types declarations))
           (place-of-type-p place to alloc-types declarations))
  :use implicitly-coercible-p-cases
  :enable place-of-type-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Environments of typing with other locals or loops.

(defrulel typing-env-parts-of-env-add-locals
  (b* ((new-env (env-add-locals locals env)))
    (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
         (equal (typing-env->structs new-env) (typing-env->structs env))
         (equal (typing-env->enums new-env) (typing-env->enums env))
         (equal (typing-env->return-type new-env)
                (typing-env->return-type env))
         (equal (typing-env->breakables new-env)
                (typing-env->breakables env))))
  :induct (len locals)
  :enable (env-add-locals (:induction len)))

(defrulel typing-env-parts-of-statement-list-env
  (b* ((new-env (statement-list-env stmts env)))
    (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
         (equal (typing-env->structs new-env) (typing-env->structs env))
         (equal (typing-env->enums new-env) (typing-env->enums env))
         (equal (typing-env->return-type new-env)
                (typing-env->return-type env))
         (equal (typing-env->breakables new-env)
                (typing-env->breakables env))))
  :induct (statement-list-env stmts env)
  :enable statement-list-env)

(defrulel typing-env-parts-of-adjusted-conditions-env
  (b* ((new-env (adjusted-conditions-env conditions type env)))
    (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
         (equal (typing-env->structs new-env) (typing-env->structs env))
         (equal (typing-env->enums new-env) (typing-env->enums env))
         (equal (typing-env->return-type new-env)
                (typing-env->return-type env))
         (equal (typing-env->breakables new-env)
                (typing-env->breakables env))))
  :enable adjusted-conditions-env)

(defrulel same-items-p-of-new-envs
  (and (equal (same-items-p (env-add-locals locals env) declarations)
              (same-items-p env declarations))
       (equal (same-items-p (statement-list-env stmts env) declarations)
              (same-items-p env declarations))
       (equal (same-items-p (adjusted-conditions-env conditions type env)
                            declarations)
              (same-items-p env declarations))
       (equal (same-items-p (env-enter-breakable label kind expected env)
                            declarations)
              (same-items-p env declarations)))
  :enable (same-items-p env-enter-breakable))

(defrulel typing-env->locals-of-env-enter-breakable
  (equal (typing-env->locals (env-enter-breakable label kind expected env))
         (typing-env->locals env))
  :enable env-enter-breakable)

(defrulel stop-result-p-of-new-envs
  (and (equal (stop-result-p stop
                             st
                             (env-add-locals locals env)
                             alloc-types
                             sigs)
              (stop-result-p stop st env alloc-types sigs))
       (equal (stop-result-p stop
                             st
                             (statement-list-env stmts env)
                             alloc-types
                             sigs)
              (stop-result-p stop st env alloc-types sigs))
       (equal (stop-result-p stop
                             st
                             (adjusted-conditions-env conditions type env)
                             alloc-types
                             sigs)
              (stop-result-p stop st env alloc-types sigs)))
  :enable (stop-result-p stop-of-types-p))

(defrulel stop-result-p-of-eval-state-exit-scope
  (implies (stop-result-p stop st env alloc-types sigs)
           (stop-result-p stop
                          (eval-state-exit-scope st)
                          env
                          alloc-types
                          sigs))
  :enable stop-result-p)

(defrulel stop-result-p-when-stop-ends-run-p
  (implies (stop-ends-run-p stop)
           (stop-result-p stop st env alloc-types sigs))
  :enable (stop-result-p stop-of-types-p stop-ends-run-p))

;;;;;;;;;;;;;;;;;;;;

; The outcome of a loop after an iteration.

(defrulel expression-result-p-of-new-envs
  (and (equal (expression-result-p outcome
                                   st
                                   type
                                   (env-add-locals locals env)
                                   alloc-types
                                   sigs)
              (expression-result-p outcome st type env alloc-types sigs))
       (equal (expression-result-p outcome
                                   st
                                   type
                                   (statement-list-env stmts env)
                                   alloc-types
                                   sigs)
              (expression-result-p outcome st type env alloc-types sigs))
       (equal (expression-result-p outcome
                                   st
                                   type
                                   (adjusted-conditions-env conditions
                                                            type1
                                                            env)
                                   alloc-types
                                   sigs)
              (expression-result-p outcome st type env alloc-types sigs)))
  :enable expression-result-p)

(defrulel eval-state-of-types-p-when-loop-goes-on
  (implies (and (expression-result-p outcome st type env alloc-types sigs)
                (not (loop-outcome-after label outcome)))
           (eval-state-of-types-p st alloc-types sigs))
  :enable (expression-result-p
           loop-outcome-after
           stop-result-p
           stop-ends-run-p))

(defrulel expression-result-p-of-loop-outcome-after
  (b* ((env1 (env-enter-breakable (label-name label) kind type env))
       (new-outcome (loop-outcome-after label outcome)))
    (implies (and (expression-result-p outcome
                                       st
                                       block-type
                                       env1
                                       alloc-types
                                       sigs)
                  (typep type)
                  (not (equal (label-kind-kind kind) :block))
                  new-outcome)
             (expression-result-p new-outcome st type env alloc-types sigs)))
  :enable (expression-result-p
           loop-outcome-after
           loop-labels
           stop-result-p
           stop-of-types-p
           stop-ends-run-p
           env-enter-breakable)
  :expand ((:free (label breakable breakables)
                  (breakable-list-target label (cons breakable breakables)))))

; The outcome of a labeled block.

(defrulel expression-result-p-of-label-block-outcome
  (b* ((name (rust$::lifetime->name label)))
    (implies (and (expression-result-p outcome
                                       st
                                       block-type
                                       (env-enter-breakable name
                                                            kind
                                                            break-type
                                                            env)
                                       alloc-types
                                       sigs)
                  (equal kind (label-kind-block))
                  (typep break-type)
                  (not (equal name ""))
                  (implicitly-coercible-p block-type type)
                  (or (equal (type-kind break-type) :never)
                      (equal break-type type)))
             (expression-result-p (label-block-outcome label outcome)
                                  st
                                  type
                                  env
                                  alloc-types
                                  sigs)))
  :enable (expression-result-p
           label-block-outcome
           stop-result-p
           stop-of-types-p
           stop-ends-run-p
           env-enter-breakable)
  :expand ((:free (label breakable breakables)
                  (breakable-list-target label (cons breakable breakables)))))

; If its breaks have type !, it has a value only if its block has one.

(defrulel label-block-outcome-without-value
  (b* ((name (rust$::lifetime->name label)))
    (implies (and (expression-result-p outcome
                                       st
                                       block-type
                                       (env-enter-breakable name
                                                            kind
                                                            break-type
                                                            env)
                                       alloc-types
                                       sigs)
                  (equal kind (label-kind-block))
                  (typep break-type)
                  (equal (type-kind break-type) :never)
                  (not (equal name ""))
                  (or (not (equal (expression-outcome-kind outcome) :value))
                      (equal (type-kind block-type) :never)))
             (not (equal (expression-outcome-kind
                          (label-block-outcome label outcome))
                         :value))))
  :enable (expression-result-p
           label-block-outcome
           stop-result-p
           stop-of-types-p
           env-enter-breakable)
  :expand ((:free (label breakable breakables)
                  (breakable-list-target label (cons breakable breakables)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What depends only on the items of an environment.

(defrulel typing-env-items-when-same-items-p
  (implies (same-items-p env declarations)
           (and (equal (typing-env->sigs env)
                       (typing-env->sigs declarations))
                (equal (typing-env->structs env)
                       (typing-env->structs declarations))
                (equal (typing-env->enums env)
                       (typing-env->enums declarations))))
  :enable same-items-p)

(defrulel env-items-when-same-items-p
  (implies (same-items-p env declarations)
           (and (equal (env-function name env)
                       (env-function name declarations))
                (equal (env-struct name env)
                       (env-struct name declarations))
                (equal (env-variant enum variant env)
                       (env-variant enum variant declarations))))
  :enable (env-function env-struct env-variant))

(defrulel path-in-expression-item-when-same-items-p
  (implies (same-items-p env declarations)
           (equal (path-in-expression-item path env)
                  (path-in-expression-item path declarations)))
  :enable path-in-expression-item)

(defrulel call-signature-when-same-items-p
  (implies (same-items-p env declarations)
           (equal (call-signature function env)
                  (call-signature function declarations)))
  :enable call-signature)

(defrulel type-autoderef-field-when-same-items-p
  (implies (same-items-p env declarations)
           (equal (type-autoderef-field type name env)
                  (type-autoderef-field type name declarations)))
  :induct (type-autoderef-field type name env)
  :enable type-autoderef-field)

(defrulel type-autoderef-tuple-index-when-same-items-p
  (implies (same-items-p env declarations)
           (equal (type-autoderef-tuple-index type index env)
                  (type-autoderef-tuple-index type index declarations)))
  :induct (type-autoderef-tuple-index type index env)
  :enable type-autoderef-tuple-index
  :expand (:free (env) (type-autoderef-tuple-index type index env)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals.

(defrulel literal-val-of-equal-type
  (implies (and (equal type (literal-type literal))
                type
                (or (not negative)
                    (equal (type-kind type) :integer)))
           (and (not (mv-nth 0 (literal-val negative literal)))
                (val-of-type-p (mv-nth 1 (literal-val negative literal))
                               type
                               alloc-types
                               sigs))))

(local
 (define typing-without-groups ((expr rust$::expressionp)
                                (typing adjusted-typingp))
   :returns (new-typing adjusted-typingp)
   :measure (rust$::expression-count expr)
   :hooks nil
   (rust$::expression-case
    expr
    :grouped-expression
    (typing-without-groups expr.expression
                           (adjusted-part 0 (adjusted-typing->parts typing)))
    :otherwise (adjusted-typing-fix typing))))

(defrulel literal-type-of-expression-without-groups
  (b* ((sub (expression-without-groups expr)))
    (implies (and (adjusted-expression-typing-p expr typing env)
                  (equal (rust$::expression-kind sub) :literal-expression))
             (and (equal (literal-type
                          (rust$::literal-expression->literal sub))
                         (adjusted-typing->type typing))
                  (not (adjusted-typing->diverges typing)))))
  :induct (typing-without-groups expr typing)
  :enable (typing-without-groups
           expression-without-groups
           adjusted-expression-diverges-p)
  :expand (adjusted-expression-typing-p expr typing env))

(defrulel expression-literal-val-of-type
  (implies (and (expression-literal-val expr)
                (adjusted-expression-typing-p expr typing env))
           (and (val-of-type-p (expression-literal-val expr)
                               (adjusted-typing->type typing)
                               alloc-types
                               sigs)
                (not (adjusted-typing->diverges typing))))
  :induct (typing-without-groups expr typing)
  :enable (typing-without-groups
           expression-literal-val
           adjusted-expression-diverges-p
           adjusted-typing-no-value-p
           negation-type)
  :expand (adjusted-expression-typing-p expr typing env))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions in value contexts.

(defrulel type-option-some->val-when-typep
  (implies (typep type)
           (equal (type-option-some->val type) type))
  :enable type-option-some->val)

(defrulel stop-option-some->val-when-stopp
  (implies (stopp stop)
           (equal (stop-option-some->val stop) stop))
  :enable stop-option-some->val)

(defrulel expression-claim-p-when-literal
  (implies (expression-literal-val expr)
           (expression-claim-p expr typing tenv typings ext env st at fuel))
  :enable (expression-claim-p expression-result-p run-typed-p)
  :expand ((interpret-expression expr ext env st fuel)
           (expression-alloc-types expr
                                   typing
                                   tenv
                                   typings
                                   ext
                                   env
                                   st
                                   at
                                   fuel)))

(defrulel expression-claim-p-when-local-place
  (implies (and (not (expression-literal-val expr))
                (expression-local-place-p expr (eval-env->locals env))
                (place-claim-p expr
                               typing
                               tenv
                               typings
                               ext
                               (place-use-other)
                               env
                               st
                               at
                               fuel))
           (expression-claim-p expr typing tenv typings ext env st at fuel))
  :enable (expression-claim-p
           place-claim-p
           expression-result-p
           place-result-p
           expression-outcome-of)
  :expand ((interpret-expression expr ext env st fuel)
           (expression-alloc-types expr
                                   typing
                                   tenv
                                   typings
                                   ext
                                   env
                                   st
                                   at
                                   fuel)))

; The lemma for a kind of expressions in a value context,
; from the claims of the parts. If it is closed,
; the lemma uses that the result is typed, and not what this means.
; The lemma is local. The macro is not, since its calls are events of the book.

(defmacro def-evaluation-claim (kind
                                &key claims enable disable expand use closed)
  `(defrulel ,(acl2::packn-pos (list 'expression-claim-p-when-
                                     (symbol-name kind))
                               'expression-claim-p)
     (implies (and (equal (rust$::expression-kind expr) ,kind)
                   (not (expression-literal-val expr))
                   (not (expression-local-place-p expr (eval-env->locals env)))
                   ,@claims)
              (expression-claim-p expr typing tenv typings ext env st at fuel))
     :enable (expression-claim-p
              ,@(and (not closed) '(expression-result-p))
              run-typed-p
              adjusted-expression-diverges-p
              adjusted-typing-no-value-p
              ,@enable)
     :expand ((interpret-expression expr ext env st fuel)
              (expression-alloc-types expr
                                      typing
                                      tenv
                                      typings
                                      ext
                                      env
                                      st
                                      at
                                      fuel)
              (adjusted-expression-typing-p expr typing tenv)
              ,@expand)
     ,@(and disable `(:disable ,disable))
     ,@(and use `(:use ,use))))

; The claim of an expression that is evaluated first,
; and that of one after another expression.

(local
 (defmacro first-operand-claim (accessor index &key ext)
   `(expression-claim-p (,accessor expr)
                        (adjusted-part ,index (adjusted-typing->parts typing))
                        tenv
                        typings
                        ,ext
                        env
                        st
                        at
                        fuel)))

(local
 (defmacro second-operand-claim (accessor1 index1 accessor2 index2)
   `(b* ((operand1 (,accessor1 expr))
         (typing1
          (adjusted-part ,index1 (adjusted-typing->parts typing)))
         ((mv outcome st1) (interpret-expression operand1 nil env st fuel))
         (at1 (expression-alloc-types operand1
                                      typing1
                                      tenv
                                      typings
                                      nil
                                      env
                                      st
                                      at
                                      fuel)))
      (implies (equal (expression-outcome-kind outcome) :value)
               (expression-claim-p (,accessor2 expr)
                                   (adjusted-part ,index2
                                                  (adjusted-typing->parts
                                                   typing))
                                   tenv
                                   typings
                                   nil
                                   env
                                   st1
                                   at1
                                   fuel)))))

(def-evaluation-claim :grouped-expression
  :claims ((first-operand-claim rust$::grouped-expression->expression
                                0
                                :ext ext)))

(defrulel eval-negation-of-equal-type
  (b* (((mv stop? val) (eval-negation op operand checks)))
    (implies (and (val-of-type-p operand operand-type alloc-types sigs)
                  (equal type (negation-type op operand-type))
                  type
                  (not stop?))
             (val-of-type-p val type alloc-types sigs))))

(def-evaluation-claim :negation-expression
  :claims ((first-operand-claim rust$::negation-expression->expression 0))
  :enable (expression-outcome-of))

(defrulel cast-outcome-of-equal-type
  (b* ((outcome (cast-outcome val stype declarations)))
    (implies (and (val-of-type-p val from alloc-types sigs)
                  (equal type
                         (denoted-type stype
                                       (typing-env->structs declarations)
                                       (typing-env->enums declarations)))
                  (typep type)
                  (cast-allowed-p from type)
                  (or (not (equal (type-kind from) :reference))
                      (implicitly-coercible-p from type)))
             (and (equal (expression-outcome-kind outcome) :value)
                  (val-of-type-p (expression-outcome-value->value outcome)
                                 type
                                 alloc-types
                                 sigs))))
  :use (:instance implicitly-coercible-p-cases (to type)))

(def-evaluation-claim :type-cast-expression
  :claims ((first-operand-claim rust$::type-cast-expression->expression
                                0
                                :ext (extension-of-part ext))))

; The right operand is evaluated after the left one.

(defrulel eval-arithmetic-or-logical-of-operands
  (b* (((mv stop? val) (eval-arithmetic-or-logical op left right checks))
       (type? (arithmetic-or-logical-type op left-type right-type)))
    (implies (and (val-of-type-p left left-type old sigs)
                  (val-of-type-p right right-type alloc-types sigs)
                  (alloc-types-extend-p alloc-types old)
                  type?)
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (and (not stop?)
                                (equal type type?))
                           (val-of-type-p val type alloc-types sigs)))))
  :use eval-arithmetic-or-logical-of-type)

(defrulel eval-comparison-of-operands
  (b* (((mv stop? val) (eval-comparison op left right)))
    (implies (and (val-of-type-p left left-type old sigs)
                  (val-of-type-p right right-type alloc-types sigs)
                  (alloc-types-extend-p alloc-types old)
                  (comparison-operands-p left-type right-type))
             (and (not stop?)
                  (equal (val-kind val) :bool))))
  :use eval-comparison-of-type)

(def-evaluation-claim :arithmetic-or-logical-expression
  :claims
  ((first-operand-claim rust$::arithmetic-or-logical-expression->left 0)
   (second-operand-claim rust$::arithmetic-or-logical-expression->left
                         0
                         rust$::arithmetic-or-logical-expression->right
                         1))
  :enable (expression-outcome-of))

(def-evaluation-claim :comparison-expression
  :claims
  ((first-operand-claim rust$::comparison-expression->left 0)
   (second-operand-claim rust$::comparison-expression->left
                         0
                         rust$::comparison-expression->right
                         1))
  :enable (expression-outcome-of))

; The operands of && and || are evaluated in their own scopes.

(def-evaluation-claim :lazy-boolean-expression
  :claims
  ((b* ((op (rust$::lazy-boolean-expression->operator expr))
        (left (rust$::lazy-boolean-expression->left expr))
        (right (rust$::lazy-boolean-expression->right expr))
        (parts (adjusted-typing->parts typing))
        (typing0 (adjusted-part 0 parts))
        (typing1 (adjusted-part 1 parts))
        ((mv scope0 st0) (eval-state-enter-scope st))
        (env0 (change-eval-env env :scope scope0))
        ((mv outcome st1) (interpret-expression left nil env0 st0 fuel))
        (val (expression-outcome-value->value outcome))
        (at1
         (expression-alloc-types left
                                 typing0
                                 tenv
                                 typings
                                 nil
                                 env0
                                 st0
                                 at
                                 fuel))
        ((mv scope2 st2) (eval-state-enter-scope (eval-state-exit-scope st1)))
        (env2 (change-eval-env env :scope scope2)))
     (and (expression-claim-p left typing0 tenv typings nil env0 st0 at fuel)
          (implies (and (equal (expression-outcome-kind outcome) :value)
                        (equal (val-kind val) :bool)
                        (not (rust$::lazy-boolean-operator-case
                              op
                              :or (val-bool->value val)
                              :and (not (val-bool->value val)))))
                   (expression-claim-p right
                                       typing1
                                       tenv
                                       typings
                                       nil
                                       env2
                                       st2
                                       at1
                                       fuel))))))

; An assignment evaluates its right side first.

(local
 (defmacro assignment-claims (left right)
   `(b* ((right (,right expr))
         (parts (adjusted-typing->parts typing))
         (typing0 (adjusted-part 0 parts))
         (typing1 (adjusted-part 1 parts))
         ((mv outcome st1) (interpret-expression right nil env st fuel))
         (at1 (expression-alloc-types right
                                      typing1
                                      tenv
                                      typings
                                      nil
                                      env
                                      st
                                      at
                                      fuel)))
      (and (expression-claim-p right typing1 tenv typings nil env st at fuel)
           (implies (equal (expression-outcome-kind outcome) :value)
                    (place-claim-p (,left expr)
                                   typing0
                                   tenv
                                   typings
                                   nil
                                   (place-use-other)
                                   env
                                   st1
                                   at1
                                   fuel))))))

(defrulel place-compound-assign-of-operands
  (b* (((mv stop? new-st)
        (place-compound-assign place op right checks st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (place-of-type-p place type alloc-types declarations)
                  (val-of-type-p right right-type old sigs)
                  (alloc-types-extend-p alloc-types old)
                  (arithmetic-or-logical-type op type right-type)
                  (eval-state-of-types-p st alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (eval-state-of-types-p new-st alloc-types sigs))))
  :use place-compound-assign-of-type)

(def-evaluation-claim :assignment-expression
  :claims ((assignment-claims rust$::assignment-expression->left
                              rust$::assignment-expression->right))
  :enable (place-claim-p place-result-p expression-outcome-of))

(defrulel arithmetic-or-logical-type-when-never
  (implies (equal (type-kind left) :never)
           (not (arithmetic-or-logical-type op left right)))
  :enable arithmetic-or-logical-type)

(def-evaluation-claim :compound-assignment-expression
  :claims ((assignment-claims rust$::compound-assignment-expression->left
                              rust$::compound-assignment-expression->right))
  :enable (place-claim-p place-result-p expression-outcome-of))

(def-evaluation-claim :break-expression
  :claims
  ((implies (rust$::break-expression->expression expr)
            (expression-claim-p (rust$::expression-option-some->val
                                 (rust$::break-expression->expression expr))
                                (adjusted-part 0
                                               (adjusted-typing->parts typing))
                                tenv
                                typings
                                nil
                                env
                                st
                                at
                                fuel)))
  :enable (stop-result-p stop-of-types-p))

(def-evaluation-claim :continue-expression
  :enable (stop-result-p stop-of-types-p))

(def-evaluation-claim :return-expression
  :claims
  ((implies (rust$::return-expression->expression expr)
            (expression-claim-p (rust$::expression-option-some->val
                                 (rust$::return-expression->expression expr))
                                (adjusted-part 0
                                               (adjusted-typing->parts typing))
                                tenv
                                typings
                                nil
                                env
                                st
                                at
                                fuel)))
  :enable (stop-result-p stop-of-types-p))

(def-evaluation-claim :block-expression
  :claims ((block-claim-p (rust$::expression-block-expression->block expr)
                          (adjusted-part 0 (adjusted-typing->parts typing))
                          tenv
                          typings
                          ext
                          env
                          st
                          at
                          fuel))
  :enable (block-claim-p))

(def-evaluation-claim :label-block-expression
  :claims ((block-claim-p (rust$::label-block-expression->block expr)
                          (adjusted-part 0 (adjusted-typing->parts typing))
                          (env-enter-breakable
                           (rust$::lifetime->name
                            (rust$::label-block-expression->label expr))
                           (label-kind-block)
                           (if (adjusted-typing->diverges typing)
                               (type-never)
                             (adjusted-typing->type typing))
                           tenv)
                          typings
                          ext
                          env
                          st
                          at
                          fuel))
  :enable (block-claim-p)
  :closed t)

(def-evaluation-claim :infinite-loop-expression
  :claims
  ((infinite-loop-claim-p (rust$::infinite-loop-expression->label expr)
                          (rust$::infinite-loop-expression->block expr)
                          (adjusted-part 0 (adjusted-typing->parts typing))
                          (adjusted-typing->type typing)
                          tenv
                          typings
                          env
                          st
                          at
                          fuel))
  :enable (infinite-loop-claim-p)
  :closed t)

(def-evaluation-claim :predicate-loop-expression
  :claims
  ((predicate-loop-claim-p (rust$::predicate-loop-expression->label expr)
                           (rust$::predicate-loop-expression->conditions expr)
                           (adjusted-part 0 (adjusted-typing->parts typing))
                           (rust$::predicate-loop-expression->block expr)
                           (adjusted-part 1 (adjusted-typing->parts typing))
                           tenv
                           typings
                           env
                           st
                           at
                           fuel))
  :enable (predicate-loop-claim-p)
  :closed t)

; A path that is not a local is a unit struct or a variant without fields.

(defrulel path-item-when-not-local
  (b* ((path (rust$::expression-path-expression->path expr))
       (type? (path-expression-value-type path env))
       ((mv okp path1) (expression-path expr))
       ((mv found type fields) (path-in-expression-item path1 declarations)))
    (implies (and (equal (rust$::expression-kind expr) :path-expression)
                  type?
                  (same-items-p env declarations)
                  (local-map-of-types-p map
                                        (typing-env->locals env)
                                        alloc-types
                                        sigs)
                  (not (expression-local-place-p expr map)))
             (and okp
                  found
                  (equal (fields-kind fields) :unit)
                  (equal type type?))))
  :rule-classes nil
  :use (:instance local-of-type-p-when-local-map-of-types-p
                  (name (path-local-name
                         (rust$::expression-path-expression->path expr)))
                  (locals (typing-env->locals env)))
  :enable (path-expression-value-type
           path-in-expression-item
           expression-path
           expression-local-place-p
           path-local-name
           local-of-type-p))

(defrulel constructor-outcome-is-value
  (b* (((mv found & fields) (path-in-expression-item path declarations)))
    (implies (and found
                  (equal (len vals) (len (fields-types fields))))
             (equal (expression-outcome-kind
                     (constructor-outcome path vals declarations))
                    :value)))
  :enable (constructor-outcome path-in-expression-item))

(defrulel constructor-outcome-of-equal-type
  (b* ((outcome (constructor-outcome path vals declarations))
       ((mv found type1 fields) (path-in-expression-item path declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and found
                  (equal type type1)
                  (val-list-of-types-p vals
                                       (fields-types fields)
                                       alloc-types
                                       sigs))
             (val-of-type-p (expression-outcome-value->value outcome)
                            type
                            alloc-types
                            sigs))))

(defrulel fields-types-when-unit
  (implies (equal (fields-kind fields) :unit)
           (equal (fields-types fields) nil))
  :enable fields-types)

(defrulel val-list-of-types-p-of-no-values
  (val-list-of-types-p nil nil alloc-types sigs)
  :enable val-list-of-types-p)

(def-evaluation-claim :path-expression
  :use (:instance path-item-when-not-local
                  (env tenv)
                  (declarations (eval-env->declarations env))
                  (map (eval-env->locals env))
                  (alloc-types at)
                  (sigs (typing-env->sigs (eval-env->declarations env)))))

; A borrow makes a pointer to the place of its operand.
; That of a borrow with && is the value of an allocation of its own.

(defrulel val-of-type-p-of-val-pointer-when-reference
  (implies (equal (type-kind type) :reference)
           (equal (val-of-type-p (val-pointer pointer) type alloc-types sigs)
                  (pointer-of-type-p pointer
                                     (type-reference->type type)
                                     alloc-types
                                     sigs)))
  :expand (val-of-type-p (val-pointer pointer) type alloc-types sigs))

(defrulel pointer-of-type-p-of-new-allocation
  (b* (((mv allocation &) (eval-state-allocate val scope st)))
    (implies (and (val-of-type-p val new-type alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (equal type (type-fix new-type)))
             (pointer-of-type-p (pointer allocation nil)
                                type
                                (alloc-types-add new-type alloc-types)
                                sigs)))
  :use ((:instance eval-state-allocate-of-type (type new-type))
        (:instance pointer-of-type-p-of-allocation
                   (allocation (len alloc-types))
                   (mem (eval-state->memory
                         (mv-nth 1 (eval-state-allocate val scope st))))
                   (alloc-types (alloc-types-add new-type alloc-types))))
  :enable eval-state-of-types-p)

(def-evaluation-claim :borrow-expression
  :claims
  ((b* ((operand (rust$::borrow-expression->expression expr))
        (and-and (rust$::borrow-expression->and-and expr))
        (outer-ext (extension-of-borrowed ext)))
     (implies (not (rust$::borrow-expression->raw expr))
              (place-claim-p operand
                             (adjusted-part 0 (adjusted-typing->parts typing))
                             tenv
                             typings
                             (if and-and
                                 (extension-of-borrowed outer-ext)
                               outer-ext)
                             (make-place-use-borrow
                              :mut (rust$::borrow-expression->mut expr)
                              :operand operand)
                             env
                             st
                             at
                             fuel))))
  :enable (place-claim-p place-result-p))

; Tuples and arrays.

(defrulel val-of-type-p-of-val-tuple-when-tuple-type
  (implies (equal (type-kind type) :tuple)
           (equal (val-of-type-p (val-tuple vals) type alloc-types sigs)
                  (val-list-of-types-p vals
                                       (type-tuple->elements type)
                                       alloc-types
                                       sigs)))
  :expand (val-of-type-p (val-tuple vals) type alloc-types sigs))

(def-evaluation-claim :tuple-expression
  :claims
  ((expression-list-claim-p (rust$::tuple-expression->elements expr)
                            (adjusted-typing->parts typing)
                            (type-tuple->elements
                             (adjusted-typing->type typing))
                            tenv
                            typings
                            (extension-of-part ext)
                            env
                            st
                            at
                            fuel))
  :enable (expression-list-claim-p expression-list-result-p))

(defrulel val-of-type-p-of-val-array-when-array-type
  (implies (equal (type-kind type) :array)
           (equal (val-of-type-p (val-array vals) type alloc-types sigs)
                  (and (equal (len vals) (type-array->length type))
                       (val-list-of-type-p vals
                                           (type-array->type type)
                                           alloc-types
                                           sigs))))
  :expand (val-of-type-p (val-array vals) type alloc-types sigs))

(defrulel val-of-type-p-when-empty-array
  (implies (and (equal val (val-array nil))
                (equal (type-kind type) :array)
                (equal (type-array->length type) 0))
           (val-of-type-p val type alloc-types sigs))
  :use (:instance val-of-type-p-of-val-array-when-array-type (vals nil))
  :enable val-list-of-type-p)

(local
 (defun both-lists-induct (list1 list2)
   (if (endp list2)
       list1
     (both-lists-induct (cdr list1) (cdr list2)))))

(defrulel val-list-of-type-p-when-copies
  (implies (val-list-of-types-p vals
                                (type-copies exprs type)
                                alloc-types
                                sigs)
           (and (equal (len vals) (len exprs))
                (val-list-of-type-p vals type alloc-types sigs)))
  :rule-classes nil
  :induct (both-lists-induct vals exprs)
  :enable (type-copies val-list-of-types-p val-list-of-type-p))

(defrulel adjusted-typing-list-any-no-value-p-of-one-part
  (implies (equal (len parts) 1)
           (equal (adjusted-typing-list-any-no-value-p parts)
                  (adjusted-typing-no-value-p (adjusted-part 0 parts))))
  :enable (adjusted-typing-list-any-no-value-p adjusted-part)
  :expand (adjusted-typing-list-any-no-value-p (cdr parts)))

(def-evaluation-claim :array-expression
  :claims
  ((b* ((parts (adjusted-typing->parts typing))
        (elem (type-array->type (adjusted-typing->type typing)))
        ((mv listp exprs) (expression-array-elements expr))
        ((mv repeatp repeated &) (expression-array-repeat expr)))
     (if listp
         (expression-list-claim-p exprs
                                  parts
                                  (type-copies exprs elem)
                                  tenv
                                  typings
                                  (extension-of-part ext)
                                  env
                                  st
                                  at
                                  fuel)
       (implies repeatp
                (expression-claim-p repeated
                                    (adjusted-part 0 parts)
                                    tenv
                                    typings
                                    nil
                                    env
                                    st
                                    at
                                    fuel)))))
  :use (:instance val-list-of-type-p-when-copies
                  (exprs (mv-nth 1 (expression-array-elements expr)))
                  (vals (expression-list-outcome-values->values
                         (mv-nth 0
                                 (interpret-expression-list
                                  (mv-nth 1 (expression-array-elements expr))
                                  (extension-of-part ext)
                                  env
                                  st
                                  fuel))))
                  (type (type-array->type (adjusted-typing->type typing)))
                  (alloc-types
                   (b* ((exprs (mv-nth 1 (expression-array-elements expr))))
                     (expression-list-alloc-types
                      exprs
                      (adjusted-typing->parts typing)
                      (type-copies exprs
                                   (type-array->type
                                    (adjusted-typing->type typing)))
                      tenv
                      typings
                      (extension-of-part ext)
                      env
                      st
                      at
                      fuel)))
                  (sigs (typing-env->sigs (eval-env->declarations env))))
  :enable (expression-list-claim-p
           expression-list-result-p
           expression-array-elements
           expression-array-repeat)
  ; An empty array has no elements to evaluate.
  :expand ((:free (types) (adjusted-expression-list-typing-p nil
                                                             nil
                                                             types
                                                             tenv))
           (:free (type) (type-copies nil type))))

; Struct expressions.

(defrulel fields-valid-p-of-enum-variant-list-fields
  (b* (((mv found fields) (enum-variant-list-fields name variants)))
    (implies (and (enum-variant-list-valid-p variants)
                  found)
             (fields-valid-p fields)))
  :induct (enum-variant-list-fields name variants)
  :enable (enum-variant-list-fields enum-variant-list-valid-p))

(defrulel no-duplicate-fields-of-path-item
  (b* (((mv found & fields) (path-in-expression-item path declarations)))
    (implies (and (signatures-fields-valid-p (typing-env->sigs declarations))
                  found)
             (no-duplicatesp-equal (fields-keys fields))))
  :use ((:instance signatures-fields-valid-p-necc
                   (sigs (typing-env->sigs declarations))
                   (name (path-names-name->name
                          (path-in-expression-names path))))
        (:instance signatures-fields-valid-p-necc
                   (sigs (typing-env->sigs declarations))
                   (name (path-names-variant->enum
                          (path-in-expression-names path))))
        (:instance fields-valid-p-of-enum-variant-list-fields
                   (name (path-names-variant->variant
                          (path-in-expression-names path)))
                   (variants (omap::lookup
                              (path-names-variant->enum
                               (path-in-expression-names path))
                              (signatures->enums
                               (typing-env->sigs declarations))))))
  :enable (path-in-expression-item env-struct env-variant fields-valid-p)
  :expand (:free (names sigs) (adts-valid-p names sigs)))

(defrulel struct-expr-field-vals-of-types-p-when-alloc-types-extend-p
  (implies (and (struct-expr-field-vals-of-types-p exprs vals fields old sigs)
                (alloc-types-extend-p alloc-types old))
           (struct-expr-field-vals-of-types-p exprs
                                              vals
                                              fields
                                              alloc-types
                                              sigs))
  :induct (struct-expr-field-vals-of-types-p exprs vals fields old sigs)
  :enable struct-expr-field-vals-of-types-p)

(defrulel struct-outcome-of-equal-type
  (b* ((outcome (struct-outcome path exprs vals base? declarations))
       ((mv found type1 fields) (path-in-expression-item path declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (struct-expr-field-vals-of-types-p exprs
                                                     vals
                                                     fields
                                                     old
                                                     sigs)
                  (alloc-types-extend-p alloc-types old)
                  found
                  (signatures-fields-valid-p sigs)
                  (if base?
                      (and (equal (type-kind type1) :struct)
                           (val-of-type-p base? type1 alloc-types sigs))
                    (subsetp-equal (fields-keys fields)
                                   (struct-expr-field-list-keys exprs))))
             (and (equal (expression-outcome-kind outcome) :value)
                  (implies (equal type type1)
                           (val-of-type-p (expression-outcome-value->value
                                           outcome)
                                          type
                                          alloc-types
                                          sigs)))))
  :use struct-outcome-of-type)

(defrulel place-read-of-coerced-type
  (b* (((mv stop? val) (place-read place st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (place-of-type-p place from alloc-types declarations)
                  (implicitly-coercible-p from to)
                  (eval-state-of-types-p st alloc-types sigs)
                  (not stop?))
             (val-of-type-p val to alloc-types sigs)))
  :use ((:instance place-read-of-type (type from))
        (:instance val-of-type-p-when-implicitly-coercible-p
                   (val (mv-nth 1 (place-read place st declarations)))
                   (old alloc-types)
                   (sigs (typing-env->sigs declarations)))))

(defrulel place-read-gives-val
  (mv-nth 1 (place-read place st declarations))
  :use valp-of-place-read.val
  :disable valp-of-place-read.val)

(defrulel struct-outcome-with-base-of-type
  (b* (((mv stop? base) (place-read place st declarations))
       ((mv found type1 fields) (path-in-expression-item path declarations))
       (sigs (typing-env->sigs declarations))
       (outcome (struct-outcome path exprs vals base declarations)))
    (implies (and (place-of-type-p place from alloc-types declarations)
                  (struct-expr-field-vals-of-types-p exprs
                                                     vals
                                                     fields
                                                     old
                                                     sigs)
                  (alloc-types-extend-p alloc-types old)
                  (eval-state-of-types-p st alloc-types sigs)
                  found
                  (signatures-fields-valid-p sigs)
                  (implicitly-coercible-p from type1)
                  (equal (type-kind type1) :struct)
                  (not stop?))
             (and (equal (expression-outcome-kind outcome) :value)
                  (implies (equal type type1)
                           (val-of-type-p (expression-outcome-value->value
                                           outcome)
                                          type
                                          alloc-types
                                          sigs)))))
  :use (:instance struct-outcome-of-equal-type
                  (base? (mv-nth 1 (place-read place st declarations)))))

(defrulel place-read-stops-when-never
  (implies (and (place-of-type-p place type alloc-types declarations)
                (equal (type-kind type) :never)
                (eval-state-of-types-p st
                                       alloc-types
                                       (typing-env->sigs declarations)))
           (mv-nth 0 (place-read place st declarations)))
  :use place-read-of-type)

(def-evaluation-claim :struct-expr-struct
  :claims
  ((b* ((exprs (rust$::struct-expr-struct->fields expr))
        (base? (rust$::struct-expr-struct->base expr))
        (parts (adjusted-typing->parts typing))
        ((mv & & fields)
         (path-in-expression-item (rust$::struct-expr-struct->path expr) tenv))
        (ext1 (extension-of-part ext))
        ((mv outcome st1)
         (interpret-struct-expr-field-list exprs ext1 env st fuel))
        (at1 (struct-expr-field-list-alloc-types exprs
                                                 (cdr parts)
                                                 fields
                                                 tenv
                                                 typings
                                                 ext1
                                                 env
                                                 st
                                                 at
                                                 fuel)))
     (and (implies (not (rust$::struct-expr-struct->et-cetera expr))
                   (struct-expr-field-list-claim-p exprs
                                                   (cdr parts)
                                                   fields
                                                   tenv
                                                   typings
                                                   ext1
                                                   env
                                                   st
                                                   at
                                                   fuel))
          (implies (and (not (rust$::struct-expr-struct->et-cetera expr))
                        base?
                        (equal (expression-list-outcome-kind outcome) :values))
                   (place-claim-p (rust$::expression-option-some->val base?)
                                  (adjusted-part 0 parts)
                                  tenv
                                  typings
                                  nil
                                  (place-use-other)
                                  env
                                  st1
                                  at1
                                  fuel)))))
  :enable (struct-expr-field-list-claim-p
           struct-expr-field-list-result-p
           place-claim-p
           place-result-p
           program-typed-p))

; An if.

(def-evaluation-claim :if-expression
  :claims
  ((b* ((conditions (rust$::if-expression->conditions expr))
        (block (rust$::if-expression->block expr))
        (else? (rust$::if-expression->else expr))
        (parts (adjusted-typing->parts typing))
        (typing0 (adjusted-part 0 parts))
        ((mv scope st0) (eval-state-enter-scope st))
        (condition-scope (if (temporaries-end-early-p (eval-env->edition env))
                             scope
                           (eval-env->scope env)))
        (env0 (change-eval-env env :scope condition-scope))
        ((mv condition st1)
         (interpret-condition conditions scope env0 st0 fuel))
        (at1 (condition-alloc-types conditions
                                    typing0
                                    tenv
                                    typings
                                    scope
                                    env0
                                    st0
                                    at
                                    fuel))
        ((mv scope2 st2) (eval-state-enter-scope (eval-state-exit-scope st1))))
     (and (condition-claim-p conditions
                             typing0
                             tenv
                             typings
                             scope
                             env0
                             st0
                             at
                             fuel)
          (implies (equal (condition-outcome-kind condition) :holds)
                   (block-claim-p block
                                  (adjusted-part 1 parts)
                                  (adjusted-conditions-env
                                   conditions
                                   (adjusted-typing->type typing0)
                                   tenv)
                                  typings
                                  (extension-of-part ext)
                                  (change-eval-env
                                   env
                                   :locals (condition-outcome-holds->locals
                                            condition)
                                   :scope scope)
                                  st1
                                  at1
                                  fuel))
          (implies (and (equal (condition-outcome-kind condition) :fails)
                        else?)
                   (expression-claim-p (rust$::expression-option-some->val
                                        else?)
                                       (adjusted-part 2 parts)
                                       tenv
                                       typings
                                       (extension-of-part ext)
                                       (change-eval-env env :scope scope2)
                                       st2
                                       at1
                                       fuel)))))
  :enable (condition-claim-p condition-result-p block-claim-p))

; A match.

(defrulel pattern-list-typing-p-of-adjusted-arms
  (implies (adjusted-match-arm-list-typing-p arms
                                             parts
                                             scrutinee-type
                                             type
                                             env)
           (pattern-list-typing-p (match-arm-list-patterns arms)
                                  scrutinee-type
                                  env))
  :induct (both-lists-induct parts arms)
  :enable (match-arm-list-patterns pattern-list-typing-p)
  :expand ((adjusted-match-arm-list-typing-p arms
                                             parts
                                             scrutinee-type
                                             type
                                             env)
           (adjusted-match-arm-typing-p (car arms)
                                        (car parts)
                                        scrutinee-type
                                        type
                                        env)))

(defrulel match-candidates-of-adjusted-arms
  (b* (((mv stop? candidates) (match-candidates arms place st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (place-of-type-p place
                                   scrutinee-type
                                   alloc-types
                                   declarations)
                  (eval-state-of-types-p st alloc-types sigs)
                  (adjusted-match-arm-list-typing-p arms
                                                    parts
                                                    scrutinee-type
                                                    type
                                                    env)
                  (patterns-cover-type-p (match-arm-list-unguarded-patterns
                                          arms)
                                         scrutinee-type
                                         env)
                  (same-items-p env declarations)
                  (signatures-fields-valid-p sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (match-candidate-list-of-types-p candidates
                                                                 arms
                                                                 scrutinee-type
                                                                 alloc-types
                                                                 env)
                                (match-candidate-list-some-unguarded-p
                                 candidates))))))
  :use ((:instance match-candidates-of-type
                   (type scrutinee-type)
                   (valid t))
        (:instance patterns-exhaustive-p-when-same-sigs
                   (patterns (match-arm-list-unguarded-patterns arms))
                   (type scrutinee-type)
                   (valid t)
                   (env1 env)
                   (env2 declarations)))
  :enable (patterns-cover-type-p same-items-p))

(defrulel match-candidates-stop-when-never
  (implies (and (place-of-type-p place type alloc-types declarations)
                (equal (type-kind type) :never)
                (eval-state-of-types-p st
                                       alloc-types
                                       (typing-env->sigs declarations)))
           (mv-nth 0 (match-candidates arms place st declarations)))
  :enable match-candidates)

(def-evaluation-claim :match-expression
  :claims
  ((b* ((scrutinee (rust$::match-expression->scrutinee expr))
        (arms (rust$::match-expression->arms expr))
        (parts (adjusted-typing->parts typing))
        (typing0 (adjusted-part 0 parts))
        (use (make-place-use-match :patterns (match-arm-list-patterns arms)
                                   :scrutinee scrutinee))
        ((mv outcome st1) (interpret-place scrutinee nil use env st fuel))
        (at1 (place-alloc-types scrutinee
                                typing0
                                tenv
                                typings
                                nil
                                use
                                env
                                st
                                at
                                fuel))
        ((mv stop? candidates)
         (match-candidates arms
                           (place-outcome-place->place outcome)
                           st1
                           (eval-env->declarations env))))
     (and (place-claim-p scrutinee
                         typing0
                         tenv
                         typings
                         nil
                         use
                         env
                         st
                         at
                         fuel)
          (implies (and (equal (place-outcome-kind outcome) :place)
                        (not stop?))
                   (match-candidate-list-claim-p candidates
                                                 arms
                                                 (cdr parts)
                                                 (adjusted-typing->type
                                                  typing0)
                                                 (adjusted-typing->type typing)
                                                 tenv
                                                 typings
                                                 (extension-of-part ext)
                                                 env
                                                 st1
                                                 at1
                                                 fuel)))))
  :enable (place-claim-p
           place-result-p
           match-candidate-list-claim-p
           program-typed-p))

; A call of a constructor.

(defrulel constructor-of-call
  (b* (((mv found params type) (call-signature function declarations))
       ((mv okp path) (expression-path function))
       ((mv item-found item-type fields)
        (path-in-expression-item path declarations)))
    (implies (and (equal (callee-kind function declarations) :constructor)
                  found)
             (and okp
                  item-found
                  (equal item-type type)
                  (equal (fields-types fields) params))))
  :enable (callee-kind
           call-signature
           expression-path
           path-in-expression-item
           fields-types))

; A call of a function of the crate.

(defrulel item-list-function-when-signature
  (b* ((sigs (item-list-signatures items structs enums))
       (functions (signatures->functions sigs))
       ((mv found item) (item-list-function name items)))
    (implies (and (not (fty::reserrp sigs))
                  (stringp name)
                  (omap::assoc name functions))
             (and found
                  (equal (rust$::item-kind item) :function)
                  (equal (omap::lookup name functions)
                         (item-function-signature item structs enums))
                  (not (fty::reserrp
                        (item-function-signature item structs enums))))))
  :induct (item-list-function name items)
  :enable (item-list-signatures
           item-list-function
           function-signaturep-when-result-not-error
           omap::lookup))

(defrulel adjusted-block-typing-p-of-adjusted-typing-fix
  (equal (adjusted-block-typing-p block (adjusted-typing-fix typing) env)
         (adjusted-block-typing-p block typing env))
  :expand (:free (typing) (adjusted-block-typing-p block typing env)))

(defrulel adjusted-function-typing-p-of-fixes
  (equal (adjusted-function-typing-p (rust$::item-fix item)
                                     (adjusted-typing-fix typing)
                                     env)
         (adjusted-function-typing-p item typing env))
  :enable adjusted-function-typing-p)

(defrulel adjusted-function-typing-p-of-item-list-function
  (b* (((mv found item) (item-list-function name items)))
    (implies (and (adjusted-item-list-typing-p items typings env)
                  found)
             (adjusted-function-typing-p
              item
              (item-list-function-typing name items typings)
              env)))
  :induct (item-list-function-typing name items typings)
  :enable (item-list-function item-list-function-typing adjusted-part)
  :expand (adjusted-item-list-typing-p items typings env))

(defrulel types-of-item-function-signature
  (b* ((sig (item-function-signature item structs enums)))
    (implies (not (fty::reserrp sig))
             (and (equal (function-signature->parameters sig)
                         (function-param-list-types
                          (rust$::function->parameters item)
                          structs
                          enums))
                  (equal (function-signature->return-type sig)
                         (denoted-return-type
                          (rust$::function->return-type item)
                          structs
                          enums))
                  (not (fty::reserrp
                        (function-param-list-types
                         (rust$::function->parameters item)
                         structs
                         enums)))
                  (not (fty::reserrp
                        (denoted-return-type
                         (rust$::function->return-type item)
                         structs
                         enums))))))
  :enable (item-function-signature type-listp-when-result-not-error))

(defrulel function-of-call
  (b* (((mv found params type) (call-signature function declarations))
       ((mv item-found item) (callee-function function items)))
    (implies (and (program-typed-p typings items declarations)
                  (not (equal (callee-kind function declarations)
                              :constructor))
                  found)
             (and item-found
                  (equal (rust$::item-kind item) :function)
                  (adjusted-function-typing-p item
                                              (callee-typing function
                                                             items
                                                             typings)
                                              declarations)
                  (equal (function-param-list-types
                          (rust$::function->parameters item)
                          (typing-env->structs declarations)
                          (typing-env->enums declarations))
                         params)
                  (equal (function-return-type item declarations)
                         type))))
  :use ((:instance item-list-function-when-signature
                   (name (path-names-name->name
                          (path-in-expression-names
                           (mv-nth 1 (expression-path function)))))
                   (structs (typing-env->structs declarations))
                   (enums (typing-env->enums declarations)))
        (:instance types-of-item-function-signature
                   (item (mv-nth 1 (callee-function function items)))
                   (structs (typing-env->structs declarations))
                   (enums (typing-env->enums declarations))))
  :enable (program-typed-p
           not-reserrp-when-signaturesp
           callee-kind
           call-signature
           callee-function
           callee-typing
           expression-path
           env-function
           function-return-type))

(def-evaluation-claim :call-expression
  :claims
  ((b* ((function (rust$::call-expression->function expr))
        (arguments (rust$::call-expression->arguments expr))
        (parts (adjusted-typing->parts typing))
        ((mv & params &) (call-signature function tenv))
        (constructorp (equal (callee-kind function
                                          (eval-env->declarations env))
                             :constructor))
        (ext1 (if constructorp
                  (extension-of-constructor-argument ext
                                                     (eval-env->version env))
                nil))
        ((mv outcome st1)
         (interpret-expression-list arguments nil env st fuel))
        (at1 (expression-list-alloc-types arguments
                                          parts
                                          params
                                          tenv
                                          typings
                                          nil
                                          env
                                          st
                                          at
                                          fuel))
        ((mv okp &) (expression-path function))
        ((mv found item) (callee-function function (eval-env->items env))))
     (and (implies (if constructorp okp found)
                   (expression-list-claim-p arguments
                                            parts
                                            params
                                            tenv
                                            typings
                                            ext1
                                            env
                                            st
                                            at
                                            fuel))
          (implies (and (not constructorp)
                        found
                        (equal (expression-list-outcome-kind outcome) :values))
                   (function-claim-p item
                                     (expression-list-outcome-values->values
                                      outcome)
                                     (callee-typing function
                                                    (eval-env->items env)
                                                    typings)
                                     typings
                                     env
                                     st1
                                     at1
                                     fuel)))))
  :enable (expression-list-claim-p
           expression-list-result-p
           function-claim-p
           stop-of-run-p
           stop-result-p
           stop-of-types-p
           len-when-val-list-of-types-p))

; An expression of another kind has no parts that are evaluated,
; or the judgment of typing rejects it.

(defrulel literal-val-gives-val
  (mv-nth 1 (literal-val negative literal))
  :use valp-of-literal-val.val
  :disable valp-of-literal-val.val)

(defrulel literal-expression-has-val
  (implies (and (adjusted-expression-typing-p expr typing env)
                (equal (rust$::expression-kind expr) :literal-expression))
           (expression-literal-val expr))
  :enable expression-literal-val
  :expand (adjusted-expression-typing-p expr typing env))

(defrulel expression-claim-p-when-other-kind
  (implies (and (not (member-equal (rust$::expression-kind expr)
                                   '(:grouped-expression
                                     :borrow-expression
                                     :negation-expression
                                     :type-cast-expression
                                     :arithmetic-or-logical-expression
                                     :comparison-expression
                                     :lazy-boolean-expression
                                     :assignment-expression
                                     :compound-assignment-expression
                                     :tuple-expression
                                     :array-expression
                                     :struct-expr-struct
                                     :call-expression
                                     :break-expression
                                     :return-expression
                                     :block-expression
                                     :label-block-expression
                                     :infinite-loop-expression
                                     :predicate-loop-expression
                                     :if-expression
                                     :match-expression)))
                (not (expression-local-place-p expr (eval-env->locals env))))
           (expression-claim-p expr typing tenv typings ext env st at fuel))
  :use (expression-claim-p-when-path-expression
        expression-claim-p-when-continue-expression
        (:instance literal-expression-has-val (env tenv)))
  :enable (expression-claim-p expression-local-place-p)
  :expand (adjusted-expression-typing-p expr typing tenv))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions in place contexts.

; A value in a place context gets an allocation.

(defrulel place-of-type-p-of-new-allocation
  (implies (type-with-values-p type (typing-env->sigs declarations))
           (place-of-type-p (deferred-place (pointer (len alloc-types) nil)
                                            nil)
                            type
                            (alloc-types-add type alloc-types)
                            declarations))
  :enable (pointer-of-type-p pointer-target-type type-at-path))

(defrulel place-claim-p-when-not-local-place
  (implies (and (not (expression-local-place-p expr (eval-env->locals env)))
                (expression-claim-p expr
                                    typing
                                    tenv
                                    typings
                                    ext
                                    env
                                    st
                                    at
                                    fuel))
           (place-claim-p expr typing tenv typings ext use env st at fuel))
  :enable (place-claim-p
           place-result-p
           expression-claim-p
           expression-result-p)
  :expand ((interpret-place expr ext use env st fuel)
           (place-alloc-types expr
                              typing
                              tenv
                              typings
                              ext
                              use
                              env
                              st
                              at
                              fuel)))

; The lemma for a kind of place expressions, from the claims of the parts
; (see def-evaluation-claim).

(defmacro def-place-claim (kind &key claims enable disable expand use)
  `(defrulel ,(acl2::packn-pos (list 'place-claim-p-when-
                                     (symbol-name kind))
                               'place-claim-p)
     (implies (and (equal (rust$::expression-kind expr) ,kind)
                   (expression-local-place-p expr (eval-env->locals env))
                   ,@claims)
              (place-claim-p expr typing tenv typings ext use env st at fuel))
     :enable (place-claim-p
              place-result-p
              run-typed-p
              adjusted-expression-diverges-p
              adjusted-typing-no-value-p
              ,@enable)
     :expand ((interpret-place expr ext use env st fuel)
              (place-alloc-types expr
                                 typing
                                 tenv
                                 typings
                                 ext
                                 use
                                 env
                                 st
                                 at
                                 fuel)
              (adjusted-expression-typing-p expr typing tenv)
              ,@expand)
     ,@(and disable `(:disable ,disable))
     ,@(and use `(:use ,use))))

(local
 (defmacro base-place-claim (accessor &key ext use)
   `(place-claim-p (,accessor expr)
                   (adjusted-part 0 (adjusted-typing->parts typing))
                   tenv
                   typings
                   ,ext
                   ,use
                   env
                   st
                   at
                   fuel)))

(def-place-claim :grouped-expression
  :claims ((base-place-claim rust$::grouped-expression->expression
                             :ext ext
                             :use use)))

(defrulel place-of-type-p-of-dereference-of-equal-type
  (implies (and (place-of-type-p place reference alloc-types declarations)
                (equal step (place-step-dereference))
                (equal (type-kind reference) :reference)
                (equal type (type-reference->type reference)))
           (place-of-type-p (place-extend step place)
                            type
                            alloc-types
                            declarations))
  :use (:instance place-of-type-p-of-dereference (type reference)))

(def-place-claim :dereference-expression
  :claims ((base-place-claim rust$::dereference-expression->expression
                             :ext (extension-of-base ext)
                             :use (place-use-other))))

(defrulel place-of-type-p-of-field-of-equal-type
  (implies (and (place-of-type-p place base alloc-types declarations)
                (not (equal (type-kind base) :reference))
                (equal type (type-autoderef-field base name declarations))
                type)
           (place-of-type-p (place-extend (place-step-named-field name) place)
                            type
                            alloc-types
                            declarations))
  :use (:instance place-of-type-p-of-named-field (type base))
  :expand (type-autoderef-field base name declarations))

(defrulel type-autoderef-when-never
  (implies (equal (type-kind type) :never)
           (and (not (type-autoderef-field type name env))
                (not (type-autoderef-tuple-index type index env))))
  :expand ((type-autoderef-field type name env)
           (type-autoderef-tuple-index type index env)))

(def-place-claim :field-expression
  :claims ((implies (equal (rust$::path-ident-segment-kind
                            (rust$::field-expression->name expr))
                           :identifier)
                    (base-place-claim rust$::field-expression->expression
                                      :ext (extension-of-base ext)
                                      :use use))))

(defrulel type-list-nth-is-nth
  (implies (and (natp index)
                (< index (len types)))
           (equal (type-list-nth index types)
                  (type-fix (nth index types))))
  :induct (nth index types)
  :enable (type-list-nth nth))

(defrulel type-step-of-field-of-equal-type
  (b* ((type (type-autoderef-tuple-index base index declarations)))
    (implies (and (natp index)
                  (not (equal (type-kind base) :reference))
                  type)
             (equal (type-step base
                               (pointer-step-field index)
                               (typing-env->sigs declarations))
                    type)))
  :enable (type-step fields-positional-type fields-types)
  :expand (type-autoderef-tuple-index base index declarations))

(defrulel type-autoderef-tuple-index-without-index
  (implies (not (equal (type-kind type) :reference))
           (not (type-autoderef-tuple-index type nil env)))
  :enable fields-positional-type
  :expand (type-autoderef-tuple-index type nil env))

(defrulel place-positional-field-of-type
  (b* ((outcome (place-positional-field index place)))
    (implies (and (place-of-type-p place base alloc-types declarations)
                  (not (equal (type-kind base) :reference))
                  (equal type
                         (type-autoderef-tuple-index base
                                                     (tuple-index-value index)
                                                     declarations))
                  type)
             (and (equal (place-outcome-kind outcome) :place)
                  (place-of-type-p (place-outcome-place->place outcome)
                                   type
                                   alloc-types
                                   declarations))))
  :use ((:instance place-of-type-p-of-part
                   (type base)
                   (step (pointer-step-field (tuple-index-value index))))
        (:instance type-step-of-field-of-equal-type
                   (index (tuple-index-value index))))
  :enable place-positional-field)

(def-place-claim :tuple-indexing-expression
  :claims ((base-place-claim rust$::tuple-indexing-expression->expression
                             :ext (extension-of-base ext)
                             :use use)))

(defrulel place-steps-target-type-when-alloc-types-extend-p
  (implies (and (place-steps-target-type steps start old declarations)
                (alloc-types-extend-p alloc-types old))
           (equal (place-steps-target-type steps
                                           start
                                           alloc-types
                                           declarations)
                  (place-steps-target-type steps start old declarations)))
  :rule-classes nil
  :induct (place-steps-target-type steps start old declarations)
  :enable (place-steps-target-type pointer-target-type)
  :disable type-list-nth-is-nth)

(defrulel place-of-type-p-when-alloc-types-extend-p
  (implies (and (place-of-type-p place type old declarations)
                (alloc-types-extend-p alloc-types old))
           (place-of-type-p place type alloc-types declarations))
  :use (:instance place-steps-target-type-when-alloc-types-extend-p
                  (steps (deferred-place->steps place))
                  (start (deferred-place->start place)))
  :enable (place-of-type-p place-target-type))

(defrulel place-element-of-equal-type
  (b* ((outcome (place-element index place st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (place-of-type-p place base old declarations)
                  (alloc-types-extend-p alloc-types old)
                  (equal (type-kind base) :array)
                  (val-of-type-p index index-type alloc-types sigs)
                  (equal index-type (type-integer (integer-type-usize))))
             (and (implies (not (equal (place-outcome-kind outcome) :place))
                           (stop-ends-run-p
                            (place-outcome-stop->stop outcome)))
                  (implies (and (equal (place-outcome-kind outcome) :place)
                                (equal type (type-array->type base)))
                           (place-of-type-p
                            (place-outcome-place->place outcome)
                            type
                            alloc-types
                            declarations)))))
  :use (:instance place-element-of-type (type base)))

(def-place-claim :index-expression
  :claims
  ((base-place-claim rust$::index-expression->expression
                     :ext (extension-of-base ext)
                     :use use)
   (b* ((base (rust$::index-expression->expression expr))
        (parts (adjusted-typing->parts typing))
        (typing0 (adjusted-part 0 parts))
        (ext1 (extension-of-base ext))
        ((mv outcome st1) (interpret-place base ext1 use env st fuel))
        (at1 (place-alloc-types base
                                typing0
                                tenv
                                typings
                                ext1
                                use
                                env
                                st
                                at
                                fuel)))
     (implies (equal (place-outcome-kind outcome) :place)
              (expression-claim-p (rust$::index-expression->index expr)
                                  (adjusted-part 1 parts)
                                  tenv
                                  typings
                                  nil
                                  env
                                  st1
                                  at1
                                  fuel))))
  :enable (expression-claim-p expression-result-p))

; A local.

(defrulel local-place-of-type
  (b* ((name (path-local-name (rust$::expression-path-expression->path expr)))
       (type? (path-expression-value-type
               (rust$::expression-path-expression->path expr)
               env)))
    (implies (and (equal (rust$::expression-kind expr) :path-expression)
                  (expression-local-place-p expr map)
                  type?
                  (local-map-of-types-p map
                                        (typing-env->locals env)
                                        alloc-types
                                        sigs))
             (and (consp (omap::assoc name (local-map-fix map)))
                  (pointer-of-type-p (omap::lookup name (local-map-fix map))
                                     type?
                                     alloc-types
                                     sigs))))
  :rule-classes nil
  :use (:instance local-of-type-p-when-local-map-of-types-p
                  (name (path-local-name
                         (rust$::expression-path-expression->path expr)))
                  (locals (typing-env->locals env)))
  :enable (path-expression-value-type
           expression-local-place-p
           path-local-name
           local-of-type-p))

(def-place-claim :path-expression
  :use (:instance local-place-of-type
                  (env tenv)
                  (map (eval-env->locals env))
                  (alloc-types at)
                  (sigs (typing-env->sigs (eval-env->declarations env))))
  :enable (omap::lookup))

(defrulel place-claim-p-when-other-kind
  (implies (and (not (member-equal (rust$::expression-kind expr)
                                   '(:grouped-expression
                                     :dereference-expression
                                     :field-expression
                                     :tuple-indexing-expression
                                     :index-expression)))
                (expression-local-place-p expr (eval-env->locals env)))
           (place-claim-p expr typing tenv typings ext use env st at fuel))
  :enable expression-local-place-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of expressions, and the fields of struct expressions.

(defrulel adjusted-expression-typing-p-of-adjusted-typing-fix
  (equal (adjusted-expression-typing-p expr (adjusted-typing-fix typing) env)
         (adjusted-expression-typing-p expr typing env))
  :expand (:free (typing) (adjusted-expression-typing-p expr typing env)))

(defrulel adjusted-part-0-when-parts
  (implies (consp parts)
           (equal (adjusted-part 0 parts)
                  (adjusted-typing-fix (car parts))))
  :enable adjusted-part)

(defrulel expression-list-claim-p-when-parts
  (b* (((mv outcome st1) (interpret-expression (car exprs) ext env st fuel))
       (typing (adjusted-part 0 parts))
       (at1 (expression-alloc-types (car exprs)
                                    typing
                                    tenv
                                    typings
                                    ext
                                    env
                                    st
                                    at
                                    fuel)))
    (implies (implies (consp exprs)
                      (and (expression-claim-p (car exprs)
                                               typing
                                               tenv
                                               typings
                                               ext
                                               env
                                               st
                                               at
                                               fuel)
                           (implies (expression-outcome-case outcome :value)
                                    (expression-list-claim-p (cdr exprs)
                                                             (cdr parts)
                                                             (cdr types)
                                                             tenv
                                                             typings
                                                             ext
                                                             env
                                                             st1
                                                             at1
                                                             fuel))))
             (expression-list-claim-p exprs
                                      parts
                                      types
                                      tenv
                                      typings
                                      ext
                                      env
                                      st
                                      at
                                      fuel)))
  :enable (expression-list-claim-p
           expression-list-result-p
           expression-claim-p
           expression-result-p
           run-typed-p
           adjusted-typing-no-value-p)
  :expand ((interpret-expression-list exprs ext env st fuel)
           (expression-list-alloc-types exprs
                                        parts
                                        types
                                        tenv
                                        typings
                                        ext
                                        env
                                        st
                                        at
                                        fuel)
           (adjusted-expression-list-typing-p exprs parts types tenv)
           (adjusted-typing-list-any-no-value-p parts)
           (:free (vals at sigs) (val-list-of-types-p vals types at sigs))))

; The value of a field that is a name alone is that of the local.

(defrulel adjusted-expression-typing-p-of-field-value
  (implies (adjusted-struct-expr-field-typing-p field typing fields env)
           (adjusted-expression-typing-p (struct-expr-field-value field)
                                         typing
                                         env))
  :enable (struct-expr-field-value
           local-path-expression
           path-expression-value-type
           path-in-expression-names
           path-expr-segments-plain-p
           path-expr-segment-list-idents
           path-ident-segment-list-names
           path-ident-segment-name)
  :expand ((adjusted-struct-expr-field-typing-p field typing fields env)
           (:free (info attrs path)
                  (adjusted-expression-typing-p
                   (rust$::expression-path-expression info attrs path)
                   typing
                   env))))

(defrulel type-of-adjusted-field
  (implies (adjusted-struct-expr-field-typing-p field typing fields env)
           (and (struct-expr-field-type field fields)
                (implicitly-coercible-p
                 (adjusted-typing->type typing)
                 (struct-expr-field-type field fields))))
  :expand (adjusted-struct-expr-field-typing-p field typing fields env))

(defrulel struct-expr-field-list-claim-p-when-parts
  (b* ((expr (struct-expr-field-value (car exprs)))
       ((mv outcome st1) (interpret-expression expr ext env st fuel))
       (typing (adjusted-part 0 parts))
       (at1 (expression-alloc-types expr
                                    typing
                                    tenv
                                    typings
                                    ext
                                    env
                                    st
                                    at
                                    fuel)))
    (implies (implies (consp exprs)
                      (and (expression-claim-p expr
                                               typing
                                               tenv
                                               typings
                                               ext
                                               env
                                               st
                                               at
                                               fuel)
                           (implies (expression-outcome-case outcome :value)
                                    (struct-expr-field-list-claim-p (cdr exprs)
                                                                    (cdr parts)
                                                                    fields
                                                                    tenv
                                                                    typings
                                                                    ext
                                                                    env
                                                                    st1
                                                                    at1
                                                                    fuel))))
             (struct-expr-field-list-claim-p exprs
                                             parts
                                             fields
                                             tenv
                                             typings
                                             ext
                                             env
                                             st
                                             at
                                             fuel)))
  :enable (struct-expr-field-list-claim-p
           struct-expr-field-list-result-p
           expression-claim-p
           expression-result-p
           run-typed-p
           adjusted-typing-no-value-p)
  :expand ((interpret-struct-expr-field-list exprs ext env st fuel)
           (struct-expr-field-list-alloc-types exprs
                                               parts
                                               fields
                                               tenv
                                               typings
                                               ext
                                               env
                                               st
                                               at
                                               fuel)
           (adjusted-struct-expr-field-list-typing-p exprs parts fields tenv)
           (adjusted-typing-list-any-no-value-p parts)
           (:free (vals at sigs)
                  (struct-expr-field-vals-of-types-p exprs
                                                     vals
                                                     fields
                                                     at
                                                     sigs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Conditions.

(defrulel condition-pattern-bind-in-env
  (b* (((mv outcome new-st)
        (condition-pattern-bind pattern place scope map st declarations))
       (new-at
        (condition-pattern-alloc-types pattern type place st at declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (place-of-type-p place type at declarations)
                  (pattern-typing-p pattern type env)
                  (same-items-p env declarations)
                  (eval-state-of-types-p st at sigs)
                  (local-map-of-types-p map (typing-env->locals env) old sigs)
                  (alloc-types-extend-p at old))
             (and (implies (equal (condition-outcome-kind outcome) :stop)
                           (stop-ends-run-p
                            (condition-outcome-stop->stop outcome)))
                  (implies (not (equal (condition-outcome-kind outcome) :stop))
                           (eval-state-of-types-p new-st new-at sigs))
                  (implies (equal (condition-outcome-kind outcome) :holds)
                           (local-map-of-types-p
                            (condition-outcome-holds->locals outcome)
                            (append (pattern-binding-types pattern type env)
                                    (typing-env->locals env))
                            new-at
                            sigs)))))
  :use (:instance condition-pattern-bind-of-type
                  (alloc-types at)
                  (outer-locals (typing-env->locals env)))
  :enable same-items-p)

(defrulel condition-pattern-bind-stops-when-never
  (b* (((mv outcome &)
        (condition-pattern-bind pattern place scope map st declarations)))
    (implies (and (place-of-type-p place type alloc-types declarations)
                  (equal (type-kind type) :never)
                  (eval-state-of-types-p st
                                         alloc-types
                                         (typing-env->sigs declarations)))
             (equal (condition-outcome-kind outcome) :stop)))
  :enable condition-pattern-bind)

(defrulel condition-claim-p-when-expression
  (b* (((mv scope1 st1) (eval-state-enter-scope st)))
    (implies (and (equal (rust$::conditions-kind conditions) :expression)
                  (expression-claim-p (rust$::conditions-expression->expression
                                       conditions)
                                      typing
                                      tenv
                                      typings
                                      nil
                                      (change-eval-env env :scope scope1)
                                      st1
                                      at
                                      fuel))
             (condition-claim-p conditions
                                typing
                                tenv
                                typings
                                scope
                                env
                                st
                                at
                                fuel)))
  :enable (condition-claim-p
           condition-result-p
           expression-claim-p
           expression-result-p
           run-typed-p
           adjusted-typing-no-value-p
           adjusted-conditions-env)
  :expand ((interpret-condition conditions scope env st fuel)
           (condition-alloc-types conditions
                                  typing
                                  tenv
                                  typings
                                  scope
                                  env
                                  st
                                  at
                                  fuel)
           (adjusted-conditions-typing-p conditions typing tenv)))

(defrulel condition-claim-p-when-let
  (b* (((mv okp pattern scrutinee) (conditions-let conditions)))
    (implies (and (not (equal (rust$::conditions-kind conditions) :expression))
                  (implies okp
                           (place-claim-p scrutinee
                                          typing
                                          tenv
                                          typings
                                          nil
                                          (make-place-use-match
                                           :patterns (list pattern)
                                           :scrutinee scrutinee)
                                          env
                                          st
                                          at
                                          fuel)))
             (condition-claim-p conditions
                                typing
                                tenv
                                typings
                                scope
                                env
                                st
                                at
                                fuel)))
  :enable (condition-claim-p
           condition-result-p
           place-claim-p
           place-result-p
           run-typed-p
           adjusted-typing-no-value-p
           adjusted-conditions-env
           conditions-let)
  :expand ((interpret-condition conditions scope env st fuel)
           (condition-alloc-types conditions
                                  typing
                                  tenv
                                  typings
                                  scope
                                  env
                                  st
                                  at
                                  fuel)
           (adjusted-conditions-typing-p conditions typing tenv)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The arms of a match.

(defrulel match-body-claim-p-when-parts
  (implies (implies (not (stop-option-fix stop?))
                    (expression-claim-p body
                                        typing
                                        tenv
                                        typings
                                        ext
                                        env
                                        st
                                        at
                                        fuel))
           (match-body-claim-p stop?
                               body
                               typing
                               tenv
                               typings
                               ext
                               env
                               st
                               at
                               fuel))
  :enable (match-body-claim-p
           expression-claim-p
           expression-result-p
           run-typed-p)
  :expand ((:free (stop?)
                  (interpret-match-body stop? body ext env st fuel))
           (:free (stop?)
                  (match-body-alloc-types stop?
                                          body
                                          typing
                                          tenv
                                          typings
                                          ext
                                          env
                                          st
                                          at
                                          fuel))))

(defrulel adjusted-match-arm-typing-p-of-adjusted-typing-fix
  (equal (adjusted-match-arm-typing-p arm
                                      (adjusted-typing-fix typing)
                                      scrutinee-type
                                      type
                                      env)
         (adjusted-match-arm-typing-p arm typing scrutinee-type type env))
  :expand (:free (typing)
                 (adjusted-match-arm-typing-p arm
                                              typing
                                              scrutinee-type
                                              type
                                              env)))

(defrulel adjusted-match-arm-typing-p-when-same-arm
  (implies (and (adjusted-match-arm-typing-p arm1
                                             typing
                                             scrutinee-type
                                             type
                                             env)
                (equal (rust$::match-arm-fix arm1)
                       (rust$::match-arm-fix arm)))
           (adjusted-match-arm-typing-p arm typing scrutinee-type type env))
  :use ((:instance adjusted-match-arm-typing-p-of-match-arm-fix (arm arm1))
        adjusted-match-arm-typing-p-of-match-arm-fix)
  :disable adjusted-match-arm-typing-p-of-match-arm-fix
  :prep-lemmas
  ((defrule adjusted-match-arm-typing-p-of-match-arm-fix
     (equal (adjusted-match-arm-typing-p (rust$::match-arm-fix arm)
                                         typing
                                         scrutinee-type
                                         type
                                         env)
            (adjusted-match-arm-typing-p arm typing scrutinee-type type env))
     :expand (:free (arm)
                    (adjusted-match-arm-typing-p arm
                                                 typing
                                                 scrutinee-type
                                                 type
                                                 env)))))

(defrulel adjusted-match-arm-typing-p-of-match-arm-list-typing-of
  (implies (and (adjusted-match-arm-list-typing-p arms
                                                  parts
                                                  scrutinee-type
                                                  type
                                                  env)
                (member-equal (rust$::match-arm-fix arm)
                              (rust$::match-arm-list-fix arms)))
           (adjusted-match-arm-typing-p arm
                                        (match-arm-list-typing-of arm
                                                                  arms
                                                                  parts)
                                        scrutinee-type
                                        type
                                        env))
  :induct (match-arm-list-typing-of arm arms parts)
  :enable match-arm-list-typing-of
  :expand (adjusted-match-arm-list-typing-p arms
                                            parts
                                            scrutinee-type
                                            type
                                            env))

(defrulel not-all-no-value-when-arm-has-value
  (implies (and (member-equal (rust$::match-arm-fix arm)
                              (rust$::match-arm-list-fix arms))
                (equal (len parts) (len arms))
                (not (adjusted-typing-no-value-p
                      (match-arm-list-typing-of arm arms parts))))
           (not (adjusted-typing-list-all-no-value-p parts)))
  :induct (match-arm-list-typing-of arm arms parts)
  :enable (match-arm-list-typing-of
           adjusted-typing-list-all-no-value-p))

(defrulel len-of-adjusted-match-arm-typings
  (implies (adjusted-match-arm-list-typing-p arms
                                             parts
                                             scrutinee-type
                                             type
                                             env)
           (equal (len parts) (len arms)))
  :rule-classes nil
  :induct (both-lists-induct parts arms)
  :expand (adjusted-match-arm-list-typing-p arms
                                            parts
                                            scrutinee-type
                                            type
                                            env))

; The environments in an arm without a guard, in a guard,
; and in the body after the guard.

(defrulel arm-without-guard-in-env
  (b* ((locals (pattern-binding-types pattern scrutinee-type tenv))
       ((mv scope1 st1) (eval-state-enter-scope st))
       ((mv stop? map st2)
        (bindings-allocate way scope1 (eval-env->locals env) st1)))
    (implies (and (run-typed-p tenv typings env st at)
                  (pattern-typing-p pattern scrutinee-type tenv)
                  (pattern-way-of-types-p way
                                          locals
                                          at
                                          (typing-env->sigs tenv)))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (run-typed-p (env-add-locals locals tenv)
                                        typings
                                        (change-eval-env env
                                                         :locals map
                                                         :scope scope1)
                                        st2
                                        (bindings-alloc-types way
                                                              locals
                                                              at))))))
  :enable (run-typed-p same-items-p))

(defrulel guard-in-env
  (b* ((locals (pattern-binding-types pattern scrutinee-type tenv))
       (refs (pattern-binding-list-by-ref t way))
       (values (pattern-binding-list-by-ref nil way))
       ((mv scope1 st1) (eval-state-enter-scope st))
       ((mv stop? map st2)
        (bindings-allocate refs scope1 (eval-env->locals env) st1))
       ((mv scope2 st3) (eval-state-enter-scope st2)))
    (implies (and (run-typed-p tenv typings env st at)
                  (pattern-typing-p pattern scrutinee-type tenv)
                  (pattern-way-of-types-p way
                                          locals
                                          at
                                          (typing-env->sigs tenv)))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (run-typed-p (env-add-locals locals tenv)
                                        typings
                                        (change-eval-env
                                         env
                                         :locals (bindings-places values map)
                                         :scope scope2)
                                        st3
                                        (bindings-alloc-types refs
                                                              locals
                                                              at))))))
  :enable (run-typed-p same-items-p))

(defrulel body-after-guard-in-env
  (b* ((locals (pattern-binding-types pattern scrutinee-type tenv))
       (refs (pattern-binding-list-by-ref t way))
       (values (pattern-binding-list-by-ref nil way))
       ((mv scope1 st1) (eval-state-enter-scope st))
       ((mv refs-stop? refs-map &)
        (bindings-allocate refs scope1 (eval-env->locals env) st1))
       ((mv stop? map st2)
        (bindings-allocate values
                           scope1
                           refs-map
                           (eval-state-exit-scope guard-st))))
    (implies (and (run-typed-p tenv typings env st at)
                  (pattern-typing-p pattern scrutinee-type tenv)
                  (pattern-way-of-types-p way
                                          locals
                                          at
                                          (typing-env->sigs tenv))
                  (not refs-stop?)
                  (eval-state-of-types-p guard-st
                                         guard-at
                                         (typing-env->sigs
                                          (eval-env->declarations env)))
                  (alloc-types-extend-p guard-at
                                        (bindings-alloc-types refs
                                                              locals
                                                              at)))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (run-typed-p (env-add-locals locals tenv)
                                        typings
                                        (change-eval-env env
                                                         :locals map
                                                         :scope scope1)
                                        st2
                                        (bindings-alloc-types values
                                                              locals
                                                              guard-at))))))
  :use (:instance body-locals-of-types
                  (locals (pattern-binding-types pattern scrutinee-type tenv))
                  (outer-locals (typing-env->locals tenv))
                  (map (eval-env->locals env))
                  (scope (mv-nth 0 (eval-state-enter-scope st)))
                  (st (mv-nth 1 (eval-state-enter-scope st)))
                  (alloc-types at)
                  (scope1 (mv-nth 0 (eval-state-enter-scope st)))
                  (later-st (eval-state-exit-scope guard-st))
                  (later-alloc-types guard-at)
                  (sigs (typing-env->sigs tenv)))
  :enable (run-typed-p same-items-p))

(defrulel next-candidate-in-env
  (implies (and (run-typed-p tenv typings env st at)
                (eval-state-of-types-p guard-st
                                       guard-at
                                       (typing-env->sigs
                                        (eval-env->declarations env)))
                (alloc-types-extend-p guard-at at))
           (run-typed-p tenv
                        typings
                        env
                        (eval-state-exit-scope
                         (eval-state-exit-scope guard-st))
                        guard-at))
  :enable run-typed-p)

(defrulel match-candidate-list-claim-p-when-parts
  (b* ((candidate (car candidates))
       (way (match-candidate->way candidate))
       (arm (match-candidate->arm candidate))
       (guard? (rust$::match-arm->guard arm))
       (guard (rust$::conditions-expression->expression
               (rust$::conditions-option-some->val guard?)))
       (arm-parts (adjusted-typing->parts
                   (match-arm-list-typing-of arm arms parts)))
       (locals (pattern-binding-types (rust$::match-arm->pattern arm)
                                      scrutinee-type
                                      tenv))
       (tenv1 (env-add-locals locals tenv))
       (outer-map (eval-env->locals env))
       ((mv scope1 st1) (eval-state-enter-scope st))

       ; Without a guard.
       (at1 (bindings-alloc-types way locals at))
       ((mv stop1? map1 st2) (bindings-allocate way scope1 outer-map st1))

       ; With a guard: the references, the guard, and the values.
       (refs (pattern-binding-list-by-ref t way))
       (values (pattern-binding-list-by-ref nil way))
       (at2 (bindings-alloc-types refs locals at))
       ((mv stop2? map2 st3) (bindings-allocate refs scope1 outer-map st1))
       ((mv scope2 st4) (eval-state-enter-scope st3))
       (env2 (change-eval-env env
                              :locals (bindings-places values map2)
                              :scope scope2))
       ((mv outcome st5) (interpret-expression guard nil env2 st4 fuel))
       (val (expression-outcome-value->value outcome))
       (at3 (expression-alloc-types guard
                                    (adjusted-part 1 arm-parts)
                                    tenv1
                                    typings
                                    nil
                                    env2
                                    st4
                                    at2
                                    fuel))
       (st6 (eval-state-exit-scope st5))
       ((mv stop3? map3 st7) (bindings-allocate values scope1 map2 st6))
       (guard-expression-p
        (and guard?
             (equal (rust$::conditions-kind
                     (rust$::conditions-option-some->val guard?))
                    :expression))))
    (implies (implies
              (consp candidates)
              (and (implies (not guard?)
                            (match-body-claim-p stop1?
                                                (rust$::match-arm->body arm)
                                                (adjusted-part 0 arm-parts)
                                                tenv1
                                                typings
                                                ext
                                                (change-eval-env env
                                                                 :locals map1
                                                                 :scope scope1)
                                                st2
                                                at1
                                                fuel))
                   (implies (and guard-expression-p
                                 (not stop2?))
                            (expression-claim-p guard
                                                (adjusted-part 1 arm-parts)
                                                tenv1
                                                typings
                                                nil
                                                env2
                                                st4
                                                at2
                                                fuel))
                   (implies (and guard-expression-p
                                 (not stop2?)
                                 (equal (expression-outcome-kind outcome)
                                        :value)
                                 (equal (val-kind val) :bool))
                            (if (val-bool->value val)
                                (match-body-claim-p
                                 stop3?
                                 (rust$::match-arm->body arm)
                                 (adjusted-part 0 arm-parts)
                                 tenv1
                                 typings
                                 ext
                                 (change-eval-env env
                                                  :locals map3
                                                  :scope scope1)
                                 st7
                                 (bindings-alloc-types values locals at3)
                                 fuel)
                              (match-candidate-list-claim-p
                               (cdr candidates)
                               arms
                               parts
                               scrutinee-type
                               type
                               tenv
                               typings
                               ext
                               env
                               (eval-state-exit-scope st6)
                               at3
                               fuel)))))
             (match-candidate-list-claim-p candidates
                                           arms
                                           parts
                                           scrutinee-type
                                           type
                                           tenv
                                           typings
                                           ext
                                           env
                                           st
                                           at
                                           fuel)))
  :use ((:instance adjusted-match-arm-typing-p-of-match-arm-list-typing-of
                   (arm (match-candidate->arm (car candidates)))
                   (env tenv))
        (:instance not-all-no-value-when-arm-has-value
                   (arm (match-candidate->arm (car candidates))))
        (:instance len-of-adjusted-match-arm-typings (env tenv)))
  :enable (match-candidate-list-claim-p
           match-body-claim-p
           expression-claim-p
           expression-result-p
           adjusted-typing-no-value-p)
  :expand ((interpret-match-candidate-list candidates ext env st fuel)
           (match-candidate-list-alloc-types candidates
                                             arms
                                             parts
                                             scrutinee-type
                                             type
                                             tenv
                                             typings
                                             ext
                                             env
                                             st
                                             at
                                             fuel)
           (match-candidate-list-of-types-p candidates
                                            arms
                                            scrutinee-type
                                            at
                                            tenv)
           (match-candidate-list-some-unguarded-p candidates)
           (:free (typing)
                  (adjusted-match-arm-typing-p
                   (match-candidate->arm (car candidates))
                   typing
                   scrutinee-type
                   type
                   tenv))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Loops.

(defrulel expression-result-p-of-eval-state-exit-scope
  (implies (expression-result-p outcome st type env alloc-types sigs)
           (expression-result-p outcome
                                (eval-state-exit-scope st)
                                type
                                env
                                alloc-types
                                sigs))
  :enable expression-result-p)

(defrulel expression-result-p-when-out-of-fuel
  (implies (and (equal (expression-outcome-kind outcome) :stop)
                (equal (stop-kind (expression-outcome-stop->stop outcome))
                       :out-of-fuel))
           (equal (expression-result-p outcome st type env alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)))
  :enable (expression-result-p
           stop-result-p
           stop-of-types-p
           stop-ends-run-p))

(defrulel expression-outcome-option-some->val-when-expression-outcomep
  (implies (and (expression-outcome-optionp outcome?)
                outcome?)
           (equal (expression-outcome-option-some->val outcome?) outcome?))
  :enable expression-outcome-option-some->val)

(defrulel infinite-loop-claim-p-when-parts
  (b* (((mv scope1 st1) (eval-state-enter-scope st))
       (env1 (change-eval-env env :scope scope1))
       (tenv1 (env-enter-breakable (label-name label)
                                   (label-kind-loop)
                                   type
                                   tenv))
       ((mv outcome st2) (interpret-block block nil env1 st1 (1- fuel)))
       (at2 (block-alloc-types block
                               typing
                               tenv1
                               typings
                               nil
                               env1
                               st1
                               at
                               (1- fuel))))
    (implies (and (typep type)
                  (implies (not (zp fuel))
                           (and (block-claim-p block
                                               typing
                                               tenv1
                                               typings
                                               nil
                                               env1
                                               st1
                                               at
                                               (1- fuel))
                                (implies (not (loop-outcome-after label
                                                                  outcome))
                                         (infinite-loop-claim-p
                                          label
                                          block
                                          typing
                                          type
                                          tenv
                                          typings
                                          env
                                          (eval-state-exit-scope st2)
                                          at2
                                          (1- fuel))))))
             (infinite-loop-claim-p label
                                    block
                                    typing
                                    type
                                    tenv
                                    typings
                                    env
                                    st
                                    at
                                    fuel)))
  :enable (infinite-loop-claim-p block-claim-p run-typed-p)
  :expand ((interpret-infinite-loop label block env st fuel)
           (infinite-loop-alloc-types label
                                      block
                                      typing
                                      type
                                      tenv
                                      typings
                                      env
                                      st
                                      at
                                      fuel)))

(defrulel condition-stop-result-p-when-loop-ends
  (b* ((outcome (expression-outcome-stop stop))
       (env1 (env-enter-breakable (label-name label) kind type env))
       (new-outcome (loop-outcome-after label outcome)))
    (implies (and (stop-result-p stop st env1 alloc-types sigs)
                  (typep type)
                  (not (equal (label-kind-kind kind) :block)))
             (and (implies new-outcome
                           (expression-result-p new-outcome
                                                st
                                                type
                                                env
                                                alloc-types
                                                sigs))
                  (implies (not new-outcome)
                           (eval-state-of-types-p st alloc-types sigs)))))
  :use ((:instance expression-result-p-of-loop-outcome-after
                   (outcome (expression-outcome-stop stop))
                   (block-type type))
        (:instance eval-state-of-types-p-when-loop-goes-on
                   (outcome (expression-outcome-stop stop))
                   (env (env-enter-breakable (label-name label)
                                             kind
                                             type
                                             env))))
  :enable expression-result-p)

(defrulel expression-result-p-of-unit
  (implies (equal outcome (expression-outcome-value (val-unit)))
           (equal (expression-result-p outcome
                                       st
                                       '(:tuple nil)
                                       env
                                       alloc-types
                                       sigs)
                  (eval-state-of-types-p st alloc-types sigs)))
  :enable expression-result-p)

(defrulel predicate-loop-claim-p-when-parts
  (b* (((mv scope1 st1) (eval-state-enter-scope st))
       (env1 (change-eval-env env :scope scope1))
       (fuel1 (1- fuel))
       (tenv1 (env-enter-breakable (label-name label)
                                   (label-kind-while)
                                   (type-unit)
                                   tenv))
       ((mv condition st2)
        (interpret-condition conditions scope1 env1 st1 fuel1))
       (at2 (condition-alloc-types conditions
                                   typing0
                                   tenv1
                                   typings
                                   scope1
                                   env1
                                   st1
                                   at
                                   fuel1))
       (env2 (change-eval-env env1
                              :locals (condition-outcome-holds->locals
                                       condition)))
       (tenv2 (adjusted-conditions-env conditions
                                       (adjusted-typing->type typing0)
                                       tenv1))
       ((mv outcome st3) (interpret-block block nil env2 st2 fuel1))
       (at3 (block-alloc-types block
                               typing1
                               tenv2
                               typings
                               nil
                               env2
                               st2
                               at2
                               fuel1))
       (stop (expression-outcome-stop (condition-outcome-stop->stop
                                       condition))))
    (implies (implies (not (zp fuel))
                      (and (condition-claim-p conditions
                                              typing0
                                              tenv1
                                              typings
                                              scope1
                                              env1
                                              st1
                                              at
                                              fuel1)
                           (implies (and (equal (condition-outcome-kind
                                                 condition)
                                                :stop)
                                         (not (loop-outcome-after label stop)))
                                    (predicate-loop-claim-p
                                     label
                                     conditions
                                     typing0
                                     block
                                     typing1
                                     tenv
                                     typings
                                     env
                                     (eval-state-exit-scope st2)
                                     at2
                                     fuel1))
                           (implies (equal (condition-outcome-kind condition)
                                           :holds)
                                    (and (block-claim-p block
                                                        typing1
                                                        tenv2
                                                        typings
                                                        nil
                                                        env2
                                                        st2
                                                        at2
                                                        fuel1)
                                         (implies (not (loop-outcome-after
                                                        label
                                                        outcome))
                                                  (predicate-loop-claim-p
                                                   label
                                                   conditions
                                                   typing0
                                                   block
                                                   typing1
                                                   tenv
                                                   typings
                                                   env
                                                   (eval-state-exit-scope st3)
                                                   at3
                                                   fuel1))))))
             (predicate-loop-claim-p label
                                     conditions
                                     typing0
                                     block
                                     typing1
                                     tenv
                                     typings
                                     env
                                     st
                                     at
                                     fuel)))
  :enable (predicate-loop-claim-p
           condition-claim-p
           condition-result-p
           block-claim-p
           run-typed-p)
  :expand ((interpret-predicate-loop label conditions block env st fuel)
           (predicate-loop-alloc-types label
                                       conditions
                                       typing0
                                       block
                                       typing1
                                       tenv
                                       typings
                                       env
                                       st
                                       at
                                       fuel)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Blocks and statements.

(defrulel val-of-type-p-when-unit-coerces
  (implies (and (equal val (val-unit))
                (implicitly-coercible-p (type-unit) type))
           (val-of-type-p val type alloc-types sigs))
  :use (:instance val-of-type-p-when-implicitly-coercible-p
                  (from (type-unit))
                  (to type)
                  (old alloc-types)))

(defrulel block-claim-p-when-parts
  (b* ((parts (adjusted-typing->parts typing))
       (stmts (block-statements block))
       (tail? (block-tail block))
       ((mv scope1 st1) (eval-state-enter-scope st))
       ((mv statements st2)
        (interpret-statement-list stmts scope1 env st1 fuel))
       (at2 (statement-list-alloc-types stmts
                                        (cdr parts)
                                        tenv
                                        typings
                                        scope1
                                        env
                                        st1
                                        at
                                        fuel))
       ((mv tail-scope st3)
        (if (temporaries-end-early-p (eval-env->edition env))
            (eval-state-enter-scope st2)
          (mv (eval-env->scope env) st2))))
    (implies (and (statement-list-claim-p stmts
                                          (cdr parts)
                                          tenv
                                          typings
                                          scope1
                                          env
                                          st1
                                          at
                                          fuel)
                  (implies (and tail?
                                (equal (statement-outcome-kind statements)
                                       :locals))
                           (expression-claim-p
                            (rust$::expression-option-some->val tail?)
                            (adjusted-part 0 parts)
                            (statement-list-env stmts tenv)
                            typings
                            (extension-of-part ext)
                            (change-eval-env
                             env
                             :locals (statement-outcome-locals->locals
                                      statements)
                             :scope tail-scope)
                            st3
                            at2
                            fuel)))
             (block-claim-p block typing tenv typings ext env st at fuel)))
  :enable (block-claim-p
           statement-list-claim-p
           statement-result-p
           expression-claim-p
           expression-result-p
           run-typed-p
           adjusted-typing-no-value-p)
  :expand ((interpret-block block ext env st fuel)
           (block-alloc-types block typing tenv typings ext env st at fuel)
           (adjusted-block-typing-p block typing tenv)))

(defrulel statement-list-env-of-no-statements
  (implies (not (consp stmts))
           (equal (statement-list-env stmts env)
                  (typing-env-fix env)))
  :expand (statement-list-env stmts env))

(defrulel statement-list-env-of-rest
  (implies (consp stmts)
           (equal (statement-list-env (cdr stmts)
                                      (statement-list-env (list (car stmts))
                                                          env))
                  (statement-list-env stmts env)))
  :expand ((statement-list-env stmts env)
           (:free (stmt) (statement-list-env (list stmt) env))))

(defrulel adjusted-statement-typing-p-of-adjusted-typing-fix
  (equal (adjusted-statement-typing-p stmt (adjusted-typing-fix typing) env)
         (adjusted-statement-typing-p stmt typing env))
  :expand (:free (typing) (adjusted-statement-typing-p stmt typing env)))

(defrulel statement-list-claim-p-when-parts
  (b* ((stmt (car stmts))
       (typing (adjusted-part 0 parts))
       ((mv outcome st1) (interpret-statement stmt scope env st fuel))
       (at1 (statement-alloc-types stmt
                                   typing
                                   tenv
                                   typings
                                   scope
                                   env
                                   st
                                   at
                                   fuel)))
    (implies (implies (consp stmts)
                      (and (statement-claim-p stmt
                                              typing
                                              tenv
                                              typings
                                              scope
                                              env
                                              st
                                              at
                                              fuel)
                           (implies (equal (statement-outcome-kind outcome)
                                           :locals)
                                    (statement-list-claim-p
                                     (cdr stmts)
                                     (cdr parts)
                                     (statement-list-env (list stmt) tenv)
                                     typings
                                     scope
                                     (change-eval-env
                                      env
                                      :locals (statement-outcome-locals->locals
                                               outcome))
                                     st1
                                     at1
                                     fuel))))
             (statement-list-claim-p stmts
                                     parts
                                     tenv
                                     typings
                                     scope
                                     env
                                     st
                                     at
                                     fuel)))
  :enable (statement-list-claim-p
           statement-claim-p
           statement-result-p
           run-typed-p)
  :expand ((interpret-statement-list stmts scope env st fuel)
           (statement-list-alloc-types stmts
                                       parts
                                       tenv
                                       typings
                                       scope
                                       env
                                       st
                                       at
                                       fuel)
           (adjusted-statement-list-typing-p stmts parts tenv)
           (adjusted-typing-list-any-no-value-p parts)))

(defrulel pattern-irrefutable-p-when-patterns-cover-type-p
  (implies (and (patterns-cover-type-p (list (pattern-of-no-top-alt pattern))
                                       type
                                       env)
                (same-items-p env declarations))
           (pattern-irrefutable-p pattern type t declarations))
  :use (:instance patterns-exhaustive-p-when-same-sigs
                  (patterns (list (pattern-of-no-top-alt pattern)))
                  (valid t)
                  (env1 env)
                  (env2 declarations))
  :enable (patterns-cover-type-p
           pattern-irrefutable-p
           scrutinee-valid-p
           same-items-p))

(defrulel statement-pattern-bind-in-env
  (b* (((mv outcome new-st)
        (statement-pattern-bind pattern place scope map st declarations))
       (new-at
        (statement-pattern-alloc-types pattern type place st at declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (place-of-type-p place from at declarations)
                  (implicitly-coercible-p from type)
                  (pattern-no-top-alt-typing-p pattern type env)
                  (patterns-cover-type-p (list (pattern-of-no-top-alt pattern))
                                         type
                                         env)
                  (same-items-p env declarations)
                  (signatures-fields-valid-p sigs)
                  (eval-state-of-types-p st at sigs)
                  (local-map-of-types-p map (typing-env->locals env) old sigs)
                  (alloc-types-extend-p at old))
             (and (implies (equal (statement-outcome-kind outcome) :stop)
                           (stop-ends-run-p
                            (statement-outcome-stop->stop outcome)))
                  (implies (equal (statement-outcome-kind outcome) :locals)
                           (and (not (equal (type-kind from) :never))
                                (eval-state-of-types-p new-st new-at sigs)
                                (local-map-of-types-p
                                 (statement-outcome-locals->locals outcome)
                                 (append (pattern-no-top-alt-binding-types
                                          pattern
                                          type
                                          env)
                                         (typing-env->locals env))
                                 new-at
                                 sigs))))))
  :cases ((equal (type-kind from) :never))
  :use ((:instance statement-pattern-bind-of-type
                   (alloc-types at)
                   (valid t)
                   (outer-locals (typing-env->locals env)))
        (:instance place-pointer-of-type
                   (type from)
                   (alloc-types at)))
  :enable (same-items-p statement-pattern-bind))

(defrulel statement-claim-p-when-let
  (b* ((init (rust$::expression-option-some->val
              (rust$::let-statement->expression stmt)))
       (pattern (rust$::let-statement->pattern stmt))
       ((mv scope1 st1) (eval-state-enter-scope st)))
    (implies (and (equal (rust$::statement-kind stmt) :let-statement)
                  (implies (and (rust$::let-statement->expression stmt)
                                (not (rust$::let-statement->else stmt)))
                           (place-claim-p
                            init
                            (adjusted-part 0 (adjusted-typing->parts typing))
                            tenv
                            typings
                            (extension-of-let scope pattern)
                            (make-place-use-match
                             :patterns (list (pattern-of-no-top-alt pattern))
                             :scrutinee init)
                            (change-eval-env env :scope scope1)
                            st1
                            at
                            fuel)))
             (statement-claim-p stmt
                                typing
                                tenv
                                typings
                                scope
                                env
                                st
                                at
                                fuel)))
  :enable (statement-claim-p
           statement-result-p
           place-claim-p
           place-result-p
           run-typed-p
           program-typed-p
           adjusted-typing-no-value-p)
  :expand ((interpret-statement stmt scope env st fuel)
           (statement-alloc-types stmt
                                  typing
                                  tenv
                                  typings
                                  scope
                                  env
                                  st
                                  at
                                  fuel)
           (adjusted-statement-typing-p stmt typing tenv)
           (statement-list-env (list stmt) tenv)))

(defrulel statement-claim-p-when-expression
  (b* (((mv scope1 st1) (eval-state-enter-scope st)))
    (implies (and (equal (rust$::statement-kind stmt) :expression-statement)
                  (expression-claim-p
                   (rust$::expression-statement->expression stmt)
                   (adjusted-part 0 (adjusted-typing->parts typing))
                   tenv
                   typings
                   nil
                   (change-eval-env env :scope scope1)
                   st1
                   at
                   fuel))
             (statement-claim-p stmt
                                typing
                                tenv
                                typings
                                scope
                                env
                                st
                                at
                                fuel)))
  :enable (statement-claim-p
           statement-result-p
           expression-claim-p
           expression-result-p
           run-typed-p
           adjusted-typing-no-value-p)
  :expand ((interpret-statement stmt scope env st fuel)
           (statement-alloc-types stmt
                                  typing
                                  tenv
                                  typings
                                  scope
                                  env
                                  st
                                  at
                                  fuel)
           (adjusted-statement-typing-p stmt typing tenv)
           (statement-list-env (list stmt) tenv)))

(defrulel statement-claim-p-when-other-kind
  (implies (not (member-equal (rust$::statement-kind stmt)
                              '(:let-statement :expression-statement)))
           (statement-claim-p stmt typing tenv typings scope env st at fuel))
  :enable (statement-claim-p
           statement-result-p
           run-typed-p
           adjusted-typing-no-value-p)
  :expand ((interpret-statement stmt scope env st fuel)
           (statement-alloc-types stmt
                                  typing
                                  tenv
                                  typings
                                  scope
                                  env
                                  st
                                  at
                                  fuel)
           (adjusted-statement-typing-p stmt typing tenv)
           (statement-list-env (list stmt) tenv)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions.

(defrulel typing-env-items-of-function-param-list-env
  (b* (((mv & new-env) (function-param-list-env params env)))
    (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
         (equal (typing-env->structs new-env) (typing-env->structs env))
         (equal (typing-env->enums new-env) (typing-env->enums env))))
  :induct (function-param-list-env params env)
  :enable function-param-list-env)

(defrulel function-param-list-types-when-env
  (implies (mv-nth 0 (function-param-list-env params env))
           (not (fty::reserrp
                 (function-param-list-types params
                                            (typing-env->structs env)
                                            (typing-env->enums env)))))
  :induct (function-param-list-env params env)
  :enable (function-param-list-env
           function-param-list-types
           not-reserrp-when-type-listp
           type-listp-when-result-not-error))

(defrulel parameters-allocate-in-env
  (b* ((types (function-param-list-types params
                                         (typing-env->structs declarations)
                                         (typing-env->enums declarations)))
       ((mv stop? new-map new-st)
        (parameters-allocate params vals scope nil st declarations))
       (new-at (parameters-alloc-types params
                                       types
                                       vals
                                       scope
                                       nil
                                       st
                                       at
                                       declarations))
       ((mv okp new-env) (function-param-list-env params declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (val-list-of-types-p vals types at sigs)
                  (eval-state-of-types-p st at sigs)
                  (signatures-fields-valid-p sigs)
                  okp
                  (not (typing-env->locals declarations))
                  (function-param-list-patterns-p params declarations))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (eval-state-of-types-p new-st new-at sigs)
                                (local-map-of-types-p
                                 new-map
                                 (typing-env->locals new-env)
                                 new-at
                                 sigs))))))
  :use (:instance parameters-allocate-of-types
                  (map nil)
                  (alloc-types at)
                  (env declarations)
                  (types (function-param-list-types
                          params
                          (typing-env->structs declarations)
                          (typing-env->enums declarations)))))

; What leaves a function: no break and no continue does.

(defrulel function-outcome-of-type
  (b* ((new-outcome (function-outcome outcome))
       (stop (expression-outcome-stop->stop new-outcome)))
    (implies (and (expression-result-p outcome st type env alloc-types sigs)
                  (not (typing-env->breakables env))
                  (implicitly-coercible-p type (typing-env->return-type env)))
             (and (implies (and (equal (expression-outcome-kind new-outcome)
                                       :value)
                                (equal return-type
                                       (typing-env->return-type env)))
                           (val-of-type-p (expression-outcome-value->value
                                           new-outcome)
                                          return-type
                                          alloc-types
                                          sigs))
                  (implies (or (equal (expression-outcome-kind new-outcome)
                                      :value)
                               (not (stop-ends-run-p stop)))
                           (eval-state-of-types-p st alloc-types sigs))
                  (implies (not (equal (expression-outcome-kind new-outcome)
                                       :value))
                           (stop-of-run-p stop)))))
  :enable (expression-result-p
           function-outcome
           stop-of-run-p
           stop-result-p
           stop-of-types-p
           stop-ends-run-p
           breakable-list-target))

(defrulel stop-of-run-p-when-stop-ends-run-p
  (implies (stop-ends-run-p stop)
           (stop-of-run-p stop))
  :enable stop-of-run-p)

(defrulel function-claim-p-when-parts
  (b* (((eval-env env) env)
       (params (rust$::function->parameters item))
       (body? (rust$::function->body item))
       ((mv scope1 st1) (eval-state-enter-scope st))
       ((mv stop? map st2)
        (parameters-allocate params vals scope1 nil st1 env.declarations))
       (at2 (parameters-alloc-types params
                                    (function-param-list-types
                                     params
                                     (typing-env->structs env.declarations)
                                     (typing-env->enums env.declarations))
                                    vals
                                    scope1
                                    nil
                                    st1
                                    at
                                    env.declarations))
       ((mv scope3 st3) (eval-state-enter-scope st2)))
    (implies (implies (and (not (zp fuel))
                           (not stop?)
                           body?)
                      (block-claim-p (rust$::block-expression-option-some->val
                                      body?)
                                     typing
                                     (env-of-function-body item
                                                           env.declarations)
                                     typings
                                     nil
                                     (change-eval-env env
                                                      :locals map
                                                      :scope scope3)
                                     st3
                                     at2
                                     (1- fuel)))
             (function-claim-p item vals typing typings env st at fuel)))
  :enable (function-claim-p
           block-claim-p
           run-typed-p
           program-typed-p
           same-items-p
           adjusted-function-typing-p
           env-of-function-body
           function-return-type)
  :expand ((interpret-function item vals env st fuel)
           (function-alloc-types item vals typing typings env st at fuel)))

(defrulel function-claim-p-when-no-function
  (implies (not (equal (rust$::item-kind item) :function))
           (function-claim-p item vals typing typings env st at fuel))
  :enable function-claim-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The induction.

(local
 (defthm-run-alloc-types-flag
   (defthm expression-claim-p-holds
     (expression-claim-p expr typing tenv typings ext env st at fuel)
     :flag expression-alloc-types)
   (defthm expression-list-claim-p-holds
     (expression-list-claim-p exprs
                              parts
                              types
                              tenv
                              typings
                              ext
                              env
                              st
                              at
                              fuel)
     :flag expression-list-alloc-types)
   (defthm struct-expr-field-list-claim-p-holds
     (struct-expr-field-list-claim-p exprs
                                     parts
                                     fields
                                     tenv
                                     typings
                                     ext
                                     env
                                     st
                                     at
                                     fuel)
     :flag struct-expr-field-list-alloc-types)
   (defthm place-claim-p-holds
     (place-claim-p expr typing tenv typings ext use env st at fuel)
     :flag place-alloc-types)
   (defthm condition-claim-p-holds
     (condition-claim-p conditions typing tenv typings scope env st at fuel)
     :flag condition-alloc-types)
   (defthm match-candidate-list-claim-p-holds
     (match-candidate-list-claim-p candidates
                                   arms
                                   parts
                                   scrutinee-type
                                   type
                                   tenv
                                   typings
                                   ext
                                   env
                                   st
                                   at
                                   fuel)
     :flag match-candidate-list-alloc-types)
   (defthm match-body-claim-p-holds
     (match-body-claim-p stop?
                         body
                         typing
                         tenv
                         typings
                         ext
                         env
                         st
                         at
                         fuel)
     :flag match-body-alloc-types)
   (defthm infinite-loop-claim-p-holds
     (implies (typep type)
              (infinite-loop-claim-p label
                                     block
                                     typing
                                     type
                                     tenv
                                     typings
                                     env
                                     st
                                     at
                                     fuel))
     :flag infinite-loop-alloc-types)
   (defthm predicate-loop-claim-p-holds
     (predicate-loop-claim-p label
                             conditions
                             typing0
                             block
                             typing1
                             tenv
                             typings
                             env
                             st
                             at
                             fuel)
     :flag predicate-loop-alloc-types)
   (defthm block-claim-p-holds
     (block-claim-p block typing tenv typings ext env st at fuel)
     :flag block-alloc-types)
   (defthm statement-list-claim-p-holds
     (statement-list-claim-p stmts parts tenv typings scope env st at fuel)
     :flag statement-list-alloc-types)
   (defthm statement-claim-p-holds
     (statement-claim-p stmt typing tenv typings scope env st at fuel)
     :flag statement-alloc-types)
   (defthm function-claim-p-holds
     (function-claim-p item vals typing typings env st at fuel)
     :flag function-alloc-types)
   :hints (("Goal" :in-theory (enable member-equal)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(define outcome-of-run-p ((outcome expression-outcomep))
  :returns (yes/no booleanp)
  :short "Check if an outcome is one that the run of a well-typed crate
          may have: the unit value, a panic, undefined behavior,
          or the end of the fuel."
  (expression-outcome-case outcome
                           :value (equal outcome.value (val-unit))
                           :stop (stop-of-run-p outcome.stop)))

(defrulel val-tuple-without-elements
  (implies (and (valp val)
                (equal (val-kind val) :tuple)
                (not (consp (val-tuple->elements val))))
           (equal (val-tuple nil) val))
  :rule-classes nil
  :disable ((:e val-tuple)))

(defrulel val-unit-when-main-type
  (implies (and (val-of-type-p val type alloc-types sigs)
                (valp val)
                (or (equal type (type-unit))
                    (equal (type-kind type) :never)))
           (equal (equal val '(:tuple nil))
                  t))
  :use val-tuple-without-elements
  :expand ((val-of-type-p val type alloc-types sigs)
           (:free (vals at sigs) (val-list-of-types-p vals nil at sigs))))

(defrulel typing-env->sigs-of-crate-env
  (equal (typing-env->sigs (crate-env crate sigs beyond-r0))
         (signatures-fix sigs))
  :enable crate-env)

(defrulel program-typed-p-of-crate
  (b* ((sigs (crate-signatures crate)))
    (implies (and (adjusted-crate-typing-p crate typings)
                  (signatures-fields-valid-p sigs))
             (program-typed-p typings
                              (rust$::crate->items crate)
                              (crate-env crate sigs nil))))
  :enable (program-typed-p
           adjusted-crate-typing-p
           crate-signatures
           crate-env))

(defrulel main-function-of-program
  (b* (((mv found item) (item-list-function "main" items))
       (type (function-return-type item declarations)))
    (implies (and (program-typed-p typings items declarations)
                  (main-function-valid-p (typing-env->sigs declarations)))
             (and found
                  (equal (rust$::item-kind item) :function)
                  (adjusted-function-typing-p
                   item
                   (item-list-function-typing "main" items typings)
                   declarations)
                  (val-list-of-types-p nil
                                       (function-param-list-types
                                        (rust$::function->parameters item)
                                        (typing-env->structs declarations)
                                        (typing-env->enums declarations))
                                       nil
                                       (typing-env->sigs declarations))
                  (or (equal type (type-unit))
                      (equal (type-kind type) :never)))))
  :rule-classes nil
  :use ((:instance item-list-function-when-signature
                   (name "main")
                   (structs (typing-env->structs declarations))
                   (enums (typing-env->enums declarations)))
        (:instance types-of-item-function-signature
                   (item (mv-nth 1 (item-list-function "main" items)))
                   (structs (typing-env->structs declarations))
                   (enums (typing-env->enums declarations))))
  :disable types-of-item-function-signature
  :enable (program-typed-p
           main-function-valid-p
           function-return-type
           not-reserrp-when-signaturesp))

(defrulel eval-state-of-types-p-when-initial
  (implies (equal st (eval-state-initial))
           (eval-state-of-types-p st nil sigs))
  :use eval-state-of-types-p-of-eval-state-initial)

(defrulel outcome-of-run-p-of-main
  (b* (((eval-env env) env)
       ((mv & item) (item-list-function "main" env.items))
       ((mv outcome &)
        (interpret-function item nil env (eval-state-initial) fuel)))
    (implies (and (program-typed-p typings env.items env.declarations)
                  (main-function-valid-p (typing-env->sigs env.declarations)))
             (outcome-of-run-p outcome)))
  :rule-classes nil
  :use ((:instance main-function-of-program
                   (items (eval-env->items env))
                   (declarations (eval-env->declarations env)))
        (:instance function-claim-p-holds
                   (item (mv-nth 1
                                 (item-list-function "main"
                                                     (eval-env->items env))))
                   (vals nil)
                   (typing (item-list-function-typing "main"
                                                      (eval-env->items env)
                                                      typings))
                   (st (eval-state-initial))
                   (at nil)))
  :enable (function-claim-p outcome-of-run-p)
  :disable (function-claim-p-holds function-claim-p-when-parts))

(defruled interpret-crate-when-adjusted-crate-typing-p
  :short "A run of a crate with adjusted typings does not get stuck."
  (b* ((sigs (crate-signatures crate))
       (outcome (interpret-crate crate version edition overflow-checks fuel)))
    (implies (and (adjusted-crate-typing-p crate typings)
                  (signatures-fields-valid-p sigs)
                  (main-function-valid-p sigs))
             (outcome-of-run-p outcome)))
  :use ((:instance outcome-of-run-p-of-main
                   (env (mv-nth 1
                                (crate-eval-env crate
                                                version
                                                edition
                                                overflow-checks))))
        (:instance main-function-of-program
                   (items (rust$::crate->items crate))
                   (declarations
                    (crate-env crate (crate-signatures crate) nil))))
  :enable (interpret-crate
           crate-eval-env
           adjusted-crate-typing-p))

(defrule outcome-of-run-p-of-well-typed-crate
  :short "Type soundness: a run of a well-typed crate does not get stuck."
  (b* ((adjusted (crate-adjust crate typings))
       (outcome
        (interpret-crate adjusted version edition overflow-checks fuel)))
    (implies (and (crate-typing-p crate typings)
                  (crate-patterns-p crate typings)
                  (main-function-valid-p (crate-signatures crate)))
             (outcome-of-run-p outcome)))
  :use (:instance interpret-crate-when-adjusted-crate-typing-p
                  (crate (crate-adjust crate typings))
                  (typings (crate-adjusted-typings crate typings))))
