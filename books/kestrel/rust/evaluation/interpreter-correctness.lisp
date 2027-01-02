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

(local (include-book "kestrel/arithmetic-light/plus-and-minus" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ interpreter-correctness
  :parents (dynamic-semantics)
  :short "The interpreter and the relation of evaluation."
  :long
  (xdoc::topstring
   (xdoc::p
    "A run of the @(see interpreter)
     that is not stuck and not out of fuel
     has a derivation of its outcome (see @(see derivations)).
     The functions @(see derive-expressions) build it.
     Conversely, an outcome that has a derivation
     is what the interpreter gives if it has enough fuel.")
   (xdoc::p
    "So a crate evaluates to an outcome of Rust
     if and only if the interpreter gives this outcome with some fuel
     (see @(tsee crate-evaluates-to-p-is-interpret-crate-gives-p)),
     and it evaluates to at most one outcome
     (see @(tsee crate-evaluates-to-one-outcome)).
     A run that gets stuck, or that does not end, has no derivation."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The derivations of the runs of the interpreter.

(defines derive-expressions
  :short "The derivation of a run of the interpreter."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is a function for each function of the interpreter,
     with the same arguments and the same recursion
     (see @(see interpret-expressions)).
     The outcome and the state after are those of the interpreter,
     and the rule says which parts it evaluated.
     An evaluation that is stuck or out of fuel has no derivation;
     what these functions give for it has no meaning."))
  :flag-local nil
  :ruler-extenders :all
  :hints (("Goal" :in-theory (enable nfix len)))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-expression ((expr rust$::expressionp)
                             (ext extension-optionp)
                             (env eval-envp)
                             (st eval-statep)
                             (fuel natp))
    :returns (deriv expression-derivationp)
    :measure (interpreter-measure fuel (expression-parts-size expr) 1)
    :short "The derivation of a run for an expression in a value context."
    (b* (((mv outcome new-st) (interpret-expression expr ext env st fuel))
         ((eval-env env) env)
         ((when (expression-literal-val expr))
          (make-expression-derivation :outcome outcome
                                      :state-after new-st
                                      :rule (expression-rule-literal)))
         ((when (expression-local-place-p expr env.locals))
          (make-expression-derivation
           :outcome outcome
           :state-after new-st
           :rule (expression-rule-read
                  (derive-place expr ext (place-use-other) env st fuel))))
         (rule
          (rust$::expression-case
           expr

           :path-expression
           (expression-rule-unit-constructor)

           :grouped-expression
           (expression-rule-grouped
            (derive-expression expr.expression ext env st fuel))

           :borrow-expression
           (b* ((outer-ext (extension-of-borrowed ext))
                (inner-ext (if expr.and-and
                               (extension-of-borrowed outer-ext)
                             outer-ext)))
             (expression-rule-borrow
              (derive-place expr.expression
                            inner-ext
                            (make-place-use-borrow :mut expr.mut
                                                   :operand expr.expression)
                            env
                            st
                            fuel)))

           :negation-expression
           (expression-rule-negation
            (derive-expression expr.expression nil env st fuel))

           :type-cast-expression
           (expression-rule-cast
            (derive-expression expr.expression
                               (extension-of-part ext)
                               env
                               st
                               fuel))

           :arithmetic-or-logical-expression
           (b* ((left (derive-expression expr.left nil env st fuel))
                ((expression-derivation left) left))
             (make-expression-rule-arithmetic-or-logical
              :left left
              :right (expression-outcome-case
                      left.outcome
                      :stop nil
                      :value (derive-expression expr.right
                                                nil
                                                env
                                                left.state-after
                                                fuel))))

           :comparison-expression
           (b* ((left (derive-expression expr.left nil env st fuel))
                ((expression-derivation left) left))
             (make-expression-rule-comparison
              :left left
              :right (expression-outcome-case
                      left.outcome
                      :stop nil
                      :value (derive-expression expr.right
                                                nil
                                                env
                                                left.state-after
                                                fuel))))

           :lazy-boolean-expression
           (b* (((mv scope st) (eval-state-enter-scope st))
                (left (derive-expression expr.left
                                         nil
                                         (change-eval-env env :scope scope)
                                         st
                                         fuel))
                ((expression-derivation left) left)
                (evaluate-right
                 (expression-outcome-case
                  left.outcome
                  :stop nil
                  :value (and (val-case left.outcome.value :bool)
                              (rust$::lazy-boolean-operator-case
                               expr.operator
                               :or (not (val-bool->value left.outcome.value))
                               :and (val-bool->value left.outcome.value)))))
                ((unless evaluate-right)
                 (make-expression-rule-lazy-boolean :left left :right nil))
                (st (eval-state-exit-scope left.state-after))
                ((mv scope st) (eval-state-enter-scope st)))
             (make-expression-rule-lazy-boolean
              :left left
              :right (derive-expression expr.right
                                        nil
                                        (change-eval-env env :scope scope)
                                        st
                                        fuel)))

           :assignment-expression
           (b* ((right (derive-expression expr.right nil env st fuel))
                ((expression-derivation right) right))
             (make-expression-rule-assignment
              :right right
              :left (expression-outcome-case
                     right.outcome
                     :stop nil
                     :value (derive-place expr.left
                                          nil
                                          (place-use-other)
                                          env
                                          right.state-after
                                          fuel))))

           :compound-assignment-expression
           (b* ((right (derive-expression expr.right nil env st fuel))
                ((expression-derivation right) right))
             (make-expression-rule-compound-assignment
              :right right
              :left (expression-outcome-case
                     right.outcome
                     :stop nil
                     :value (derive-place expr.left
                                          nil
                                          (place-use-other)
                                          env
                                          right.state-after
                                          fuel))))

           :tuple-expression
           (expression-rule-tuple
            (derive-expression-list expr.elements
                                    (extension-of-part ext)
                                    env
                                    st
                                    fuel))

           :array-expression
           (b* (((mv listp exprs) (expression-array-elements expr))
                ((when listp)
                 (expression-rule-array
                  (derive-expression-list exprs
                                          (extension-of-part ext)
                                          env
                                          st
                                          fuel)))
                ((mv repeatp repeated &) (expression-array-repeat expr))
                ((unless repeatp) (expression-rule-array nil)))
             (expression-rule-repeat
              (derive-expression repeated nil env st fuel)))

           :struct-expr-struct
           (b* ((fields (derive-struct-expr-field-list expr.fields
                                                       (extension-of-part ext)
                                                       env
                                                       st
                                                       fuel))
                (outcome (expression-derivation-list-outcome fields))
                (st (expression-derivation-list-state fields st)))
             (make-expression-rule-struct
              :fields fields
              :base (expression-list-outcome-case
                     outcome
                     :stop nil
                     :values (rust$::expression-option-case
                              expr.base
                              :none nil
                              :some (derive-place expr.base.val
                                                  nil
                                                  (place-use-other)
                                                  env
                                                  st
                                                  fuel)))))

           :call-expression
           (b* (((when (eq (callee-kind expr.function env.declarations)
                           :constructor))
                 (expression-rule-constructor-call
                  (derive-expression-list
                   expr.arguments
                   (extension-of-constructor-argument ext env.version)
                   env
                   st
                   fuel)))
                ((mv & item) (callee-function expr.function env.items))
                (arguments
                 (derive-expression-list expr.arguments nil env st fuel))
                (outcome (expression-derivation-list-outcome arguments))
                (st (expression-derivation-list-state arguments st)))
             (make-expression-rule-function-call
              :arguments arguments
              :function (expression-list-outcome-case
                         outcome
                         :stop nil
                         :values (derive-function item
                                                  outcome.values
                                                  env
                                                  st
                                                  fuel))))

           :break-expression
           (expression-rule-break
            (rust$::expression-option-case
             expr.expression
             :none nil
             :some (derive-expression expr.expression.val nil env st fuel)))

           :continue-expression
           (expression-rule-continue)

           :return-expression
           (expression-rule-return
            (rust$::expression-option-case
             expr.expression
             :none nil
             :some (derive-expression expr.expression.val nil env st fuel)))

           :block-expression
           (expression-rule-block (derive-block expr.block ext env st fuel))

           :label-block-expression
           (expression-rule-label-block
            (derive-block expr.block ext env st fuel))

           :infinite-loop-expression
           (expression-rule-infinite-loop
            (derive-infinite-loop expr.label expr.block env st fuel))

           :predicate-loop-expression
           (expression-rule-predicate-loop
            (derive-predicate-loop expr.label
                                   expr.conditions
                                   expr.block
                                   env
                                   st
                                   fuel))

           :if-expression
           (b* (((mv scope st) (eval-state-enter-scope st))
                (condition-scope (if (temporaries-end-early-p env.edition)
                                     scope
                                   env.scope))
                (condition
                 (derive-condition expr.conditions
                                   scope
                                   (change-eval-env env
                                                    :scope condition-scope)
                                   st
                                   fuel))
                ((condition-derivation condition) condition))
             (condition-outcome-case
              condition.outcome
              :stop (make-expression-rule-if :condition condition
                                             :block nil
                                             :else nil)
              :holds
              (make-expression-rule-if
               :condition condition
               :block (derive-block expr.block
                                    (extension-of-part ext)
                                    (change-eval-env
                                     env
                                     :locals condition.outcome.locals
                                     :scope scope)
                                    condition.state-after
                                    fuel)
               :else nil)
              :fails
              (b* ((st (eval-state-exit-scope condition.state-after))
                   ((mv scope st) (eval-state-enter-scope st)))
                (make-expression-rule-if
                 :condition condition
                 :block nil
                 :else (rust$::expression-option-case
                        expr.else
                        :none nil
                        :some (derive-expression
                               expr.else.val
                               (extension-of-part ext)
                               (change-eval-env env :scope scope)
                               st
                               fuel))))))

           :match-expression
           (b* ((scrutinee
                 (derive-place expr.scrutinee
                               nil
                               (make-place-use-match
                                :patterns (match-arm-list-patterns expr.arms)
                                :scrutinee expr.scrutinee)
                               env
                               st
                               fuel))
                ((place-derivation scrutinee) scrutinee))
             (make-expression-rule-match
              :scrutinee scrutinee
              :candidates
              (place-outcome-case
               scrutinee.outcome
               :stop nil
               :place (b* (((mv stop? candidates)
                            (match-candidates expr.arms
                                              scrutinee.outcome.place
                                              scrutinee.state-after
                                              env.declarations))
                           ((when stop?) nil))
                        (derive-match-candidate-list candidates
                                                     (extension-of-part ext)
                                                     env
                                                     scrutinee.state-after
                                                     fuel)))))

           :otherwise
           (expression-rule-literal))))
      (make-expression-derivation :outcome outcome
                                  :state-after new-st
                                  :rule rule)))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-expression-list ((exprs rust$::expression-listp)
                                  (ext extension-optionp)
                                  (env eval-envp)
                                  (st eval-statep)
                                  (fuel natp))
    :returns (derivs expression-derivation-listp)
    :measure (interpreter-measure fuel (rust$::expression-list-count exprs) 0)
    :short "The derivations of a run for some expressions in value contexts."
    (b* (((when (endp exprs)) nil)
         (first (derive-expression (car exprs) ext env st fuel))
         ((expression-derivation first) first))
      (expression-outcome-case
       first.outcome
       :stop (list first)
       :value (cons first
                    (derive-expression-list (cdr exprs)
                                            ext
                                            env
                                            first.state-after
                                            fuel)))))

  (define derive-struct-expr-field-list
    ((fields rust$::struct-expr-field-listp)
     (ext extension-optionp)
     (env eval-envp)
     (st eval-statep)
     (fuel natp))
    :returns (derivs expression-derivation-listp)
    :measure (interpreter-measure fuel
                                  (rust$::struct-expr-field-list-count fields)
                                  0)
    :short "The derivations of a run for the fields of a struct expression."
    (b* (((when (endp fields)) nil)
         (first (derive-expression (struct-expr-field-value (car fields))
                                   ext
                                   env
                                   st
                                   fuel))
         ((expression-derivation first) first))
      (expression-outcome-case
       first.outcome
       :stop (list first)
       :value (cons first
                    (derive-struct-expr-field-list (cdr fields)
                                                   ext
                                                   env
                                                   first.state-after
                                                   fuel)))))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-place ((expr rust$::expressionp)
                        (ext extension-optionp)
                        (use place-usep)
                        (env eval-envp)
                        (st eval-statep)
                        (fuel natp))
    :returns (deriv place-derivationp)
    :measure (interpreter-measure
              fuel
              (expression-parts-size expr)
              (if (expression-local-place-p expr (eval-env->locals env)) 0 2))
    :short "The derivation of a run for an expression in a place context."
    (b* (((mv outcome new-st) (interpret-place expr ext use env st fuel))
         ((eval-env env) env)
         ((unless (expression-local-place-p expr env.locals))
          (make-place-derivation
           :outcome outcome
           :state-after new-st
           :rule (place-rule-temporary
                  (derive-expression expr ext env st fuel))))
         (rule
          (rust$::expression-case
           expr

           :path-expression
           (place-rule-local)

           :grouped-expression
           (place-rule-grouped
            (derive-place expr.expression ext use env st fuel))

           :dereference-expression
           (place-rule-dereference (derive-place expr.expression
                                                 (extension-of-base ext)
                                                 (place-use-other)
                                                 env
                                                 st
                                                 fuel))

           :field-expression
           (place-rule-field (derive-place expr.expression
                                           (extension-of-base ext)
                                           use
                                           env
                                           st
                                           fuel))

           :tuple-indexing-expression
           (place-rule-field (derive-place expr.expression
                                           (extension-of-base ext)
                                           use
                                           env
                                           st
                                           fuel))

           :index-expression
           (b* ((operand (derive-place expr.expression
                                       (extension-of-base ext)
                                       use
                                       env
                                       st
                                       fuel))
                ((place-derivation operand) operand))
             (make-place-rule-index
              :operand operand
              :index (place-outcome-case
                      operand.outcome
                      :stop nil
                      :place (derive-expression expr.index
                                                nil
                                                env
                                                operand.state-after
                                                fuel))))

           :otherwise
           (place-rule-local))))
      (make-place-derivation :outcome outcome
                             :state-after new-st
                             :rule rule)))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-condition ((conditions rust$::conditionsp)
                            (scope natp)
                            (env eval-envp)
                            (st eval-statep)
                            (fuel natp))
    :returns (deriv condition-derivationp)
    :measure (interpreter-measure fuel (rust$::conditions-count conditions) 0)
    :short "The derivation of a run for a condition."
    (b* (((mv outcome new-st)
          (interpret-condition conditions scope env st fuel))
         (rule
          (rust$::conditions-case
           conditions
           :expression
           (b* (((mv scope st) (eval-state-enter-scope st)))
             (condition-rule-expression
              (derive-expression conditions.expression
                                 nil
                                 (change-eval-env env :scope scope)
                                 st
                                 fuel)))
           :let-chain
           (b* (((mv okp pattern scrutinee) (conditions-let conditions))
                ((unless okp)
                 (condition-rule-expression
                  (make-expression-derivation
                   :outcome (expression-outcome-value (val-unit))
                   :state-after st
                   :rule (expression-rule-literal)))))
             (condition-rule-let
              (derive-place scrutinee
                            nil
                            (make-place-use-match :patterns (list pattern)
                                                  :scrutinee scrutinee)
                            env
                            st
                            fuel))))))
      (make-condition-derivation :outcome outcome
                                 :state-after new-st
                                 :rule rule)))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-match-candidate-list ((candidates match-candidate-listp)
                                       (ext extension-optionp)
                                       (env eval-envp)
                                       (st eval-statep)
                                       (fuel natp))
    :returns (derivs match-candidate-derivation-listp)
    :measure (interpreter-measure fuel
                                  (match-candidate-list-size candidates)
                                  (len candidates))
    :short "The derivations of a run for the candidates of a @('match'),
            up to the last that is tried."
    (b* (((eval-env env) env)
         ((when (endp candidates)) nil)
         ((match-candidate candidate) (car candidates))
         ((rust$::match-arm arm) candidate.arm)
         ((mv scope st) (eval-state-enter-scope st)))
      (rust$::conditions-option-case
       arm.guard
       :none (b* (((mv stop? locals st)
                   (bindings-allocate candidate.way scope env.locals st)))
               (list (make-match-candidate-derivation
                      :guard nil
                      :body (derive-match-body stop?
                                               arm.body
                                               ext
                                               (change-eval-env env
                                                                :locals locals
                                                                :scope scope)
                                               st
                                               fuel))))
       :some
       (b* (((unless (rust$::conditions-case arm.guard.val :expression)) nil)
            (guard-expr
             (rust$::conditions-expression->expression arm.guard.val))
            (refs (pattern-binding-list-by-ref t candidate.way))
            (values (pattern-binding-list-by-ref nil candidate.way))
            ((mv stop? locals st)
             (bindings-allocate refs scope env.locals st))
            ((when stop?)
             (list (make-match-candidate-derivation :guard nil :body nil)))
            (guard-locals (bindings-places values locals))
            ((mv guard-scope st) (eval-state-enter-scope st))
            (guard (derive-expression guard-expr
                                      nil
                                      (change-eval-env env
                                                       :locals guard-locals
                                                       :scope guard-scope)
                                      st
                                      fuel))
            ((expression-derivation guard) guard)
            (st (eval-state-exit-scope guard.state-after)))
         (expression-outcome-case
          guard.outcome
          :stop (list (make-match-candidate-derivation :guard guard :body nil))
          :value
          (b* (((when (and (val-case guard.outcome.value :bool)
                           (val-bool->value guard.outcome.value)))
                (b* (((mv stop? locals st)
                      (bindings-allocate values scope locals st)))
                  (list (make-match-candidate-derivation
                         :guard guard
                         :body (derive-match-body
                                stop?
                                arm.body
                                ext
                                (change-eval-env env
                                                 :locals locals
                                                 :scope scope)
                                st
                                fuel))))))
            (cons (make-match-candidate-derivation :guard guard :body nil)
                  (derive-match-candidate-list (cdr candidates)
                                               ext
                                               env
                                               (eval-state-exit-scope st)
                                               fuel))))))))

  (define derive-match-body ((stop? stop-optionp)
                             (body rust$::expressionp)
                             (ext extension-optionp)
                             (env eval-envp)
                             (st eval-statep)
                             (fuel natp))
    :returns (deriv? expression-derivation-optionp)
    :measure (interpreter-measure fuel (expression-parts-size body) 2)
    :short "The derivation of a run for the body of an arm of a @('match'),
            or none if making the bindings stopped."
    (b* (((when (stop-option-fix stop?)) nil))
      (derive-expression body ext env st fuel)))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-infinite-loop ((label rust$::lifetime-optionp)
                                (block rust$::block-expressionp)
                                (env eval-envp)
                                (st eval-statep)
                                (fuel natp))
    :returns (derivs block-derivation-listp)
    :measure (interpreter-measure fuel 0 0)
    :short "The derivations of a run for the iterations of a @('loop')."
    (b* (((when (zp fuel)) nil)
         (fuel (1- fuel))
         ((mv scope st) (eval-state-enter-scope st))
         (first (derive-block block
                              nil
                              (change-eval-env env :scope scope)
                              st
                              fuel))
         ((block-derivation first) first)
         (st (eval-state-exit-scope first.state-after))
         (outcome? (loop-outcome-after label first.outcome)))
      (expression-outcome-option-case
       outcome?
       :some (list first)
       :none (cons first (derive-infinite-loop label block env st fuel)))))

  (define derive-predicate-loop ((label rust$::lifetime-optionp)
                                 (conditions rust$::conditionsp)
                                 (block rust$::block-expressionp)
                                 (env eval-envp)
                                 (st eval-statep)
                                 (fuel natp))
    :returns (derivs predicate-loop-iteration-derivation-listp)
    :measure (interpreter-measure fuel 0 0)
    :short "The derivations of a run for the iterations of a @('while')."
    (b* (((when (zp fuel)) nil)
         (fuel (1- fuel))
         ((mv scope st) (eval-state-enter-scope st))
         (env1 (change-eval-env env :scope scope))
         (condition (derive-condition conditions scope env1 st fuel))
         ((condition-derivation condition) condition)
         ((mv sub? outcome? st)
          (condition-outcome-case
           condition.outcome
           :fails (mv nil
                      (expression-outcome-value (val-unit))
                      condition.state-after)
           :stop (mv nil
                     (loop-outcome-after
                      label
                      (expression-outcome-stop condition.outcome.stop))
                     condition.state-after)
           :holds (b* ((sub (derive-block block
                                          nil
                                          (change-eval-env
                                           env1
                                           :locals condition.outcome.locals)
                                          condition.state-after
                                          fuel))
                       ((block-derivation sub) sub))
                    (mv sub
                        (loop-outcome-after label sub.outcome)
                        sub.state-after))))
         (first (make-predicate-loop-iteration-derivation :condition condition
                                                          :block sub?))
         (st (eval-state-exit-scope st)))
      (expression-outcome-option-case
       outcome?
       :some (list first)
       :none (cons first
                   (derive-predicate-loop label
                                          conditions
                                          block
                                          env
                                          st
                                          fuel)))))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-block ((block rust$::block-expressionp)
                        (ext extension-optionp)
                        (env eval-envp)
                        (st eval-statep)
                        (fuel natp))
    :returns (deriv block-derivationp)
    :measure (interpreter-measure fuel (rust$::block-expression-count block) 0)
    :short "The derivation of a run for a block."
    (b* (((mv outcome new-st) (interpret-block block ext env st fuel))
         ((eval-env env) env)
         ((mv scope st) (eval-state-enter-scope st))
         (statements (derive-statement-list (block-statements block)
                                            scope
                                            env
                                            st
                                            fuel))
         (statements-outcome
          (statement-derivation-list-outcome statements env.locals))
         (st (statement-derivation-list-state statements st))
         (tail? (block-tail block))
         (tail
          (statement-outcome-case
           statements-outcome
           :stop nil
           :locals
           (rust$::expression-option-case
            tail?
            :none nil
            :some
            (b* (((mv tail-scope st)
                  (if (temporaries-end-early-p env.edition)
                      (eval-state-enter-scope st)
                    (mv env.scope st))))
              (derive-expression tail?.val
                                 (extension-of-part ext)
                                 (change-eval-env
                                  env
                                  :locals statements-outcome.locals
                                  :scope tail-scope)
                                 st
                                 fuel))))))
      (make-block-derivation :outcome outcome
                             :state-after new-st
                             :statements statements
                             :tail tail)))

  (define derive-statement-list ((stmts rust$::statement-listp)
                                 (scope natp)
                                 (env eval-envp)
                                 (st eval-statep)
                                 (fuel natp))
    :returns (derivs statement-derivation-listp)
    :measure (interpreter-measure fuel (rust$::statement-list-count stmts) 0)
    :short "The derivations of a run for some statements."
    (b* (((when (endp stmts)) nil)
         (first (derive-statement (car stmts) scope env st fuel))
         ((statement-derivation first) first))
      (statement-outcome-case
       first.outcome
       :stop (list first)
       :locals (cons first
                     (derive-statement-list
                      (cdr stmts)
                      scope
                      (change-eval-env env :locals first.outcome.locals)
                      first.state-after
                      fuel)))))

  (define derive-statement ((stmt rust$::statementp)
                            (scope natp)
                            (env eval-envp)
                            (st eval-statep)
                            (fuel natp))
    :returns (deriv statement-derivationp)
    :measure (interpreter-measure fuel (rust$::statement-count stmt) 0)
    :short "The derivation of a run for a statement."
    (b* (((mv outcome new-st) (interpret-statement stmt scope env st fuel))
         ((mv temporaries st) (eval-state-enter-scope st))
         (env (change-eval-env env :scope temporaries))
         (rule
          (rust$::statement-case
           stmt
           :let-statement
           (rust$::expression-option-case
            stmt.expression
            :none (statement-rule-empty)
            :some
            (statement-rule-let
             (derive-place
              stmt.expression.val
              (extension-of-let scope stmt.pattern)
              (make-place-use-match
               :patterns (list (pattern-of-no-top-alt stmt.pattern))
               :scrutinee stmt.expression.val)
              env
              st
              fuel)))
           :expression-statement
           (statement-rule-expression
            (derive-expression stmt.expression nil env st fuel))
           :otherwise
           (statement-rule-empty))))
      (make-statement-derivation :outcome outcome
                                 :state-after new-st
                                 :rule rule)))

  ;;;;;;;;;;;;;;;;;;;;

  (define derive-function ((item rust$::itemp)
                           (vals val-listp)
                           (env eval-envp)
                           (st eval-statep)
                           (fuel natp))
    :returns (deriv function-derivationp)
    :measure (interpreter-measure fuel 0 0)
    :short "The derivation of a run of a function."
    (b* (((mv outcome new-st) (interpret-function item vals env st fuel))
         (body
          (b* (((when (zp fuel)) nil)
               (fuel (1- fuel))
               ((unless (rust$::item-case item :function)) nil)
               (parameters (rust$::function->parameters item))
               (body? (rust$::function->body item))
               ((unless body?) nil)
               ((mv scope st) (eval-state-enter-scope st))
               ((mv stop? locals st)
                (parameters-allocate parameters
                                     vals
                                     scope
                                     nil
                                     st
                                     (eval-env->declarations env)))
               ((when stop?) nil)
               ((mv temporaries st) (eval-state-enter-scope st)))
            (derive-block (rust$::block-expression-option-some->val body?)
                          nil
                          (change-eval-env env
                                           :locals locals
                                           :scope temporaries)
                          st
                          fuel))))
      (make-function-derivation :outcome outcome
                                :state-after new-st
                                :body body)))

  ;;;;;;;;;;;;;;;;;;;;

  :verify-guards :after-returns)

(define derive-crate ((crate rust$::cratep)
                      (version versionp)
                      (edition editionp)
                      (overflow-checks booleanp)
                      (fuel natp))
  :returns (deriv function-derivationp)
  :short "The derivation of a run of a crate."
  (b* (((mv & env) (crate-eval-env crate version edition overflow-checks))
       ((mv & item) (item-list-function "main" (rust$::crate->items crate))))
    (derive-function item nil env (eval-state-initial) fuel))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The proofs below are by induction on the interpreter, on the functions
; that build derivations, or on the judgments. In each case of an induction
; we expand the calls of the function of the case, in these three forms,
; and leave all other functions of the three cliques closed.

(local
 (defconst *evaluation-functions*
   '((interpret-expression
      derive-expression
      expression-evaluation-p)
     (interpret-expression-list
      derive-expression-list
      expression-list-evaluation-p)
     (interpret-struct-expr-field-list
      derive-struct-expr-field-list
      struct-expr-field-list-evaluation-p)
     (interpret-place
      derive-place
      place-evaluation-p)
     (interpret-condition
      derive-condition
      condition-evaluation-p)
     (interpret-match-candidate-list
      derive-match-candidate-list
      match-candidate-list-evaluation-p)
     (interpret-match-body
      derive-match-body
      match-body-evaluation-p)
     (interpret-infinite-loop
      derive-infinite-loop
      infinite-loop-evaluation-p)
     (interpret-predicate-loop
      derive-predicate-loop
      predicate-loop-evaluation-p)
     (interpret-block
      derive-block
      block-evaluation-p)
     (interpret-statement-list
      derive-statement-list
      statement-list-evaluation-p)
     (interpret-statement
      derive-statement
      statement-evaluation-p)
     (interpret-function
      derive-function
      function-evaluation-p))))

(local
 (defun evaluation-functions-with (fn rows)
   (declare (xargs :mode :program))
   (cond ((endp rows) nil)
         ((member-eq fn (car rows)) (car rows))
         (t (evaluation-functions-with fn (cdr rows))))))

(local
 (defun expand-calls (fns world)
   (declare (xargs :mode :program))
   (if (endp fns)
       nil
     (cons `(:free (stop? fuel deriv deriv? derivs outcome new-st)
                   (,(car fns) ,@(acl2::formals (car fns) world)))
           (expand-calls (cdr fns) world)))))

(local
 (defun flag-expand-hint (clause world)
   (declare (xargs :mode :program))
   (b* ((fn (flag::find-flag-is-hyp clause))
        ((unless fn) nil)
        (fns (evaluation-functions-with fn *evaluation-functions*)))
     `(:expand ,(expand-calls fns world)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel stop-option-fix-when-stop
  (implies stop?
           (equal (stop-option-fix stop?)
                  (stop-fix stop?)))
  :enable stop-option-fix)

; A stop that is not one of Rust is not caught:
; it goes through loops, labeled blocks, and functions.

(defrulel loop-outcome-after-when-not-of-rust
  (implies (not (expression-outcome-of-rust-p outcome))
           (equal (loop-outcome-after label outcome)
                  (expression-outcome-fix outcome)))
  :enable (loop-outcome-after expression-outcome-of-rust-p stop-of-rust-p))

(defrulel label-block-outcome-when-not-of-rust
  (implies (not (expression-outcome-of-rust-p outcome))
           (equal (label-block-outcome label outcome)
                  (expression-outcome-fix outcome)))
  :enable (label-block-outcome expression-outcome-of-rust-p stop-of-rust-p))

(defrulel function-outcome-when-not-of-rust
  (implies (not (expression-outcome-of-rust-p outcome))
           (equal (function-outcome outcome)
                  (expression-outcome-fix outcome)))
  :enable (function-outcome expression-outcome-of-rust-p stop-of-rust-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection interpreter-fuel
  :short "More fuel does not change the outcome of a run,
          nor the state after it, unless the run is out of fuel."

  (defthm-interpret-expressions-flag
    (defthm interpret-expression-of-more-fuel
      (b* (((mv outcome &) (interpret-expression expr ext env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-expression expr ext env st (+ extra fuel))
                        (interpret-expression expr ext env st fuel))))
      :flag interpret-expression)
    (defthm interpret-expression-list-of-more-fuel
      (b* (((mv outcome &) (interpret-expression-list exprs ext env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-list-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-expression-list exprs
                                                   ext
                                                   env
                                                   st
                                                   (+ extra fuel))
                        (interpret-expression-list exprs ext env st fuel))))
      :flag interpret-expression-list)
    (defthm interpret-struct-expr-field-list-of-more-fuel
      (b* (((mv outcome &)
            (interpret-struct-expr-field-list fields ext env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-list-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-struct-expr-field-list fields
                                                          ext
                                                          env
                                                          st
                                                          (+ extra fuel))
                        (interpret-struct-expr-field-list fields
                                                          ext
                                                          env
                                                          st
                                                          fuel))))
      :flag interpret-struct-expr-field-list)
    (defthm interpret-place-of-more-fuel
      (b* (((mv outcome &) (interpret-place expr ext use env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (place-outcome-stop (stop-out-of-fuel)))))
                 (equal (interpret-place expr ext use env st (+ extra fuel))
                        (interpret-place expr ext use env st fuel))))
      :flag interpret-place)
    (defthm interpret-condition-of-more-fuel
      (b* (((mv outcome &) (interpret-condition conditions scope env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (condition-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-condition conditions
                                             scope
                                             env
                                             st
                                             (+ extra fuel))
                        (interpret-condition conditions scope env st fuel))))
      :flag interpret-condition)
    (defthm interpret-match-candidate-list-of-more-fuel
      (b* (((mv outcome &)
            (interpret-match-candidate-list candidates ext env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-match-candidate-list candidates
                                                        ext
                                                        env
                                                        st
                                                        (+ extra fuel))
                        (interpret-match-candidate-list candidates
                                                        ext
                                                        env
                                                        st
                                                        fuel))))
      :flag interpret-match-candidate-list)
    (defthm interpret-match-body-of-more-fuel
      (b* (((mv outcome &) (interpret-match-body stop? body ext env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-match-body stop?
                                              body
                                              ext
                                              env
                                              st
                                              (+ extra fuel))
                        (interpret-match-body stop? body ext env st fuel))))
      :flag interpret-match-body)
    (defthm interpret-infinite-loop-of-more-fuel
      (b* (((mv outcome &) (interpret-infinite-loop label block env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-infinite-loop label
                                                 block
                                                 env
                                                 st
                                                 (+ extra fuel))
                        (interpret-infinite-loop label block env st fuel))))
      :flag interpret-infinite-loop)
    (defthm interpret-predicate-loop-of-more-fuel
      (b* (((mv outcome &)
            (interpret-predicate-loop label conditions block env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-predicate-loop label
                                                  conditions
                                                  block
                                                  env
                                                  st
                                                  (+ extra fuel))
                        (interpret-predicate-loop label
                                                  conditions
                                                  block
                                                  env
                                                  st
                                                  fuel))))
      :flag interpret-predicate-loop)
    (defthm interpret-block-of-more-fuel
      (b* (((mv outcome &) (interpret-block block ext env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-block block ext env st (+ extra fuel))
                        (interpret-block block ext env st fuel))))
      :flag interpret-block)
    (defthm interpret-statement-list-of-more-fuel
      (b* (((mv outcome &) (interpret-statement-list stmts scope env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (statement-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-statement-list stmts
                                                  scope
                                                  env
                                                  st
                                                  (+ extra fuel))
                        (interpret-statement-list stmts scope env st fuel))))
      :flag interpret-statement-list)
    (defthm interpret-statement-of-more-fuel
      (b* (((mv outcome &) (interpret-statement stmt scope env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (statement-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-statement stmt scope env st (+ extra fuel))
                        (interpret-statement stmt scope env st fuel))))
      :flag interpret-statement)
    (defthm interpret-function-of-more-fuel
      (b* (((mv outcome &) (interpret-function item vals env st fuel)))
        (implies (and (natp fuel)
                      (natp extra)
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel)))))
                 (equal (interpret-function item vals env st (+ extra fuel))
                        (interpret-function item vals env st fuel))))
      :flag interpret-function)
    :hints ((flag-expand-hint clause world))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The outcome and the state after of what the functions above build
; are those of the interpreter.

(defrulel outcome-and-state-after-of-derive-expression
  (b* (((mv outcome new-st) (interpret-expression expr ext env st fuel))
       ((expression-derivation deriv)
        (derive-expression expr ext env st fuel)))
    (and (equal deriv.outcome outcome)
         (equal deriv.state-after new-st)))
  :expand (derive-expression expr ext env st fuel))

(defrulel outcome-and-state-after-of-derive-place
  (b* (((mv outcome new-st) (interpret-place expr ext use env st fuel))
       ((place-derivation deriv) (derive-place expr ext use env st fuel)))
    (and (equal deriv.outcome outcome)
         (equal deriv.state-after new-st)))
  :expand (derive-place expr ext use env st fuel))

(defrulel outcome-and-state-after-of-derive-condition
  (b* (((mv outcome new-st) (interpret-condition conditions scope env st fuel))
       ((condition-derivation deriv)
        (derive-condition conditions scope env st fuel)))
    (and (equal deriv.outcome outcome)
         (equal deriv.state-after new-st)))
  :expand (derive-condition conditions scope env st fuel))

(defrulel outcome-and-state-after-of-derive-block
  (b* (((mv outcome new-st) (interpret-block block ext env st fuel))
       ((block-derivation deriv) (derive-block block ext env st fuel)))
    (and (equal deriv.outcome outcome)
         (equal deriv.state-after new-st)))
  :expand (derive-block block ext env st fuel))

(defrulel outcome-and-state-after-of-derive-statement
  (b* (((mv outcome new-st) (interpret-statement stmt scope env st fuel))
       ((statement-derivation deriv)
        (derive-statement stmt scope env st fuel)))
    (and (equal deriv.outcome outcome)
         (equal deriv.state-after new-st)))
  :expand (derive-statement stmt scope env st fuel))

(defrulel outcome-and-state-after-of-derive-function
  (b* (((mv outcome new-st) (interpret-function item vals env st fuel))
       ((function-derivation deriv) (derive-function item vals env st fuel)))
    (and (equal deriv.outcome outcome)
         (equal deriv.state-after new-st)))
  :expand (derive-function item vals env st fuel))

(local
 (defthm-derive-expressions-flag
   (defthm outcome-and-state-of-derive-expression-list
     (b* (((mv outcome new-st)
           (interpret-expression-list exprs ext env st fuel))
          (derivs (derive-expression-list exprs ext env st fuel)))
       (and (equal (expression-derivation-list-outcome derivs) outcome)
            (equal (expression-derivation-list-state derivs st) new-st)))
     :flag derive-expression-list)
   (defthm outcome-and-state-of-derive-struct-expr-field-list
     (b* (((mv outcome new-st)
           (interpret-struct-expr-field-list fields ext env st fuel))
          (derivs (derive-struct-expr-field-list fields ext env st fuel)))
       (and (equal (expression-derivation-list-outcome derivs) outcome)
            (equal (expression-derivation-list-state derivs st) new-st)))
     :flag derive-struct-expr-field-list)
   (defthm outcome-and-state-of-derive-statement-list
     (b* (((mv outcome new-st)
           (interpret-statement-list stmts scope env st fuel))
          (derivs (derive-statement-list stmts scope env st fuel))
          (locals (eval-env->locals env)))
       (and (equal (statement-derivation-list-outcome derivs locals) outcome)
            (equal (statement-derivation-list-state derivs st) new-st)))
     :flag derive-statement-list)
   :skip-others t
   :hints (("Goal" :in-theory (enable expression-derivation-list-outcome
                                      expression-derivation-list-state
                                      statement-derivation-list-outcome
                                      statement-derivation-list-state))
           (flag-expand-hint clause world))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection interpreter-soundness
  :short "A run whose outcome is one of Rust has a derivation."

  (defthm-derive-expressions-flag
    (defthm interpret-expression-sound
      (b* (((mv outcome &) (interpret-expression expr ext env st fuel))
           (deriv (derive-expression expr ext env st fuel)))
        (implies (expression-outcome-of-rust-p outcome)
                 (expression-evaluation-p expr ext env st deriv)))
      :flag derive-expression)
    (defthm interpret-expression-list-sound
      (b* (((mv outcome &) (interpret-expression-list exprs ext env st fuel))
           (derivs (derive-expression-list exprs ext env st fuel)))
        (implies (expression-list-outcome-of-rust-p outcome)
                 (expression-list-evaluation-p exprs ext env st derivs)))
      :flag derive-expression-list)
    (defthm interpret-struct-expr-field-list-sound
      (b* (((mv outcome &)
            (interpret-struct-expr-field-list fields ext env st fuel))
           (derivs (derive-struct-expr-field-list fields ext env st fuel)))
        (implies (expression-list-outcome-of-rust-p outcome)
                 (struct-expr-field-list-evaluation-p fields
                                                      ext
                                                      env
                                                      st
                                                      derivs)))
      :flag derive-struct-expr-field-list)
    (defthm interpret-place-sound
      (b* (((mv outcome &) (interpret-place expr ext use env st fuel))
           (deriv (derive-place expr ext use env st fuel)))
        (implies (place-outcome-of-rust-p outcome)
                 (place-evaluation-p expr ext use env st deriv)))
      :flag derive-place)
    (defthm interpret-condition-sound
      (b* (((mv outcome &) (interpret-condition conditions scope env st fuel))
           (deriv (derive-condition conditions scope env st fuel)))
        (implies (condition-outcome-of-rust-p outcome)
                 (condition-evaluation-p conditions scope env st deriv)))
      :flag derive-condition)
    (defthm interpret-match-candidate-list-sound
      (b* (((mv outcome new-st)
            (interpret-match-candidate-list candidates ext env st fuel))
           (derivs (derive-match-candidate-list candidates ext env st fuel)))
        (implies (expression-outcome-of-rust-p outcome)
                 (match-candidate-list-evaluation-p candidates
                                                    ext
                                                    env
                                                    st
                                                    derivs
                                                    outcome
                                                    new-st)))
      :flag derive-match-candidate-list)
    (defthm interpret-match-body-sound
      (b* (((mv outcome new-st)
            (interpret-match-body stop? body ext env st fuel))
           (deriv? (derive-match-body stop? body ext env st fuel)))
        (implies (expression-outcome-of-rust-p outcome)
                 (match-body-evaluation-p stop?
                                          body
                                          ext
                                          env
                                          st
                                          deriv?
                                          outcome
                                          new-st)))
      :flag derive-match-body)
    (defthm interpret-infinite-loop-sound
      (b* (((mv outcome new-st)
            (interpret-infinite-loop label block env st fuel))
           (derivs (derive-infinite-loop label block env st fuel)))
        (implies (expression-outcome-of-rust-p outcome)
                 (infinite-loop-evaluation-p label
                                             block
                                             env
                                             st
                                             derivs
                                             outcome
                                             new-st)))
      :flag derive-infinite-loop)
    (defthm interpret-predicate-loop-sound
      (b* (((mv outcome new-st)
            (interpret-predicate-loop label conditions block env st fuel))
           (derivs
            (derive-predicate-loop label conditions block env st fuel)))
        (implies (expression-outcome-of-rust-p outcome)
                 (predicate-loop-evaluation-p label
                                              conditions
                                              block
                                              env
                                              st
                                              derivs
                                              outcome
                                              new-st)))
      :flag derive-predicate-loop)
    (defthm interpret-block-sound
      (b* (((mv outcome &) (interpret-block block ext env st fuel))
           (deriv (derive-block block ext env st fuel)))
        (implies (expression-outcome-of-rust-p outcome)
                 (block-evaluation-p block ext env st deriv)))
      :flag derive-block)
    (defthm interpret-statement-list-sound
      (b* (((mv outcome &) (interpret-statement-list stmts scope env st fuel))
           (derivs (derive-statement-list stmts scope env st fuel)))
        (implies (statement-outcome-of-rust-p outcome)
                 (statement-list-evaluation-p stmts scope env st derivs)))
      :flag derive-statement-list)
    (defthm interpret-statement-sound
      (b* (((mv outcome &) (interpret-statement stmt scope env st fuel))
           (deriv (derive-statement stmt scope env st fuel)))
        (implies (statement-outcome-of-rust-p outcome)
                 (statement-evaluation-p stmt scope env st deriv)))
      :flag derive-statement)
    (defthm interpret-function-sound
      (b* (((mv outcome &) (interpret-function item vals env st fuel))
           (deriv (derive-function item vals env st fuel)))
        (implies (expression-outcome-of-rust-p outcome)
                 (function-evaluation-p item vals env st deriv)))
      :flag derive-function)
    :hints (("Goal" :in-theory (enable expression-outcome-of-rust-p
                                       expression-list-outcome-of-rust-p
                                       place-outcome-of-rust-p
                                       condition-outcome-of-rust-p
                                       statement-outcome-of-rust-p
                                       expression-derivation-gives-p
                                       place-derivation-gives-p
                                       condition-derivation-gives-p
                                       statement-derivation-gives-p
                                       block-derivation-gives-p
                                       function-derivation-gives-p
                                       expression-derivation-option-some->val
                                       place-derivation-option-some->val
                                       block-derivation-option-some->val
                                       function-derivation-option-some->val
                                       expression-outcome-option-some->val))
            (flag-expand-hint clause world))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The interpreter looks at the expression, and the judgment at the rule.
; These are the facts on expressions that a rule does not check,
; since the kind of the expression decides them.

(defrulel expression-literal-val-when-other-kind
  (implies (not (member-equal (rust$::expression-kind expr)
                              '(:literal-expression
                                :negation-expression
                                :grouped-expression)))
           (not (expression-literal-val expr)))
  :expand (expression-literal-val expr))

(defrulel expression-local-place-p-when-place-kind
  (implies (member-equal (rust$::expression-kind expr)
                         '(:dereference-expression
                           :field-expression
                           :tuple-indexing-expression
                           :index-expression))
           (expression-local-place-p expr locals))
  :expand (expression-local-place-p expr locals))

(defrulel expression-local-place-p-when-path
  (implies (rust$::expression-case expr :path-expression)
           (b* ((name (path-local-name
                       (rust$::expression-path-expression->path expr))))
             (equal (expression-local-place-p expr locals)
                    (consp (omap::assoc name (local-map-fix locals))))))
  :expand (expression-local-place-p expr locals))

(defrulel expression-local-place-p-when-other-kind
  (implies (not (member-equal (rust$::expression-kind expr)
                              '(:path-expression
                                :dereference-expression
                                :field-expression
                                :tuple-indexing-expression
                                :index-expression
                                :grouped-expression)))
           (not (expression-local-place-p expr locals)))
  :expand (expression-local-place-p expr locals))

(defrulel expression-literal-val-when-expression-local-place-p
  (implies (expression-local-place-p expr locals)
           (not (expression-literal-val expr)))
  :induct (expression-local-place-p expr locals)
  :enable (expression-local-place-p expression-literal-val))

(defrulel expression-kind-when-expression-path
  (b* (((mv okp &) (expression-path expr)))
    (implies okp
             (rust$::expression-case expr :path-expression)))
  :rule-classes :forward-chaining
  :enable expression-path)

(defrulel expression-kind-when-expression-array-elements
  (b* (((mv okp &) (expression-array-elements expr)))
    (implies okp
             (rust$::expression-case expr :array-expression)))
  :rule-classes :forward-chaining
  :enable expression-array-elements)

(defrulel expression-kind-when-expression-array-repeat
  (b* (((mv repeatp & &) (expression-array-repeat expr))
       ((mv listp &) (expression-array-elements expr)))
    (implies repeatp
             (and (rust$::expression-case expr :array-expression)
                  (not listp))))
  :rule-classes :forward-chaining
  :enable (expression-array-repeat expression-array-elements))

(defrulel conditions-kind-when-conditions-let
  (b* (((mv okp & &) (conditions-let conditions)))
    (implies okp
             (rust$::conditions-case conditions :let-chain)))
  :rule-classes :forward-chaining
  :enable conditions-let)

;;;;;;;;;;;;;;;;;;;;

; In the proof of completeness, the fuel for a construct is
; the count of its derivation, and that for a part is the count of its own,
; which is smaller. These rules replace the fuel that a part gets
; by the smaller one, for which the induction hypothesis gives the outcome.

(local
 (defmacro def-of-larger-fuel (fn formals of-rust-p)
   (b* ((of-more-fuel (acl2::packn-pos (list fn '-of-more-fuel) fn)))
     `(defrule ,(acl2::packn-pos (list fn '-of-larger-fuel) fn)
        (b* (((mv outcome1 &) (,fn ,@formals fuel1)))
          (implies (and (equal outcome1 outcome)
                        (,of-rust-p outcome)
                        (< fuel1 fuel)
                        (natp fuel1)
                        (natp fuel))
                   (equal (,fn ,@formals fuel)
                          (,fn ,@formals fuel1))))
        :use (:instance ,of-more-fuel (fuel fuel1) (extra (- fuel fuel1)))
        :enable (fix natp ,of-rust-p)
        :disable ,of-more-fuel))))

(local
 (progn
   (def-of-larger-fuel interpret-expression
     (expr ext env st)
     expression-outcome-of-rust-p)
   (def-of-larger-fuel interpret-expression-list
     (exprs ext env st)
     expression-list-outcome-of-rust-p)
   (def-of-larger-fuel interpret-struct-expr-field-list
     (fields ext env st)
     expression-list-outcome-of-rust-p)
   (def-of-larger-fuel interpret-place
     (expr ext use env st)
     place-outcome-of-rust-p)
   (def-of-larger-fuel interpret-condition
     (conditions scope env st)
     condition-outcome-of-rust-p)
   (def-of-larger-fuel interpret-match-candidate-list
     (candidates ext env st)
     expression-outcome-of-rust-p)
   (def-of-larger-fuel interpret-match-body
     (stop? body ext env st)
     expression-outcome-of-rust-p)
   (def-of-larger-fuel interpret-infinite-loop
     (label block env st)
     expression-outcome-of-rust-p)
   (def-of-larger-fuel interpret-predicate-loop
     (label conditions block env st)
     expression-outcome-of-rust-p)
   (def-of-larger-fuel interpret-block
     (block ext env st)
     expression-outcome-of-rust-p)
   (def-of-larger-fuel interpret-statement-list
     (stmts scope env st)
     statement-outcome-of-rust-p)
   (def-of-larger-fuel interpret-statement
     (stmt scope env st)
     statement-outcome-of-rust-p)
   (def-of-larger-fuel interpret-function
     (item vals env st)
     expression-outcome-of-rust-p)))

;;;;;;;;;;;;;;;;;;;;

(defsection interpreter-completeness
  :short "An outcome that has a derivation is one of Rust,
          and it is that of a run."
  :long
  (xdoc::topstring
   (xdoc::p
    "The size of the derivation is enough fuel for the run."))

  (defthm-expression-evaluation-flag
    (defthm interpret-expression-complete
      (b* ((fuel (expression-derivation-count deriv))
           ((mv outcome new-st) (interpret-expression expr ext env st fuel))
           ((expression-derivation deriv) deriv))
        (implies (expression-evaluation-p expr ext env st deriv)
                 (and (equal outcome deriv.outcome)
                      (equal new-st deriv.state-after)
                      (expression-outcome-of-rust-p deriv.outcome))))
      :flag expression-evaluation-p)
    (defthm interpret-expression-list-complete
      (b* ((fuel (expression-derivation-list-count derivs))
           ((mv outcome new-st)
            (interpret-expression-list exprs ext env st fuel))
           (derivs-outcome (expression-derivation-list-outcome derivs)))
        (implies (expression-list-evaluation-p exprs ext env st derivs)
                 (and (equal outcome derivs-outcome)
                      (equal new-st
                             (expression-derivation-list-state derivs st))
                      (expression-list-outcome-of-rust-p derivs-outcome))))
      :flag expression-list-evaluation-p)
    (defthm interpret-struct-expr-field-list-complete
      (b* ((fuel (expression-derivation-list-count derivs))
           ((mv outcome new-st)
            (interpret-struct-expr-field-list fields ext env st fuel))
           (derivs-outcome (expression-derivation-list-outcome derivs)))
        (implies (struct-expr-field-list-evaluation-p fields ext env st derivs)
                 (and (equal outcome derivs-outcome)
                      (equal new-st
                             (expression-derivation-list-state derivs st))
                      (expression-list-outcome-of-rust-p derivs-outcome))))
      :flag struct-expr-field-list-evaluation-p)
    (defthm interpret-place-complete
      (b* ((fuel (place-derivation-count deriv))
           ((mv outcome new-st) (interpret-place expr ext use env st fuel))
           ((place-derivation deriv) deriv))
        (implies (place-evaluation-p expr ext use env st deriv)
                 (and (equal outcome deriv.outcome)
                      (equal new-st deriv.state-after)
                      (place-outcome-of-rust-p deriv.outcome))))
      :flag place-evaluation-p)
    (defthm interpret-condition-complete
      (b* ((fuel (condition-derivation-count deriv))
           ((mv outcome new-st)
            (interpret-condition conditions scope env st fuel))
           ((condition-derivation deriv) deriv))
        (implies (condition-evaluation-p conditions scope env st deriv)
                 (and (equal outcome deriv.outcome)
                      (equal new-st deriv.state-after)
                      (condition-outcome-of-rust-p deriv.outcome))))
      :flag condition-evaluation-p)
    (defthm interpret-match-candidate-list-complete
      (b* ((fuel (match-candidate-derivation-list-count derivs))
           ((mv outcome1 new-st1)
            (interpret-match-candidate-list candidates ext env st fuel)))
        (implies (and (match-candidate-list-evaluation-p candidates
                                                         ext
                                                         env
                                                         st
                                                         derivs
                                                         outcome
                                                         new-st)
                      (expression-outcome-of-rust-p outcome))
                 (and (equal outcome1 (expression-outcome-fix outcome))
                      (equal new-st1 (eval-state-fix new-st)))))
      :flag match-candidate-list-evaluation-p)
    (defthm interpret-match-body-complete
      (b* ((fuel (expression-derivation-option-count deriv?))
           ((mv outcome1 new-st1)
            (interpret-match-body stop? body ext env st fuel)))
        (implies (and (match-body-evaluation-p stop?
                                               body
                                               ext
                                               env
                                               st
                                               deriv?
                                               outcome
                                               new-st)
                      (expression-outcome-of-rust-p outcome))
                 (and (equal outcome1 (expression-outcome-fix outcome))
                      (equal new-st1 (eval-state-fix new-st)))))
      :flag match-body-evaluation-p)
    (defthm interpret-infinite-loop-complete
      (b* ((fuel (block-derivation-list-count derivs))
           ((mv outcome1 new-st1)
            (interpret-infinite-loop label block env st fuel)))
        (implies (and (infinite-loop-evaluation-p label
                                                  block
                                                  env
                                                  st
                                                  derivs
                                                  outcome
                                                  new-st)
                      (expression-outcome-of-rust-p outcome))
                 (and (equal outcome1 (expression-outcome-fix outcome))
                      (equal new-st1 (eval-state-fix new-st)))))
      :flag infinite-loop-evaluation-p)
    (defthm interpret-predicate-loop-complete
      (b* ((fuel (predicate-loop-iteration-derivation-list-count derivs))
           ((mv outcome1 new-st1)
            (interpret-predicate-loop label conditions block env st fuel)))
        (implies (and (predicate-loop-evaluation-p label
                                                   conditions
                                                   block
                                                   env
                                                   st
                                                   derivs
                                                   outcome
                                                   new-st)
                      (expression-outcome-of-rust-p outcome))
                 (and (equal outcome1 (expression-outcome-fix outcome))
                      (equal new-st1 (eval-state-fix new-st)))))
      :flag predicate-loop-evaluation-p)
    (defthm interpret-block-complete
      (b* ((fuel (block-derivation-count deriv))
           ((mv outcome new-st) (interpret-block block ext env st fuel))
           ((block-derivation deriv) deriv))
        (implies (block-evaluation-p block ext env st deriv)
                 (and (equal outcome deriv.outcome)
                      (equal new-st deriv.state-after)
                      (expression-outcome-of-rust-p deriv.outcome))))
      :flag block-evaluation-p)
    (defthm interpret-statement-list-complete
      (b* ((fuel (statement-derivation-list-count derivs))
           ((mv outcome new-st)
            (interpret-statement-list stmts scope env st fuel))
           (derivs-outcome
            (statement-derivation-list-outcome derivs
                                               (eval-env->locals env))))
        (implies (statement-list-evaluation-p stmts scope env st derivs)
                 (and (equal outcome derivs-outcome)
                      (equal new-st
                             (statement-derivation-list-state derivs st))
                      (statement-outcome-of-rust-p derivs-outcome))))
      :flag statement-list-evaluation-p)
    (defthm interpret-statement-complete
      (b* ((fuel (statement-derivation-count deriv))
           ((mv outcome new-st) (interpret-statement stmt scope env st fuel))
           ((statement-derivation deriv) deriv))
        (implies (statement-evaluation-p stmt scope env st deriv)
                 (and (equal outcome deriv.outcome)
                      (equal new-st deriv.state-after)
                      (statement-outcome-of-rust-p deriv.outcome))))
      :flag statement-evaluation-p)
    (defthm interpret-function-complete
      (b* ((fuel (function-derivation-count deriv))
           ((mv outcome new-st) (interpret-function item vals env st fuel))
           ((function-derivation deriv) deriv))
        (implies (function-evaluation-p item vals env st deriv)
                 (and (equal outcome deriv.outcome)
                      (equal new-st deriv.state-after)
                      (expression-outcome-of-rust-p deriv.outcome))))
      :flag function-evaluation-p)
    :hints (("Goal" :in-theory (enable stop-of-rust-p
                                       expression-outcome-of-rust-p
                                       expression-list-outcome-of-rust-p
                                       place-outcome-of-rust-p
                                       condition-outcome-of-rust-p
                                       statement-outcome-of-rust-p
                                       expression-derivation-gives-p
                                       place-derivation-gives-p
                                       condition-derivation-gives-p
                                       statement-derivation-gives-p
                                       block-derivation-gives-p
                                       function-derivation-gives-p
                                       expression-derivation-list-outcome
                                       expression-derivation-list-state
                                       statement-derivation-list-outcome
                                       statement-derivation-list-state
                                       expression-outcome-option-some->val))
            (flag-expand-hint clause world))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions, with quantifiers over the fuel and over the derivation.

(define-sk interpret-function-gives-p ((item rust$::itemp)
                                       (vals val-listp)
                                       (env eval-envp)
                                       (st eval-statep)
                                       (outcome expression-outcomep)
                                       (new-st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if the interpreter gives an outcome and a state
          for a function on the values of its arguments, with some fuel."
  (exists (fuel)
          (and (natp fuel)
               (b* (((mv outcome1 new-st1)
                     (interpret-function item vals env st fuel)))
                 (and (equal outcome1 (expression-outcome-fix outcome))
                      (equal new-st1 (eval-state-fix new-st)))))))

(defrulel interpret-function-gives-p-when-function-evaluates-to-p
  (implies (function-evaluates-to-p item vals env st outcome new-st)
           (and (expression-outcome-of-rust-p outcome)
                (interpret-function-gives-p item vals env st outcome new-st)))
  :enable (function-evaluates-to-p function-derivation-gives-p)
  :use (:instance interpret-function-gives-p-suff
                  (fuel (function-derivation-count
                         (function-evaluates-to-p-witness item
                                                          vals
                                                          env
                                                          st
                                                          outcome
                                                          new-st)))))

(defrulel function-evaluates-to-p-when-interpret-function-gives-p
  (implies (and (expression-outcome-of-rust-p outcome)
                (interpret-function-gives-p item vals env st outcome new-st))
           (function-evaluates-to-p item vals env st outcome new-st))
  :enable (interpret-function-gives-p function-derivation-gives-p)
  :use (:instance function-evaluates-to-p-suff
                  (deriv (derive-function
                          item
                          vals
                          env
                          st
                          (interpret-function-gives-p-witness item
                                                              vals
                                                              env
                                                              st
                                                              outcome
                                                              new-st)))))

(defruled function-evaluates-to-p-is-interpret-function-gives-p
  :short "A function evaluates to an outcome and a state
          if and only if the interpreter gives them with some fuel,
          and the outcome is one of Rust."
  (equal (function-evaluates-to-p item vals env st outcome new-st)
         (and (expression-outcome-of-rust-p outcome)
              (interpret-function-gives-p item vals env st outcome new-st)))
  :cases ((function-evaluates-to-p item vals env st outcome new-st)))

(defrule interpret-function-with-enough-fuel
  :short "Two runs of a function that are not out of fuel
          have the same outcome and the same state after."
  (b* (((mv outcome1 new-st1) (interpret-function item vals env st fuel1))
       ((mv outcome2 new-st2) (interpret-function item vals env st fuel2))
       (out-of-fuel (expression-outcome-stop (stop-out-of-fuel))))
    (implies (and (natp fuel1)
                  (natp fuel2)
                  (not (equal outcome1 out-of-fuel))
                  (not (equal outcome2 out-of-fuel)))
             (and (equal outcome1 outcome2)
                  (equal new-st1 new-st2))))
  :rule-classes nil
  :use ((:instance interpret-function-of-more-fuel
                   (fuel fuel1)
                   (extra (- fuel2 fuel1)))
        (:instance interpret-function-of-more-fuel
                   (fuel fuel2)
                   (extra (- fuel1 fuel2))))
  :enable (fix natp)
  :disable interpret-function-of-more-fuel)

(defruled function-evaluates-to-one-outcome
  :short "A function evaluates to at most one outcome and state."
  (implies (and (function-evaluates-to-p item vals env st outcome1 new-st1)
                (function-evaluates-to-p item vals env st outcome2 new-st2))
           (and (equal (expression-outcome-fix outcome1)
                       (expression-outcome-fix outcome2))
                (equal (eval-state-fix new-st1)
                       (eval-state-fix new-st2))))
  :enable (function-evaluates-to-p-is-interpret-function-gives-p
           interpret-function-gives-p)
  :use (:instance interpret-function-with-enough-fuel
                  (fuel1 (interpret-function-gives-p-witness item
                                                             vals
                                                             env
                                                             st
                                                             outcome1
                                                             new-st1))
                  (fuel2 (interpret-function-gives-p-witness item
                                                             vals
                                                             env
                                                             st
                                                             outcome2
                                                             new-st2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(defrule interpret-crate-of-more-fuel
  :short "More fuel does not change the outcome of a run of a crate
          that is not out of fuel."
  (b* ((outcome (interpret-crate crate version edition overflow-checks fuel)))
    (implies (and (natp fuel)
                  (natp extra)
                  (not (equal outcome
                              (expression-outcome-stop (stop-out-of-fuel)))))
             (equal (interpret-crate crate
                                     version
                                     edition
                                     overflow-checks
                                     (+ extra fuel))
                    outcome)))
  :enable interpret-crate)

(defrule interpret-crate-sound
  :short "A run of a crate whose outcome is one of Rust has a derivation."
  (b* ((outcome (interpret-crate crate version edition overflow-checks fuel))
       (deriv (derive-crate crate version edition overflow-checks fuel)))
    (implies (expression-outcome-of-rust-p outcome)
             (and (crate-evaluation-p crate
                                      version
                                      edition
                                      overflow-checks
                                      deriv)
                  (equal (function-derivation->outcome deriv) outcome))))
  :enable (interpret-crate crate-evaluation-p derive-crate))

(defrule interpret-crate-complete
  :short "An outcome of a crate that has a derivation is one of Rust,
          and it is that of a run."
  (b* ((fuel (function-derivation-count deriv))
       (outcome (interpret-crate crate version edition overflow-checks fuel))
       ((function-derivation deriv) deriv))
    (implies (crate-evaluation-p crate version edition overflow-checks deriv)
             (and (equal outcome deriv.outcome)
                  (expression-outcome-of-rust-p deriv.outcome))))
  :enable (interpret-crate crate-evaluation-p))

(define-sk interpret-crate-gives-p ((crate rust$::cratep)
                                    (version versionp)
                                    (edition editionp)
                                    (overflow-checks booleanp)
                                    (outcome expression-outcomep))
  :returns (yes/no booleanp)
  :short "Check if the interpreter gives an outcome for a crate,
          with some fuel."
  (exists (fuel)
          (and (natp fuel)
               (equal (interpret-crate crate
                                       version
                                       edition
                                       overflow-checks
                                       fuel)
                      (expression-outcome-fix outcome)))))

(defrulel interpret-crate-gives-p-when-crate-evaluates-to-p
  (implies (crate-evaluates-to-p crate version edition overflow-checks outcome)
           (and (expression-outcome-of-rust-p outcome)
                (interpret-crate-gives-p crate
                                         version
                                         edition
                                         overflow-checks
                                         outcome)))
  :enable crate-evaluates-to-p
  :disable interpret-crate-complete
  :use ((:instance interpret-crate-complete
                   (deriv (crate-evaluates-to-p-witness crate
                                                        version
                                                        edition
                                                        overflow-checks
                                                        outcome)))
        (:instance interpret-crate-gives-p-suff
                   (fuel (function-derivation-count
                          (crate-evaluates-to-p-witness crate
                                                        version
                                                        edition
                                                        overflow-checks
                                                        outcome))))))

(defrulel crate-evaluates-to-p-when-interpret-crate-gives-p
  (implies (and (expression-outcome-of-rust-p outcome)
                (interpret-crate-gives-p crate
                                         version
                                         edition
                                         overflow-checks
                                         outcome))
           (crate-evaluates-to-p crate
                                 version
                                 edition
                                 overflow-checks
                                 outcome))
  :enable interpret-crate-gives-p
  :use (:instance crate-evaluates-to-p-suff
                  (deriv (derive-crate
                          crate
                          version
                          edition
                          overflow-checks
                          (interpret-crate-gives-p-witness crate
                                                           version
                                                           edition
                                                           overflow-checks
                                                           outcome)))))

(defruled crate-evaluates-to-p-is-interpret-crate-gives-p
  :short "A crate evaluates to an outcome
          if and only if the interpreter gives it with some fuel,
          and it is one of Rust."
  (equal (crate-evaluates-to-p crate version edition overflow-checks outcome)
         (and (expression-outcome-of-rust-p outcome)
              (interpret-crate-gives-p crate
                                       version
                                       edition
                                       overflow-checks
                                       outcome)))
  :cases ((crate-evaluates-to-p crate
                                version
                                edition
                                overflow-checks
                                outcome)))

(defrule interpret-crate-with-enough-fuel
  :short "Two runs of a crate that are not out of fuel
          have the same outcome."
  (b* ((outcome1 (interpret-crate crate version edition overflow-checks fuel1))
       (outcome2 (interpret-crate crate version edition overflow-checks fuel2))
       (out-of-fuel (expression-outcome-stop (stop-out-of-fuel))))
    (implies (and (natp fuel1)
                  (natp fuel2)
                  (not (equal outcome1 out-of-fuel))
                  (not (equal outcome2 out-of-fuel)))
             (equal outcome1 outcome2)))
  :rule-classes nil
  :use ((:instance interpret-crate-of-more-fuel
                   (fuel fuel1)
                   (extra (- fuel2 fuel1)))
        (:instance interpret-crate-of-more-fuel
                   (fuel fuel2)
                   (extra (- fuel1 fuel2))))
  :enable (fix natp)
  :disable interpret-crate-of-more-fuel)

(defruled crate-evaluates-to-one-outcome
  :short "A crate evaluates to at most one outcome."
  (implies (and (crate-evaluates-to-p crate
                                      version
                                      edition
                                      overflow-checks
                                      outcome1)
                (crate-evaluates-to-p crate
                                      version
                                      edition
                                      overflow-checks
                                      outcome2))
           (equal (expression-outcome-fix outcome1)
                  (expression-outcome-fix outcome2)))
  :enable (crate-evaluates-to-p-is-interpret-crate-gives-p
           interpret-crate-gives-p)
  :use (:instance interpret-crate-with-enough-fuel
                  (fuel1 (interpret-crate-gives-p-witness crate
                                                          version
                                                          edition
                                                          overflow-checks
                                                          outcome1))
                  (fuel2 (interpret-crate-gives-p-witness crate
                                                          version
                                                          edition
                                                          overflow-checks
                                                          outcome2))))
