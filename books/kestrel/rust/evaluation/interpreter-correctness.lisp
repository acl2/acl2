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
     The functions @(see derive-expressions) build it."))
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
         ((rust$::match-arm arm) candidate.arm))
      (rust$::conditions-option-case
       arm.guard
       :none (list (make-match-candidate-derivation
                    :guard nil
                    :body (derive-match-body candidate.way
                                             arm.body
                                             ext
                                             env
                                             st
                                             fuel)))
       :some
       (b* (((unless (rust$::conditions-case arm.guard.val :expression)) nil)
            (guard-expr
             (rust$::conditions-expression->expression arm.guard.val))
            ((mv scope st) (eval-state-enter-scope st))
            ((mv stop? locals st)
             (bindings-allocate candidate.way scope env.locals st))
            ((when stop?)
             (list (make-match-candidate-derivation :guard nil :body nil)))
            (guard (derive-expression guard-expr
                                      nil
                                      (change-eval-env env
                                                       :locals locals
                                                       :scope scope)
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
                (list (make-match-candidate-derivation
                       :guard guard
                       :body (derive-match-body candidate.way
                                                arm.body
                                                ext
                                                env
                                                st
                                                fuel)))))
            (cons (make-match-candidate-derivation :guard guard :body nil)
                  (derive-match-candidate-list (cdr candidates)
                                               ext
                                               env
                                               st
                                               fuel))))))))

  (define derive-match-body ((way pattern-binding-listp)
                             (body rust$::expressionp)
                             (ext extension-optionp)
                             (env eval-envp)
                             (st eval-statep)
                             (fuel natp))
    :returns (deriv? expression-derivation-optionp)
    :measure (interpreter-measure fuel (expression-parts-size body) 2)
    :short "The derivation of a run for the body of an arm of a @('match'),
            or none if the bindings stop."
    (b* (((eval-env env) env)
         ((mv scope st) (eval-state-enter-scope st))
         ((mv stop? locals st) (bindings-allocate way scope env.locals st))
         ((when stop?) nil))
      (derive-expression body
                         ext
                         (change-eval-env env :locals locals :scope scope)
                         st
                         fuel)))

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
