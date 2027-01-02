; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "evaluation")

(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ interpreter
  :parents (dynamic-semantics)
  :short "An interpreter, which computes the outcome of a run of a crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "This does what the relation of @(see evaluation) says:
     it evaluates the same parts in the same order,
     with the same operations on values and memory.
     It has two more outcomes.
     A run is stuck when no rule applies,
     which can only happen in a crate that is not well typed;
     and a run is out of fuel when it needs
     more calls or iterations than it may make.")
   (xdoc::p
    "Each call and each iteration of a loop uses a unit of fuel,
     and passes what is left to the evaluations in it.
     An iteration also passes it to the next one,
     but a call that has ended does not count for the calls after it.
     So a run needs as much fuel as its calls are nested
     and its loops iterate, whatever the size of the crate."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The termination of the interpreter.

(define interpreter-measure ((fuel natp) (size natp) (order natp))
  :returns (measure o-p)
  :short "The measure for the interpreter:
          the fuel, then the size of a construct,
          and then the order among calls on the same construct."
  (make-ord 2
            (1+ (lnfix fuel))
            (make-ord 1 (1+ (lnfix size)) (lnfix order)))
  :guard-hints (("Goal" :in-theory (enable o-p o-finp)))
  ///

  (defrule o<-of-interpreter-measure
    (equal (o< (interpreter-measure fuel1 size1 order1)
               (interpreter-measure fuel2 size2 order2))
           (or (< (nfix fuel1) (nfix fuel2))
               (and (equal (nfix fuel1) (nfix fuel2))
                    (or (< (nfix size1) (nfix size2))
                        (and (equal (nfix size1) (nfix size2))
                             (< (nfix order1) (nfix order2)))))))
    :enable (o< o-finp o-first-expt o-first-coeff o-rst make-ord)))

(define expression-parts-size ((expr rust$::expressionp))
  :returns (size natp)
  :short "The size of an expression as far as it is evaluated:
          a path has no parts to evaluate."
  :long
  (xdoc::topstring
   (xdoc::p
    "The field @('a') in @('S { a }') is evaluated as the path @('a'),
     which is larger than the field."))
  (if (rust$::expression-case expr :path-expression)
      0
    (rust$::expression-count expr))
  ///

  (defret expression-parts-size-upper-bound
    (<= size (rust$::expression-count expr))
    :rule-classes :linear)

  (defrule expression-parts-size-when-not-path
    (implies (not (rust$::expression-case expr :path-expression))
             (equal (expression-parts-size expr)
                    (rust$::expression-count expr))))

  (defrule expression-parts-size-of-struct-expr-field-value
    (<= (expression-parts-size (struct-expr-field-value field))
        (rust$::struct-expr-field-count field))
    :rule-classes :linear
    :enable (struct-expr-field-value local-path-expression)))

(define match-candidate-list-size ((candidates match-candidate-listp))
  :returns (size natp)
  :short "The size of the largest arm among some candidates of a @('match')."
  (if (endp candidates)
      0
    (max (rust$::match-arm-count (match-candidate->arm (car candidates)))
         (match-candidate-list-size (cdr candidates))))
  ///

  (local (in-theory (enable max)))

  (defrule match-candidate-list-size-bounds-first-arm
    (implies (consp candidates)
             (<= (rust$::match-arm-count
                  (match-candidate->arm (car candidates)))
                 (match-candidate-list-size candidates)))
    :rule-classes :linear)

  (defrule match-candidate-list-size-bounds-rest
    (<= (match-candidate-list-size (cdr candidates))
        (match-candidate-list-size candidates))
    :rule-classes :linear)

  (defrule match-candidate-list-size-of-append
    (equal (match-candidate-list-size (append candidates1 candidates2))
           (max (match-candidate-list-size candidates1)
                (match-candidate-list-size candidates2)))
    :induct t
    :enable append)

  (defrule match-candidate-list-size-of-match-candidate-list-of-arm
    (<= (match-candidate-list-size (match-candidate-list-of-arm arm ways))
        (rust$::match-arm-count arm))
    :rule-classes :linear
    :induct t
    :enable match-candidate-list-of-arm)

  (defrule match-candidate-list-size-of-match-arm-list-candidates
    (b* (((mv & candidates)
          (match-arm-list-candidates arms pointer st declarations)))
      (<= (match-candidate-list-size candidates)
          (rust$::match-arm-list-count arms)))
    :rule-classes :linear
    :induct t
    :enable (match-arm-list-candidates rust$::match-arm-list-count))

  (defrule match-candidate-list-size-of-match-candidates
    (b* (((mv & candidates) (match-candidates arms place st declarations)))
      (<= (match-candidate-list-size candidates)
          (rust$::match-arm-list-count arms)))
    :rule-classes :linear
    :enable match-candidates))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The interpreter.

(defines interpret-expressions
  :short "The interpreter for expressions, and for what they consist of."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is a function for each judgment of @(see expression-evaluation).
     Each takes a construct, an environment, a state, and the fuel,
     and gives the outcome and the state after.
     The parameter @('ext') says if a @('let')
     extends the temporaries of the expression (see @(tsee extension)).")
   (xdoc::p
    "The recursion is on the fuel, and on the size of the construct
     where the fuel stays the same.
     An expression in a value context that is a place expression
     is evaluated as a place, and the other way around,
     so the third part of the measure says
     which of the two comes first."))
  :flag-local nil
  :ruler-extenders :all
  :hints (("Goal" :in-theory (enable nfix len)))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-expression ((expr rust$::expressionp)
                                (ext extension-optionp)
                                (env eval-envp)
                                (st eval-statep)
                                (fuel natp))
    :returns (mv (outcome expression-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel (expression-parts-size expr) 1)
    :short "Evaluate an expression in a value context."
    (b* (((eval-env env) env)
         (st (eval-state-fix st))
         (val? (expression-literal-val expr))
         ((when val?) (mv (expression-outcome-value val?) st))
         ((when (expression-local-place-p expr env.locals))
          (b* (((mv outcome st)
                (interpret-place expr ext (place-use-other) env st fuel)))
            (place-outcome-case
             outcome
             :stop (mv (expression-outcome-stop outcome.stop) st)
             :place (b* (((mv stop? val)
                          (place-read outcome.place st env.declarations)))
                      (mv (expression-outcome-of stop? val) st))))))
      (rust$::expression-case
       expr

       :path-expression
       (b* (((mv okp path) (expression-path expr))
            ((mv found & fields) (path-in-expression-item path
                                                          env.declarations))
            ((unless (and okp found (fields-case fields :unit)))
             (mv (expression-outcome-stop
                  (stop-stuck "a path without a value"))
                 st)))
         (mv (constructor-outcome path nil env.declarations) st))

       :grouped-expression
       (interpret-expression expr.expression ext env st fuel)

       :borrow-expression
       (b* (((when expr.raw)
             (mv (expression-outcome-stop (stop-stuck "a raw borrow")) st))
            (outer-ext (extension-of-borrowed ext))
            (inner-ext (if expr.and-and
                           (extension-of-borrowed outer-ext)
                         outer-ext))
            ((mv operand st)
             (interpret-place expr.expression
                              inner-ext
                              (make-place-use-borrow :mut expr.mut
                                                     :operand expr.expression)
                              env
                              st
                              fuel)))
         (place-outcome-case
          operand
          :stop (mv (expression-outcome-stop operand.stop) st)
          :place
          (b* (((mv stop? pointer)
                (place-pointer operand.place st env.declarations))
               ((when stop?) (mv (expression-outcome-stop stop?) st))
               ((unless expr.and-and)
                (mv (expression-outcome-value (val-pointer pointer)) st))
               ((mv allocation st)
                (eval-state-allocate
                 (val-pointer pointer)
                 (temporary-scope (borrow-constant-p expr.mut
                                                     expr.expression
                                                     env.declarations)
                                  outer-ext
                                  env)
                 st)))
            (mv (expression-outcome-value
                 (val-pointer (pointer allocation nil)))
                st))))

       :negation-expression
       (b* (((mv operand st)
             (interpret-expression expr.expression nil env st fuel)))
         (expression-outcome-case
          operand
          :stop (mv (expression-outcome-fix operand) st)
          :value (b* (((mv stop? val) (eval-negation expr.operator
                                                     operand.value
                                                     env.overflow-checks)))
                   (mv (expression-outcome-of stop? val) st))))

       :type-cast-expression
       (b* (((mv operand st) (interpret-expression expr.expression
                                                   (extension-of-part ext)
                                                   env
                                                   st
                                                   fuel)))
         (expression-outcome-case
          operand
          :stop (mv (expression-outcome-fix operand) st)
          :value (mv (cast-outcome operand.value expr.type env.declarations)
                     st)))

       :arithmetic-or-logical-expression
       (b* (((mv left st) (interpret-expression expr.left nil env st fuel)))
         (expression-outcome-case
          left
          :stop (mv (expression-outcome-fix left) st)
          :value
          (b* (((mv right st)
                (interpret-expression expr.right nil env st fuel)))
            (expression-outcome-case
             right
             :stop (mv (expression-outcome-fix right) st)
             :value (b* (((mv stop? val)
                          (eval-arithmetic-or-logical expr.operator
                                                      left.value
                                                      right.value
                                                      env.overflow-checks)))
                      (mv (expression-outcome-of stop? val) st))))))

       :comparison-expression
       (b* (((mv left st) (interpret-expression expr.left nil env st fuel)))
         (expression-outcome-case
          left
          :stop (mv (expression-outcome-fix left) st)
          :value
          (b* (((mv right st)
                (interpret-expression expr.right nil env st fuel)))
            (expression-outcome-case
             right
             :stop (mv (expression-outcome-fix right) st)
             :value (b* (((mv stop? val) (eval-comparison expr.operator
                                                          left.value
                                                          right.value)))
                      (mv (expression-outcome-of stop? val) st))))))

       :lazy-boolean-expression
       (b* (((mv scope st) (eval-state-enter-scope st))
            ((mv left st)
             (interpret-expression expr.left
                                   nil
                                   (change-eval-env env :scope scope)
                                   st
                                   fuel))
            (st (eval-state-exit-scope st)))
         (expression-outcome-case
          left
          :stop (mv (expression-outcome-fix left) st)
          :value
          (b* (((unless (val-case left.value :bool))
                (mv (expression-outcome-stop
                     (stop-stuck "an operand of && or || that is no boolean"))
                    st))
               (value (val-bool->value left.value))
               ((when (rust$::lazy-boolean-operator-case expr.operator
                                                         :or value
                                                         :and (not value)))
                (mv (expression-outcome-fix left) st))
               ((mv scope st) (eval-state-enter-scope st))
               ((mv right st)
                (interpret-expression expr.right
                                      nil
                                      (change-eval-env env :scope scope)
                                      st
                                      fuel)))
            (mv right (eval-state-exit-scope st)))))

       :assignment-expression
       (b* (((mv right st) (interpret-expression expr.right nil env st fuel)))
         (expression-outcome-case
          right
          :stop (mv (expression-outcome-fix right) st)
          :value
          (b* (((mv left st) (interpret-place expr.left
                                              nil
                                              (place-use-other)
                                              env
                                              st
                                              fuel)))
            (place-outcome-case
             left
             :stop (mv (expression-outcome-stop left.stop) st)
             :place (b* (((mv stop? st)
                          (place-write left.place
                                       right.value
                                       st
                                       env.declarations)))
                      (mv (expression-outcome-of stop? (val-unit)) st))))))

       :compound-assignment-expression
       (b* (((mv right st) (interpret-expression expr.right nil env st fuel)))
         (expression-outcome-case
          right
          :stop (mv (expression-outcome-fix right) st)
          :value
          (b* (((mv left st) (interpret-place expr.left
                                              nil
                                              (place-use-other)
                                              env
                                              st
                                              fuel)))
            (place-outcome-case
             left
             :stop (mv (expression-outcome-stop left.stop) st)
             :place (b* (((mv stop? st)
                          (place-compound-assign left.place
                                                 expr.operator
                                                 right.value
                                                 env.overflow-checks
                                                 st
                                                 env.declarations)))
                      (mv (expression-outcome-of stop? (val-unit)) st))))))

       :tuple-expression
       (b* (((mv elements st) (interpret-expression-list expr.elements
                                                         (extension-of-part ext)
                                                         env
                                                         st
                                                         fuel)))
         (mv (expression-list-outcome-case
              elements
              :stop (expression-outcome-stop elements.stop)
              :values (expression-outcome-value (val-tuple elements.values)))
             st))

       :array-expression
       (b* (((mv listp exprs) (expression-array-elements expr))
            ((when listp)
             (b* (((mv elements st)
                   (interpret-expression-list exprs
                                              (extension-of-part ext)
                                              env
                                              st
                                              fuel)))
               (mv (expression-list-outcome-case
                    elements
                    :stop (expression-outcome-stop elements.stop)
                    :values (expression-outcome-value
                             (val-array elements.values)))
                   st)))
            ((mv repeatp repeated length) (expression-array-repeat expr))
            ((unless repeatp)
             (mv (expression-outcome-stop
                  (stop-stuck "an array whose length is no literal"))
                 st))
            ((mv element st)
             (interpret-expression repeated nil env st fuel)))
         (mv (expression-outcome-case
              element
              :stop (expression-outcome-fix element)
              :value (expression-outcome-value
                      (val-array (val-list-repeat length element.value))))
             st))

       :struct-expr-struct
       (b* (((when expr.et-cetera)
             (mv (expression-outcome-stop
                  (stop-stuck "a struct expression that ends with .."))
                 st))
            ((mv fields st)
             (interpret-struct-expr-field-list expr.fields
                                               (extension-of-part ext)
                                               env
                                               st
                                               fuel)))
         (expression-list-outcome-case
          fields
          :stop (mv (expression-outcome-stop fields.stop) st)
          :values
          (rust$::expression-option-case
           expr.base
           :none (mv (struct-outcome expr.path
                                     expr.fields
                                     fields.values
                                     nil
                                     env.declarations)
                     st)
           :some
           (b* (((mv base st) (interpret-place expr.base.val
                                               nil
                                               (place-use-other)
                                               env
                                               st
                                               fuel)))
             (place-outcome-case
              base
              :stop (mv (expression-outcome-stop base.stop) st)
              :place (b* (((mv stop? val)
                           (place-read base.place st env.declarations)))
                       (mv (if stop?
                               (expression-outcome-stop stop?)
                             (struct-outcome expr.path
                                             expr.fields
                                             fields.values
                                             val
                                             env.declarations))
                           st)))))))

       :call-expression
       (b* (((when (eq (callee-kind expr.function env.declarations)
                       :constructor))
             (b* (((mv okp path) (expression-path expr.function))
                  ((unless okp)
                   (mv (expression-outcome-stop
                        (stop-stuck "a call of a constructor without a name"))
                       st))
                  ((mv arguments st)
                   (interpret-expression-list
                    expr.arguments
                    (extension-of-constructor-argument ext env.version)
                    env
                    st
                    fuel)))
               (mv (expression-list-outcome-case
                    arguments
                    :stop (expression-outcome-stop arguments.stop)
                    :values (constructor-outcome path
                                                 arguments.values
                                                 env.declarations))
                   st)))
            ((mv found item) (callee-function expr.function env.items))
            ((unless found)
             (mv (expression-outcome-stop
                  (stop-stuck "a call of a function that does not exist"))
                 st))
            ((mv arguments st)
             (interpret-expression-list expr.arguments nil env st fuel)))
         (expression-list-outcome-case
          arguments
          :stop (mv (expression-outcome-stop arguments.stop) st)
          :values (interpret-function item arguments.values env st fuel)))

       :break-expression
       (b* ((label (label-name expr.label)))
         (rust$::expression-option-case
          expr.expression
          :none (mv (expression-outcome-stop
                     (make-stop-break :label label :value (val-unit)))
                    st)
          :some (b* (((mv outcome st)
                      (interpret-expression expr.expression.val
                                            nil
                                            env
                                            st
                                            fuel)))
                  (mv (expression-outcome-case
                       outcome
                       :stop (expression-outcome-fix outcome)
                       :value (expression-outcome-stop
                               (make-stop-break :label label
                                                :value outcome.value)))
                      st))))

       :continue-expression
       (mv (expression-outcome-stop (stop-continue (label-name expr.label)))
           st)

       :return-expression
       (rust$::expression-option-case
        expr.expression
        :none (mv (expression-outcome-stop (stop-return (val-unit))) st)
        :some (b* (((mv outcome st)
                    (interpret-expression expr.expression.val
                                          nil
                                          env
                                          st
                                          fuel)))
                (mv (expression-outcome-case
                     outcome
                     :stop (expression-outcome-fix outcome)
                     :value (expression-outcome-stop
                             (stop-return outcome.value)))
                    st)))

       :block-expression
       (interpret-block expr.block ext env st fuel)

       :label-block-expression
       (b* (((mv outcome st) (interpret-block expr.block ext env st fuel)))
         (mv (label-block-outcome expr.label outcome) st))

       :infinite-loop-expression
       (interpret-infinite-loop expr.label expr.block env st fuel)

       :predicate-loop-expression
       (interpret-predicate-loop expr.label
                                 expr.conditions
                                 expr.block
                                 env
                                 st
                                 fuel)

       :if-expression
       (b* (((mv scope st) (eval-state-enter-scope st))
            (condition-scope (if (temporaries-end-early-p env.edition)
                                 scope
                               env.scope))
            ((mv condition st)
             (interpret-condition expr.conditions
                                  scope
                                  (change-eval-env env :scope condition-scope)
                                  st
                                  fuel)))
         (condition-outcome-case
          condition
          :stop (mv (expression-outcome-stop condition.stop)
                    (eval-state-exit-scope st))
          :holds
          (b* (((mv outcome st)
                (interpret-block expr.block
                                 (extension-of-part ext)
                                 (change-eval-env env
                                                  :locals condition.locals
                                                  :scope scope)
                                 st
                                 fuel)))
            (mv outcome (eval-state-exit-scope st)))
          :fails
          (b* ((st (eval-state-exit-scope st)))
            (rust$::expression-option-case
             expr.else
             :none (mv (expression-outcome-value (val-unit)) st)
             :some
             (b* (((mv scope st) (eval-state-enter-scope st))
                  ((mv outcome st)
                   (interpret-expression expr.else.val
                                         (extension-of-part ext)
                                         (change-eval-env env :scope scope)
                                         st
                                         fuel)))
               (mv outcome (eval-state-exit-scope st)))))))

       :match-expression
       (b* (((mv scrutinee st)
             (interpret-place expr.scrutinee
                              nil
                              (make-place-use-match
                               :patterns (match-arm-list-patterns expr.arms)
                               :scrutinee expr.scrutinee)
                              env
                              st
                              fuel)))
         (place-outcome-case
          scrutinee
          :stop (mv (expression-outcome-stop scrutinee.stop) st)
          :place
          (b* (((mv stop? candidates) (match-candidates expr.arms
                                                        scrutinee.place
                                                        st
                                                        env.declarations))
               ((when stop?) (mv (expression-outcome-stop stop?) st)))
            (interpret-match-candidate-list candidates
                                            (extension-of-part ext)
                                            env
                                            st
                                            fuel))))

       :otherwise
       (mv (expression-outcome-stop (stop-stuck "an expression outside R0"))
           st))))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-expression-list ((exprs rust$::expression-listp)
                                     (ext extension-optionp)
                                     (env eval-envp)
                                     (st eval-statep)
                                     (fuel natp))
    :returns (mv (outcome expression-list-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel (rust$::expression-list-count exprs) 0)
    :short "Evaluate some expressions in value contexts,
            one after another, up to the first that stops."
    (b* ((st (eval-state-fix st))
         ((when (endp exprs)) (mv (expression-list-outcome-values nil) st))
         ((mv first st) (interpret-expression (car exprs) ext env st fuel)))
      (expression-outcome-case
       first
       :stop (mv (expression-list-outcome-stop first.stop) st)
       :value
       (b* (((mv rest st)
             (interpret-expression-list (cdr exprs) ext env st fuel)))
         (mv (expression-list-outcome-case
              rest
              :stop (expression-list-outcome-stop rest.stop)
              :values (expression-list-outcome-values
                       (cons first.value rest.values)))
             st)))))

  (define interpret-struct-expr-field-list
    ((fields rust$::struct-expr-field-listp)
     (ext extension-optionp)
     (env eval-envp)
     (st eval-statep)
     (fuel natp))
    :returns (mv (outcome expression-list-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel
                                  (rust$::struct-expr-field-list-count fields)
                                  0)
    :short "Evaluate the fields of a struct expression,
            one after another, up to the first that stops."
    (b* ((st (eval-state-fix st))
         ((when (endp fields)) (mv (expression-list-outcome-values nil) st))
         ((mv first st)
          (interpret-expression (struct-expr-field-value (car fields))
                                ext
                                env
                                st
                                fuel)))
      (expression-outcome-case
       first
       :stop (mv (expression-list-outcome-stop first.stop) st)
       :value
       (b* (((mv rest st)
             (interpret-struct-expr-field-list (cdr fields) ext env st fuel)))
         (mv (expression-list-outcome-case
              rest
              :stop (expression-list-outcome-stop rest.stop)
              :values (expression-list-outcome-values
                       (cons first.value rest.values)))
             st)))))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-place ((expr rust$::expressionp)
                           (ext extension-optionp)
                           (use place-usep)
                           (env eval-envp)
                           (st eval-statep)
                           (fuel natp))
    :returns (mv (outcome place-outcomep) (new-st eval-statep))
    :measure (interpreter-measure
              fuel
              (expression-parts-size expr)
              (if (expression-local-place-p expr (eval-env->locals env)) 0 2))
    :short "Evaluate an expression in a place context."
    (b* (((eval-env env) env)
         (st (eval-state-fix st))
         ((unless (expression-local-place-p expr env.locals))
          (b* (((mv outcome st) (interpret-expression expr ext env st fuel)))
            (expression-outcome-case
             outcome
             :stop (mv (place-outcome-stop outcome.stop) st)
             :value
             (b* ((promoted (place-use-promoted-p use
                                                  outcome.value
                                                  env.declarations))
                  ((mv allocation st)
                   (eval-state-allocate outcome.value
                                        (temporary-scope promoted ext env)
                                        st)))
               (mv (place-outcome-place
                    (make-deferred-place :start (pointer allocation nil)
                                         :steps nil))
                   st))))))
      (rust$::expression-case
       expr

       :path-expression
       (b* ((name+pointer (omap::assoc (path-local-name expr.path)
                                       env.locals))
            ((unless (consp name+pointer))
             (mv (place-outcome-stop (stop-stuck "a local out of scope")) st)))
         (mv (place-outcome-place
              (make-deferred-place :start (cdr name+pointer) :steps nil))
             st))

       :grouped-expression
       (interpret-place expr.expression ext use env st fuel)

       :dereference-expression
       (b* (((mv operand st) (interpret-place expr.expression
                                              (extension-of-base ext)
                                              (place-use-other)
                                              env
                                              st
                                              fuel)))
         (mv (place-outcome-case
              operand
              :stop (place-outcome-fix operand)
              :place (place-outcome-place
                      (place-extend (place-step-dereference) operand.place)))
             st))

       :field-expression
       (b* (((unless (rust$::path-ident-segment-case expr.name :identifier))
             (mv (place-outcome-stop
                  (stop-stuck "a field whose name is a keyword"))
                 st))
            (name (rust$::identifier->name
                   (rust$::path-ident-segment-identifier->identifier
                    expr.name)))
            ((mv operand st) (interpret-place expr.expression
                                              (extension-of-base ext)
                                              use
                                              env
                                              st
                                              fuel)))
         (mv (place-outcome-case
              operand
              :stop (place-outcome-fix operand)
              :place (place-outcome-place
                      (place-extend (place-step-named-field name)
                                    operand.place)))
             st))

       :tuple-indexing-expression
       (b* (((mv operand st) (interpret-place expr.expression
                                              (extension-of-base ext)
                                              use
                                              env
                                              st
                                              fuel)))
         (mv (place-outcome-case
              operand
              :stop (place-outcome-fix operand)
              :place (place-positional-field expr.index operand.place))
             st))

       :index-expression
       (b* (((mv operand st) (interpret-place expr.expression
                                              (extension-of-base ext)
                                              use
                                              env
                                              st
                                              fuel)))
         (place-outcome-case
          operand
          :stop (mv (place-outcome-fix operand) st)
          :place
          (b* (((mv index st)
                (interpret-expression expr.index nil env st fuel)))
            (mv (expression-outcome-case
                 index
                 :stop (place-outcome-stop index.stop)
                 :value (place-element index.value
                                       operand.place
                                       st
                                       env.declarations))
                st))))

       :otherwise
       (mv (place-outcome-stop (stop-stuck "no place expression")) st))))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-condition ((conditions rust$::conditionsp)
                               (scope natp)
                               (env eval-envp)
                               (st eval-statep)
                               (fuel natp))
    :returns (mv (outcome condition-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel (rust$::conditions-count conditions) 0)
    :short "Evaluate the condition of an @('if') or a @('while').
            The locals that a @('let') binds are in the scope given;
            the environment has that of the temporaries of its scrutinee."
    (b* (((eval-env env) env)
         (st (eval-state-fix st)))
      (rust$::conditions-case
       conditions

       :expression
       (b* (((mv scope st) (eval-state-enter-scope st))
            ((mv outcome st)
             (interpret-expression conditions.expression
                                   nil
                                   (change-eval-env env :scope scope)
                                   st
                                   fuel))
            (st (eval-state-exit-scope st)))
         (mv (expression-outcome-case
              outcome
              :stop (condition-outcome-stop outcome.stop)
              :value (cond ((not (val-case outcome.value :bool))
                            (condition-outcome-stop
                             (stop-stuck "a condition that is no boolean")))
                           ((val-bool->value outcome.value)
                            (condition-outcome-holds env.locals))
                           (t (condition-outcome-fails))))
             st))

       :let-chain
       (b* (((mv okp pattern scrutinee) (conditions-let conditions))
            ((unless okp)
             (mv (condition-outcome-stop
                  (stop-stuck "a chain of conditions"))
                 st))
            ((mv place st)
             (interpret-place scrutinee
                              nil
                              (make-place-use-match :patterns (list pattern)
                                                    :scrutinee scrutinee)
                              env
                              st
                              fuel)))
         (place-outcome-case
          place
          :stop (mv (condition-outcome-stop place.stop) st)
          :place (condition-pattern-bind pattern
                                         place.place
                                         scope
                                         env.locals
                                         st
                                         env.declarations))))))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-match-candidate-list ((candidates match-candidate-listp)
                                          (ext extension-optionp)
                                          (env eval-envp)
                                          (st eval-statep)
                                          (fuel natp))
    :returns (mv (outcome expression-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel
                                  (match-candidate-list-size candidates)
                                  (len candidates))
    :short "Try the candidates of a @('match') one after another,
            up to the first whose guard succeeds or stops."
    (b* (((eval-env env) env)
         (st (eval-state-fix st))
         ((when (endp candidates))
          (mv (expression-outcome-stop
               (stop-stuck "a match in which no arm matches"))
              st))
         ((match-candidate candidate) (car candidates))
         ((rust$::match-arm arm) candidate.arm)
         (outer-st st)
         ((mv scope st) (eval-state-enter-scope st)))
      (rust$::conditions-option-case
       arm.guard
       :none (b* (((mv stop? locals st)
                   (bindings-allocate candidate.way scope env.locals st)))
               (interpret-match-body stop?
                                     arm.body
                                     ext
                                     (change-eval-env env
                                                      :locals locals
                                                      :scope scope)
                                     st
                                     fuel))
       :some
       (b* (((unless (rust$::conditions-case arm.guard.val :expression))
             (mv (expression-outcome-stop (stop-stuck "a guard with a let"))
                 outer-st))
            (guard (rust$::conditions-expression->expression arm.guard.val))
            (refs (pattern-binding-list-by-ref t candidate.way))
            (values (pattern-binding-list-by-ref nil candidate.way))
            ((mv stop? locals st)
             (bindings-allocate refs scope env.locals st))
            ((when stop?)
             (mv (expression-outcome-stop stop?) (eval-state-exit-scope st)))
            (guard-locals (bindings-places values locals))
            ((mv guard-scope st) (eval-state-enter-scope st))
            ((mv outcome st)
             (interpret-expression guard
                                   nil
                                   (change-eval-env env
                                                    :locals guard-locals
                                                    :scope guard-scope)
                                   st
                                   fuel))
            (st (eval-state-exit-scope st)))
         (expression-outcome-case
          outcome
          :stop (mv (expression-outcome-fix outcome)
                    (eval-state-exit-scope st))
          :value
          (b* (((unless (val-case outcome.value :bool))
                (mv (expression-outcome-stop
                     (stop-stuck "a guard that is no boolean"))
                    (eval-state-exit-scope st)))
               ((when (val-bool->value outcome.value))
                (b* (((mv stop? locals st)
                      (bindings-allocate values scope locals st)))
                  (interpret-match-body stop?
                                        arm.body
                                        ext
                                        (change-eval-env env
                                                         :locals locals
                                                         :scope scope)
                                        st
                                        fuel))))
            (interpret-match-candidate-list (cdr candidates)
                                            ext
                                            env
                                            (eval-state-exit-scope st)
                                            fuel)))))))

  (define interpret-match-body ((stop? stop-optionp)
                                (body rust$::expressionp)
                                (ext extension-optionp)
                                (env eval-envp)
                                (st eval-statep)
                                (fuel natp))
    :returns (mv (outcome expression-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel (expression-parts-size body) 2)
    :short "Evaluate the body of an arm of a @('match'),
            unless making its bindings stopped, and end the scope of the arm."
    (b* ((stop? (stop-option-fix stop?))
         ((when stop?)
          (mv (expression-outcome-stop stop?) (eval-state-exit-scope st)))
         ((mv outcome st) (interpret-expression body ext env st fuel)))
      (mv outcome (eval-state-exit-scope st))))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-infinite-loop ((label rust$::lifetime-optionp)
                                   (block rust$::block-expressionp)
                                   (env eval-envp)
                                   (st eval-statep)
                                   (fuel natp))
    :returns (mv (outcome expression-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel 0 0)
    :short "Run the iterations of a @('loop')."
    (b* ((st (eval-state-fix st))
         ((when (zp fuel)) (mv (expression-outcome-stop (stop-out-of-fuel)) st))
         (fuel (1- fuel))
         ((mv scope st) (eval-state-enter-scope st))
         ((mv outcome st) (interpret-block block
                                           nil
                                           (change-eval-env env :scope scope)
                                           st
                                           fuel))
         (st (eval-state-exit-scope st))
         (outcome? (loop-outcome-after label outcome)))
      (expression-outcome-option-case
       outcome?
       :some (mv outcome?.val st)
       :none (interpret-infinite-loop label block env st fuel))))

  (define interpret-predicate-loop ((label rust$::lifetime-optionp)
                                    (conditions rust$::conditionsp)
                                    (block rust$::block-expressionp)
                                    (env eval-envp)
                                    (st eval-statep)
                                    (fuel natp))
    :returns (mv (outcome expression-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel 0 0)
    :short "Run the iterations of a @('while')."
    (b* ((st (eval-state-fix st))
         ((when (zp fuel)) (mv (expression-outcome-stop (stop-out-of-fuel)) st))
         (fuel (1- fuel))
         ((mv scope st) (eval-state-enter-scope st))
         (env1 (change-eval-env env :scope scope))
         ((mv condition st)
          (interpret-condition conditions scope env1 st fuel))
         ((mv outcome? st)
          (condition-outcome-case
           condition
           :fails (mv (expression-outcome-value (val-unit)) st)
           :stop (mv (loop-outcome-after label
                                         (expression-outcome-stop
                                          condition.stop))
                     st)
           :holds (b* (((mv outcome st)
                        (interpret-block
                         block
                         nil
                         (change-eval-env env1 :locals condition.locals)
                         st
                         fuel)))
                    (mv (loop-outcome-after label outcome) st))))
         (st (eval-state-exit-scope st)))
      (expression-outcome-option-case
       outcome?
       :some (mv outcome?.val st)
       :none (interpret-predicate-loop label conditions block env st fuel))))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-block ((block rust$::block-expressionp)
                           (ext extension-optionp)
                           (env eval-envp)
                           (st eval-statep)
                           (fuel natp))
    :returns (mv (outcome expression-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel (rust$::block-expression-count block) 0)
    :short "Evaluate a block."
    (b* (((eval-env env) env)
         ((mv scope st) (eval-state-enter-scope st))
         ((mv statements st)
          (interpret-statement-list (block-statements block)
                                    scope
                                    env
                                    st
                                    fuel))
         (tail? (block-tail block)))
      (statement-outcome-case
       statements
       :stop (mv (expression-outcome-stop statements.stop)
                 (eval-state-exit-scope st))
       :locals
       (rust$::expression-option-case
        tail?
        :none (mv (expression-outcome-value (val-unit))
                  (eval-state-exit-scope st))
        :some
        (b* ((early (temporaries-end-early-p env.edition))
             ((mv tail-scope st) (if early
                                     (eval-state-enter-scope st)
                                   (mv env.scope st)))
             ((mv outcome st)
              (interpret-expression tail?.val
                                    (extension-of-part ext)
                                    (change-eval-env env
                                                     :locals statements.locals
                                                     :scope tail-scope)
                                    st
                                    fuel))
             (st (if early (eval-state-exit-scope st) st)))
          (mv outcome (eval-state-exit-scope st)))))))

  (define interpret-statement-list ((stmts rust$::statement-listp)
                                    (scope natp)
                                    (env eval-envp)
                                    (st eval-statep)
                                    (fuel natp))
    :returns (mv (outcome statement-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel (rust$::statement-list-count stmts) 0)
    :short "Execute some statements, one after another,
            up to the first that stops.
            The locals that they bind are in the scope given."
    (b* (((eval-env env) env)
         (st (eval-state-fix st))
         ((when (endp stmts)) (mv (statement-outcome-locals env.locals) st))
         ((mv first st)
          (interpret-statement (car stmts) scope env st fuel)))
      (statement-outcome-case
       first
       :stop (mv (statement-outcome-fix first) st)
       :locals (interpret-statement-list
                (cdr stmts)
                scope
                (change-eval-env env :locals first.locals)
                st
                fuel))))

  (define interpret-statement ((stmt rust$::statementp)
                               (scope natp)
                               (env eval-envp)
                               (st eval-statep)
                               (fuel natp))
    :returns (mv (outcome statement-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel (rust$::statement-count stmt) 0)
    :short "Execute a statement.
            The locals that a @('let') binds are in the scope given."
    (b* (((eval-env env) env)
         (st (eval-state-fix st)))
      (rust$::statement-case
       stmt

       :empty
       (mv (statement-outcome-locals env.locals) st)

       :let-statement
       (rust$::expression-option-case
        stmt.expression
        :none (mv (statement-outcome-stop
                   (stop-stuck "a let without an initializer"))
                  st)
        :some
        (b* (((unless (rust$::block-expression-option-case stmt.else :none))
              (mv (statement-outcome-stop (stop-stuck "a let with an else"))
                  st))
             ((mv temporaries st) (eval-state-enter-scope st))
             ((mv place st)
              (interpret-place
               stmt.expression.val
               (extension-of-let scope stmt.pattern)
               (make-place-use-match
                :patterns (list (pattern-of-no-top-alt stmt.pattern))
                :scrutinee stmt.expression.val)
               (change-eval-env env :scope temporaries)
               st
               fuel)))
          (place-outcome-case
           place
           :stop (mv (statement-outcome-stop place.stop)
                     (eval-state-exit-scope st))
           :place (b* (((mv outcome st)
                        (statement-pattern-bind stmt.pattern
                                                place.place
                                                scope
                                                env.locals
                                                st
                                                env.declarations)))
                    (mv outcome (eval-state-exit-scope st))))))

       :expression-statement
       (b* (((mv temporaries st) (eval-state-enter-scope st))
            ((mv outcome st)
             (interpret-expression stmt.expression
                                   nil
                                   (change-eval-env env :scope temporaries)
                                   st
                                   fuel)))
         (mv (expression-outcome-case
              outcome
              :stop (statement-outcome-stop outcome.stop)
              :value (statement-outcome-locals env.locals))
             (eval-state-exit-scope st)))

       :otherwise
       (mv (statement-outcome-stop (stop-stuck "a statement outside R0"))
           st))))

  ;;;;;;;;;;;;;;;;;;;;

  (define interpret-function ((item rust$::itemp)
                              (vals val-listp)
                              (env eval-envp)
                              (st eval-statep)
                              (fuel natp))
    :returns (mv (outcome expression-outcomep) (new-st eval-statep))
    :measure (interpreter-measure fuel 0 0)
    :short "Run a function on the values of its arguments."
    (b* ((st (eval-state-fix st))
         ((when (zp fuel)) (mv (expression-outcome-stop (stop-out-of-fuel)) st))
         (fuel (1- fuel)))
      (rust$::item-case
       item
       :function
       (rust$::block-expression-option-case
        item.body
        :none (mv (expression-outcome-stop
                   (stop-stuck "a function without a body"))
                  st)
        :some
        (b* (((mv scope st) (eval-state-enter-scope st))
             ((mv stop? locals st)
              (parameters-allocate item.parameters
                                   vals
                                   scope
                                   nil
                                   st
                                   (eval-env->declarations env)))
             ((when stop?)
              (mv (expression-outcome-stop stop?) (eval-state-exit-scope st)))
             ((mv temporaries st) (eval-state-enter-scope st))
             ((mv outcome st)
              (interpret-block item.body.val
                               nil
                               (change-eval-env env
                                                :locals locals
                                                :scope temporaries)
                               st
                               fuel)))
          (mv (function-outcome outcome)
              (eval-state-exit-scope (eval-state-exit-scope st)))))
       :otherwise (mv (expression-outcome-stop
                       (stop-stuck "a call of an item that is no function"))
                      st))))

  ;;;;;;;;;;;;;;;;;;;;

  :verify-guards :after-returns

  ///

  (defrulel zp-of-nfix
    (equal (zp (nfix x)) (zp x))
    :enable (zp nfix))

  (fty::deffixequiv-mutual interpret-expressions))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(define interpret-crate ((crate rust$::cratep)
                         (version versionp)
                         (edition editionp)
                         (overflow-checks booleanp)
                         (fuel natp))
  :returns (outcome expression-outcomep)
  :short "Run a crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "This runs the function @('main') of the crate, without arguments
     (see @(tsee crate-evaluation-p)).
     The outcome is the unit value, a panic, or undefined behavior,
     unless the run is out of fuel,
     or stuck, if the crate is not well typed."))
  (b* (((mv okp env) (crate-eval-env crate version edition overflow-checks))
       ((unless okp)
        (expression-outcome-stop
         (stop-stuck "a crate whose signatures are not valid")))
       ((mv found item) (item-list-function "main"
                                            (rust$::crate->items crate)))
       ((unless found)
        (expression-outcome-stop (stop-stuck "a crate without main")))
       ((mv outcome &)
        (interpret-function item nil env (eval-state-initial) fuel)))
    outcome))
