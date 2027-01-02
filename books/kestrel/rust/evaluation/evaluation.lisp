; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "temporaries")
(include-book "matching")

(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ evaluation
  :parents (dynamic-semantics)
  :short "The relation of evaluation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This relates a crate to the outcome of its run
     (see @(tsee crate-evaluates-to-p)):
     there is a derivation, a value of a fixtype,
     that records every evaluation in the run
     (see @(see derivations)),
     and a predicate that checks it, rule by rule
     (see @(see expression-evaluation)).")
   (xdoc::p
    "The rules are those of the Rust Reference,
     and those of rustc 1.87.0 and 1.100.0
     where the Reference does not say or rustc differs.
     A run that panics has a derivation, and so does one
     that comes to undefined behavior.
     A run that does not end has none, and neither has one that is stuck,
     which can only happen in a crate that is not well typed."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places and locals.

(fty::deftagsum place-step
  :short "Fixtype of the steps of a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "A step goes to a part of the value at a place,
     to a field that has a name of the struct at a place,
     or to what a pointer at the place points to."))
  (:part ((step pointer-step)))
  (:named-field ((name string)))
  (:dereference ())
  :pred place-stepp)

(fty::deflist place-step-list
  :short "Fixtype of lists of steps of a place."
  :elt-type place-step
  :true-listp t
  :elementp-of-nil nil
  :pred place-step-listp)

(fty::defprod deferred-place
  :short "Fixtype of places, whose dereferences are not done yet."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what an expression in a place context gives:
     a pointer to the local or the temporary where it starts,
     and the steps from there, the innermost first,
     as in a @(tsee pointer).
     Unlike a pointer, it can go through pointers in the memory,
     which are read when the place is used:
     in @('p[{ p = &b; 0 }]') the place is
     an element of what @('p') points to,
     and that is @('b') when the element is read.
     A field with a name is also looked up when the place is used,
     since the struct has to be read for that:
     in @('p.x[{ p = &b; 0 }]') nothing is read through @('p')
     before the assignment."))
  ((start pointer)
   (steps place-step-list))
  :pred deferred-placep)

(fty::defomap local-map
  :short "Fixtype of maps from the names of the locals in scope
          to pointers to their places."
  :long
  (xdoc::topstring
   (xdoc::p
    "The place of a local is an allocation,
     but in the guard of an arm of a @('match'),
     a name that the pattern binds by value is the place that it matches
     (see @(tsee bindings-places))."))
  :key-type string
  :val-type pointer
  :pred local-mapp)

(fty::defprod eval-env
  :short "Fixtype of the environments of evaluation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first five components are the same in a whole run:
     the items of the crate;
     what they declare, as an environment of typing without locals
     (see @(tsee crate-env));
     and the parameters of the semantics:
     the version and the edition of Rust,
     and whether the overflow of integers is checked.")
   (xdoc::p
    "The others are the locals in scope,
     and the number of the scope of the temporaries
     (see @(see temporaries))."))
  ((items rust$::item-list)
   (declarations typing-env)
   (version version)
   (edition edition)
   (overflow-checks bool)
   (locals local-map)
   (scope nat))
  :pred eval-envp)

(fty::deftagsum place-use
  :short "Fixtype of the uses of an expression in a place context,
          as far as they matter for the promotion of its temporary
          (see @(see promotion))."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the operand of a borrow;
     or it is matched with some patterns,
     as the scrutinee of a @('match') or the initializer of a @('let');
     or another use, in which the temporary is not promoted.
     A field or an element has the use of the expression that it is in:
     the temporary is for the value of the whole."))
  (:borrow ((mut bool)
            (operand rust$::expression)))
  (:match ((patterns rust$::pattern-list)
           (scrutinee rust$::expression)))
  (:other ())
  :pred place-usep)

(fty::defprod match-candidate
  :short "Fixtype of the candidates of a @('match')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A candidate is an arm with one of the ways in which its pattern matches
     (see @(see matching)).
     The candidates are tried in the order of the arms,
     and for an arm in the order of the ways."))
  ((arm rust$::match-arm)
   (way pattern-binding-list))
  :pred match-candidatep)

(fty::deflist match-candidate-list
  :short "Fixtype of lists of candidates of a @('match')."
  :elt-type match-candidate
  :true-listp t
  :elementp-of-nil nil
  :pred match-candidate-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Outcomes.

(fty::deftagsum expression-outcome
  :short "Fixtype of the outcomes of an expression in a value context,
          of a block, and of a call: a value, or a stop."
  (:value ((value val)))
  (:stop ((stop stop)))
  :pred expression-outcomep)

(fty::defoption expression-outcome-option
  expression-outcome
  :short "Fixtype of optional outcomes of an expression in a value context:
          none, where a loop goes on."
  :pred expression-outcome-optionp)

(fty::deftagsum expression-list-outcome
  :short "Fixtype of the outcomes of some expressions
          that are evaluated one after another:
          their values, or the stop of the first that stops."
  (:values ((values val-list)))
  (:stop ((stop stop)))
  :pred expression-list-outcomep)

(fty::deftagsum place-outcome
  :short "Fixtype of the outcomes of an expression in a place context:
          a place, or a stop."
  (:place ((place deferred-place)))
  (:stop ((stop stop)))
  :pred place-outcomep)

(fty::deftagsum condition-outcome
  :short "Fixtype of the outcomes of the condition
          of an @('if') or a @('while')."
  :long
  (xdoc::topstring
   (xdoc::p
    "It holds, with the locals in scope where it does,
     which include those that a @('let') binds;
     or it fails; or it stops."))
  (:holds ((locals local-map)))
  (:fails ())
  (:stop ((stop stop)))
  :pred condition-outcomep)

(fty::deftagsum statement-outcome
  :short "Fixtype of the outcomes of a statement:
          the locals in scope after it, or a stop."
  (:locals ((locals local-map)))
  (:stop ((stop stop)))
  :pred statement-outcomep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Derivations.

(fty::deftypes derivations
  :short "Fixtypes of the derivations of evaluation."
  :long
  (xdoc::topstring
   (xdoc::p
    "A derivation records an evaluation:
     its outcome, the state after it, and the rule that gives them,
     with a derivation for each part that was evaluated.
     There is one rule for each form of expression.
     The parts of a rule are listed in the order of evaluation,
     which is not always that of the program:
     an assignment evaluates its right side first.")
   (xdoc::p
    "A part that is always evaluated has a derivation.
     A part that may not be evaluated has an optional one:
     it is absent when an earlier part stops,
     as the right operand is in @('return + 1u8');
     when an earlier part makes it unnecessary,
     as the right operand is in @('false && b');
     and when the program does not have the part,
     as the value of @('break') without one.")
   (xdoc::p
    "Where a rule evaluates a list of parts,
     it has the list of the derivations of those that were evaluated:
     all of them, or those up to the first that stops."))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod expression-derivation
    :short "Fixtype of the derivations of an expression in a value context."
    ((outcome expression-outcome)
     (state-after eval-state)
     (rule expression-rule))
    :pred expression-derivationp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum expression-rule
    :short "Fixtype of the rules for an expression in a value context."
    :long
    (xdoc::topstring
     (xdoc::p
      "These are:")
     (xdoc::ul
      (xdoc::li
       "@(':literal') for a literal, also with @('-') before it;")
      (xdoc::li
       "@(':unit-constructor') for a unit struct or variant;")
      (xdoc::li
       "@(':read') for a place expression, whose value is copied;")
      (xdoc::li
       "@(':grouped') for an expression in parentheses
        that is not a place expression;")
      (xdoc::li
       "@(':borrow'), @(':negation'), @(':cast'),
        @(':arithmetic-or-logical'), and @(':comparison')
        for these operators;")
      (xdoc::li
       "@(':lazy-boolean') for @('&&') and @('||'),
        with no right operand if the left one decides;")
      (xdoc::li
       "@(':assignment') and @(':compound-assignment'),
        with the right side first;")
      (xdoc::li
       "@(':tuple'), @(':array'), and @(':repeat')
        for @('(a, b)'), @('[a, b]'), and @('[a; 2]');")
      (xdoc::li
       "@(':struct') for @('S { a: x, ..b }'),
        with the fields in the order in which they are written,
        and then the base;")
      (xdoc::li
       "@(':constructor-call') for a call of a tuple struct or variant,
        and @(':function-call') for a call of a function;")
      (xdoc::li
       "@(':break'), @(':continue'), and @(':return');")
      (xdoc::li
       "@(':block') and @(':label-block');")
      (xdoc::li
       "@(':infinite-loop') and @(':predicate-loop'),
        that is, @('while'), with a derivation for each iteration;")
      (xdoc::li
       "@(':if'), with the block if the condition holds,
        and the @('else') if it fails;")
      (xdoc::li
       "@(':match'), with the candidates that are tried.")))
    (:literal ())
    (:unit-constructor ())
    (:read ((place place-derivation)))
    (:grouped ((expression expression-derivation)))
    (:borrow ((operand place-derivation)))
    (:negation ((operand expression-derivation)))
    (:cast ((operand expression-derivation)))
    (:arithmetic-or-logical ((left expression-derivation)
                             (right expression-derivation-option)))
    (:comparison ((left expression-derivation)
                  (right expression-derivation-option)))
    (:lazy-boolean ((left expression-derivation)
                    (right expression-derivation-option)))
    (:assignment ((right expression-derivation)
                  (left place-derivation-option)))
    (:compound-assignment ((right expression-derivation)
                           (left place-derivation-option)))
    (:tuple ((elements expression-derivation-list)))
    (:array ((elements expression-derivation-list)))
    (:repeat ((element expression-derivation)))
    (:struct ((fields expression-derivation-list)
              (base place-derivation-option)))
    (:constructor-call ((arguments expression-derivation-list)))
    (:function-call ((arguments expression-derivation-list)
                     (function function-derivation-option)))
    (:break ((value expression-derivation-option)))
    (:continue ())
    (:return ((value expression-derivation-option)))
    (:block ((block block-derivation)))
    (:label-block ((block block-derivation)))
    (:infinite-loop ((iterations block-derivation-list)))
    (:predicate-loop ((iterations predicate-loop-iteration-derivation-list)))
    (:if ((condition condition-derivation)
          (block block-derivation-option)
          (else expression-derivation-option)))
    (:match ((scrutinee place-derivation)
             (candidates match-candidate-derivation-list)))
    :pred expression-rulep
    :base-case-override :literal
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption expression-derivation-option
    expression-derivation
    :short "Fixtype of optional derivations of an expression
            in a value context."
    :pred expression-derivation-optionp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deflist expression-derivation-list
    :short "Fixtype of lists of derivations of expressions in a value context."
    :elt-type expression-derivation
    :true-listp t
    :elementp-of-nil nil
    :pred expression-derivation-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod place-derivation
    :short "Fixtype of the derivations of an expression in a place context."
    ((outcome place-outcome)
     (state-after eval-state)
     (rule place-rule))
    :pred place-derivationp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum place-rule
    :short "Fixtype of the rules for an expression in a place context."
    :long
    (xdoc::topstring
     (xdoc::p
      "These are:
       @(':local') for a local;
       @(':dereference'), @(':field'), and @(':index')
       for @('*e'), for @('e.a') and @('e.0'), and for @('e[i]');
       @(':grouped') for a place expression in parentheses;
       and @(':temporary') for any other expression,
       whose value is put in a temporary."))
    (:local ())
    (:dereference ((operand place-derivation)))
    (:field ((operand place-derivation)))
    (:index ((operand place-derivation)
             (index expression-derivation-option)))
    (:grouped ((expression place-derivation)))
    (:temporary ((expression expression-derivation)))
    :pred place-rulep
    :base-case-override :local
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption place-derivation-option
    place-derivation
    :short "Fixtype of optional derivations of an expression
            in a place context."
    :pred place-derivation-optionp
    :measure (two-nats-measure (acl2-count x) 3))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod condition-derivation
    :short "Fixtype of the derivations of a condition."
    ((outcome condition-outcome)
     (state-after eval-state)
     (rule condition-rule))
    :pred condition-derivationp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::deftagsum condition-rule
    :short "Fixtype of the rules for a condition:
            an expression, or a @('let') with its scrutinee."
    (:expression ((expression expression-derivation)))
    (:let ((scrutinee place-derivation)))
    :pred condition-rulep
    :base-case-override :expression
    :measure (two-nats-measure (acl2-count x) 3))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod match-candidate-derivation
    :short "Fixtype of the derivations of a candidate of a @('match')
            that is tried (see @(tsee match-candidate))."
    :long
    (xdoc::topstring
     (xdoc::p
      "The guard is absent when the arm has none.
       The body is absent when the guard gives @('false'),
       and then the next candidate is tried,
       or when the guard stops."))
    ((guard expression-derivation-option)
     (body expression-derivation-option))
    :pred match-candidate-derivationp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::deflist match-candidate-derivation-list
    :short "Fixtype of lists of derivations of the candidates
            of a @('match')."
    :elt-type match-candidate-derivation
    :true-listp t
    :elementp-of-nil nil
    :pred match-candidate-derivation-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::defprod predicate-loop-iteration-derivation
    :short "Fixtype of the derivations of an iteration of a @('while')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The block is absent when the condition fails or stops,
       which ends the loop."))
    ((condition condition-derivation)
     (block block-derivation-option))
    :pred predicate-loop-iteration-derivationp
    :measure (two-nats-measure (acl2-count x) 6))

  (fty::deflist predicate-loop-iteration-derivation-list
    :short "Fixtype of lists of derivations of the iterations
            of a @('while')."
    :elt-type predicate-loop-iteration-derivation
    :true-listp t
    :elementp-of-nil nil
    :pred predicate-loop-iteration-derivation-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod block-derivation
    :short "Fixtype of the derivations of a block:
            of its statements, and of its tail, if it has one
            (see @(tsee block-tail))."
    ((outcome expression-outcome)
     (state-after eval-state)
     (statements statement-derivation-list)
     (tail expression-derivation-option))
    :pred block-derivationp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defoption block-derivation-option
    block-derivation
    :short "Fixtype of optional derivations of a block."
    :pred block-derivation-optionp
    :measure (two-nats-measure (acl2-count x) 5))

  (fty::deflist block-derivation-list
    :short "Fixtype of lists of derivations of blocks:
            the iterations of a @('loop')."
    :elt-type block-derivation
    :true-listp t
    :elementp-of-nil nil
    :pred block-derivation-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::defprod statement-derivation
    :short "Fixtype of the derivations of a statement."
    ((outcome statement-outcome)
     (state-after eval-state)
     (rule statement-rule))
    :pred statement-derivationp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum statement-rule
    :short "Fixtype of the rules for a statement:
            an empty one, a @('let') with its initializer,
            or an expression."
    (:empty ())
    (:let ((initializer place-derivation)))
    (:expression ((expression expression-derivation)))
    :pred statement-rulep
    :base-case-override :empty
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist statement-derivation-list
    :short "Fixtype of lists of derivations of statements."
    :elt-type statement-derivation
    :true-listp t
    :elementp-of-nil nil
    :pred statement-derivation-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod function-derivation
    :short "Fixtype of the derivations of a run of a function
            on the values of its arguments."
    :long
    (xdoc::topstring
     (xdoc::p
      "The body is absent when matching the parameters stops:
       the pattern in @('fn f(&x: &u8)') reads
       what the argument points to,
       which is undefined behavior if that has been freed."))
    ((outcome expression-outcome)
     (state-after eval-state)
     (body block-derivation-option))
    :pred function-derivationp
    :measure (two-nats-measure (acl2-count x) 6))

  (fty::defoption function-derivation-option
    function-derivation
    :short "Fixtype of optional derivations of a run of a function."
    :pred function-derivation-optionp
    :measure (two-nats-measure (acl2-count x) 7)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Outcomes and lists of derivations.

(define expression-outcome-of ((stop? stop-optionp) (val valp))
  :returns (outcome expression-outcomep)
  :short "The outcome of an operation that gives a value, unless it stops."
  (stop-option-case stop?
                    :some (expression-outcome-stop stop?.val)
                    :none (expression-outcome-value val)))

(define stop-of-rust-p ((stop stopp))
  :returns (yes/no booleanp)
  :short "Check if a stop is one of a run of a Rust program:
          the evaluation is not stuck, nor out of fuel."
  (not (or (stop-case stop :stuck)
           (stop-case stop :out-of-fuel))))

(define expression-outcome-of-rust-p ((outcome expression-outcomep))
  :returns (yes/no booleanp)
  :short "Check if an outcome is a value or a stop of a run of a program."
  (expression-outcome-case outcome
                           :value t
                           :stop (stop-of-rust-p outcome.stop)))

(define expression-list-outcome-of-rust-p ((outcome expression-list-outcomep))
  :returns (yes/no booleanp)
  :short "Check if an outcome is some values or a stop of a run of a program."
  (expression-list-outcome-case outcome
                                :values t
                                :stop (stop-of-rust-p outcome.stop)))

(define place-outcome-of-rust-p ((outcome place-outcomep))
  :returns (yes/no booleanp)
  :short "Check if an outcome is a place or a stop of a run of a program."
  (place-outcome-case outcome
                      :place t
                      :stop (stop-of-rust-p outcome.stop)))

(define condition-outcome-of-rust-p ((outcome condition-outcomep))
  :returns (yes/no booleanp)
  :short "Check if an outcome is that a condition holds or fails,
          or a stop of a run of a program."
  (condition-outcome-case outcome
                          :holds t
                          :fails t
                          :stop (stop-of-rust-p outcome.stop)))

(define statement-outcome-of-rust-p ((outcome statement-outcomep))
  :returns (yes/no booleanp)
  :short "Check if an outcome is some locals or a stop of a run of a program."
  (statement-outcome-case outcome
                          :locals t
                          :stop (stop-of-rust-p outcome.stop)))

(define expression-derivation-list-outcome
  ((derivs expression-derivation-listp))
  :returns (outcome expression-list-outcomep)
  :short "The outcome of some expressions evaluated one after another."
  (b* (((when (endp derivs)) (expression-list-outcome-values nil))
       (outcome (expression-derivation->outcome (car derivs))))
    (expression-outcome-case
     outcome
     :stop (expression-list-outcome-stop outcome.stop)
     :value (b* ((rest (expression-derivation-list-outcome (cdr derivs))))
              (expression-list-outcome-case
               rest
               :values (expression-list-outcome-values
                        (cons outcome.value rest.values))
               :stop (expression-list-outcome-stop rest.stop)))))
  :verify-guards :after-returns)

(define expression-derivation-list-state
  ((derivs expression-derivation-listp) (st eval-statep))
  :returns (new-st eval-statep)
  :short "The state after some expressions evaluated one after another
          from a state."
  (if (endp derivs)
      (eval-state-fix st)
    (expression-derivation-list-state
     (cdr derivs)
     (expression-derivation->state-after (car derivs)))))

(define statement-derivation-list-outcome
  ((derivs statement-derivation-listp) (locals local-mapp))
  :returns (outcome statement-outcomep)
  :short "The outcome of some statements evaluated one after another
          with some locals in scope before them."
  (b* (((when (endp derivs)) (statement-outcome-locals locals))
       (outcome (statement-derivation->outcome (car derivs))))
    (statement-outcome-case
     outcome
     :stop (statement-outcome-stop outcome.stop)
     :locals (statement-derivation-list-outcome (cdr derivs)
                                                outcome.locals))))

(define statement-derivation-list-state
  ((derivs statement-derivation-listp) (st eval-statep))
  :returns (new-st eval-statep)
  :short "The state after some statements evaluated one after another
          from a state."
  (if (endp derivs)
      (eval-state-fix st)
    (statement-derivation-list-state
     (cdr derivs)
     (statement-derivation->state-after (car derivs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The memory of a state.

(define eval-state-read ((pointer pointerp) (st eval-statep))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "Read the value that a pointer points to."
  (memory-read pointer (eval-state->memory st)))

(define eval-state-write ((pointer pointerp) (val valp) (st eval-statep))
  :returns (mv (stop? stop-optionp) (new-st eval-statep))
  :short "Write a value where a pointer points."
  (b* (((mv stop? mem) (memory-write pointer val (eval-state->memory st))))
    (mv stop? (change-eval-state st :memory mem))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places.

(define place-extend ((step place-stepp) (place deferred-placep))
  :returns (new-place deferred-placep)
  :short "Add a step to a place."
  (change-deferred-place place
                         :steps (cons (place-step-fix step)
                                      (deferred-place->steps place))))

(define pointer-to-named-field ((name stringp)
                                (pointer pointerp)
                                (st eval-statep)
                                (declarations typing-envp))
  :returns (mv (stop? stop-optionp) (new-pointer pointerp))
  :short "The pointer to a named field of the struct
          that a pointer points to."
  :long
  (xdoc::topstring
   (xdoc::p
    "The declaration of the struct gives the index of the field.
     The name of the struct is in its value, which is read for that."))
  (b* (((mv stop? val) (eval-state-read pointer st))
       ((when stop?) (mv stop? (pointer-fix pointer)))
       ((unless (val-case val :struct))
        (mv (stop-stuck "a field of a value without fields")
            (pointer-fix pointer)))
       ((mv found fields) (env-struct (val-struct->name val) declarations))
       (index? (and found (fields-named-index name fields)))
       ((unless index?)
        (mv (stop-stuck "a field that does not exist")
            (pointer-fix pointer))))
    (mv nil (pointer-extend (pointer-step-field index?) pointer))))

(define place-pointer ((place deferred-placep)
                       (st eval-statep)
                       (declarations typing-envp))
  :returns (mv (stop? stop-optionp) (pointer pointerp))
  :short "The pointer to a place, by reading the pointers on the way to it."
  (place-steps-pointer (deferred-place->steps place)
                       (deferred-place->start place)
                       st
                       declarations)
  :prepwork
  ((define place-steps-pointer ((steps place-step-listp)
                                (start pointerp)
                                (st eval-statep)
                                (declarations typing-envp))
     :returns (mv (stop? stop-optionp) (pointer pointerp))
     :short "The pointer to where some steps lead from a pointer."
     (b* (((when (endp steps)) (mv nil (pointer-fix start)))
          ((mv stop? pointer)
           (place-steps-pointer (cdr steps) start st declarations))
          ((when stop?) (mv stop? pointer))
          (step (car steps)))
       (place-step-case step
                        :part (mv nil (pointer-extend step.step pointer))
                        :named-field (pointer-to-named-field step.name
                                                             pointer
                                                             st
                                                             declarations)
                        :dereference
                        (memory-read-pointer pointer
                                             (eval-state->memory st))))
     :verify-guards :after-returns)))

(define place-read ((place deferred-placep)
                    (st eval-statep)
                    (declarations typing-envp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "Read the value at a place."
  (b* (((mv stop? pointer) (place-pointer place st declarations))
       ((when stop?) (mv stop? (val-unit))))
    (eval-state-read pointer st)))

(define place-write ((place deferred-placep)
                     (val valp)
                     (st eval-statep)
                     (declarations typing-envp))
  :returns (mv (stop? stop-optionp) (new-st eval-statep))
  :short "Write a value at a place."
  (b* (((mv stop? pointer) (place-pointer place st declarations))
       ((when stop?) (mv stop? (eval-state-fix st))))
    (eval-state-write pointer val st)))

(define place-positional-field ((index rust$::tuple-indexp)
                                (place deferred-placep))
  :returns (outcome place-outcomep)
  :short "The place of a field of the tuple or the tuple struct at a place."
  (b* ((index? (tuple-index-value index))
       ((unless index?)
        (place-outcome-stop (stop-stuck "a field that does not exist"))))
    (place-outcome-place
     (place-extend (place-step-part (pointer-step-field index?)) place))))

(define place-element ((index valp)
                       (place deferred-placep)
                       (st eval-statep)
                       (declarations typing-envp))
  :returns (outcome place-outcomep)
  :short "The place of an element of the array at a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "The index is compared with the length of the array here,
     when the index expression has been evaluated,
     also if the element is not read."))
  (b* (((mv stop? val) (place-read place st declarations))
       ((when stop?) (place-outcome-stop stop?))
       ((unless (and (val-case val :array)
                     (val-case index :int)
                     (integer-type-case (val-int->type index) :usize)))
        (place-outcome-stop (stop-stuck "an index that does not apply")))
       (length (len (val-array->elements val)))
       (index (nfix (val-int->value index)))
       ((unless (< index length))
        (place-outcome-stop
         (stop-panic (make-panic-reason-index-out-of-bounds :length length
                                                            :index index)))))
    (place-outcome-place
     (place-extend (place-step-part (pointer-step-element index)) place))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions.

(define expression-local-place-p ((expr rust$::expressionp)
                                  (locals local-mapp))
  :returns (yes/no booleanp)
  :short "Check if an expression is a place expression,
          with some locals in scope."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is a local, a dereference, a field, an index,
     or one of these in parentheses, as in @(tsee expression-place-p)."))
  :measure (rust$::expression-count expr)
  (rust$::expression-case
   expr
   :path-expression (consp (omap::assoc (path-local-name expr.path)
                                        (local-map-fix locals)))
   :dereference-expression t
   :field-expression t
   :tuple-indexing-expression t
   :index-expression t
   :grouped-expression (expression-local-place-p expr.expression locals)
   :otherwise nil))

(define expression-path ((expr rust$::expressionp))
  :returns (mv (okp booleanp) (path rust$::path-in-expressionp))
  :short "The path that an expression is, if it is one."
  (b* ((irr (rust$::irr-path-in-expression))
       ((unless (rust$::expression-case expr :path-expression)) (mv nil irr))
       (path (rust$::expression-path-expression->path expr))
       ((unless (rust$::path-expression-case path :path-in-expression))
        (mv nil irr)))
    (mv t (rust$::path-expression-path-in-expression->path path))))

(define constructor-outcome ((path rust$::path-in-expressionp)
                             (vals val-listp)
                             (declarations typing-envp))
  :returns (outcome expression-outcomep)
  :short "The value of the struct or of the variant that a path names,
          with some values of its fields, in the order of the declaration."
  (b* (((mv found type fields) (path-in-expression-item path declarations))
       (names? (path-in-expression-names path))
       (stuck (expression-outcome-stop
               (stop-stuck "a constructor that does not have these fields")))
       ((unless (and found
                     names?
                     (equal (len vals) (len (fields-types fields)))))
        stuck))
    (path-names-case
     names?
     :name (expression-outcome-value
            (make-val-struct :name names?.name :fields vals))
     :variant (type-case
               type
               :enum (expression-outcome-value
                      (make-val-variant :enum names?.enum
                                        :name names?.variant
                                        :fields vals))
               :otherwise stuck))))

(define struct-expr-field-index ((field rust$::struct-expr-fieldp)
                                 (fields fieldsp))
  :returns (index? nat-optionp)
  :short "The index of the field that a field of a struct expression gives,
          if the declaration of the fields has it."
  (rust$::struct-expr-field-case
   field
   :shorthand (fields-named-index (rust$::identifier->name field.name) fields)
   :identifier (fields-named-index (rust$::identifier->name field.name) fields)
   :tuple-index (tuple-index-value field.index)))

(define struct-expr-field-list-val ((index natp)
                                    (exprs rust$::struct-expr-field-listp)
                                    (vals val-listp)
                                    (fields fieldsp))
  :returns (val? val-optionp)
  :short "The value that a struct expression gives to the field of an index,
          if it does, given the values of its fields as they are written."
  (b* (((when (or (endp exprs) (endp vals))) nil)
       ((when (equal (struct-expr-field-index (car exprs) fields)
                     (lnfix index)))
        (val-fix (car vals))))
    (struct-expr-field-list-val index (cdr exprs) (cdr vals) fields)))

(define struct-expr-field-vals ((index natp)
                                (types type-listp)
                                (exprs rust$::struct-expr-field-listp)
                                (vals val-listp)
                                (base-vals val-listp)
                                (fields fieldsp))
  :returns (field-vals val-listp)
  :short "The values of the fields of a struct expression
          from an index on, which have some types,
          in the order of the declaration."
  :long
  (xdoc::topstring
   (xdoc::p
    "A field that is not written has the value that the base has.
     If there is none, the values end there."))
  (b* (((when (endp types)) nil)
       (index (lnfix index))
       (val? (or (struct-expr-field-list-val index exprs vals fields)
                 (val-list-nth index base-vals)))
       ((unless val?) nil))
    (cons val?
          (struct-expr-field-vals (1+ index)
                                  (cdr types)
                                  exprs
                                  vals
                                  base-vals
                                  fields)))
  :measure (acl2-count types))

(define struct-outcome ((path rust$::path-in-expressionp)
                        (exprs rust$::struct-expr-field-listp)
                        (vals val-listp)
                        (base? val-optionp)
                        (declarations typing-envp))
  :returns (outcome expression-outcomep)
  :short "The value of a struct expression,
          given the values of its fields as they are written,
          and that of its base, if it has one."
  (b* (((mv & & fields) (path-in-expression-item path declarations))
       (base-vals (val-option-case base?
                                   :some (val-case base?.val
                                                   :struct base?.val.fields
                                                   :otherwise nil)
                                   :none nil)))
    (constructor-outcome path
                         (struct-expr-field-vals 0
                                                 (fields-types fields)
                                                 exprs
                                                 vals
                                                 base-vals
                                                 fields)
                         declarations)))

(define val-list-repeat ((count natp) (val valp))
  :returns (vals val-listp)
  :short "A value as many times as a number."
  (if (zp count)
      nil
    (cons (val-fix val) (val-list-repeat (1- count) val)))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define cast-outcome ((val valp)
                      (type rust$::typep)
                      (declarations typing-envp))
  :returns (outcome expression-outcomep)
  :short "The outcome of a cast of a value to a type."
  (b* ((type (denoted-type type
                           (typing-env->structs declarations)
                           (typing-env->enums declarations)))
       ((when (fty::reserrp type))
        (expression-outcome-stop (stop-stuck "a cast to an invalid type")))
       ((mv stop? new-val) (eval-cast val type)))
    (expression-outcome-of stop? new-val)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Temporaries.

(define place-use-promoted-p ((use place-usep)
                              (val valp)
                              (declarations typing-envp))
  :returns (yes/no booleanp)
  :short "Check if the temporary for an expression in a place context
          is promoted, given its use and its value."
  (place-use-case use
                  :borrow (borrow-promoted-p use.mut
                                             use.operand
                                             val
                                             declarations)
                  :match (match-promoted-p use.patterns
                                           use.scrutinee
                                           val
                                           declarations)
                  :other nil))

(define temporary-scope ((promoted booleanp)
                         (ext extension-optionp)
                         (env eval-envp))
  :returns (scope? nat-optionp)
  :short "The scope of the temporary for an expression,
          or none if it is promoted."
  (if promoted
      nil
    (extension-temporary-scope ext (eval-env->scope env))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bindings.

(define bindings-allocate ((bindings pattern-binding-listp)
                           (scope natp)
                           (locals local-mapp)
                           (st eval-statep))
  :returns (mv (stop? stop-optionp)
               (new-locals local-mapp)
               (new-st eval-statep))
  :short "Make the locals that some bindings bind, in a scope,
          and add them to those in scope."
  (b* ((locals (local-map-fix locals))
       (st (eval-state-fix st))
       ((when (endp bindings)) (mv nil locals st))
       ((pattern-binding binding) (car bindings))
       ((mv stop? val) (if binding.ref
                           (mv nil (val-pointer binding.pointer))
                         (eval-state-read binding.pointer st)))
       ((when stop?) (mv stop? locals st))
       ((mv allocation st) (eval-state-allocate val (lnfix scope) st)))
    (bindings-allocate (cdr bindings)
                       scope
                       (omap::update binding.name
                                     (pointer allocation nil)
                                     locals)
                       st)))

(define pattern-binding-list-by-ref ((ref booleanp)
                                     (bindings pattern-binding-listp))
  :returns (new-bindings pattern-binding-listp)
  :short "The bindings by @('ref') among some bindings,
          or the others, as @('ref') says."
  (b* (((when (endp bindings)) nil)
       (binding (pattern-binding-fix (car bindings)))
       (rest (pattern-binding-list-by-ref ref (cdr bindings))))
    (if (iff (pattern-binding->ref binding) ref)
        (cons binding rest)
      rest)))

(define bindings-places ((bindings pattern-binding-listp) (locals local-mapp))
  :returns (new-locals local-mapp)
  :short "Let the names of some bindings by value
          be the places that they bind, for a guard."
  :long
  (xdoc::topstring
   (xdoc::p
    "The value is copied or moved only after the guard has succeeded.
     Until then the name is used through a shared reference to the place,
     so @('&x') in the guard is a reference to what @('x') matches ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.100.0/reference/expressions/match-expr.html"
     "Reference: Match expressions, Match guards")
    "].
     It can be used after the guard,
     as in @('match a { x if { r = &x; true } => *r, _ => 0 }')."))
  (b* ((locals (local-map-fix locals))
       ((when (endp bindings)) locals)
       ((pattern-binding binding) (car bindings)))
    (bindings-places (cdr bindings)
                     (omap::update binding.name binding.pointer locals))))

(define pattern-ways-first ((ways pattern-way-listp))
  :returns (way pattern-binding-listp)
  :short "The first of the ways in which a pattern matches."
  (if (pattern-way-exists-p ways)
      (pattern-binding-list-fix (car ways))
    nil)
  :guard-hints (("Goal" :in-theory (enable pattern-way-exists-p))))

(define irrefutable-pattern-bind ((pattern rust$::pattern-no-top-altp)
                                  (pointer pointerp)
                                  (scope natp)
                                  (locals local-mapp)
                                  (st eval-statep)
                                  (declarations typing-envp))
  :returns (mv (stop? stop-optionp)
               (new-locals local-mapp)
               (new-st eval-statep))
  :short "Make the locals of the pattern of a @('let') or of a parameter,
          which is matched with the value that a pointer points to."
  (b* (((mv stop? ways) (pattern-no-top-alt-ways pattern
                                                 pointer
                                                 (eval-state->memory st)
                                                 declarations))
       ((when stop?) (mv stop? (local-map-fix locals) (eval-state-fix st)))
       ((unless (pattern-way-exists-p ways))
        (mv (stop-stuck "a refutable pattern that does not match")
            (local-map-fix locals)
            (eval-state-fix st))))
    (bindings-allocate (pattern-ways-first ways) scope locals st)))

(define match-arm-list-patterns ((arms rust$::match-arm-listp))
  :returns (patterns rust$::pattern-listp)
  :short "The patterns of the arms of a @('match')."
  (if (endp arms)
      nil
    (cons (rust$::match-arm->pattern (car arms))
          (match-arm-list-patterns (cdr arms)))))

(define match-candidate-list-of-arm ((arm rust$::match-armp)
                                     (ways pattern-way-listp))
  :returns (candidates match-candidate-listp)
  :short "The candidates of an arm, given the ways in which it matches."
  (if (endp ways)
      nil
    (cons (make-match-candidate :arm arm :way (car ways))
          (match-candidate-list-of-arm arm (cdr ways)))))

(define match-arm-list-candidates ((arms rust$::match-arm-listp)
                                   (pointer pointerp)
                                   (st eval-statep)
                                   (declarations typing-envp))
  :returns (mv (stop? stop-optionp) (candidates match-candidate-listp))
  :short "The candidates of a @('match')
          whose scrutinee is what a pointer points to."
  :long
  (xdoc::topstring
   (xdoc::p
    "All arms are matched here, before a guard is evaluated:
     a guard cannot change what the patterns test,
     which the borrow checker of rustc makes sure of."))
  (b* (((when (endp arms)) (mv nil nil))
       (arm (car arms))
       ((mv stop? ways) (pattern-ways (rust$::match-arm->pattern arm)
                                      pointer
                                      (eval-state->memory st)
                                      declarations))
       ((when stop?) (mv stop? nil))
       ((mv stop? candidates)
        (match-arm-list-candidates (cdr arms) pointer st declarations))
       ((when stop?) (mv stop? nil)))
    (mv nil (append (match-candidate-list-of-arm arm ways) candidates))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Loops, labeled blocks, and functions.

(define loop-outcome-after ((label rust$::lifetime-optionp)
                            (outcome expression-outcomep))
  :returns (loop-outcome? expression-outcome-optionp)
  :short "The outcome of a loop after an iteration
          whose block has an outcome, or none if the loop goes on."
  (b* ((labels (loop-labels label)))
    (expression-outcome-case
     outcome
     :value nil
     :stop (stop-case
            outcome.stop
            :break (if (member-equal outcome.stop.label labels)
                       (expression-outcome-value outcome.stop.value)
                     (expression-outcome-fix outcome))
            :continue (if (member-equal outcome.stop.label labels)
                          nil
                        (expression-outcome-fix outcome))
            :otherwise (expression-outcome-fix outcome)))))

(define label-block-outcome ((label rust$::lifetimep)
                             (outcome expression-outcomep))
  :returns (new-outcome expression-outcomep)
  :short "The outcome of a labeled block, given that of the block:
          a @('break') with the label gives its value."
  (expression-outcome-case
   outcome
   :value (expression-outcome-fix outcome)
   :stop (stop-case
          outcome.stop
          :break (if (equal outcome.stop.label (rust$::lifetime->name label))
                     (expression-outcome-value outcome.stop.value)
                   (expression-outcome-fix outcome))
          :otherwise (expression-outcome-fix outcome))))

(define function-outcome ((outcome expression-outcomep))
  :returns (new-outcome expression-outcomep)
  :short "The outcome of a call, given that of the body of the function:
          a @('return') gives its value."
  (expression-outcome-case
   outcome
   :value (expression-outcome-fix outcome)
   :stop (stop-case
          outcome.stop
          :return (expression-outcome-value outcome.stop.value)
          :break (expression-outcome-stop (stop-stuck "a break out of a loop"))
          :continue (expression-outcome-stop
                     (stop-stuck "a continue out of a loop"))
          :otherwise (expression-outcome-fix outcome))))

(define item-list-function ((name stringp) (items rust$::item-listp))
  :returns (mv (found booleanp) (item rust$::itemp))
  :short "The function with a name among some items, if there is one."
  (b* (((when (endp items)) (mv nil (rust$::irr-item)))
       (item (rust$::item-fix (car items)))
       ((when (and (rust$::item-case item :function)
                   (equal (rust$::identifier->name (rust$::function->name item))
                          (acl2::str-fix name))))
        (mv t item)))
    (item-list-function name (cdr items)))
  :guard-hints (("Goal" :in-theory (enable endp))))

(define callee-function ((function rust$::expressionp)
                         (items rust$::item-listp))
  :returns (mv (found booleanp) (item rust$::itemp))
  :short "The function of the crate that a call calls, if it calls one."
  (b* (((mv okp path) (expression-path function))
       (names? (path-in-expression-names path))
       ((unless (and okp
                     names?
                     (path-names-case names? :name)
                     (path-names-name->crate names?)))
        (mv nil (rust$::irr-item))))
    (item-list-function (path-names-name->name names?) items)))

(define parameters-allocate ((params rust$::function-param-listp)
                             (vals val-listp)
                             (scope natp)
                             (locals local-mapp)
                             (st eval-statep)
                             (declarations typing-envp))
  :returns (mv (stop? stop-optionp)
               (new-locals local-mapp)
               (new-st eval-statep))
  :short "Make the locals of the parameters of a function, in a scope,
          given the values of the arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each argument has an allocation,
     with which the pattern of the parameter is matched."))
  (b* ((locals (local-map-fix locals))
       (st (eval-state-fix st))
       (stuck (stop-stuck "a call with another number of arguments"))
       ((when (endp params)) (mv (if (endp vals) nil stuck) locals st))
       ((when (endp vals)) (mv stuck locals st))
       (param (car params))
       ((unless (rust$::function-param-case param :function-param-pattern))
        (mv (stop-stuck "a parameter without a pattern") locals st))
       ((mv allocation st)
        (eval-state-allocate (car vals) (lnfix scope) st))
       ((mv stop? locals st)
        (irrefutable-pattern-bind (rust$::function-param-pattern->pattern param)
                                  (pointer allocation nil)
                                  scope
                                  locals
                                  st
                                  declarations))
       ((when stop?) (mv stop? locals st)))
    (parameters-allocate (cdr params)
                         (cdr vals)
                         scope
                         locals
                         st
                         declarations)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Steps of single rules.

(define place-compound-assign ((place deferred-placep)
                               (op rust$::arithmetic-or-logical-operatorp)
                               (right valp)
                               (checks booleanp)
                               (st eval-statep)
                               (declarations typing-envp))
  :returns (mv (stop? stop-optionp) (new-st eval-statep))
  :short "Combine the value at a place with another one, as @('+=') does."
  (b* (((mv stop? left) (place-read place st declarations))
       ((when stop?) (mv stop? (eval-state-fix st)))
       ((mv stop? val) (eval-arithmetic-or-logical op left right checks))
       ((when stop?) (mv stop? (eval-state-fix st))))
    (place-write place val st declarations)))

(define expression-array-elements ((expr rust$::expressionp))
  :returns (mv (okp booleanp) (elements rust$::expression-listp))
  :short "The elements of an array expression, if it is one with a list."
  (b* (((unless (rust$::expression-case expr :array-expression)) (mv nil nil))
       (elements? (rust$::array-expression->elements expr)))
    (rust$::array-elements-option-case
     elements?
     :none (mv t nil)
     :some (b* ((elements elements?.val))
             (rust$::array-elements-case elements
                                         :list (mv t elements.elements)
                                         :repeat (mv nil nil)))))
  ///
  (defret expression-list-count-of-expression-array-elements
    (implies okp
             (< (rust$::expression-list-count elements)
                (rust$::expression-count expr)))
    :rule-classes :linear))

(define expression-array-repeat ((expr rust$::expressionp))
  :returns (mv (okp booleanp) (element rust$::expressionp) (length natp))
  :short "The element and the length of an array expression @('[e; n]'),
          if it is one."
  (b* ((irr (rust$::expression-fix expr))
       ((unless (rust$::expression-case expr :array-expression))
        (mv nil irr 0))
       (elements? (rust$::array-expression->elements expr)))
    (rust$::array-elements-option-case
     elements?
     :none (mv nil irr 0)
     :some
     (b* ((elements elements?.val))
       (rust$::array-elements-case
        elements
        :list (mv nil irr 0)
        :repeat (b* ((length? (array-length-literal-value
                               elements.length-operand))
                     ((unless (and length?
                                   (not (literal-value-too-large-p length?))))
                      (mv nil irr 0)))
                  (mv t
                      elements.repeat-operand
                      (array-length-of-value length?)))))))
  ///
  (defret expression-count-of-expression-array-repeat
    (implies okp
             (< (rust$::expression-count element)
                (rust$::expression-count expr)))
    :rule-classes :linear))

(define struct-expr-field-value ((field rust$::struct-expr-fieldp))
  :returns (expr rust$::expressionp)
  :short "The expression of a field of a struct expression:
          for a name alone, the local with that name."
  (rust$::struct-expr-field-case field
                                 :shorthand (local-path-expression field.name)
                                 :identifier field.expression
                                 :tuple-index field.expression))

(define conditions-let ((conditions rust$::conditionsp))
  :returns (mv (okp booleanp)
               (pattern rust$::patternp)
               (scrutinee rust$::expressionp))
  :short "The pattern and the scrutinee of a condition, if it is a @('let')."
  (b* ((irr-pattern (rust$::irr-pattern))
       (irr-expr (rust$::irr-expression))
       ((unless (rust$::conditions-case conditions :let-chain))
        (mv nil irr-pattern irr-expr))
       (chain (rust$::conditions-let-chain->conditions conditions))
       ((unless (and (consp chain)
                     (endp (cdr chain))))
        (mv nil irr-pattern irr-expr))
       (condition (car chain)))
    (rust$::let-chain-condition-case
     condition
     :let (mv t condition.pattern condition.scrutinee)
     :expression (mv nil irr-pattern irr-expr)))
  ///
  (defret expression-count-of-conditions-let
    (implies okp
             (< (rust$::expression-count scrutinee)
                (rust$::conditions-count conditions)))
    :rule-classes :linear))

(define condition-pattern-bind ((pattern rust$::patternp)
                                (place deferred-placep)
                                (scope natp)
                                (locals local-mapp)
                                (st eval-statep)
                                (declarations typing-envp))
  :returns (mv (outcome condition-outcomep) (new-st eval-statep))
  :short "Match the pattern of a condition with the value at a place:
          the condition holds if it matches, with the locals that it binds."
  (b* (((mv stop? pointer) (place-pointer place st declarations))
       ((when stop?) (mv (condition-outcome-stop stop?) (eval-state-fix st)))
       ((mv stop? ways)
        (pattern-ways pattern pointer (eval-state->memory st) declarations))
       ((when stop?) (mv (condition-outcome-stop stop?) (eval-state-fix st)))
       ((unless (pattern-way-exists-p ways))
        (mv (condition-outcome-fails) (eval-state-fix st)))
       ((mv stop? locals st)
        (bindings-allocate (pattern-ways-first ways) scope locals st)))
    (mv (if stop?
            (condition-outcome-stop stop?)
          (condition-outcome-holds locals))
        st)))

(define statement-pattern-bind ((pattern rust$::pattern-no-top-altp)
                                (place deferred-placep)
                                (scope natp)
                                (locals local-mapp)
                                (st eval-statep)
                                (declarations typing-envp))
  :returns (mv (outcome statement-outcomep) (new-st eval-statep))
  :short "Match the pattern of a @('let') statement with the value at a place."
  (b* (((mv stop? pointer) (place-pointer place st declarations))
       ((when stop?) (mv (statement-outcome-stop stop?) (eval-state-fix st)))
       ((mv stop? locals st) (irrefutable-pattern-bind pattern
                                                       pointer
                                                       scope
                                                       locals
                                                       st
                                                       declarations)))
    (mv (if stop?
            (statement-outcome-stop stop?)
          (statement-outcome-locals locals))
        st)))

(define match-candidates ((arms rust$::match-arm-listp)
                          (place deferred-placep)
                          (st eval-statep)
                          (declarations typing-envp))
  :returns (mv (stop? stop-optionp) (candidates match-candidate-listp))
  :short "The candidates of a @('match') whose scrutinee is at a place."
  (b* (((mv stop? pointer) (place-pointer place st declarations))
       ((when stop?) (mv stop? nil)))
    (match-arm-list-candidates arms pointer st declarations)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What a derivation gives.

(define expression-derivation-gives-p ((deriv expression-derivationp)
                                       (outcome expression-outcomep)
                                       (st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if a derivation has an outcome of Rust and a state after it."
  (b* (((expression-derivation deriv) deriv))
    (and (equal deriv.outcome (expression-outcome-fix outcome))
         (equal deriv.state-after (eval-state-fix st))
         (expression-outcome-of-rust-p outcome))))

(define place-derivation-gives-p ((deriv place-derivationp)
                                  (outcome place-outcomep)
                                  (st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if a derivation has an outcome of Rust and a state after it."
  (b* (((place-derivation deriv) deriv))
    (and (equal deriv.outcome (place-outcome-fix outcome))
         (equal deriv.state-after (eval-state-fix st))
         (place-outcome-of-rust-p outcome))))

(define condition-derivation-gives-p ((deriv condition-derivationp)
                                      (outcome condition-outcomep)
                                      (st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if a derivation has an outcome of Rust and a state after it."
  (b* (((condition-derivation deriv) deriv))
    (and (equal deriv.outcome (condition-outcome-fix outcome))
         (equal deriv.state-after (eval-state-fix st))
         (condition-outcome-of-rust-p outcome))))

(define statement-derivation-gives-p ((deriv statement-derivationp)
                                      (outcome statement-outcomep)
                                      (st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if a derivation has an outcome of Rust and a state after it."
  (b* (((statement-derivation deriv) deriv))
    (and (equal deriv.outcome (statement-outcome-fix outcome))
         (equal deriv.state-after (eval-state-fix st))
         (statement-outcome-of-rust-p outcome))))

(define block-derivation-gives-p ((deriv block-derivationp)
                                  (outcome expression-outcomep)
                                  (st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if a derivation has an outcome of Rust and a state after it."
  (b* (((block-derivation deriv) deriv))
    (and (equal deriv.outcome (expression-outcome-fix outcome))
         (equal deriv.state-after (eval-state-fix st))
         (expression-outcome-of-rust-p outcome))))

(define function-derivation-gives-p ((deriv function-derivationp)
                                     (outcome expression-outcomep)
                                     (st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if a derivation has an outcome of Rust and a state after it."
  (b* (((function-derivation deriv) deriv))
    (and (equal deriv.outcome (expression-outcome-fix outcome))
         (equal deriv.state-after (eval-state-fix st))
         (expression-outcome-of-rust-p outcome))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The relation.

(defines expression-evaluation
  :short "The judgments of evaluation."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each judgment relates a construct, an environment, and a state
     to a derivation (see @(see derivations)),
     which has the outcome and the state after.
     It checks that the rule of the derivation applies to the construct,
     that the derivations of the parts are derivations of them,
     each from the state after the one before,
     and that the outcome and the state are what the rule gives.
     No rule gives an outcome that is stuck,
     so an evaluation that would be stuck has no derivation;
     nor has one that does not end.")
   (xdoc::p
    "An expression is evaluated in a value context or in a place context ["
    (xdoc::ahref "https://doc.rust-lang.org/1.100.0/reference/expressions.html"
                 "Reference: Expressions, Place and Value Expressions")
    "].
     Where a value expression is in a place context,
     its value is put in a temporary, which is the place;
     where a place expression is in a value context, the place is read.
     A place is read, written, or borrowed
     only when its operands have been evaluated
     (see @(tsee deferred-place)).")
   (xdoc::p
    "The parameter @('ext') says if a @('let')
     extends the temporaries of the expression (see @(tsee extension))."))
  :flag-local nil
  :ruler-extenders :all

  ;;;;;;;;;;;;;;;;;;;;

  (define expression-evaluation-p ((expr rust$::expressionp)
                                   (ext extension-optionp)
                                   (env eval-envp)
                                   (st eval-statep)
                                   (deriv expression-derivationp))
    :returns (yes/no booleanp)
    :measure (expression-derivation-count deriv)
    :short "The judgment of evaluation for expressions in a value context."
    (b* (((eval-env env) env)
         (rule (expression-derivation->rule deriv)))
      (expression-rule-case
       rule

       :literal
       (b* ((val? (expression-literal-val expr)))
         (and val?
              (expression-derivation-gives-p deriv
                                             (expression-outcome-value val?)
                                             st)))

       :unit-constructor
       (b* (((mv okp path) (expression-path expr))
            ((unless (and okp
                          (not (expression-local-place-p expr env.locals))))
             nil)
            ((mv found & fields) (path-in-expression-item path
                                                          env.declarations))
            ((unless (and found (fields-case fields :unit))) nil))
         (expression-derivation-gives-p deriv
                                        (constructor-outcome path
                                                             nil
                                                             env.declarations)
                                        st))

       :read
       (b* (((unless (expression-local-place-p expr env.locals)) nil)
            ((unless (place-evaluation-p expr
                                         ext
                                         (place-use-other)
                                         env
                                         st
                                         rule.place))
             nil)
            ((place-derivation place) rule.place))
         (place-outcome-case
          place.outcome
          :stop (expression-derivation-gives-p
                 deriv
                 (expression-outcome-stop place.outcome.stop)
                 place.state-after)
          :place (b* (((mv stop? val) (place-read place.outcome.place
                                                  place.state-after
                                                  env.declarations)))
                   (expression-derivation-gives-p
                    deriv
                    (expression-outcome-of stop? val)
                    place.state-after))))

       :grouped
       (rust$::expression-case
        expr
        :grouped-expression
        (b* (((unless (and (not (expression-literal-val expr))
                           (not (expression-local-place-p expr env.locals))
                           (expression-evaluation-p expr.expression
                                                    ext
                                                    env
                                                    st
                                                    rule.expression)))
              nil)
             ((expression-derivation sub) rule.expression))
          (expression-derivation-gives-p deriv sub.outcome sub.state-after))
        :otherwise nil)

       :borrow
       (rust$::expression-case
        expr
        :borrow-expression
        (b* (((when expr.raw) nil)
             (outer-ext (extension-of-borrowed ext))
             (inner-ext (if expr.and-and
                            (extension-of-borrowed outer-ext)
                          outer-ext))
             ((unless (place-evaluation-p expr.expression
                                          inner-ext
                                          (make-place-use-borrow
                                           :mut expr.mut
                                           :operand expr.expression)
                                          env
                                          st
                                          rule.operand))
              nil)
             ((place-derivation operand) rule.operand)
             (st operand.state-after))
          (place-outcome-case
           operand.outcome
           :stop (expression-derivation-gives-p
                  deriv
                  (expression-outcome-stop operand.outcome.stop)
                  st)
           :place
           (b* (((mv stop? pointer) (place-pointer operand.outcome.place
                                                   st
                                                   env.declarations))
                ((when stop?)
                 (expression-derivation-gives-p deriv
                                                (expression-outcome-stop stop?)
                                                st))
                ((unless expr.and-and)
                 (expression-derivation-gives-p
                  deriv
                  (expression-outcome-value (val-pointer pointer))
                  st))
                ((mv allocation st)
                 (eval-state-allocate
                  (val-pointer pointer)
                  (temporary-scope (borrow-constant-p expr.mut
                                                      expr.expression
                                                      env.declarations)
                                   outer-ext
                                   env)
                  st)))
             (expression-derivation-gives-p
              deriv
              (expression-outcome-value (val-pointer (pointer allocation nil)))
              st))))
        :otherwise nil)

       :negation
       (rust$::expression-case
        expr
        :negation-expression
        (b* (((unless (and (not (expression-literal-val expr))
                           (expression-evaluation-p expr.expression
                                                    nil
                                                    env
                                                    st
                                                    rule.operand)))
              nil)
             ((expression-derivation operand) rule.operand))
          (expression-outcome-case
           operand.outcome
           :stop (expression-derivation-gives-p deriv
                                                operand.outcome
                                                operand.state-after)
           :value (b* (((mv stop? val) (eval-negation expr.operator
                                                      operand.outcome.value
                                                      env.overflow-checks)))
                    (expression-derivation-gives-p
                     deriv
                     (expression-outcome-of stop? val)
                     operand.state-after))))
        :otherwise nil)

       :cast
       (rust$::expression-case
        expr
        :type-cast-expression
        (b* (((unless (expression-evaluation-p expr.expression
                                               (extension-of-part ext)
                                               env
                                               st
                                               rule.operand))
              nil)
             ((expression-derivation operand) rule.operand))
          (expression-outcome-case
           operand.outcome
           :stop (expression-derivation-gives-p deriv
                                                operand.outcome
                                                operand.state-after)
           :value (expression-derivation-gives-p
                   deriv
                   (cast-outcome operand.outcome.value
                                 expr.type
                                 env.declarations)
                   operand.state-after)))
        :otherwise nil)

       :arithmetic-or-logical
       (rust$::expression-case
        expr
        :arithmetic-or-logical-expression
        (b* (((unless (expression-evaluation-p expr.left nil env st rule.left))
              nil)
             ((expression-derivation left) rule.left))
          (expression-outcome-case
           left.outcome
           :stop (and (not rule.right)
                      (expression-derivation-gives-p deriv
                                                     left.outcome
                                                     left.state-after))
           :value
           (expression-derivation-option-case
            rule.right
            :none nil
            :some
            (b* (((unless (expression-evaluation-p expr.right
                                                   nil
                                                   env
                                                   left.state-after
                                                   rule.right.val))
                  nil)
                 ((expression-derivation right) rule.right.val))
              (expression-outcome-case
               right.outcome
               :stop (expression-derivation-gives-p deriv
                                                    right.outcome
                                                    right.state-after)
               :value (b* (((mv stop? val)
                            (eval-arithmetic-or-logical expr.operator
                                                        left.outcome.value
                                                        right.outcome.value
                                                        env.overflow-checks)))
                        (expression-derivation-gives-p
                         deriv
                         (expression-outcome-of stop? val)
                         right.state-after)))))))
        :otherwise nil)

       :comparison
       (rust$::expression-case
        expr
        :comparison-expression
        (b* (((unless (expression-evaluation-p expr.left nil env st rule.left))
              nil)
             ((expression-derivation left) rule.left))
          (expression-outcome-case
           left.outcome
           :stop (and (not rule.right)
                      (expression-derivation-gives-p deriv
                                                     left.outcome
                                                     left.state-after))
           :value
           (expression-derivation-option-case
            rule.right
            :none nil
            :some
            (b* (((unless (expression-evaluation-p expr.right
                                                   nil
                                                   env
                                                   left.state-after
                                                   rule.right.val))
                  nil)
                 ((expression-derivation right) rule.right.val))
              (expression-outcome-case
               right.outcome
               :stop (expression-derivation-gives-p deriv
                                                    right.outcome
                                                    right.state-after)
               :value (b* (((mv stop? val)
                            (eval-comparison expr.operator
                                             left.outcome.value
                                             right.outcome.value)))
                        (expression-derivation-gives-p
                         deriv
                         (expression-outcome-of stop? val)
                         right.state-after)))))))
        :otherwise nil)

       :lazy-boolean
       (rust$::expression-case
        expr
        :lazy-boolean-expression
        (b* (((mv scope st) (eval-state-enter-scope st))
             ((unless (expression-evaluation-p expr.left
                                               nil
                                               (change-eval-env env
                                                                :scope scope)
                                               st
                                               rule.left))
              nil)
             ((expression-derivation left) rule.left)
             (st (eval-state-exit-scope left.state-after)))
          (expression-outcome-case
           left.outcome
           :stop (and (not rule.right)
                      (expression-derivation-gives-p deriv left.outcome st))
           :value
           (b* (((unless (val-case left.outcome.value :bool)) nil)
                (value (val-bool->value left.outcome.value))
                ((when (rust$::lazy-boolean-operator-case expr.operator
                                                          :or value
                                                          :and (not value)))
                 (and (not rule.right)
                      (expression-derivation-gives-p deriv left.outcome st)))
                ((mv scope st) (eval-state-enter-scope st)))
             (expression-derivation-option-case
              rule.right
              :none nil
              :some
              (b* (((unless (expression-evaluation-p
                             expr.right
                             nil
                             (change-eval-env env :scope scope)
                             st
                             rule.right.val))
                    nil)
                   ((expression-derivation right) rule.right.val))
                (expression-derivation-gives-p
                 deriv
                 right.outcome
                 (eval-state-exit-scope right.state-after)))))))
        :otherwise nil)

       :assignment
       (rust$::expression-case
        expr
        :assignment-expression
        (b* (((unless (expression-evaluation-p expr.right
                                               nil
                                               env
                                               st
                                               rule.right))
              nil)
             ((expression-derivation right) rule.right))
          (expression-outcome-case
           right.outcome
           :stop (and (not rule.left)
                      (expression-derivation-gives-p deriv
                                                     right.outcome
                                                     right.state-after))
           :value
           (place-derivation-option-case
            rule.left
            :none nil
            :some
            (b* (((unless (place-evaluation-p expr.left
                                              nil
                                              (place-use-other)
                                              env
                                              right.state-after
                                              rule.left.val))
                  nil)
                 ((place-derivation left) rule.left.val))
              (place-outcome-case
               left.outcome
               :stop (expression-derivation-gives-p
                      deriv
                      (expression-outcome-stop left.outcome.stop)
                      left.state-after)
               :place (b* (((mv stop? new-st)
                            (place-write left.outcome.place
                                         right.outcome.value
                                         left.state-after
                                         env.declarations)))
                        (expression-derivation-gives-p
                         deriv
                         (expression-outcome-of stop? (val-unit))
                         new-st)))))))
        :otherwise nil)

       :compound-assignment
       (rust$::expression-case
        expr
        :compound-assignment-expression
        (b* (((unless (expression-evaluation-p expr.right
                                               nil
                                               env
                                               st
                                               rule.right))
              nil)
             ((expression-derivation right) rule.right))
          (expression-outcome-case
           right.outcome
           :stop (and (not rule.left)
                      (expression-derivation-gives-p deriv
                                                     right.outcome
                                                     right.state-after))
           :value
           (place-derivation-option-case
            rule.left
            :none nil
            :some
            (b* (((unless (place-evaluation-p expr.left
                                              nil
                                              (place-use-other)
                                              env
                                              right.state-after
                                              rule.left.val))
                  nil)
                 ((place-derivation left) rule.left.val))
              (place-outcome-case
               left.outcome
               :stop (expression-derivation-gives-p
                      deriv
                      (expression-outcome-stop left.outcome.stop)
                      left.state-after)
               :place
               (b* (((mv stop? new-st)
                     (place-compound-assign left.outcome.place
                                            expr.operator
                                            right.outcome.value
                                            env.overflow-checks
                                            left.state-after
                                            env.declarations)))
                 (expression-derivation-gives-p
                  deriv
                  (expression-outcome-of stop? (val-unit))
                  new-st)))))))
        :otherwise nil)

       :tuple
       (rust$::expression-case
        expr
        :tuple-expression
        (b* (((unless (expression-list-evaluation-p expr.elements
                                                    (extension-of-part ext)
                                                    env
                                                    st
                                                    rule.elements))
              nil)
             (outcome (expression-derivation-list-outcome rule.elements))
             (st (expression-derivation-list-state rule.elements st)))
          (expression-derivation-gives-p
           deriv
           (expression-list-outcome-case
            outcome
            :stop (expression-outcome-stop outcome.stop)
            :values (expression-outcome-value (val-tuple outcome.values)))
           st))
        :otherwise nil)

       :array
       (b* (((mv okp elements) (expression-array-elements expr))
            ((unless (and okp
                          (expression-list-evaluation-p elements
                                                        (extension-of-part ext)
                                                        env
                                                        st
                                                        rule.elements)))
             nil)
            (outcome (expression-derivation-list-outcome rule.elements))
            (st (expression-derivation-list-state rule.elements st)))
         (expression-derivation-gives-p
          deriv
          (expression-list-outcome-case
           outcome
           :stop (expression-outcome-stop outcome.stop)
           :values (expression-outcome-value (val-array outcome.values)))
          st))

       :repeat
       (b* (((mv okp element length) (expression-array-repeat expr))
            ((unless (and okp
                          (expression-evaluation-p element
                                                   nil
                                                   env
                                                   st
                                                   rule.element)))
             nil)
            ((expression-derivation sub) rule.element))
         (expression-derivation-gives-p
          deriv
          (expression-outcome-case
           sub.outcome
           :stop sub.outcome
           :value (expression-outcome-value
                   (val-array (val-list-repeat length sub.outcome.value))))
          sub.state-after))

       :struct
       (rust$::expression-case
        expr
        :struct-expr-struct
        (b* (((when expr.et-cetera) nil)
             ((unless (struct-expr-field-list-evaluation-p
                       expr.fields
                       (extension-of-part ext)
                       env
                       st
                       rule.fields))
              nil)
             (outcome (expression-derivation-list-outcome rule.fields))
             (st (expression-derivation-list-state rule.fields st)))
          (expression-list-outcome-case
           outcome
           :stop (and (not rule.base)
                      (expression-derivation-gives-p
                       deriv
                       (expression-outcome-stop outcome.stop)
                       st))
           :values
           (rust$::expression-option-case
            expr.base
            :none (and (not rule.base)
                       (expression-derivation-gives-p
                        deriv
                        (struct-outcome expr.path
                                        expr.fields
                                        outcome.values
                                        nil
                                        env.declarations)
                        st))
            :some
            (place-derivation-option-case
             rule.base
             :none nil
             :some
             (b* (((unless (place-evaluation-p expr.base.val
                                               nil
                                               (place-use-other)
                                               env
                                               st
                                               rule.base.val))
                   nil)
                  ((place-derivation base) rule.base.val))
               (place-outcome-case
                base.outcome
                :stop (expression-derivation-gives-p
                       deriv
                       (expression-outcome-stop base.outcome.stop)
                       base.state-after)
                :place
                (b* (((mv stop? val) (place-read base.outcome.place
                                                 base.state-after
                                                 env.declarations)))
                  (expression-derivation-gives-p
                   deriv
                   (if stop?
                       (expression-outcome-stop stop?)
                     (struct-outcome expr.path
                                     expr.fields
                                     outcome.values
                                     val
                                     env.declarations))
                   base.state-after))))))))
        :otherwise nil)

       :constructor-call
       (rust$::expression-case
        expr
        :call-expression
        (b* (((mv okp path) (expression-path expr.function))
             ((unless (and okp
                           (eq (callee-kind expr.function env.declarations)
                               :constructor)
                           (expression-list-evaluation-p
                            expr.arguments
                            (extension-of-constructor-argument ext env.version)
                            env
                            st
                            rule.arguments)))
              nil)
             (outcome (expression-derivation-list-outcome rule.arguments))
             (st (expression-derivation-list-state rule.arguments st)))
          (expression-derivation-gives-p
           deriv
           (expression-list-outcome-case
            outcome
            :stop (expression-outcome-stop outcome.stop)
            :values (constructor-outcome path outcome.values env.declarations))
           st))
        :otherwise nil)

       :function-call
       (rust$::expression-case
        expr
        :call-expression
        (b* (((mv found item) (callee-function expr.function env.items))
             ((unless (and found
                           (not (eq (callee-kind expr.function env.declarations)
                                    :constructor))
                           (expression-list-evaluation-p expr.arguments
                                                         nil
                                                         env
                                                         st
                                                         rule.arguments)))
              nil)
             (outcome (expression-derivation-list-outcome rule.arguments))
             (st (expression-derivation-list-state rule.arguments st)))
          (expression-list-outcome-case
           outcome
           :stop (and (not rule.function)
                      (expression-derivation-gives-p
                       deriv
                       (expression-outcome-stop outcome.stop)
                       st))
           :values
           (function-derivation-option-case
            rule.function
            :none nil
            :some
            (b* (((unless (function-evaluation-p item
                                                 outcome.values
                                                 env
                                                 st
                                                 rule.function.val))
                  nil)
                 ((function-derivation function) rule.function.val))
              (expression-derivation-gives-p deriv
                                             function.outcome
                                             function.state-after)))))
        :otherwise nil)

       :break
       (rust$::expression-case
        expr
        :break-expression
        (b* ((label (label-name expr.label)))
          (rust$::expression-option-case
           expr.expression
           :none (and (not rule.value)
                      (expression-derivation-gives-p
                       deriv
                       (expression-outcome-stop
                        (make-stop-break :label label :value (val-unit)))
                       st))
           :some
           (expression-derivation-option-case
            rule.value
            :none nil
            :some
            (b* (((unless (expression-evaluation-p expr.expression.val
                                                   nil
                                                   env
                                                   st
                                                   rule.value.val))
                  nil)
                 ((expression-derivation sub) rule.value.val))
              (expression-derivation-gives-p
               deriv
               (expression-outcome-case
                sub.outcome
                :stop sub.outcome
                :value (expression-outcome-stop
                        (make-stop-break :label label
                                         :value sub.outcome.value)))
               sub.state-after)))))
        :otherwise nil)

       :continue
       (rust$::expression-case
        expr
        :continue-expression
        (expression-derivation-gives-p
         deriv
         (expression-outcome-stop (stop-continue (label-name expr.label)))
         st)
        :otherwise nil)

       :return
       (rust$::expression-case
        expr
        :return-expression
        (rust$::expression-option-case
         expr.expression
         :none (and (not rule.value)
                    (expression-derivation-gives-p
                     deriv
                     (expression-outcome-stop (stop-return (val-unit)))
                     st))
         :some
         (expression-derivation-option-case
          rule.value
          :none nil
          :some
          (b* (((unless (expression-evaluation-p expr.expression.val
                                                 nil
                                                 env
                                                 st
                                                 rule.value.val))
                nil)
               ((expression-derivation sub) rule.value.val))
            (expression-derivation-gives-p
             deriv
             (expression-outcome-case
              sub.outcome
              :stop sub.outcome
              :value (expression-outcome-stop
                      (stop-return sub.outcome.value)))
             sub.state-after))))
        :otherwise nil)

       :block
       (rust$::expression-case
        expr
        :block-expression
        (b* (((unless (block-evaluation-p expr.block ext env st rule.block))
              nil)
             ((block-derivation block) rule.block))
          (expression-derivation-gives-p deriv
                                         block.outcome
                                         block.state-after))
        :otherwise nil)

       :label-block
       (rust$::expression-case
        expr
        :label-block-expression
        (b* (((unless (block-evaluation-p expr.block ext env st rule.block))
              nil)
             ((block-derivation block) rule.block))
          (expression-derivation-gives-p
           deriv
           (label-block-outcome expr.label block.outcome)
           block.state-after))
        :otherwise nil)

       :infinite-loop
       (rust$::expression-case
        expr
        :infinite-loop-expression
        (b* (((expression-derivation deriv) deriv))
          (and (infinite-loop-evaluation-p expr.label
                                           expr.block
                                           env
                                           st
                                           rule.iterations
                                           deriv.outcome
                                           deriv.state-after)
               (expression-outcome-of-rust-p deriv.outcome)))
        :otherwise nil)

       :predicate-loop
       (rust$::expression-case
        expr
        :predicate-loop-expression
        (b* (((expression-derivation deriv) deriv))
          (and (predicate-loop-evaluation-p expr.label
                                            expr.conditions
                                            expr.block
                                            env
                                            st
                                            rule.iterations
                                            deriv.outcome
                                            deriv.state-after)
               (expression-outcome-of-rust-p deriv.outcome)))
        :otherwise nil)

       :if
       (rust$::expression-case
        expr
        :if-expression
        (b* (((mv scope st) (eval-state-enter-scope st))
             (condition-scope (if (temporaries-end-early-p env.edition)
                                  scope
                                env.scope))
             ((unless (condition-evaluation-p
                       expr.conditions
                       scope
                       (change-eval-env env :scope condition-scope)
                       st
                       rule.condition))
              nil)
             ((condition-derivation condition) rule.condition))
          (condition-outcome-case
           condition.outcome
           :stop (and (not rule.block)
                      (not rule.else)
                      (expression-derivation-gives-p
                       deriv
                       (expression-outcome-stop condition.outcome.stop)
                       (eval-state-exit-scope condition.state-after)))
           :holds
           (block-derivation-option-case
            rule.block
            :none nil
            :some
            (b* (((unless (and (not rule.else)
                               (block-evaluation-p
                                expr.block
                                (extension-of-part ext)
                                (change-eval-env
                                 env
                                 :locals condition.outcome.locals
                                 :scope scope)
                                condition.state-after
                                rule.block.val)))
                  nil)
                 ((block-derivation block) rule.block.val))
              (expression-derivation-gives-p
               deriv
               block.outcome
               (eval-state-exit-scope block.state-after))))
           :fails
           (b* (((when rule.block) nil)
                (st (eval-state-exit-scope condition.state-after)))
             (rust$::expression-option-case
              expr.else
              :none (and (not rule.else)
                         (expression-derivation-gives-p
                          deriv
                          (expression-outcome-value (val-unit))
                          st))
              :some
              (expression-derivation-option-case
               rule.else
               :none nil
               :some
               (b* (((mv scope st) (eval-state-enter-scope st))
                    ((unless (expression-evaluation-p
                              expr.else.val
                              (extension-of-part ext)
                              (change-eval-env env :scope scope)
                              st
                              rule.else.val))
                     nil)
                    ((expression-derivation else) rule.else.val))
                 (expression-derivation-gives-p
                  deriv
                  else.outcome
                  (eval-state-exit-scope else.state-after))))))))
        :otherwise nil)

       :match
       (rust$::expression-case
        expr
        :match-expression
        (b* (((unless (place-evaluation-p expr.scrutinee
                                          nil
                                          (make-place-use-match
                                           :patterns (match-arm-list-patterns
                                                      expr.arms)
                                           :scrutinee expr.scrutinee)
                                          env
                                          st
                                          rule.scrutinee))
              nil)
             ((place-derivation scrutinee) rule.scrutinee)
             (st scrutinee.state-after))
          (place-outcome-case
           scrutinee.outcome
           :stop (and (not rule.candidates)
                      (expression-derivation-gives-p
                       deriv
                       (expression-outcome-stop scrutinee.outcome.stop)
                       st))
           :place
           (b* (((mv stop? candidates)
                 (match-candidates expr.arms
                                   scrutinee.outcome.place
                                   st
                                   env.declarations))
                ((when stop?)
                 (and (not rule.candidates)
                      (expression-derivation-gives-p
                       deriv
                       (expression-outcome-stop stop?)
                       st)))
                ((expression-derivation deriv) deriv))
             (and (match-candidate-list-evaluation-p candidates
                                                     (extension-of-part ext)
                                                     env
                                                     st
                                                     rule.candidates
                                                     deriv.outcome
                                                     deriv.state-after)
                  (expression-outcome-of-rust-p deriv.outcome)))))
        :otherwise nil))))

  ;;;;;;;;;;;;;;;;;;;;

  (define expression-list-evaluation-p ((exprs rust$::expression-listp)
                                        (ext extension-optionp)
                                        (env eval-envp)
                                        (st eval-statep)
                                        (derivs expression-derivation-listp))
    :returns (yes/no booleanp)
    :measure (expression-derivation-list-count derivs)
    :short "The judgment of evaluation for some expressions in value contexts,
            one after another, up to the first that stops."
    (b* (((when (endp exprs)) (endp derivs))
         ((when (endp derivs)) nil)
         ((unless (expression-evaluation-p (car exprs) ext env st (car derivs)))
          nil)
         ((expression-derivation deriv) (car derivs)))
      (expression-outcome-case
       deriv.outcome
       :stop (endp (cdr derivs))
       :value (expression-list-evaluation-p (cdr exprs)
                                            ext
                                            env
                                            deriv.state-after
                                            (cdr derivs)))))

  (define struct-expr-field-list-evaluation-p
    ((fields rust$::struct-expr-field-listp)
     (ext extension-optionp)
     (env eval-envp)
     (st eval-statep)
     (derivs expression-derivation-listp))
    :returns (yes/no booleanp)
    :measure (expression-derivation-list-count derivs)
    :short "The judgment of evaluation for the fields of a struct expression,
            one after another, up to the first that stops."
    (b* (((when (endp fields)) (endp derivs))
         ((when (endp derivs)) nil)
         ((unless (expression-evaluation-p (struct-expr-field-value
                                            (car fields))
                                           ext
                                           env
                                           st
                                           (car derivs)))
          nil)
         ((expression-derivation deriv) (car derivs)))
      (expression-outcome-case
       deriv.outcome
       :stop (endp (cdr derivs))
       :value (struct-expr-field-list-evaluation-p (cdr fields)
                                                   ext
                                                   env
                                                   deriv.state-after
                                                   (cdr derivs)))))

  ;;;;;;;;;;;;;;;;;;;;

  (define place-evaluation-p ((expr rust$::expressionp)
                              (ext extension-optionp)
                              (use place-usep)
                              (env eval-envp)
                              (st eval-statep)
                              (deriv place-derivationp))
    :returns (yes/no booleanp)
    :measure (place-derivation-count deriv)
    :short "The judgment of evaluation for expressions in a place context."
    (b* (((eval-env env) env)
         (rule (place-derivation->rule deriv)))
      (place-rule-case
       rule

       :local
       (rust$::expression-case
        expr
        :path-expression
        (b* ((name+pointer (omap::assoc (path-local-name expr.path)
                                        env.locals)))
          (and (consp name+pointer)
               (place-derivation-gives-p
                deriv
                (place-outcome-place
                 (make-deferred-place :start (cdr name+pointer) :steps nil))
                st)))
        :otherwise nil)

       :dereference
       (rust$::expression-case
        expr
        :dereference-expression
        (b* (((unless (place-evaluation-p expr.expression
                                          (extension-of-base ext)
                                          (place-use-other)
                                          env
                                          st
                                          rule.operand))
              nil)
             ((place-derivation operand) rule.operand))
          (place-derivation-gives-p
           deriv
           (place-outcome-case
            operand.outcome
            :stop operand.outcome
            :place (place-outcome-place
                    (place-extend (place-step-dereference)
                                  operand.outcome.place)))
           operand.state-after))
        :otherwise nil)

       :field
       (rust$::expression-case
        expr
        :field-expression
        (b* (((unless (rust$::path-ident-segment-case expr.name :identifier))
              nil)
             (name (rust$::identifier->name
                    (rust$::path-ident-segment-identifier->identifier
                     expr.name)))
             ((unless (place-evaluation-p expr.expression
                                          (extension-of-base ext)
                                          use
                                          env
                                          st
                                          rule.operand))
              nil)
             ((place-derivation operand) rule.operand))
          (place-derivation-gives-p
           deriv
           (place-outcome-case
            operand.outcome
            :stop operand.outcome
            :place (place-outcome-place
                    (place-extend (place-step-named-field name)
                                  operand.outcome.place)))
           operand.state-after))
        :tuple-indexing-expression
        (b* (((unless (place-evaluation-p expr.expression
                                          (extension-of-base ext)
                                          use
                                          env
                                          st
                                          rule.operand))
              nil)
             ((place-derivation operand) rule.operand))
          (place-derivation-gives-p
           deriv
           (place-outcome-case
            operand.outcome
            :stop operand.outcome
            :place (place-positional-field expr.index operand.outcome.place))
           operand.state-after))
        :otherwise nil)

       :index
       (rust$::expression-case
        expr
        :index-expression
        (b* (((unless (place-evaluation-p expr.expression
                                          (extension-of-base ext)
                                          use
                                          env
                                          st
                                          rule.operand))
              nil)
             ((place-derivation operand) rule.operand))
          (place-outcome-case
           operand.outcome
           :stop (and (not rule.index)
                      (place-derivation-gives-p deriv
                                                operand.outcome
                                                operand.state-after))
           :place
           (expression-derivation-option-case
            rule.index
            :none nil
            :some
            (b* (((unless (expression-evaluation-p expr.index
                                                   nil
                                                   env
                                                   operand.state-after
                                                   rule.index.val))
                  nil)
                 ((expression-derivation index) rule.index.val))
              (place-derivation-gives-p
               deriv
               (expression-outcome-case
                index.outcome
                :stop (place-outcome-stop index.outcome.stop)
                :value (place-element index.outcome.value
                                      operand.outcome.place
                                      index.state-after
                                      env.declarations))
               index.state-after)))))
        :otherwise nil)

       :grouped
       (rust$::expression-case
        expr
        :grouped-expression
        (b* (((unless (and (expression-local-place-p expr env.locals)
                           (place-evaluation-p expr.expression
                                               ext
                                               use
                                               env
                                               st
                                               rule.expression)))
              nil)
             ((place-derivation sub) rule.expression))
          (place-derivation-gives-p deriv sub.outcome sub.state-after))
        :otherwise nil)

       :temporary
       (b* (((unless (and (not (expression-local-place-p expr env.locals))
                          (expression-evaluation-p expr
                                                   ext
                                                   env
                                                   st
                                                   rule.expression)))
             nil)
            ((expression-derivation sub) rule.expression))
         (expression-outcome-case
          sub.outcome
          :stop (place-derivation-gives-p deriv
                                          (place-outcome-stop sub.outcome.stop)
                                          sub.state-after)
          :value
          (b* ((promoted (place-use-promoted-p use
                                               sub.outcome.value
                                               env.declarations))
               ((mv allocation st)
                (eval-state-allocate sub.outcome.value
                                     (temporary-scope promoted ext env)
                                     sub.state-after)))
            (place-derivation-gives-p
             deriv
             (place-outcome-place
              (make-deferred-place :start (pointer allocation nil) :steps nil))
             st)))))))

  ;;;;;;;;;;;;;;;;;;;;

  (define condition-evaluation-p ((conditions rust$::conditionsp)
                                  (scope natp)
                                  (env eval-envp)
                                  (st eval-statep)
                                  (deriv condition-derivationp))
    :returns (yes/no booleanp)
    :measure (condition-derivation-count deriv)
    :short "The judgment of evaluation for the condition
            of an @('if') or a @('while').
            The locals that a @('let') binds are in the scope given;
            the environment has that of the temporaries of its scrutinee."
    (b* (((eval-env env) env)
         (rule (condition-derivation->rule deriv)))
      (condition-rule-case
       rule

       :expression
       (rust$::conditions-case
        conditions
        :expression
        (b* (((mv scope st) (eval-state-enter-scope st))
             ((unless (expression-evaluation-p conditions.expression
                                               nil
                                               (change-eval-env env
                                                                :scope scope)
                                               st
                                               rule.expression))
              nil)
             ((expression-derivation sub) rule.expression)
             (st (eval-state-exit-scope sub.state-after)))
          (expression-outcome-case
           sub.outcome
           :stop (condition-derivation-gives-p
                  deriv
                  (condition-outcome-stop sub.outcome.stop)
                  st)
           :value
           (and (val-case sub.outcome.value :bool)
                (condition-derivation-gives-p
                 deriv
                 (if (val-bool->value sub.outcome.value)
                     (condition-outcome-holds env.locals)
                   (condition-outcome-fails))
                 st))))
        :let-chain nil)

       :let
       (b* (((mv okp pattern scrutinee) (conditions-let conditions))
            ((unless (and okp
                          (place-evaluation-p scrutinee
                                              nil
                                              (make-place-use-match
                                               :patterns (list pattern)
                                               :scrutinee scrutinee)
                                              env
                                              st
                                              rule.scrutinee)))
             nil)
            ((place-derivation sub) rule.scrutinee)
            (st sub.state-after))
         (place-outcome-case
          sub.outcome
          :stop (condition-derivation-gives-p
                 deriv
                 (condition-outcome-stop sub.outcome.stop)
                 st)
          :place
          (b* (((mv outcome st)
                (condition-pattern-bind pattern
                                        sub.outcome.place
                                        scope
                                        env.locals
                                        st
                                        env.declarations)))
            (condition-derivation-gives-p deriv outcome st)))))))

  ;;;;;;;;;;;;;;;;;;;;

  (define match-candidate-list-evaluation-p
    ((candidates match-candidate-listp)
     (ext extension-optionp)
     (env eval-envp)
     (st eval-statep)
     (derivs match-candidate-derivation-listp)
     (outcome expression-outcomep)
     (new-st eval-statep))
    :returns (yes/no booleanp)
    :measure (match-candidate-derivation-list-count derivs)
    :short "The judgment that the candidates of a @('match'),
            tried one after another, end with an outcome and a state."
    :long
    (xdoc::topstring
     (xdoc::p
      "The locals of an arm are in a scope that ends with the arm.
       If there is a guard, the bindings by @('ref') are made before it.
       In the guard, the names that are bound by value
       are the places that they bind (see @(tsee bindings-places));
       their locals are made when the guard has succeeded."))
    (b* (((eval-env env) env)
         ((when (or (endp candidates) (endp derivs))) nil)
         ((match-candidate candidate) (car candidates))
         ((rust$::match-arm arm) candidate.arm)
         ((match-candidate-derivation deriv) (car derivs))
         ((mv scope st) (eval-state-enter-scope st)))
      (rust$::conditions-option-case
       arm.guard
       :none (b* (((mv stop? locals st)
                   (bindings-allocate candidate.way scope env.locals st)))
               (and (not deriv.guard)
                    (endp (cdr derivs))
                    (match-body-evaluation-p stop?
                                             arm.body
                                             ext
                                             (change-eval-env env
                                                              :locals locals
                                                              :scope scope)
                                             st
                                             deriv.body
                                             outcome
                                             new-st)))
       :some
       (b* (((unless (rust$::conditions-case arm.guard.val :expression)) nil)
            (guard (rust$::conditions-expression->expression arm.guard.val))
            (refs (pattern-binding-list-by-ref t candidate.way))
            (values (pattern-binding-list-by-ref nil candidate.way))
            ((mv stop? locals st)
             (bindings-allocate refs scope env.locals st))
            ((when stop?)
             (and (not deriv.guard)
                  (not deriv.body)
                  (endp (cdr derivs))
                  (equal (expression-outcome-fix outcome)
                         (expression-outcome-stop stop?))
                  (equal (eval-state-fix new-st)
                         (eval-state-exit-scope st))))
            (guard-locals (bindings-places values locals))
            ((mv guard-scope st) (eval-state-enter-scope st)))
         (expression-derivation-option-case
          deriv.guard
          :none nil
          :some
          (b* (((unless (expression-evaluation-p
                         guard
                         nil
                         (change-eval-env env
                                          :locals guard-locals
                                          :scope guard-scope)
                         st
                         deriv.guard.val))
                nil)
               ((expression-derivation sub) deriv.guard.val)
               (st (eval-state-exit-scope sub.state-after)))
            (expression-outcome-case
             sub.outcome
             :stop (and (not deriv.body)
                        (endp (cdr derivs))
                        (equal (expression-outcome-fix outcome) sub.outcome)
                        (equal (eval-state-fix new-st)
                               (eval-state-exit-scope st)))
             :value
             (b* (((unless (val-case sub.outcome.value :bool)) nil)
                  ((when (val-bool->value sub.outcome.value))
                   (b* (((mv stop? locals st)
                         (bindings-allocate values scope locals st)))
                     (and (endp (cdr derivs))
                          (match-body-evaluation-p
                           stop?
                           arm.body
                           ext
                           (change-eval-env env :locals locals :scope scope)
                           st
                           deriv.body
                           outcome
                           new-st)))))
               (and (not deriv.body)
                    (match-candidate-list-evaluation-p
                     (cdr candidates)
                     ext
                     env
                     (eval-state-exit-scope st)
                     (cdr derivs)
                     outcome
                     new-st))))))))))

  (define match-body-evaluation-p ((stop? stop-optionp)
                                   (body rust$::expressionp)
                                   (ext extension-optionp)
                                   (env eval-envp)
                                   (st eval-statep)
                                   (deriv? expression-derivation-optionp)
                                   (outcome expression-outcomep)
                                   (new-st eval-statep))
    :returns (yes/no booleanp)
    :measure (expression-derivation-option-count deriv?)
    :short "The judgment that the body of an arm of a @('match')
            ends with an outcome, and the scope of the arm with a state,
            given how making the bindings stopped, if it did."
    (b* ((stop? (stop-option-fix stop?))
         ((when stop?)
          (and (not deriv?)
               (equal (expression-outcome-fix outcome)
                      (expression-outcome-stop stop?))
               (equal (eval-state-fix new-st)
                      (eval-state-exit-scope st)))))
      (expression-derivation-option-case
       deriv?
       :none nil
       :some
       (b* (((unless (expression-evaluation-p body ext env st deriv?.val))
             nil)
            ((expression-derivation deriv) deriv?.val))
         (and (equal (expression-outcome-fix outcome) deriv.outcome)
              (equal (eval-state-fix new-st)
                     (eval-state-exit-scope deriv.state-after)))))))

  ;;;;;;;;;;;;;;;;;;;;

  (define infinite-loop-evaluation-p ((label rust$::lifetime-optionp)
                                      (block rust$::block-expressionp)
                                      (env eval-envp)
                                      (st eval-statep)
                                      (derivs block-derivation-listp)
                                      (outcome expression-outcomep)
                                      (new-st eval-statep))
    :returns (yes/no booleanp)
    :measure (block-derivation-list-count derivs)
    :short "The judgment that the iterations of a @('loop')
            end with an outcome and a state."
    (b* (((when (endp derivs)) nil)
         ((mv scope st) (eval-state-enter-scope st))
         ((unless (block-evaluation-p block
                                      nil
                                      (change-eval-env env :scope scope)
                                      st
                                      (car derivs)))
          nil)
         ((block-derivation deriv) (car derivs))
         (st (eval-state-exit-scope deriv.state-after))
         (outcome? (loop-outcome-after label deriv.outcome)))
      (expression-outcome-option-case
       outcome?
       :some (and (endp (cdr derivs))
                  (equal (expression-outcome-fix outcome) outcome?.val)
                  (equal (eval-state-fix new-st) st))
       :none (infinite-loop-evaluation-p label
                                         block
                                         env
                                         st
                                         (cdr derivs)
                                         outcome
                                         new-st))))

  (define predicate-loop-evaluation-p
    ((label rust$::lifetime-optionp)
     (conditions rust$::conditionsp)
     (block rust$::block-expressionp)
     (env eval-envp)
     (st eval-statep)
     (derivs predicate-loop-iteration-derivation-listp)
     (outcome expression-outcomep)
     (new-st eval-statep))
    :returns (yes/no booleanp)
    :measure (predicate-loop-iteration-derivation-list-count derivs)
    :short "The judgment that the iterations of a @('while')
            end with an outcome and a state."
    :long
    (xdoc::topstring
     (xdoc::p
      "A @('break') or a @('continue') in the condition
       that has the label of the loop is for this loop."))
    (b* (((when (endp derivs)) nil)
         ((predicate-loop-iteration-derivation deriv) (car derivs))
         ((mv scope st) (eval-state-enter-scope st))
         (env1 (change-eval-env env :scope scope))
         ((unless (condition-evaluation-p conditions
                                          scope
                                          env1
                                          st
                                          deriv.condition))
          nil)
         ((condition-derivation condition) deriv.condition)
         ((mv okp outcome? st)
          (condition-outcome-case
           condition.outcome
           :fails (mv (not deriv.block)
                      (expression-outcome-value (val-unit))
                      condition.state-after)
           :stop (mv (not deriv.block)
                     (loop-outcome-after
                      label
                      (expression-outcome-stop condition.outcome.stop))
                     condition.state-after)
           :holds
           (block-derivation-option-case
            deriv.block
            :none (mv nil nil condition.state-after)
            :some
            (b* (((block-derivation sub) deriv.block.val))
              (mv (block-evaluation-p block
                                      nil
                                      (change-eval-env
                                       env1
                                       :locals condition.outcome.locals)
                                      condition.state-after
                                      deriv.block.val)
                  (loop-outcome-after label sub.outcome)
                  sub.state-after)))))
         ((unless okp) nil)
         (st (eval-state-exit-scope st)))
      (expression-outcome-option-case
       outcome?
       :some (and (endp (cdr derivs))
                  (equal (expression-outcome-fix outcome) outcome?.val)
                  (equal (eval-state-fix new-st) st))
       :none (predicate-loop-evaluation-p label
                                          conditions
                                          block
                                          env
                                          st
                                          (cdr derivs)
                                          outcome
                                          new-st))))

  ;;;;;;;;;;;;;;;;;;;;

  (define block-evaluation-p ((block rust$::block-expressionp)
                              (ext extension-optionp)
                              (env eval-envp)
                              (st eval-statep)
                              (deriv block-derivationp))
    :returns (yes/no booleanp)
    :measure (block-derivation-count deriv)
    :short "The judgment of evaluation for blocks."
    :long
    (xdoc::topstring
     (xdoc::p
      "The value of a block is that of its tail (see @(tsee block-tail)),
       or the unit value if it has none.
       The locals of the block have a scope of their own,
       and in the edition 2024
       the temporaries of the tail have one inside it."))
    (b* (((block-derivation deriv) deriv)
         ((eval-env env) env)
         ((mv scope st) (eval-state-enter-scope st))
         ((unless (statement-list-evaluation-p (block-statements block)
                                               scope
                                               env
                                               st
                                               deriv.statements))
          nil)
         (outcome (statement-derivation-list-outcome deriv.statements
                                                     env.locals))
         (st (statement-derivation-list-state deriv.statements st))
         (tail? (block-tail block)))
      (statement-outcome-case
       outcome
       :stop (and (not deriv.tail)
                  (block-derivation-gives-p deriv
                                            (expression-outcome-stop
                                             outcome.stop)
                                            (eval-state-exit-scope st)))
       :locals
       (rust$::expression-option-case
        tail?
        :none (and (not deriv.tail)
                   (block-derivation-gives-p deriv
                                             (expression-outcome-value
                                              (val-unit))
                                             (eval-state-exit-scope st)))
        :some
        (expression-derivation-option-case
         deriv.tail
         :none nil
         :some
         (b* ((early (temporaries-end-early-p env.edition))
              ((mv tail-scope st) (if early
                                      (eval-state-enter-scope st)
                                    (mv env.scope st)))
              ((unless (expression-evaluation-p
                        tail?.val
                        (extension-of-part ext)
                        (change-eval-env env
                                         :locals outcome.locals
                                         :scope tail-scope)
                        st
                        deriv.tail.val))
               nil)
              ((expression-derivation sub) deriv.tail.val)
              (st (if early
                      (eval-state-exit-scope sub.state-after)
                    sub.state-after)))
           (block-derivation-gives-p deriv
                                     sub.outcome
                                     (eval-state-exit-scope st))))))))

  (define statement-list-evaluation-p ((stmts rust$::statement-listp)
                                       (scope natp)
                                       (env eval-envp)
                                       (st eval-statep)
                                       (derivs statement-derivation-listp))
    :returns (yes/no booleanp)
    :measure (statement-derivation-list-count derivs)
    :short "The judgment of evaluation for some statements,
            one after another, up to the first that stops.
            The locals that they bind are in the scope given."
    (b* (((when (endp stmts)) (endp derivs))
         ((when (endp derivs)) nil)
         ((unless (statement-evaluation-p (car stmts)
                                          scope
                                          env
                                          st
                                          (car derivs)))
          nil)
         ((statement-derivation deriv) (car derivs)))
      (statement-outcome-case
       deriv.outcome
       :stop (endp (cdr derivs))
       :locals (statement-list-evaluation-p
                (cdr stmts)
                scope
                (change-eval-env env :locals deriv.outcome.locals)
                deriv.state-after
                (cdr derivs)))))

  (define statement-evaluation-p ((stmt rust$::statementp)
                                  (scope natp)
                                  (env eval-envp)
                                  (st eval-statep)
                                  (deriv statement-derivationp))
    :returns (yes/no booleanp)
    :measure (statement-derivation-count deriv)
    :short "The judgment of evaluation for statements.
            The locals that a @('let') binds are in the scope given."
    (b* (((eval-env env) env)
         (rule (statement-derivation->rule deriv)))
      (statement-rule-case
       rule

       :empty
       (and (rust$::statement-case stmt :empty)
            (statement-derivation-gives-p deriv
                                          (statement-outcome-locals env.locals)
                                          st))

       :let
       (rust$::statement-case
        stmt
        :let-statement
        (rust$::expression-option-case
         stmt.expression
         :none nil
         :some
         (b* (((unless (rust$::block-expression-option-case stmt.else :none))
               nil)
              ((mv temporaries st) (eval-state-enter-scope st))
              ((unless (place-evaluation-p
                        stmt.expression.val
                        (extension-of-let scope stmt.pattern)
                        (make-place-use-match
                         :patterns (list (pattern-of-no-top-alt stmt.pattern))
                         :scrutinee stmt.expression.val)
                        (change-eval-env env :scope temporaries)
                        st
                        rule.initializer))
               nil)
              ((place-derivation sub) rule.initializer)
              (st sub.state-after))
           (place-outcome-case
            sub.outcome
            :stop (statement-derivation-gives-p
                   deriv
                   (statement-outcome-stop sub.outcome.stop)
                   (eval-state-exit-scope st))
            :place
            (b* (((mv outcome st)
                  (statement-pattern-bind stmt.pattern
                                          sub.outcome.place
                                          scope
                                          env.locals
                                          st
                                          env.declarations)))
              (statement-derivation-gives-p deriv
                                            outcome
                                            (eval-state-exit-scope st))))))
        :otherwise nil)

       :expression
       (rust$::statement-case
        stmt
        :expression-statement
        (b* (((mv temporaries st) (eval-state-enter-scope st))
             ((unless (expression-evaluation-p stmt.expression
                                               nil
                                               (change-eval-env
                                                env
                                                :scope temporaries)
                                               st
                                               rule.expression))
              nil)
             ((expression-derivation sub) rule.expression))
          (statement-derivation-gives-p
           deriv
           (expression-outcome-case
            sub.outcome
            :stop (statement-outcome-stop sub.outcome.stop)
            :value (statement-outcome-locals env.locals))
           (eval-state-exit-scope sub.state-after)))
        :otherwise nil))))

  ;;;;;;;;;;;;;;;;;;;;

  (define function-evaluation-p ((item rust$::itemp)
                                 (vals val-listp)
                                 (env eval-envp)
                                 (st eval-statep)
                                 (deriv function-derivationp))
    :returns (yes/no booleanp)
    :measure (function-derivation-count deriv)
    :short "The judgment of evaluation for a function
            on the values of its arguments."
    :long
    (xdoc::topstring
     (xdoc::p
      "The parameters have a scope,
       and the temporaries of the body have one inside it.
       The locals and the scopes of the caller are not in the environment."))
    (rust$::item-case
     item
     :function
     (rust$::block-expression-option-case
      item.body
      :none nil
      :some
      (b* (((function-derivation deriv) deriv)
           ((mv scope st) (eval-state-enter-scope st))
           ((mv stop? locals st)
            (parameters-allocate item.parameters
                                 vals
                                 scope
                                 nil
                                 st
                                 (eval-env->declarations env)))
           ((when stop?)
            (and (not deriv.body)
                 (function-derivation-gives-p deriv
                                              (expression-outcome-stop stop?)
                                              (eval-state-exit-scope st))))
           ((mv temporaries st) (eval-state-enter-scope st)))
        (block-derivation-option-case
         deriv.body
         :none nil
         :some
         (b* (((unless (block-evaluation-p item.body.val
                                           nil
                                           (change-eval-env env
                                                            :locals locals
                                                            :scope temporaries)
                                           st
                                           deriv.body.val))
               nil)
              ((block-derivation body) deriv.body.val))
           (function-derivation-gives-p
            deriv
            (function-outcome body.outcome)
            (eval-state-exit-scope
             (eval-state-exit-scope body.state-after)))))))
     :otherwise nil))

  ///

  (fty::deffixequiv-mutual expression-evaluation))

(define-sk function-evaluates-to-p ((item rust$::itemp)
                                    (vals val-listp)
                                    (env eval-envp)
                                    (st eval-statep)
                                    (outcome expression-outcomep)
                                    (new-st eval-statep))
  :returns (yes/no booleanp)
  :short "Check if a run of a function on the values of its arguments,
          from a state, has an outcome and a state after it."
  (exists (deriv)
          (and (function-derivationp deriv)
               (function-evaluation-p item vals env st deriv)
               (function-derivation-gives-p deriv outcome new-st))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(define eval-state-initial ()
  :returns (st eval-statep)
  :short "The state in which a run of a crate starts:
          the empty memory, and no open scope."
  (make-eval-state :memory (memory-empty) :scopes nil))

(define crate-eval-env ((crate rust$::cratep)
                        (version versionp)
                        (edition editionp)
                        (overflow-checks booleanp))
  :returns (mv (okp booleanp) (env eval-envp))
  :short "The environment in which the functions of a crate run,
          if the crate has valid signatures."
  (b* ((sigs (crate-signatures crate))
       (okp (not (fty::reserrp sigs)))
       (sigs (if okp
                 sigs
               (make-signatures :functions nil :structs nil :enums nil))))
    (mv okp
        (make-eval-env :items (rust$::crate->items crate)
                       :declarations (crate-env crate sigs nil)
                       :version version
                       :edition edition
                       :overflow-checks overflow-checks
                       :locals nil
                       :scope 0))))

(define crate-evaluation-p ((crate rust$::cratep)
                            (version versionp)
                            (edition editionp)
                            (overflow-checks booleanp)
                            (deriv function-derivationp))
  :returns (yes/no booleanp)
  :short "The judgment of evaluation for crates."
  :long
  (xdoc::topstring
   (xdoc::p
    "A run of a crate is one of its function @('main'), without arguments.
     The crate is one whose names are resolved, whose types are elaborated,
     and whose implicit dereferences are written
     (see @(see dynamic-semantics)).
     The version and the edition of Rust,
     and whether the overflow of integers is checked, are parameters."))
  (b* (((mv okp env) (crate-eval-env crate version edition overflow-checks))
       ((mv found item) (item-list-function "main"
                                            (rust$::crate->items crate))))
    (and okp
         found
         (function-evaluation-p item nil env (eval-state-initial) deriv))))

(define-sk crate-evaluates-to-p ((crate rust$::cratep)
                                 (version versionp)
                                 (edition editionp)
                                 (overflow-checks booleanp)
                                 (outcome expression-outcomep))
  :returns (yes/no booleanp)
  :short "Check if a run of a crate has an outcome."
  :long
  (xdoc::topstring
   (xdoc::p
    "The outcome is the unit value, a panic, or undefined behavior.
     A run that does not end has none."))
  (exists (deriv)
          (and (function-derivationp deriv)
               (crate-evaluation-p crate version edition overflow-checks deriv)
               (equal (function-derivation->outcome deriv)
                      (expression-outcome-fix outcome)))))
