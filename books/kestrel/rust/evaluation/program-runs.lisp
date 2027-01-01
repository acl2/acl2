; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "interpreter-correctness")
(include-book "type-soundness")
(include-book "../resolve/resolver")
(include-book "../subsets/r0")
(include-book "../syntax/parser-entry-points")
(include-book "../types/elaborator")

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable rust$::parsed-unitp-when-result-not-error
                          signaturesp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ program-runs
  :parents (dynamic-semantics)
  :short "Runs of programs, from their source texts."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here the steps from the bytes of a source file to the outcome of its run
     are put together (see @(tsee run-program)):
     the parser, the steps on the crate that it returns
     (see @(tsee prepare-crate)), and the interpreter.
     A program that a step before the run rejects is not run.")
   (xdoc::p
    "So type soundness (see @(see type-soundness)) can be stated
     without mention of typings:
     if these steps accept a program, its run does not get stuck
     (see @(tsee outcome-of-run-p-of-run-program)).
     It ends with the unit value, with a panic, or with undefined behavior,
     or it runs out of fuel.")
   (xdoc::p
    "Fuel belongs to the interpreter.
     The judgment of evaluation has none,
     and a run that gets stuck has no outcome by it,
     like a run that does not end.
     For a crate that these steps accept, only the second is possible:
     either the crate evaluates to an outcome,
     which is one of the three above,
     or its run does not end
     (see @(tsee evaluation-of-well-typed-crate)
     and @(tsee evaluation-of-prepare-crate)).")
   (xdoc::p
    "That a program has no undefined behavior
     is a property that can be stated and proved
     (see @(tsee program-has-undefined-behavior-p))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The steps before a run.

(define prepare-crate ((crate rust$::cratep)
                       (version versionp)
                       (edition editionp))
  :returns (mv erp (new-crate rust$::cratep))
  :short "Take a parsed crate through the steps before its run."
  :long
  (xdoc::topstring
   (xdoc::p
    "The crate must be in R0 (see @(tsee crate-r0p)).
     Its names are resolved (see @(tsee resolve-crate)),
     its types are elaborated (see @(tsee elaborate-crate))
     and checked (see @(tsee check-crate)),
     its patterns are checked (see @(tsee check-crate-patterns)),
     and its implicit dereferences are written (see @(tsee crate-adjust)).")
   (xdoc::p
    "An error is that of the step that rejects the crate:
     a keyword, a span, and a description.
     The keyword is @(':outside-r0') for a crate that is not in R0,
     and @(':invalid') for one that breaks a rule of Rust.
     It is @(':no-main') for a crate that passes all the steps
     and has no valid @('main'), which is a library:
     it cannot run."))
  (b* (((reterr) (rust$::crate-fix crate))
       (span (rust$::node-info->span (rust$::crate->info crate)))
       (outside (crate-outside-r0 crate))
       ((unless (endp outside))
        (b* (((construct-outside-r0 first) (car outside)))
          (reterr (list :outside-r0 first.span first.description))))
       ((erp crate) (resolve-crate crate))
       ((erp crate) (elaborate-crate crate version edition))
       ((erp typings) (check-crate crate))
       (erp (check-crate-patterns crate typings))
       ((when erp) (reterr erp))
       (sigs (crate-signatures crate))
       ((unless (and (not (fty::reserrp sigs))
                     (main-function-valid-p sigs)))
        (reterr (list :no-main span "a library without a main function"))))
    (retok (crate-adjust crate typings))))

(define run-program ((bytes acl2::byte-listp)
                     (version versionp)
                     (edition editionp)
                     (overflow-checks booleanp)
                     (fuel natp))
  :returns (mv erp (outcome expression-outcomep))
  :short "Run the program in a source file, given as its bytes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bytes are parsed (see @(tsee rust$::parse-bytes)),
     the crate is taken through the steps before its run
     (see @(tsee prepare-crate)),
     and it is run (see @(tsee interpret-crate)).")
   (xdoc::p
    "An error is that of @(tsee prepare-crate),
     or, for a text that does not parse,
     the keyword @(':syntax') with the error of the parser
     as a line of text (see @(tsee rust$::error-to-string)).
     With an error the outcome has no meaning."))
  (b* (((reterr) (expression-outcome-stop (stop-out-of-fuel)))
       (parsed (rust$::parse-bytes bytes edition version "program"))
       ((when (fty::reserrp parsed))
        (reterr (list :syntax (rust$::error-to-string parsed))))
       ((erp crate)
        (prepare-crate (rust$::parsed-unit->crate parsed) version edition)))
    (retok (interpret-crate crate version edition overflow-checks fuel))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Type soundness of the interpreter.

(defrule outcome-of-run-p-of-prepare-crate
  :short "A run of a crate that passes the steps before it
          does not get stuck."
  (b* (((mv erp new-crate) (prepare-crate crate version1 edition1))
       (outcome
        (interpret-crate new-crate version edition overflow-checks fuel)))
    (implies (not erp)
             (outcome-of-run-p outcome)))
  :enable prepare-crate)

(defrule outcome-of-run-p-of-run-program
  :short "Type soundness from the source text:
          a run of a program that the steps before it accept
          does not get stuck."
  (b* (((mv erp outcome)
        (run-program bytes version edition overflow-checks fuel)))
    (implies (not erp)
             (outcome-of-run-p outcome)))
  :enable run-program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Type soundness of the judgment of evaluation.

(define-sk crate-run-ends-p ((crate rust$::cratep)
                             (version versionp)
                             (edition editionp)
                             (overflow-checks booleanp))
  :returns (yes/no booleanp)
  :short "Check if a run of a crate has an outcome,
          by the judgment of evaluation."
  (exists (outcome)
          (and (expression-outcomep outcome)
               (crate-evaluates-to-p crate
                                     version
                                     edition
                                     overflow-checks
                                     outcome))))

(define-sk crate-run-diverges-p ((crate rust$::cratep)
                                 (version versionp)
                                 (edition editionp)
                                 (overflow-checks booleanp))
  :returns (yes/no booleanp)
  :short "Check if a run of a crate does not end:
          the interpreter runs out of any fuel."
  (forall (fuel)
          (implies (natp fuel)
                   (equal (interpret-crate crate
                                           version
                                           edition
                                           overflow-checks
                                           fuel)
                          (expression-outcome-stop (stop-out-of-fuel))))))

; For any crate, a run that has an outcome does not diverge.
; For the converse the run must not get stuck.

(defrulel not-crate-run-diverges-p-when-crate-run-ends-p
  (implies (crate-run-ends-p crate version edition overflow-checks)
           (not (crate-run-diverges-p crate version edition overflow-checks)))
  :enable (crate-run-ends-p
           crate-evaluates-to-p-is-interpret-crate-gives-p
           interpret-crate-gives-p)
  :use (:instance
        crate-run-diverges-p-necc
        (fuel (interpret-crate-gives-p-witness
               crate
               version
               edition
               overflow-checks
               (crate-run-ends-p-witness crate
                                         version
                                         edition
                                         overflow-checks)))))

(defrulel expression-outcome-of-rust-p-when-outcome-of-run-p
  (implies (and (outcome-of-run-p outcome)
                (not (equal (expression-outcome-fix outcome)
                            (expression-outcome-stop (stop-out-of-fuel)))))
           (expression-outcome-of-rust-p outcome))
  :enable (outcome-of-run-p
           stop-of-run-p
           stop-ends-run-p
           expression-outcome-of-rust-p
           stop-of-rust-p)
  :disable ((:e expression-outcome-stop)
            (:e stop-out-of-fuel)))

(defrulel crate-run-ends-p-when-outcome-of-run-p
  (b* ((fuel (crate-run-diverges-p-witness crate
                                           version
                                           edition
                                           overflow-checks))
       (outcome (interpret-crate crate version edition overflow-checks fuel)))
    (implies (and (outcome-of-run-p outcome)
                  (not (crate-run-diverges-p crate
                                             version
                                             edition
                                             overflow-checks)))
             (crate-run-ends-p crate version edition overflow-checks)))
  :enable (crate-run-diverges-p
           crate-evaluates-to-p-is-interpret-crate-gives-p)
  :use ((:instance crate-run-ends-p-suff
                   (outcome (interpret-crate
                             crate
                             version
                             edition
                             overflow-checks
                             (crate-run-diverges-p-witness crate
                                                           version
                                                           edition
                                                           overflow-checks))))
        (:instance interpret-crate-gives-p-suff
                   (outcome (interpret-crate
                             crate
                             version
                             edition
                             overflow-checks
                             (crate-run-diverges-p-witness crate
                                                           version
                                                           edition
                                                           overflow-checks)))
                   (fuel (crate-run-diverges-p-witness crate
                                                       version
                                                       edition
                                                       overflow-checks)))))

(defrulel outcome-of-run-p-when-crate-evaluates-to-p
  (b* ((fuel (interpret-crate-gives-p-witness crate
                                              version
                                              edition
                                              overflow-checks
                                              outcome))
       (outcome1 (interpret-crate crate version edition overflow-checks fuel)))
    (implies (and (crate-evaluates-to-p crate
                                        version
                                        edition
                                        overflow-checks
                                        outcome)
                  (outcome-of-run-p outcome1))
             (outcome-of-run-p outcome)))
  :enable (crate-evaluates-to-p-is-interpret-crate-gives-p
           interpret-crate-gives-p))

(defrule evaluation-of-well-typed-crate
  :short "Type soundness of the judgment of evaluation:
          a well-typed crate evaluates to the unit value, to a panic,
          or to undefined behavior, or its run does not end."
  (b* ((adjusted (crate-adjust crate typings)))
    (implies (and (crate-typing-p crate typings)
                  (crate-patterns-p crate typings)
                  (main-function-valid-p (crate-signatures crate)))
             (and (implies (crate-evaluates-to-p adjusted
                                                 version
                                                 edition
                                                 overflow-checks
                                                 outcome)
                           (outcome-of-run-p outcome))
                  (iff (crate-run-ends-p adjusted
                                         version
                                         edition
                                         overflow-checks)
                       (not (crate-run-diverges-p adjusted
                                                  version
                                                  edition
                                                  overflow-checks))))))
  :rule-classes nil)

(defrule evaluation-of-prepare-crate
  :short "A crate that passes the steps before its run
          evaluates to the unit value, to a panic,
          or to undefined behavior, or its run does not end."
  (b* (((mv erp new-crate) (prepare-crate crate version1 edition1)))
    (implies (not erp)
             (and (implies (crate-evaluates-to-p new-crate
                                                 version
                                                 edition
                                                 overflow-checks
                                                 outcome)
                           (outcome-of-run-p outcome))
                  (iff (crate-run-ends-p new-crate
                                         version
                                         edition
                                         overflow-checks)
                       (not (crate-run-diverges-p new-crate
                                                  version
                                                  edition
                                                  overflow-checks))))))
  :rule-classes nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Undefined behavior.

(define outcome-undefined-p ((outcome expression-outcomep))
  :returns (yes/no booleanp)
  :short "Check if an outcome is undefined behavior."
  (expression-outcome-case outcome
                           :value nil
                           :stop (stop-case outcome.stop :undefined)))

(define-sk program-has-undefined-behavior-p ((bytes acl2::byte-listp)
                                             (version versionp)
                                             (edition editionp)
                                             (overflow-checks booleanp))
  :returns (yes/no booleanp)
  :short "Check if the program in a source file has undefined behavior."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its run ends with undefined behavior, for some amount of fuel.
     A program of R0 has no input, so it has one run.")
   (xdoc::p
    "What is undefined behavior is what the rules of evaluation say:
     a read or a write through a reference
     to a place whose storage has ended,
     or to a field of a variant that the value there no longer has
     (see @(tsee undefined-reason)).
     Rust has more kinds of undefined behavior.
     Most of them need @('unsafe') code, which R0 does not have;
     but the rules on aliasing are also about references,
     and the rules of evaluation do not have them.")
   (xdoc::p
    "A panic is not undefined behavior, nor is a run that does not end.
     A program that a step before the run rejects
     does not have undefined behavior, since it is not run.
     The borrow checker of rustc is not one of these steps.
     So these steps can accept a program that rustc rejects,
     and that program can have undefined behavior."))
  (exists (fuel)
          (and (natp fuel)
               (b* (((mv erp outcome)
                     (run-program bytes version edition overflow-checks fuel)))
                 (and (not erp)
                      (outcome-undefined-p outcome))))))

(defrulel run-program-with-enough-fuel
  (b* (((mv erp1 outcome1)
        (run-program bytes version edition overflow-checks fuel1))
       ((mv erp2 outcome2)
        (run-program bytes version edition overflow-checks fuel2))
       (out-of-fuel (expression-outcome-stop (stop-out-of-fuel))))
    (implies (and (natp fuel1)
                  (natp fuel2))
             (and (equal erp1 erp2)
                  (implies (and (not (equal outcome1 out-of-fuel))
                                (not (equal outcome2 out-of-fuel)))
                           (equal outcome1 outcome2)))))
  :rule-classes nil
  :enable run-program
  :disable ((:e expression-outcome-stop)
            (:e stop-out-of-fuel))
  :use (:instance interpret-crate-with-enough-fuel
                  (crate (mv-nth 1 (prepare-crate
                                    (rust$::parsed-unit->crate
                                     (rust$::parse-bytes bytes
                                                         edition
                                                         version
                                                         "program"))
                                    version
                                    edition)))))

(defrule program-has-undefined-behavior-p-in-terms-of-run
  :short "A run of a program that is not out of fuel,
          or the error of a step before it,
          says whether the program has undefined behavior."
  (b* (((mv erp outcome)
        (run-program bytes version edition overflow-checks fuel)))
    (implies (and (natp fuel)
                  (or erp
                      (not (equal outcome
                                  (expression-outcome-stop
                                   (stop-out-of-fuel))))))
             (equal (program-has-undefined-behavior-p bytes
                                                      version
                                                      edition
                                                      overflow-checks)
                    (and (not erp)
                         (outcome-undefined-p outcome)))))
  :rule-classes nil
  :enable (program-has-undefined-behavior-p outcome-undefined-p)
  :disable ((:e expression-outcome-stop)
            (:e stop-out-of-fuel))
  :use (program-has-undefined-behavior-p-suff
        (:instance run-program-with-enough-fuel
                   (fuel1 fuel)
                   (fuel2 (program-has-undefined-behavior-p-witness
                           bytes
                           version
                           edition
                           overflow-checks)))))
