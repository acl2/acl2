; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "abbreviations")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ axioms
  :parents (logic)
  :short "Axioms of the ACL2 logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "Axioms are formulas,
     but many axioms of the ACL2 logic have the form
     @($t \\neq \\mathtt{NIL}$), where @($t$) is a term [PDL:9.1].
     Thus, we define two collections of axioms:
     one consisting of formulas, and one consisting of terms;
     the latter are meant to abbreviate the formula mentioned above
     (see @(tsee form-term)).")
   (xdoc::p
    "The axioms that we formalize here are taken from [PDL] and [impl].
     The two are largely, but not completely, aligned:
     each one has some axioms that the other one does not have,
     and some axioms in both are formulated differently.
     There are a few reasons for this:")
   (xdoc::ul
    (xdoc::li
     "Axioms expressed as formulas (i.e. not as terms) in [PDL]
      are not expressible directly in [impl].")
    (xdoc::li
     "[impl] has evolved since [PDL] was written.")
    (xdoc::li
     "[PDL] and [impl] have different purposes:
      the former is a specification, while the latter is an implementation."))
   (xdoc::p
    "Since our purpose here is to provide a specification,
     we follow primarily [PDL],
     with the necessary extensions and adaptations based on [impl].
     The current formulation is work in progress:
     not all axioms are present, as signaled by `TODO's in the file.
     Even after the `TODO's are removed,
     we expect that some revisions and updates may be needed or useful."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-equality-for-equal ()
  :returns (form formp)
  :short "Equality axiom for equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is in [PDL:5]; it is not a numbered axiom.
     It is related to the equality axiom schema for functions
     (see @(tsee axiom-schema-equality-for-functions)):
     equality is the (only) built-in predicate of the logic."))
  (b* ((x1y1 (form-eq (?x1) (?y1)))
       (x2y2 (form-eq (?x2) (?y2)))
       (x1x2 (form-eq (?x1) (?x2)))
       (y1y2 (form-eq (?y1) (?y2))))
    (form-imp-list (list x1y1 x2y2 x1x2) y1y2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-reflexivity ()
  :returns (form formp)
  :short "Reflexivity."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an axiom schema in [PDL:5],
     but since we have the instantiation rule of inference,
     we can just make it an axiom."))
  (form-eq (?x) (?x)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-t-is-not-nil ()
  :returns (form formp)
  :short "Non-equality of @('t') and @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 1 in [PDL:9.1]."))
  (form-neq (.t) (.nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-equal-def-t ()
  :returns (form formp)
  :short "Definition of @(tsee equal) when it returns @('t')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 2 in [PDL:9.1]."))
  (form-imp (form-eq (?x) (?y))
            (form-eq (.equal (?x) (?y))
                     (.t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-equal-def-nil ()
  :returns (form formp)
  :short "Definition of @(tsee equal) when it returns @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 3 in [PDL:9.1]."))
  (form-imp (form-neq (?x) (?y))
            (form-eq (.equal (?x) (?y))
                     (.nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-if-def-nil ()
  :returns (form formp)
  :short "Definition of @(tsee if) when the test is @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 4 in [PDL:9.1]."))
  (form-imp (form-eq (?x) (.nil))
            (form-eq (.if (?x) (?y) (?z))
                     (?z))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-if-def-not-nil ()
  :returns (form formp)
  :short "Definition of @(tsee if) when the test is not @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 5 in [PDL:9.1]."))
  (form-imp (form-neq (?x) (.nil))
            (form-eq (.if (?x) (?y) (?z))
                     (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-not-def ()
  :returns (form formp)
  :short "Definition of @(tsee not)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 6 in [PDL:9.1],
     and is isomorphic to the definition of @(tsee not) in [impl]."))
  (form-eq (.not (?p))
           (.if (?p) (.nil) (.t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-implies-def ()
  :returns (form formp)
  :short "Definition of @(tsee implies)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 7 in [PDL:9.1],
     and is isomorphic to the definition of @(tsee implies) in [impl]."))
  (form-eq (.implies (?p) (?q))
           (.if (?p) (.if (?q) (.t) (.nil)) (.t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-iff-def ()
  :returns (form formp)
  :short "Definition of @(tsee iff)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 8 in [PDL:9.1],
     and is equivalent, but not isomorphic,
     to the definition of @(tsee iff) in [impl]
     (which uses a nest of @(tsee if)s)."))
  (form-eq (.iff (?p) (?q))
           (.and$ (.implies (?p) (?q)) (.implies (?q) (?p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-def ()
  :returns (form formp)
  :short "Definition of @(tsee booleanp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 9 in [PDL:9.2],
     and is essentially isomorphic to
     the definition of @(tsee booleanp) in [impl]
     (except that the latter uses @(tsee eq))."))
  (form-eq (.booleanp (?x))
           (.if (.equal (?x) (.t)) (.t) (.equal (?x) (.nil)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; TODO: add more formula axioms

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define formula-axioms ()
  :returns (forms form-listp)
  :short "List of all the axioms expressed as formulas."
  (list (axiom-equality-for-equal)
        (axiom-reflexivity)
        (axiom-t-is-not-nil)
        (axiom-equal-def-t)
        (axiom-equal-def-nil)
        (axiom-if-def-nil)
        (axiom-if-def-not-nil)
        (axiom-not-def)
        (axiom-implies-def)
        (axiom-iff-def)
        (axiom-booleanp-def)
        ;; TODO: add more
  ))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-boolean-valued-functions ()
  :returns (term ltermp)
  :short "Axiom saying that some functions return booleans."
  :long
  (xdoc::topstring
   (xdoc::p
    "The axiom has this form in [PDL:9.2],
     while [impl] only has @('booleanp-characterp'),
     which corresponds to one conjunct."))
  (.and$ (.booleanp (.complex-rationalp (?x)))
         (.booleanp (.rationalp (?x)))
         (.booleanp (.integerp (?x)))
         (.booleanp (.equal (?x) (?y)))
         (.booleanp (.consp (?x)))
         (.booleanp (.symbolp (?x)))
         (.booleanp (.stringp (?x)))
         (.booleanp (.characterp (?x)))
         (.booleanp (.< (?x) (?y)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; TODO: add more term axioms

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define term-axioms ()
  :returns (terms lterm-listp)
  :short "List of all the axioms expressed as terms."
  (list (axiom-boolean-valued-functions))) ; TODO: add more
