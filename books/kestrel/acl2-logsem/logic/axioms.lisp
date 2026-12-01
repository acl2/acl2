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
     the latter are meant to abbreviate the formula mentioned above."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-reflexivity ()
  :returns (form formp)
  :short "Reflexivity axiom."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an axiom schema in [PDL:5],
     but since we have the instantiation rule of inference,
     we can just make it an axiom."))
  (form-eq (?x) (?x)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; TODO: add more formula axioms

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define formula-axioms ()
  :returns (forms form-listp)
  :short "List of all the axioms expressed as formulas."
  (list (axiom-reflexivity))) ; TODO: add more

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
