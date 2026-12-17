; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "syntax")
(include-book "substitutions")
(include-book "abbreviations")
(include-book "common-lisp-symbols")
(include-book "axioms")
(include-book "provability")
(include-book "propositional-formula-derived-rules")
(include-book "equality-formula-derived-rules")
(include-book "redundancy-of-t-is-not-nil")
(include-book "redundancy-of-booleanp-equal")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ logic
  :parents (acl2-logical-semantics)
  :short "A definition of the logic of ACL2."
  :long
  (xdoc::topstring
   (xdoc::p
    "The logic is the core of the ACL2 logical semantics,
     but the latter also includes
     linking the logic to the ACL2 concrete syntax,
     which we plan to do after we have formalized the logic,
     which is currently work in progress."))
  :order-subtopics (logic-syntax
                    logic-substitutions
                    logic-abbreviations
                    common-lisp-symbols
                    axioms
                    provability
                    propositional-formula-derived-rules
                    equality-formula-derived-rules
                    redundancy-of-t-is-not-nil
                    redundancy-of-booleanp-equal))
