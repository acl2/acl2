; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "propositional-formula-derived-rules")
(include-book "equality-formula-derived-rules")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ provability-derived-rules
  :parents (logic)
  :short "Derived inference rules for provability in the ACL2 logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "We prove a number of derived inference rules,
     organized in different categories.
     Some of these derived rules have
     no @(tsee theoremp) or @(tsee theoremsp) premises,
     so they are effectively theorems in the ACL2 logic."))
  :order-subtopics (propositional-formula-derived-rules
                    equality-formula-derived-rules))
