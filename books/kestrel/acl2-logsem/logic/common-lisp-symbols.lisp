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

(defxdoc+ common-lisp-symbols
  :parents (logic)
  :short "Common Lisp symbols."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the symbols in the @('COMMON-LISP') package
     that are imported into the @('ACL2') package.
     This information is needed to express axioms about packages."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define common-lisp-symbols-from-main-lisp-package ()
  :returns (syms lsym-listp)
  :short "List of the symbols in the ACL2 constant
          @(tsee *common-lisp-symbols-from-main-lisp-package*)."
  (lisp-lsym-list
   (symbol-name-lst
    *common-lisp-symbols-from-main-lisp-package*)))
