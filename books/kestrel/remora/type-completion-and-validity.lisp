; Remora Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "REMORA")

(include-book "type-validity")
(include-book "type-completion")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ type-completion-and-validity
  :parents (static-semantics)
  :short "Combination of type completion and type validity."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define a predicate saying whether a Remora type
     can be completed to a valid type.
     This combines the notions of "
    (xdoc::seetopic "type-completion" "type completion")
    " and "
    (xdoc::seetopic "type-validity" "type validity")
    "."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk type-compok ((ivars ispace-var-setp)
                        (tvars type-var-setp)
                        (type typep))
  :returns (yes/no booleanp)
  :short "Check if a type can be completed to a valid one,
          given an ispace context and a type context."
  (exists (ctype)
          (and (type-comp type ctype)
               (type-ok ivars tvars ctype)))

  ///

  (defruled typep-when-type-compok
    (implies (type-compok ivars tvars type)
             (typep type))
    :enable typep-when-type-comp)

  (defruled ispace-var-setp-and-type-var-setp-when-type-compok
    (implies (type-compok ivars tvars type)
             (and (ispace-var-setp ivars)
                  (type-var-setp tvars)))
    :enable ispace-var-setp-and-type-var-setp-when-type-ok))

;;;;;;;;;;;;;;;;;;;;

(std::deflist types-compok (ivars tvars x)
  :guard (and (ispace-var-setp ivars)
              (type-var-setp tvars)
              (type-listp x))
  :short "Lift @(tsee type-compok) to lists."
  (type-compok ivars tvars x))
