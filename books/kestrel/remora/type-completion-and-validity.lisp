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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::deflist types-compok (ivars tvars x)
  :guard (and (ispace-var-setp ivars)
              (type-var-setp tvars)
              (type-listp x))
  :short "Lift @(tsee type-compok) to lists."
  (type-compok ivars tvars x))

;;;;;;;;;;;;;;;;;;;;

(define-sk types-compok-sk ((ivars ispace-var-setp)
                            (tvars type-var-setp)
                            (types type-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of types can be completed to a valid one,
          given an ispace context and a type context."
  :long
  (xdoc::topstring
   (xdoc::p
    "While @(tsee types-compok) says that
     each type in the list can be completed to a valid one,
     this says that the list as a whole can be completed to a valid one.
     We prove that the two are equivalent."))
  (exists (ctypes)
          (and (types-comp types ctypes)
               (types-ok ivars tvars ctypes)))

  ///

  (defruledl types-compok-sk-of-nil
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars))
             (types-compok-sk ivars tvars nil))
    :use (:instance types-compok-sk-suff (types nil) (ctypes nil))
    :enable (types-comp-nil types-ok-nil))

  (defruledl types-compok-sk-of-cons
    (equal (types-compok-sk ivars tvars (cons type types))
           (and (type-compok ivars tvars type)
                (types-compok-sk ivars tvars types)))
    :use ((:instance types-compok-sk-suff
                     (types (cons type types))
                     (ctypes
                      (cons (type-compok-witness ivars tvars type)
                            (types-compok-sk-witness ivars tvars types))))
          (:instance lemma
                     (ctypes
                      (types-compok-sk-witness ivars tvars (cons type types)))))
    :enable (type-compok types-comp-of-cons types-ok-of-cons)
    :prep-lemmas
    ((defruled lemma
       (implies (and (types-comp (cons type types) ctypes)
                     (types-ok ivars tvars ctypes))
                (and (type-compok ivars tvars type)
                     (types-compok-sk ivars tvars types)))
       :enable (type-compok-suff types-comp-of-cons types-ok-of-cons)
       :disable types-compok-sk)))

  (defruled types-compok-to-types-compok-sk
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (type-listp types))
             (equal (types-compok ivars tvars types)
                    (types-compok-sk ivars tvars types)))
    :induct t
    :enable (types-compok types-compok-sk-of-nil types-compok-sk-of-cons)
    :disable types-compok-sk))
