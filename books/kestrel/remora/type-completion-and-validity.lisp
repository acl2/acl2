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
     We prove that the two are equivalent,
     and thus that a valid completion of the list as a whole
     also suffices for @(tsee types-compok)."))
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
    :disable types-compok-sk)

  (defruled types-compok-when-types-comp-and-types-ok
    (implies (and (types-comp types ctypes)
                  (types-ok ivars tvars ctypes))
             (types-compok ivars tvars types))
    :enable (types-compok-to-types-compok-sk
             type-listp-when-types-comp
             ispace-var-setp-and-type-var-setp-when-types-ok)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule type-compok-inversion
  :short "Necessary conditions for a type to be completable to a valid one,
          according to its kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a type can be completed to a valid one,
     its component types can be completed to valid ones too,
     in the contexts extended with the variables that the type binds, if any.
     Furthermore, a type variable is in the type context,
     the ispace of an array type is valid,
     the ispaces of a bracket type are valid,
     and the element type of a scalar, array, or bracket type is atom-kinded.
     The other component types have no kind requirements,
     because the ones that the type validity rules require to be array-kinded
     can be lifted when they are atom-kinded.")
   (xdoc::p
    "This is proved by applying
     @(tsee type-comp-inversion) and @(tsee type-ok-inversion)
     to a valid completion of the type.
     If the completion is derived via the @('lift') rule,
     its element type is also a valid completion of the type,
     not derived via the @('lift') rule because it is atom-kinded;
     so we apply the two inversion theorems to that element type as well.
     The element type of a scalar, array, or bracket type is atom-kinded
     because its valid completion is
     (see @(see type-completion-atom-kind))."))
  (implies (type-compok ivars tvars type)
           (type-case
            type
            :var (set::in type.var tvars)
            :base t
            :scalar (and (type-compok ivars tvars type.elem)
                         (type-atom-kindp type.elem))
            :array (and (type-compok ivars tvars type.elem)
                        (type-atom-kindp type.elem)
                        (ispace-ok ivars type.ispace))
            :bracket (and (type-compok ivars tvars type.elem)
                          (type-atom-kindp type.elem)
                          (ispaces-ok ivars type.ispaces))
            :fun (and (type-compok ivars tvars type.in)
                      (type-compok ivars tvars type.out))
            :funn (and (types-compok ivars tvars type.in)
                       (type-compok ivars tvars type.out))
            :forall (type-compok ivars
                                 (set::insert type.param tvars)
                                 type.body)
            :foralln (type-compok ivars
                                  (set::union (set::mergesort type.params)
                                              tvars)
                                  type.body)
            :pi (type-compok (set::insert type.param ivars)
                             tvars
                             type.body)
            :pin (type-compok (set::union (set::mergesort type.params)
                                          ivars)
                              tvars
                              type.body)
            :sigma (type-compok (set::insert type.param ivars)
                                tvars
                                type.body)
            :sigman (type-compok (set::union (set::mergesort type.params)
                                             ivars)
                                 tvars
                                 type.body)))
  :rule-classes nil
  :use (type-compok
        (:instance type-comp-inversion
                   (ctype (type-compok-witness ivars tvars type)))
        (:instance type-comp-inversion
                   (ctype (type-scalar->elem
                           (type-compok-witness ivars tvars type))))
        (:instance type-ok-inversion
                   (type (type-compok-witness ivars tvars type)))
        (:instance type-ok-inversion
                   (type (type-scalar->elem
                          (type-compok-witness ivars tvars type))))
        (:instance type-atom-kindp-when-type-comp
                   (ctype (type-scalar->elem
                           (type-compok-witness ivars tvars type)))))
  :expand ((type-atom-kindp type)
           (type-atom-kindp (type-scalar->elem
                             (type-compok-witness ivars tvars type))))
  :enable (type-compok-suff
           type-atom-kindp-when-type-comp
           types-compok-when-types-comp-and-types-ok
           types-ok-nil
           ispace-var-setp-and-type-var-setp-when-type-ok))
