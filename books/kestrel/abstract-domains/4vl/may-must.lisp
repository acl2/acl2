; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "kestrel/booleans/bool-fix" :dir :system)
(include-book "kestrel/utilities/polarity" :dir :system)

(include-book "value-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define may ((x p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name may-type-prescription)
  :parents (4vl)
  :short "Whether a proposition with the given @(see 4vl) value may hold."
  :long
  (xdoc::topstring-p
   "That is, whether it possibly holds:
    there is no evidence that it is false.
    This is the case for @('t') and @(':unknown').")
  (let ((x (fix x)))
    (acl2::or (eq x t)
              (eq x :unknown)))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule may-when-equiv-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (may x0)
                        (may x1)))
  :rule-classes :congruence
  :enable may)

(defruled may-when-booleanp
  (acl2::implies (booleanp x)
                 (equal (may x)
                        x))
  :enable may)

(defrule may-when-booleanp-cheap
  (acl2::implies (booleanp x)
                 (equal (may x)
                        x))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by may-when-booleanp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define must ((x p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name must-type-prescription)
  :parents (4vl)
  :short "Whether a proposition with the given @(see 4vl) value must hold."
  :long
  (xdoc::topstring-p
   "That is, whether it definitely holds:
    there is evidence that it is true.
    This is the case for @('t') and @(':contradiction').")
  (let ((x (fix x)))
    (acl2::or (eq x t)
              (eq x :contradiction)))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule must-when-equiv-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (must x0)
                        (must x1)))
  :rule-classes :congruence
  :enable must)

(defruled must-when-booleanp
  (acl2::implies (booleanp x)
                 (equal (must x)
                        x))
  :enable must)

(defrule must-when-booleanp-cheap
  (acl2::implies (booleanp x)
                 (equal (must x)
                        x))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by must-when-booleanp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define 4vl ((may booleanp)
             (must booleanp))
  :returns (value p :name p-of-4vl)
  (if may
      (if must
          t
        :unknown)
    (if must
        :contradiction
      nil))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule 4vl-type-prescription
  (p (4vl may must))
  :rule-classes ((:type-prescription :typed-term (4vl may must))))

(defrule 4vl-when-iff-of-arg1-congruence
  (acl2::implies (acl2::iff may0 may1)
                 (equal (4vl may0 must)
                        (4vl may1 must)))
  :rule-classes :congruence
  :enable 4vl)

(defrule 4vl-when-iff-of-arg2-congruence
  (acl2::implies (acl2::iff must0 must1)
                 (equal (4vl may must0)
                        (4vl may must1)))
  :rule-classes :congruence
  :enable 4vl)

(defrule may-of-4vl
  (equal (may (4vl may must))
         (acl2::bool-fix may))
  :enable (may
           4vl))

(defrule must-of-4vl
  (equal (must (4vl may must))
         (acl2::bool-fix must))
  :enable (must
           4vl))

(defrule booleanp-of-4vl
  (equal (booleanp (4vl may must))
         (acl2::iff may must))
  :enable 4vl)

(defrule 4vl-of-same
  (equal (4vl may may)
         (acl2::bool-fix may))
  :enable 4vl)

(defrule 4vl-of-may-and-must
  (equal (4vl (may x) (must x))
         (fix x))
  :enable (may
           must
           4vl
           fix
           p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled extensionality-no-backchain-limit
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (equal x y)
                        (acl2::and (acl2::iff (may x) (may y))
                                   (acl2::iff (must x) (must y)))))
  :enable (may
           must
           p))

(defruled extensionality-no-backchain-limit-polar
  (acl2::implies (acl2::and (syntaxp (acl2::want-to-weaken (equal x y)))
                            (p x)
                            (p y))
                 (equal (equal x y)
                        (acl2::and (acl2::iff (may x) (may y))
                                   (acl2::iff (must x) (must y)))))
  :by extensionality-no-backchain-limit)

(defruled extensionality
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (equal x y)
                        (acl2::and (acl2::iff (may x) (may y))
                                   (acl2::iff (must x) (must y)))))
  :parents (4vl)
  :short "Extensional equality of @(see 4vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two values are equal exactly when they agree on
     @(tsee may) and @(tsee must).
     Enable this rule to prove an equality that way."))
  :rule-classes ((:rewrite :backchain-limit-lst (1 1)))
  :by extensionality-no-backchain-limit)

(defruled extensionality-polar
  (acl2::implies (acl2::and (syntaxp (acl2::want-to-weaken (equal x y)))
                            (p x)
                            (p y))
                 (equal (equal x y)
                        (acl2::and (acl2::iff (may x) (may y))
                                   (acl2::iff (must x) (must y)))))
  :rule-classes ((:rewrite :backchain-limit-lst (nil 1 1)))
  :by extensionality-no-backchain-limit)

(defruled equiv-extensionality
  (equal (equiv x y)
         (acl2::and (equal (may x) (may y))
                    (equal (must x) (must y))))
  :enable (equiv
           extensionality-no-backchain-limit))
