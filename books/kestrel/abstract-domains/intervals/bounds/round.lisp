; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "bound-defs")
(include-book "order-defs")
(include-book "inp-defs")
(include-book "consistent-defs")
(include-book "negate-defs")
(include-book "integral-defs")
(include-book "tighten-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "inp"))
(local (include-book "consistent"))
(local (include-book "negate"))
(local (include-book "integral"))
(local (include-book "tighten"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defruledl <-of-ceiling-of-arg1-and-1-when-integerp
  (implies (and (integerp i)
                (rationalp r))
           (equal (< (acl2::ceiling r 1) i)
                  (<= r (acl2::+ -1 i))))
  :cases ((< (acl2::+ -1 i) r))
  :disable acl2::<-of-ceiling-arg1
  :use (:instance acl2::<-of-ceiling-arg1
                  (acl2::k (acl2::+ -1 i))
                  (acl2::i r)
                  (acl2::j 1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-floor ((bound boundp))
  :returns (rounded boundp)
  :parents (bounds)
  :short "The closed bound at the floor of the value of a bound."
  :long
  (xdoc::topstring-p
   "This is the greatest lower bound on the floors
    of the rationals that a lower bound admits.
    The least such floor is the floor of the value of the bound,
    whether the bound is closed or open.
    The infinite bound is unchanged.")
  (if (bound-finitep bound)
      (closed (acl2::floor (bound-value bound) 1))
    nil))

;;;;;;;;;;;;;;;;;;;;

(defrule bound-floor-type-prescription
  (boundp (bound-floor bound))
  :rule-classes ((:type-prescription :typed-term (bound-floor bound))))

(defrule bound-floor-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-floor bound0)
                  (bound-floor bound1)))
  :rule-classes :congruence
  :enable bound-floor)

(defrule bound-floor-of-nil
  (equal (bound-floor nil)
         nil))

(defrule bound-floor-of-closed
  (equal (bound-floor (closed value))
         (closed (acl2::floor (rfix value) 1)))
  :enable bound-floor)

(defrule bound-floor-of-open
  (equal (bound-floor (open value))
         (closed (acl2::floor (rfix value) 1)))
  :enable bound-floor)

(defruled bound-floor-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (equal (bound-floor bound)
                  nil))
  :enable bound-floor)

(defrule bound-floor-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (equal (bound-floor bound)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-floor-when-not-bound-finitep)

(defrule bound-finitep-of-bound-floor
  (equal (bound-finitep (bound-floor bound))
         (bound-finitep bound))
  :enable bound-floor)

(defrule bound-closedp-of-bound-floor
  (equal (bound-closedp (bound-floor bound))
         (bound-finitep bound))
  :enable bound-floor)

(defrule bound-value-of-bound-floor
  (equal (bound-value (bound-floor bound))
         (acl2::floor (bound-value bound) 1))
  :enable bound-floor)

(defrule bound-integralp-of-bound-floor
  (bound-integralp (bound-floor bound))
  :enable bound-floor)

(defrule bound-floor-when-bound-integralp
  (implies (bound-integralp bound)
           (equal (bound-floor bound)
                  (bound-fix bound)))
  :enable (bound-floor
           bound-integralp))

;;;;;;;;;;;;;;;;;;;;

(defrule lower-inp-of-floor-and-bound-floor
  (implies (and (rationalp r)
                (lower-inp (double-rewrite r) bound))
           (lower-inp (acl2::floor r 1) (bound-floor bound)))
  :enable (bound-floor
           lower-inp))

(defruled lower-inp-of-arg1-and-bound-floor
  (implies (integerp i)
           (equal (lower-inp i (bound-floor bound))
                  (consistentp bound (open (acl2::+ 1 i)))))
  :enable (bound-floor
           lower-inp
           consistentp
           not))

(defrule lower<=-of-bound-floor
  (implies (lower<= x y)
           (lower<= (bound-floor x) y))
  :enable (bound-floor
           lower<=))

(defrule monotonicity-of-bound-floor
  (implies (lower<= x y)
           (lower<= (bound-floor x)
                    (bound-floor y)))
  :enable (bound-floor
           lower<=))

(defrule consistentp-of-bound-floor-and-upper-tighten
  (implies (consistentp lower upper)
           (consistentp (bound-floor lower) (upper-tighten upper)))
  :enable (bound-floor
           upper-tighten
           consistentp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-ceiling ((bound boundp))
  :returns (rounded boundp)
  :parents (bounds)
  :short "The closed bound at the ceiling of the value of a bound."
  :long
  (xdoc::topstring-p
   "This is the least upper bound on the ceilings
    of the rationals that an upper bound admits.
    The greatest such ceiling is the ceiling of the value of the bound,
    whether the bound is closed or open.
    The infinite bound is unchanged.")
  (if (bound-finitep bound)
      (closed (acl2::ceiling (bound-value bound) 1))
    nil))

;;;;;;;;;;;;;;;;;;;;

(defrule bound-ceiling-type-prescription
  (boundp (bound-ceiling bound))
  :rule-classes ((:type-prescription :typed-term (bound-ceiling bound))))

(defrule bound-ceiling-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-ceiling bound0)
                  (bound-ceiling bound1)))
  :rule-classes :congruence
  :enable bound-ceiling)

(defrule bound-ceiling-of-nil
  (equal (bound-ceiling nil)
         nil))

(defrule bound-ceiling-of-closed
  (equal (bound-ceiling (closed value))
         (closed (acl2::ceiling (rfix value) 1)))
  :enable bound-ceiling)

(defrule bound-ceiling-of-open
  (equal (bound-ceiling (open value))
         (closed (acl2::ceiling (rfix value) 1)))
  :enable bound-ceiling)

(defruled bound-ceiling-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (equal (bound-ceiling bound)
                  nil))
  :enable bound-ceiling)

(defrule bound-ceiling-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (equal (bound-ceiling bound)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-ceiling-when-not-bound-finitep)

(defrule bound-finitep-of-bound-ceiling
  (equal (bound-finitep (bound-ceiling bound))
         (bound-finitep bound))
  :enable bound-ceiling)

(defrule bound-closedp-of-bound-ceiling
  (equal (bound-closedp (bound-ceiling bound))
         (bound-finitep bound))
  :enable bound-ceiling)

(defrule bound-value-of-bound-ceiling
  (equal (bound-value (bound-ceiling bound))
         (acl2::ceiling (bound-value bound) 1))
  :enable bound-ceiling)

(defrule bound-integralp-of-bound-ceiling
  (bound-integralp (bound-ceiling bound))
  :enable bound-ceiling)

(defrule bound-ceiling-when-bound-integralp
  (implies (bound-integralp bound)
           (equal (bound-ceiling bound)
                  (bound-fix bound)))
  :enable (bound-ceiling
           bound-integralp))

;;;;;;;;;;;;;;;;;;;;

(defrule upper-inp-of-ceiling-and-bound-ceiling
  (implies (and (rationalp r)
                (upper-inp (double-rewrite r) bound))
           (upper-inp (acl2::ceiling r 1) (bound-ceiling bound)))
  :enable (bound-ceiling
           upper-inp))

(defruled upper-inp-of-arg1-and-bound-ceiling
  (implies (integerp i)
           (equal (upper-inp i (bound-ceiling bound))
                  (consistentp (open (acl2::+ -1 i)) bound)))
  :enable (bound-ceiling
           upper-inp
           consistentp
           not
           <-of-ceiling-of-arg1-and-1-when-integerp))

(defrule upper<=-of-arg1-and-bound-ceiling
  (implies (upper<= x y)
           (upper<= x (bound-ceiling y)))
  :enable (bound-ceiling
           upper<=))

(defrule monotonicity-of-bound-ceiling
  (implies (upper<= x y)
           (upper<= (bound-ceiling x)
                    (bound-ceiling y)))
  :enable (bound-ceiling
           upper<=)
  :disable (acl2::<-of-ceiling-arg1
            acl2::ceiling-monotone)
  :use (:instance acl2::ceiling-monotone
                  (acl2::i1 (bound-value x))
                  (acl2::i2 (bound-value y))
                  (acl2::j 1)))

(defrule consistentp-of-lower-tighten-and-bound-ceiling
  (implies (consistentp lower upper)
           (consistentp (lower-tighten lower) (bound-ceiling upper)))
  :enable (bound-ceiling
           lower-tighten
           consistentp)
  :disable (acl2::<-of-ceiling-arg1
            acl2::ceiling-monotone)
  :use (:instance acl2::ceiling-monotone
                  (acl2::i1 (bound-value lower))
                  (acl2::i2 (bound-value upper))
                  (acl2::j 1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule bound---of-bound-floor
  (equal (bound-- (bound-floor bound))
         (bound-ceiling (bound-- bound)))
  :enable (bound-floor
           bound-ceiling
           acl2::ceiling-in-terms-of-floor))

(defrule bound---of-bound-ceiling
  (equal (bound-- (bound-ceiling bound))
         (bound-floor (bound-- bound)))
  :enable (bound-floor
           bound-ceiling
           acl2::ceiling-in-terms-of-floor))
