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
(include-book "min-max-defs")
(include-book "in-defs")
(include-book "consistent-defs")
(include-book "negate-defs")
(include-book "integral-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "min-max"))
(local (include-book "in"))
(local (include-book "consistent"))
(local (include-book "negate"))
(local (include-book "integral"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel <-of-arg1-and-+-of-1-and-floor-of-arg1-and-1
  (implies (and (integerp i)
                (rationalp r))
           (equal (< i (acl2::+ 1 (acl2::floor r 1)))
                  (<= i r)))
  :cases ((< r i)))

(defrulel <-of-+-of--1-and-ceiling-of-arg1-and-1
  (implies (and (integerp i)
                (rationalp r))
           (equal (< (acl2::+ -1 (acl2::ceiling r 1)) i)
                  (<= r i)))
  :cases ((< i r))
  :disable acl2::<-of-ceiling-arg1
  :use (:instance acl2::<-of-ceiling-arg1
                  (acl2::k i)
                  (acl2::i r)
                  (acl2::j 1)))

(defrulel ceiling-of---and-1
  (implies (rationalp r)
           (equal (acl2::ceiling (acl2::- r) 1)
                  (acl2::- (acl2::floor r 1))))
  :enable acl2::ceiling-in-terms-of-floor)

(defrulel floor-of---and-1
  (implies (rationalp r)
           (equal (acl2::floor (acl2::- r) 1)
                  (acl2::- (acl2::ceiling r 1))))
  :enable acl2::ceiling-in-terms-of-floor)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lower-tighten ((bound boundp))
  :returns (tightened boundp)
  :parents (bounds)
  :short "The least integral lower bound that is not below a lower bound."
  :long
  (xdoc::topstring-p
   "The result admits the same integers as the given bound,
    and it is integral (see @(tsee bound-integralp)).
    The value of a closed bound is rounded up to an integer.
    An open bound excludes its value,
    so the result is the closed bound at the next integer above the value.
    The infinite bound is unchanged.")
  (cond ((not (bound-finitep bound))
         nil)
        ((bound-closedp bound)
         (closed (acl2::ceiling (bound-value bound) 1)))
        (t (closed (acl2::+ 1 (acl2::floor (bound-value bound) 1))))))

;;;;;;;;;;;;;;;;;;;;

(defrule lower-tighten-type-prescription
  (boundp (lower-tighten bound))
  :rule-classes ((:type-prescription :typed-term (lower-tighten bound))))

(defrule lower-tighten-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (lower-tighten bound0)
                  (lower-tighten bound1)))
  :rule-classes :congruence
  :enable lower-tighten)

(defrule lower-tighten-of-nil
  (equal (lower-tighten nil)
         nil))

(defrule lower-tighten-of-closed
  (equal (lower-tighten (closed value))
         (closed (acl2::ceiling (rfix value) 1)))
  :enable lower-tighten)

(defrule lower-tighten-of-open
  (equal (lower-tighten (open value))
         (closed (acl2::+ 1 (acl2::floor (rfix value) 1))))
  :enable lower-tighten)

(defruled lower-tighten-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (equal (lower-tighten bound)
                  nil))
  :enable lower-tighten)

(defrule lower-tighten-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (equal (lower-tighten bound)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-tighten-when-not-bound-finitep)

(defrule bound-finitep-of-lower-tighten
  (equal (bound-finitep (lower-tighten bound))
         (bound-finitep bound))
  :enable lower-tighten)

(defrule bound-closedp-of-lower-tighten
  (equal (bound-closedp (lower-tighten bound))
         (bound-finitep bound))
  :enable lower-tighten)

(defruled bound-value-of-lower-tighten
  (equal (bound-value (lower-tighten bound))
         (cond ((bound-closedp bound)
                (acl2::ceiling (bound-value bound) 1))
               ((bound-finitep bound)
                (acl2::+ 1 (acl2::floor (bound-value bound) 1)))
               (t 0)))
  :enable lower-tighten)

(defrule bound-integralp-of-lower-tighten
  (bound-integralp (lower-tighten bound))
  :enable lower-tighten)

(defrule lower-tighten-when-bound-integralp
  (implies (bound-integralp bound)
           (equal (lower-tighten bound)
                  (bound-fix bound)))
  :enable (lower-tighten
           bound-integralp))

;;;;;;;;;;;;;;;;;;;;

(defrule lower-in-of-arg1-and-lower-tighten
  (implies (integerp i)
           (equal (lower-in i (lower-tighten bound))
                  (lower-in i bound)))
  :enable (lower-tighten
           lower-in
           not))

(defruledl lower<=-becomes-lower-in-when-bound-closedp
  (implies (bound-closedp y)
           (equal (lower<= x y)
                  (lower-in (bound-value y) x)))
  :enable (lower<=
           lower-in))

(defrule lower<=-of-lower-tighten-when-bound-integralp
  (implies (bound-integralp y)
           (equal (lower<= (lower-tighten x) y)
                  (lower<= x y)))
  :enable (bound-integralp
           lower<=-becomes-lower-in-when-bound-closedp
           lower<=))

(defrule lower<=-of-arg1-and-lower-tighten
  (implies (lower<= x y)
           (lower<= x (lower-tighten y)))
  :disable lower<=-of-lower-tighten-when-bound-integralp
  :use (:instance lower<=-of-lower-tighten-when-bound-integralp
                  (x y)
                  (y (lower-tighten y))))

(defruled lower-in-when-lower-in-of-arg1-and-lower-tighten
  (implies (lower-in r (lower-tighten bound))
           (lower-in r bound))
  :disable lower-in-when-lower<=
  :use (:instance lower-in-when-lower<=
                  (x bound)
                  (y (lower-tighten bound))))

(defrule lower-in-when-lower-in-of-arg1-and-lower-tighten-forward-chaining
  (implies (lower-in r (lower-tighten bound))
           (lower-in r bound))
  :rule-classes :forward-chaining
  :by lower-in-when-lower-in-of-arg1-and-lower-tighten)

(defrule monotonicity-of-lower-tighten
  (implies (lower<= x y)
           (lower<= (lower-tighten x)
                    (lower-tighten y))))

(defrule lower-tighten-of-lower-min
  (equal (lower-tighten (lower-min x y))
         (lower-min (lower-tighten x)
                    (lower-tighten y)))
  :cases ((lower<= x y))
  :enable (lower-min-when-lower<=
           lower-min-when-lower<=-arg2-arg1))

(defrule lower-tighten-of-lower-max
  (equal (lower-tighten (lower-max x y))
         (lower-max (lower-tighten x)
                    (lower-tighten y)))
  :cases ((lower<= x y))
  :enable (lower-max-when-lower<=
           lower-max-when-lower<=-arg2-arg1))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define upper-tighten ((bound boundp))
  :returns (tightened boundp)
  :parents (bounds)
  :short "The greatest integral upper bound that is not above an upper bound."
  :long
  (xdoc::topstring-p
   "The result admits the same integers as the given bound,
    and it is integral (see @(tsee bound-integralp)).
    The value of a closed bound is rounded down to an integer.
    An open bound excludes its value,
    so the result is the closed bound at the next integer below the value.
    The infinite bound is unchanged.")
  (cond ((not (bound-finitep bound))
         nil)
        ((bound-closedp bound)
         (closed (acl2::floor (bound-value bound) 1)))
        (t (closed (acl2::- (acl2::ceiling (bound-value bound) 1) 1)))))

;;;;;;;;;;;;;;;;;;;;

(defrule upper-tighten-type-prescription
  (boundp (upper-tighten bound))
  :rule-classes ((:type-prescription :typed-term (upper-tighten bound))))

(defrule upper-tighten-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (upper-tighten bound0)
                  (upper-tighten bound1)))
  :rule-classes :congruence
  :enable upper-tighten)

(defrule upper-tighten-of-nil
  (equal (upper-tighten nil)
         nil))

(defrule upper-tighten-of-closed
  (equal (upper-tighten (closed value))
         (closed (acl2::floor (rfix value) 1)))
  :enable upper-tighten)

(defrule upper-tighten-of-open
  (equal (upper-tighten (open value))
         (closed (acl2::+ -1 (acl2::ceiling (rfix value) 1))))
  :enable upper-tighten)

(defruled upper-tighten-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (equal (upper-tighten bound)
                  nil))
  :enable upper-tighten)

(defrule upper-tighten-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (equal (upper-tighten bound)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-tighten-when-not-bound-finitep)

(defrule bound-finitep-of-upper-tighten
  (equal (bound-finitep (upper-tighten bound))
         (bound-finitep bound))
  :enable upper-tighten)

(defrule bound-closedp-of-upper-tighten
  (equal (bound-closedp (upper-tighten bound))
         (bound-finitep bound))
  :enable upper-tighten)

(defruled bound-value-of-upper-tighten
  (equal (bound-value (upper-tighten bound))
         (cond ((bound-closedp bound)
                (acl2::floor (bound-value bound) 1))
               ((bound-finitep bound)
                (acl2::+ -1 (acl2::ceiling (bound-value bound) 1)))
               (t 0)))
  :enable upper-tighten)

(defrule bound-integralp-of-upper-tighten
  (bound-integralp (upper-tighten bound))
  :enable upper-tighten)

(defrule upper-tighten-when-bound-integralp
  (implies (bound-integralp bound)
           (equal (upper-tighten bound)
                  (bound-fix bound)))
  :enable (upper-tighten
           bound-integralp))

;;;;;;;;;;;;;;;;;;;;

(defrule upper-in-of-arg1-and-upper-tighten
  (implies (integerp i)
           (equal (upper-in i (upper-tighten bound))
                  (upper-in i bound)))
  :enable (upper-tighten
           upper-in
           not
           acl2::<-of-floor-arg1))

(defruledl upper<=-becomes-upper-in-when-bound-closedp
  (implies (bound-closedp x)
           (equal (upper<= x y)
                  (upper-in (bound-value x) y)))
  :enable (upper<=
           upper-in))

(defrule upper<=-of-arg1-and-upper-tighten-when-bound-integralp
  (implies (bound-integralp x)
           (equal (upper<= x (upper-tighten y))
                  (upper<= x y)))
  :enable (bound-integralp
           upper<=-becomes-upper-in-when-bound-closedp
           upper<=))

(defrule upper<=-of-upper-tighten
  (implies (upper<= x y)
           (upper<= (upper-tighten x) y))
  :disable upper<=-of-arg1-and-upper-tighten-when-bound-integralp
  :use (:instance upper<=-of-arg1-and-upper-tighten-when-bound-integralp
                  (x (upper-tighten x))
                  (y x)))

(defruled upper-in-when-upper-in-of-arg1-and-upper-tighten
  (implies (upper-in r (upper-tighten bound))
           (upper-in r bound))
  :disable upper-in-when-upper<=
  :use (:instance upper-in-when-upper<=
                  (x (upper-tighten bound))
                  (y bound)))

(defrule upper-in-when-upper-in-of-arg1-and-upper-tighten-forward-chaining
  (implies (upper-in r (upper-tighten bound))
           (upper-in r bound))
  :rule-classes :forward-chaining
  :by upper-in-when-upper-in-of-arg1-and-upper-tighten)

(defrule monotonicity-of-upper-tighten
  (implies (upper<= x y)
           (upper<= (upper-tighten x)
                    (upper-tighten y))))

(defrule upper-tighten-of-upper-min
  (equal (upper-tighten (upper-min x y))
         (upper-min (upper-tighten x)
                    (upper-tighten y)))
  :cases ((upper<= x y))
  :enable (upper-min-when-upper<=
           upper-min-when-upper<=-arg2-arg1))

(defrule upper-tighten-of-upper-max
  (equal (upper-tighten (upper-max x y))
         (upper-max (upper-tighten x)
                    (upper-tighten y)))
  :cases ((upper<= x y))
  :enable (upper-max-when-upper<=
           upper-max-when-upper<=-arg2-arg1))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule bound---of-lower-tighten
  (equal (bound-- (lower-tighten bound))
         (upper-tighten (bound-- bound)))
  :enable (lower-tighten
           upper-tighten))

(defrule bound---of-upper-tighten
  (equal (bound-- (upper-tighten bound))
         (lower-tighten (bound-- bound)))
  :enable (lower-tighten
           upper-tighten))

(defruled consistentp-when-consistentp-of-tighten
  (implies (consistentp (lower-tighten lower) (upper-tighten upper))
           (consistentp lower upper))
  :use ((:instance consistentp-when-consistentp-and-lower<=
                   (lower0 lower)
                   (lower1 (lower-tighten lower))
                   (upper (upper-tighten upper)))
        (:instance consistentp-when-consistentp-and-upper<=
                   (upper0 (upper-tighten upper))
                   (upper1 upper))))

(defrule consistentp-when-consistentp-of-tighten-forward-chaining
  (implies (consistentp (lower-tighten lower) (upper-tighten upper))
           (consistentp lower upper))
  :rule-classes :forward-chaining
  :by consistentp-when-consistentp-of-tighten)

(defrule consistentp-of-lower-tighten-and-upper-tighten-when-integerp
  (implies (and (lower-in i lower)
                (upper-in i upper)
                (integerp i))
           (consistentp (lower-tighten lower) (upper-tighten upper)))
  :disable consistentp-when-lower-in-and-upper-in
  :use (:instance consistentp-when-lower-in-and-upper-in
                  (r i)
                  (lower (lower-tighten lower))
                  (upper (upper-tighten upper))))

(defrule consistentp-of-lower-tighten-and-upper-tighten-same
  (equal (consistentp (lower-tighten bound) (upper-tighten bound))
         (bound-integralp bound))
  :enable (lower-tighten
           upper-tighten
           bound-integralp
           acl2::ceiling-in-terms-of-floor-alt))
