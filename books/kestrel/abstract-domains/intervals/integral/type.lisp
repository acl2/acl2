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

(include-book "../bounds/type-defs")
(include-book "../bounds/consistent-defs")
(include-book "../bounds/integral-defs")
(include-book "../bounds/tighten-defs")
(include-book "../type-defs")
(include-book "../interval-defs")
(include-book "../exact-defs")
(include-book "../inp-defs")
(include-book "../subintervalp-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/order"))
(local (include-book "../bounds/inp"))
(local (include-book "../bounds/consistent"))
(local (include-book "../bounds/integral"))
(local (include-book "../bounds/tighten"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../exact"))
(local (include-book "../inp"))
(local (include-book "../subintervalp"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define integralp ((interval intervalp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (integral-intervals)
  :short "Check that an interval is integral."
  :long
  (xdoc::topstring-p
   "An interval is integral when it is empty,
    or when each of its bounds is integral:
    infinite, or closed with an integer value
    (see @(tsee bound-integralp)).")
  (or (emptyp interval)
      (and (bound-integralp (lower interval))
           (bound-integralp (upper interval)))))

;;;;;;;;;;;;;;;;;;;;

(defrule integralp-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (integralp interval0)
                  (integralp interval1)))
  :rule-classes :congruence
  :enable integralp)

(defrule integralp-of-empty
  (integralp (empty))
  :enable integralp)

(defruled integralp-when-not-intervalp
  (implies (not (intervalp interval))
           (integralp interval))
  :enable integralp)

(defrule integralp-when-not-intervalp-cheap
  (implies (not (intervalp interval))
           (integralp interval))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by integralp-when-not-intervalp)

(defruled integralp-of-interval
  (equal (integralp (interval lower upper))
         (or (not (consistentp lower upper))
             (and (bound-integralp lower)
                  (bound-integralp upper))))
  :enable integralp)

(defrule integralp-of-interval-when-bound-integralp
  (implies (and (bound-integralp lower)
                (bound-integralp upper))
           (integralp (interval lower upper)))
  :enable integralp-of-interval)

(defrule integralp-of-exact
  (equal (integralp (exact value))
         (integerp (rfix value)))
  :enable integralp)

(defruled bound-integralp-of-lower-when-integralp
  (implies (integralp interval)
           (bound-integralp (lower interval)))
  :enable integralp)

(defrule bound-integralp-of-lower-when-integralp-forward-chaining
  (implies (integralp interval)
           (bound-integralp (lower interval)))
  :rule-classes :forward-chaining
  :by bound-integralp-of-lower-when-integralp)

(defruled bound-integralp-of-upper-when-integralp
  (implies (integralp interval)
           (bound-integralp (upper interval)))
  :enable integralp)

(defrule bound-integralp-of-upper-when-integralp-forward-chaining
  (implies (integralp interval)
           (bound-integralp (upper interval)))
  :rule-classes :forward-chaining
  :by bound-integralp-of-upper-when-integralp)

(defruled integralp-when-exactp
  (implies (exactp interval)
           (equal (integralp interval)
                  (integerp (bound-value (lower interval)))))
  :enable (integralp
           bound-integralp))

(defrule integralp-when-exactp-cheap
  (implies (exactp interval)
           (equal (integralp interval)
                  (integerp (bound-value (lower interval)))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by integralp-when-exactp)

(defrule inp-of-floor-when-integralp
  (implies (and (integralp interval)
                (rationalp r)
                (inp (double-rewrite r) interval))
           (inp (acl2::floor r 1) interval))
  :enable inp)

(defrule inp-of-ceiling-when-integralp
  (implies (and (integralp interval)
                (rationalp r)
                (inp (double-rewrite r) interval))
           (inp (acl2::ceiling r 1) interval))
  :enable inp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define tighten ((interval intervalp))
  :returns (tightened intervalp)
  :parents (integral-intervals)
  :short "The greatest integral interval contained in an interval."
  :long
  (xdoc::topstring-p
   "The result contains the same integers as the given interval,
    and it is integral (see @(tsee integralp)).
    Each bound moves inward to the nearest integral bound
    (see @(tsee lower-tighten) and @(tsee upper-tighten)).
    The result is empty when the interval contains no integer.")
  (if (emptyp interval)
      (empty)
    (interval$ (lower-tighten (lower interval))
               (upper-tighten (upper interval)))))

;;;;;;;;;;;;;;;;;;;;

(defrule tighten-type-prescription
  (intervalp (tighten interval))
  :rule-classes ((:type-prescription :typed-term (tighten interval))))

(defrule tighten-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (tighten interval0)
                  (tighten interval1)))
  :rule-classes :congruence
  :enable tighten)

(defrule tighten-of-empty
  (equal (tighten (empty))
         (empty))
  :enable tighten)

(defrule tighten-of-interval
  (equal (tighten (interval lower upper))
         (interval (lower-tighten lower)
                   (upper-tighten upper)))
  :enable tighten)

(defrule tighten-of-exact
  (equal (tighten (exact value))
         (if (integerp (rfix value))
             (exact value)
           (empty)))
  :enable exact
  :disable (lower-tighten-of-closed
            upper-tighten-of-closed))

(defruled equal-of-tighten-and-empty
  (equal (equal (tighten interval) (empty))
         (or (equal interval (empty))
             (not (consistentp (lower-tighten (lower interval))
                               (upper-tighten (upper interval))))))
  :enable tighten)

(defruled lower-of-tighten
  (equal (lower (tighten interval))
         (if (equal (tighten interval) (empty))
             nil
           (lower-tighten (lower interval))))
  :enable tighten)

(defrule lower-of-tighten-when-not-emptyp
  (implies (not (equal (tighten interval) (empty)))
           (equal (lower (tighten interval))
                  (lower-tighten (lower interval))))
  :enable lower-of-tighten)

(defruled upper-of-tighten
  (equal (upper (tighten interval))
         (if (equal (tighten interval) (empty))
             nil
           (upper-tighten (upper interval))))
  :enable tighten)

(defrule upper-of-tighten-when-not-emptyp
  (implies (not (equal (tighten interval) (empty)))
           (equal (upper (tighten interval))
                  (upper-tighten (upper interval))))
  :enable upper-of-tighten)

(defrule integralp-of-tighten
  (integralp (tighten interval))
  :enable tighten)

(defrule tighten-when-integralp
  (implies (integralp interval)
           (equal (tighten interval)
                  (fix interval)))
  :enable tighten)

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-arg1-and-tighten
  (implies (integerp i)
           (equal (inp i (tighten interval))
                  (inp i interval)))
  :enable (tighten
           inp))

(defruled inp-when-inp-of-arg1-and-tighten
  (implies (inp r (tighten interval))
           (inp r interval))
  :enable inp)

(defrule inp-when-inp-of-arg1-and-tighten-forward-chaining
  (implies (inp r (tighten interval))
           (inp r interval))
  :rule-classes :forward-chaining
  :by inp-when-inp-of-arg1-and-tighten)

(defruled inp-of-floor-when-inp-of-arg1-and-tighten
  (implies (and (rationalp r)
                (inp (double-rewrite r)
                     (tighten (double-rewrite interval))))
           (inp (acl2::floor r 1) interval))
  :disable inp-of-floor-when-integralp
  :use (:instance inp-of-floor-when-integralp
                  (interval (tighten interval))))

(defruled inp-of-ceiling-when-inp-of-arg1-and-tighten
  (implies (and (rationalp r)
                (inp (double-rewrite r)
                     (tighten (double-rewrite interval))))
           (inp (acl2::ceiling r 1) interval))
  :disable inp-of-ceiling-when-integralp
  :use (:instance inp-of-ceiling-when-integralp
                  (interval (tighten interval))))

(defruled not-equal-of-tighten-and-empty-when-inp
  (implies (and (inp i interval)
                (integerp i))
           (not (equal (tighten interval) (empty))))
  :disable inp-of-arg1-and-tighten
  :use inp-of-arg1-and-tighten)

(defrule not-equal-of-tighten-and-empty-when-inp-forward-chaining
  (implies (and (inp i interval)
                (integerp i))
           (not (equal (tighten interval) (empty))))
  :rule-classes :forward-chaining
  :by not-equal-of-tighten-and-empty-when-inp)

(defrule subintervalp-of-tighten
  (implies (subintervalp x y)
           (subintervalp (tighten x) y))
  :disable transitivity-of-subintervalp
  :use ((:instance transitivity-of-subintervalp
                   (x (tighten x))
                   (y x)
                   (z y)))
  :prep-lemmas
  ((defrule lemma
     (subintervalp (tighten x) x)
     :enable pick-a-point)))

(defrule subintervalp-of-arg1-and-tighten-when-integralp
  (implies (integralp x)
           (equal (subintervalp x (tighten y))
                  (subintervalp x y)))
  :use lemma
  :prep-lemmas
  ((defruled consistentp-when-consistentp-and-lower<=-and-upper<=
     (implies (and (consistentp lower1 upper0)
                   (lower<= lower0 lower1)
                   (upper<= upper0 upper1))
              (consistentp lower0 upper1))
     :use ((:instance consistentp-when-consistentp-and-lower<=
                      (upper upper0))
           (:instance consistentp-when-consistentp-and-upper<=
                      (lower lower0))))
   (defrule lemma
     (implies (and (integralp x)
                   (subintervalp x y))
              (subintervalp x (tighten y)))
     :rule-classes nil
     :enable (subintervalp
              tighten)
     :use (:instance consistentp-when-consistentp-and-lower<=-and-upper<=
                     (lower0 (lower-tighten (lower y)))
                     (lower1 (lower x))
                     (upper0 (upper x))
                     (upper1 (upper-tighten (upper y)))))))

(defrule monotonicity-of-tighten
  (implies (subintervalp x y)
           (subintervalp (tighten x)
                         (tighten y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define integral-fix ((interval intervalp))
  :guard (integralp interval)
  :returns (interval$ intervalp)
  :parents (integral-intervals)
  :short "Fixing function for integral intervals."
  :long
  (xdoc::topstring-p
   "Logically, this is @(tsee tighten), and it is enabled by default.
    On an integral interval (as the guard requires),
    @(tsee tighten) is the identity, so this function executes as the
    identity.
    Theorems are stated in terms of @(tsee tighten).")
  (mbe :logic (tighten interval)
       :exec interval)
  :inline t
  :enabled t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define integral-equiv
  ((x intervalp)
   (y intervalp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (integral-intervals)
  :short "Check that two intervals contain the same integers."
  :long
  (xdoc::topstring-p
   "This is equality of the tightened intervals (see @(tsee tighten)).
    It is an equivalence relation, coarser than @(tsee equiv):
    for instance, @($(0, 3)$) and @($[1/2, 5/2]$) are equivalent,
    since both tighten to @($[1, 2]$).")
  (equal (tighten x)
         (tighten y))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defequiv integral-equiv
  :hints (("Goal" :in-theory (enable integral-equiv))))

(defrule equiv-refines-integral-equiv
  (implies (equiv x y)
           (integral-equiv x y))
  :rule-classes :refinement
  :enable integral-equiv)

(defrule tighten-when-integral-equiv-congruence
  (implies (integral-equiv interval0 interval1)
           (equal (tighten interval0)
                  (tighten interval1)))
  :rule-classes :congruence
  :enable integral-equiv)

(defrule tighten-under-integral-equiv
  (integral-equiv (tighten interval)
                  interval)
  :enable integral-equiv)

(defruled integral-equiv-when-integralp
  (implies (and (integralp x)
                (integralp y))
           (equal (integral-equiv x y)
                  (equiv x y)))
  :enable (integral-equiv
           equiv))
