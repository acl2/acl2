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
(include-book "../bounds/order-defs")
(include-book "../bounds/tighten-defs")
(include-book "../bounds/round-defs")
(include-book "../type-defs")
(include-book "../interval-defs")
(include-book "../exact-defs")
(include-book "../inp-defs")
(include-book "../subintervalp-defs")
(include-book "../intersect-defs")
(include-book "../hull-defs")
(include-book "../negate-defs")
(include-book "../multiply-defs")
(include-book "type-defs")
(include-book "floor-defs")
(include-book "ceiling-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/arithmetic-light/truncate" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/order"))
(local (include-book "../bounds/min-max"))
(local (include-book "../bounds/inp"))
(local (include-book "../bounds/consistent"))
(local (include-book "../bounds/negate"))
(local (include-book "../bounds/integral"))
(local (include-book "../bounds/tighten"))
(local (include-book "../bounds/round"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../exact"))
(local (include-book "../inp"))
(local (include-book "../subintervalp"))
(local (include-book "../intersect"))
(local (include-book "../hull"))
(local (include-book "../negate"))
(local (include-book "../multiply"))
(local (include-book "type"))
(local (include-book "hull"))
(local (include-book "negate"))
(local (include-book "floor"))
(local (include-book "ceiling"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defruledl truncate-of-arg1-and-1
  (implies (rationalp r)
           (equal (acl2::truncate r 1)
                  (if (<= 0 r)
                      (acl2::floor r 1)
                    (acl2::ceiling r 1))))
  :enable (acl2::truncate-becomes-floor-other
           acl2::ceiling-in-terms-of-floor-alt))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define truncate ((x intervalp))
  :returns (truncate intervalp)
  :parents (arithmetic integral-intervals)
  :short "Truncate an interval toward @('0')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result contains the truncation
     of every rational that the interval contains.
     For instance, the truncation of @($(-3/2, 5/2)$) is @($[-1, 2]$).
     The truncation of a rational rounds it toward @('0'),
     written @('(acl2::truncate r 1)'):
     it is the floor of a rational at or above @('0'),
     and the ceiling of one at or below @('0').")
   (xdoc::p
    "The result is integral (see @(tsee integralp)).
     Every integer that it contains
     is the truncation of some rational in the interval
     (see @(tsee truncate-witness)).
     An integral interval is its own truncation.")
   (xdoc::p
    "Logically, the interval is split at @('0')
     (see @(tsee nonnegative-part)):
     the result is the hull of the @(tsee floor) of the part
     at or above @('0')
     and the @(tsee ceiling) of the part at or below @('0').
     For execution, the bounds are rounded directly."))
  (mbe :logic (hull (floor (nonnegative-part x))
                    (- (floor (nonnegative-part (- x)))))
       :exec (if (emptyp x)
                 (empty)
               (let ((lower (lower x))
                     (upper (upper x)))
                 (interval (if (lower<= (closed 0) lower)
                               (bound-floor lower)
                             (lower-tighten lower))
                           (if (upper<= upper (closed 0))
                               (bound-ceiling upper)
                             (upper-tighten upper))))))
  ;; Verified below
  :verify-guards nil)

;;;;;;;;;;;;;;;;;;;;

(defrule truncate-type-prescription
  (intervalp (truncate x))
  :rule-classes ((:type-prescription :typed-term (truncate x))))

(defrule truncate-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (truncate x0)
                  (truncate x1)))
  :rule-classes :congruence
  :enable truncate)

(defrule truncate-of-empty
  (equal (truncate (empty))
         (empty))
  :enable truncate)

(defrule truncate-of--
  (equal (truncate (- x))
         (- (truncate x)))
  :enable truncate)

(defrule integralp-of-truncate
  (integralp (truncate x))
  :enable truncate)

(defrule monotonicity-of-truncate
  (implies (subintervalp x y)
           (subintervalp (truncate x)
                         (truncate y)))
  :enable (truncate
           nonnegative-part))

;;;;;;;;;;;;;;;;;;;;

(defruled truncate-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (truncate x)
                  (floor x)))
  :enable (truncate
           nonnegative-part-when-lower<=
           nonnegative-part-of---when-lower<=
           hull-when-subintervalp-arg2-arg1)
  :disable inp-of-floor-and-floor
  :use (:instance inp-of-floor-and-floor
                  (r 0)))

(defruled truncate-when-upper<=
  (implies (upper<= (upper x) (closed 0))
           (equal (truncate x)
                  (ceiling x)))
  :disable (truncate-of--
            ceiling-of--)
  :use ((:instance truncate-of--
                   (x (- x)))
        (:instance truncate-when-lower<=
                   (x (- x)))
        (:instance ceiling-of--
                   (x (- x)))))

(defruled truncate-when-not-lower<=-and-not-upper<=
  (implies (and (not (equal x (empty)))
                (not (lower<= (closed 0) (lower x)))
                (not (upper<= (upper x) (closed 0))))
           (equal (truncate x)
                  (tighten (double-rewrite x))))
  :enable (truncate
           nonnegative-part-when-inp-of-0
           inp-when-not-lower<=-and-not-upper<=
           equal-of-intervals
           lower-min-when-lower<=-arg2-arg1
           upper-max-when-upper<=
           consistentp-of-closed
           consistentp-of-arg1-and-closed)
  :use (:instance not-equal-of-tighten-and-empty-when-inp
                  (i 0)
                  (interval x)))

(defrule equal-of-truncate-and-empty
  (equal (equal (truncate x) (empty))
         (equal x (empty)))
  :cases ((lower<= (closed 0) (lower x))
          (upper<= (upper x) (closed 0)))
  :enable (truncate-when-lower<=
           truncate-when-upper<=
           truncate-when-not-lower<=-and-not-upper<=
           inp-when-not-lower<=-and-not-upper<=)
  :use (:instance not-equal-of-tighten-and-empty-when-inp
                  (i 0)
                  (interval x)))

(defruled truncate-becomes-sign-cases
  (equal (truncate x)
         (if (equal x (empty))
             (empty)
           (interval (if (lower<= (closed 0) (lower x))
                         (bound-floor (lower x))
                       (lower-tighten (lower x)))
                     (if (upper<= (upper x) (closed 0))
                         (bound-ceiling (upper x))
                       (upper-tighten (upper x))))))
  :cases ((lower<= (closed 0) (lower x))
          (upper<= (upper x) (closed 0)))
  :enable (truncate-when-lower<=
           truncate-when-upper<=
           truncate-when-not-lower<=-and-not-upper<=
           floor
           ceiling
           tighten
           exact)
  :use (:instance equal-of-exact-0-when-lower<=-and-upper<=
                  (x$ x)))

(verify-guards truncate
  :hints (("Goal" :use (truncate
                        truncate-becomes-sign-cases))))

;;;;;;;;;;;;;;;;;;;;

(defruled lower-of-truncate
  (equal (lower (truncate x))
         (if (lower<= (closed 0) (lower x))
             (bound-floor (lower x))
           (lower-tighten (lower x))))
  :enable truncate-becomes-sign-cases
  :disable equal-of-truncate-and-empty
  :use equal-of-truncate-and-empty)

(defruled upper-of-truncate
  (equal (upper (truncate x))
         (if (upper<= (upper x) (closed 0))
             (bound-ceiling (upper x))
           (upper-tighten (upper x))))
  :enable truncate-becomes-sign-cases
  :disable equal-of-truncate-and-empty
  :use equal-of-truncate-and-empty)

(defrule truncate-of-exact
  (equal (truncate (exact value))
         (exact (acl2::truncate (rfix value) 1)))
  :cases ((<= 0 (rfix value)))
  :enable (truncate-when-lower<=
           truncate-when-upper<=
           truncate-of-arg1-and-1))

(defrule truncate-of-interval-nil-nil
  (equal (truncate (interval nil nil))
         (interval nil nil))
  :enable truncate-when-not-lower<=-and-not-upper<=)

(defrule truncate-when-integralp
  (implies (integralp x)
           (equal (truncate x)
                  (fix x)))
  :cases ((lower<= (closed 0) (lower x))
          (upper<= (upper x) (closed 0)))
  :enable (truncate-when-lower<=
           truncate-when-upper<=
           truncate-when-not-lower<=-and-not-upper<=))

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-truncate-and-truncate
  (implies (and (rationalp r)
                (inp (double-rewrite r) x))
           (inp (acl2::truncate r 1)
                (truncate x)))
  :cases ((<= 0 r))
  :enable (truncate-of-arg1-and-1
           acl2::ceiling-in-terms-of-floor)
  :use (lemma
        (:instance lemma
                   (r (acl2::- r))
                   (x (- x))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (rationalp r)
                   (<= 0 r)
                   (inp r x))
              (inp (acl2::truncate r 1)
                   (truncate x)))
     :rule-classes nil
     :enable (truncate
              truncate-of-arg1-and-1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel not-equal-of-intersect-and-empty-when-inp-of-arg1-and-truncate
  (implies (and (integerp i)
                (inp i (truncate x)))
           (not (equal (intersect x (interval (if (< 0 i)
                                                  (closed i)
                                                (open (acl2::+ -1 i)))
                                              (if (< i 0)
                                                  (closed i)
                                                (open (acl2::+ 1 i)))))
                       (empty))))
  :enable (inp
           lower-of-truncate
           upper-of-truncate
           equal-of-intersect-and-empty
           lower-inp-of-arg1-and-bound-floor
           upper-inp-of-arg1-and-bound-ceiling
           consistentp
           lower<=
           upper<=
           lower-inp
           upper-inp))

(define truncate-witness
  ((i integerp)
   (x intervalp))
  :guard (inp i (truncate x))
  :returns (r rationalp :rule-classes :type-prescription)
  :parents (truncate)
  :short "A rational in an interval whose truncation is a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(truncate x)'),
    then the result is in @('x'), and its truncation is @('i').
    So every integer in the truncation of an interval
    is the truncation of some rational in the interval.")
  (let ((i (mbe :logic (rfix i) :exec i)))
    (arbitrary (intersect x (interval (if (< 0 i)
                                          (closed i)
                                        (open (acl2::+ -1 i)))
                                      (if (< i 0)
                                          (closed i)
                                        (open (acl2::+ 1 i))))))))

;;;;;;;;;;;;;;;;;;;;

(defrule truncate-witness-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (truncate-witness i0 x)
                  (truncate-witness i1 x)))
  :rule-classes :congruence
  :enable truncate-witness)

(defrule truncate-witness-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (truncate-witness i x0)
                  (truncate-witness i x1)))
  :rule-classes :congruence
  :enable truncate-witness)

(defrule inp-of-truncate-witness
  (implies (and (integerp i)
                (inp i (truncate x)))
           (inp (truncate-witness i x) x))
  :enable truncate-witness
  :disable not-equal-of-intersect-and-empty-when-inp-of-arg1-and-truncate
  :use not-equal-of-intersect-and-empty-when-inp-of-arg1-and-truncate)

(defrule truncate-of-truncate-witness
  (implies (and (integerp i)
                (inp i (truncate x)))
           (equal (acl2::truncate (truncate-witness i x) 1)
                  i))
  :enable truncate-witness
  :disable (not-equal-of-intersect-and-empty-when-inp-of-arg1-and-truncate
            inp-of-arg1-and-interval)
  :use (not-equal-of-intersect-and-empty-when-inp-of-arg1-and-truncate
        (:instance lemma
                   (r (arbitrary
                       (intersect x (interval (if (< 0 i)
                                                  (closed i)
                                                (open (acl2::+ -1 i)))
                                              (if (< i 0)
                                                  (closed i)
                                                (open (acl2::+ 1 i)))))))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (integerp i)
                   (rationalp r)
                   (inp r (interval (if (< 0 i)
                                        (closed i)
                                      (open (acl2::+ -1 i)))
                                    (if (< i 0)
                                        (closed i)
                                      (open (acl2::+ 1 i))))))
              (equal (acl2::truncate r 1)
                     i))
     :rule-classes nil
     :enable (truncate-of-arg1-and-1
              acl2::ceiling-in-terms-of-floor
              acl2::floor-unique))))
