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
(include-book "../bounds/tighten-defs")
(include-book "../bounds/round-defs")
(include-book "../type-defs")
(include-book "../interval-defs")
(include-book "../exact-defs")
(include-book "../inp-defs")
(include-book "../subintervalp-defs")
(include-book "../intersect-defs")
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/inp"))
(local (include-book "../bounds/consistent"))
(local (include-book "../bounds/integral"))
(local (include-book "../bounds/tighten"))
(local (include-book "../bounds/round"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../exact"))
(local (include-book "../inp"))
(local (include-book "../subintervalp"))
(local (include-book "../intersect"))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel floor-of-arg1-and-1-when-<=-and-<
  (implies (and (<= i r)
                (< r (acl2::+ 1 i))
                (integerp i)
                (rationalp r))
           (equal (acl2::floor r 1)
                  i))
  :enable acl2::floor-unique)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define floor ((x intervalp))
  :returns (floor intervalp)
  :parents (arithmetic integral-intervals)
  :short "Take the floor of an interval."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result contains the floor
     of every rational that the interval contains.
     For instance, the floor of @($(1/2, 3)$) is @($[0, 2]$).
     The floor of a rational is the greatest integer not above it,
     written @('(acl2::floor r 1)').")
   (xdoc::p
    "The result is integral (see @(tsee integralp)).
     Every integer that it contains
     is the floor of some rational in the interval
     (see @(tsee floor-witness)).
     An integral interval is its own floor."))
  (if (emptyp x)
      (empty)
    (interval (bound-floor (lower x))
              (upper-tighten (upper x)))))

;;;;;;;;;;;;;;;;;;;;

(defrule floor-type-prescription
  (intervalp (floor x))
  :rule-classes ((:type-prescription :typed-term (floor x))))

(defrule floor-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (floor x0)
                  (floor x1)))
  :rule-classes :congruence
  :enable floor)

(defrule equal-of-floor-and-empty
  (equal (equal (floor x) (empty))
         (equal x (empty)))
  :enable floor)

(defrule lower-of-floor
  (equal (lower (floor x))
         (bound-floor (lower x)))
  :enable floor)

(defrule upper-of-floor
  (equal (upper (floor x))
         (upper-tighten (upper x)))
  :enable floor)

(defrule floor-of-empty
  (equal (floor (empty))
         (empty))
  :enable floor)

(defruled floor-of-interval
  (equal (floor (interval lower upper))
         (if (consistentp lower upper)
             (interval (bound-floor lower)
                       (upper-tighten upper))
           (empty)))
  :enable floor)

(defrule floor-of-interval-when-consistentp
  (implies (consistentp lower upper)
           (equal (floor (interval lower upper))
                  (interval (bound-floor lower)
                            (upper-tighten upper))))
  :enable floor-of-interval)

(defrule floor-of-exact
  (equal (floor (exact value))
         (exact (acl2::floor (rfix value) 1)))
  :enable exact)

(defrule floor-of-interval-nil-nil
  (equal (floor (interval nil nil))
         (interval nil nil)))

(defrule integralp-of-floor
  (integralp (floor x))
  :enable floor)

(defrule floor-when-integralp
  (implies (integralp x)
           (equal (floor x)
                  (fix x)))
  :enable (floor
           integralp))

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-floor-and-floor
  (implies (and (rationalp r)
                (inp (double-rewrite r) x))
           (inp (acl2::floor r 1)
                (floor x)))
  :enable (floor
           inp))

(defrule monotonicity-of-floor
  (implies (subintervalp x y)
           (subintervalp (floor x)
                         (floor y)))
  :enable (floor
           subintervalp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel not-equal-of-intersect-and-empty-when-inp-of-arg1-and-floor
  (implies (and (integerp i)
                (inp i (floor x)))
           (not (equal (intersect x (interval (closed i)
                                              (open (acl2::+ 1 i))))
                       (empty))))
  :enable (floor
           inp
           equal-of-intersect-and-empty
           lower-inp-of-arg1-and-bound-floor
           consistentp-of-closed))

(define floor-witness
  ((i integerp)
   (x intervalp))
  :guard (inp i (floor x))
  :returns (r rationalp :rule-classes :type-prescription)
  :parents (floor)
  :short "A rational in an interval whose floor is a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(floor x)'),
    then the result is in @('x'), and its floor is @('i').
    So every integer in the floor of an interval
    is the floor of some rational in the interval.")
  (let ((i (mbe :logic (rfix i) :exec i)))
    (arbitrary (intersect x (interval (closed i)
                                      (open (acl2::+ 1 i)))))))

;;;;;;;;;;;;;;;;;;;;

(defrule floor-witness-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (floor-witness i0 x)
                  (floor-witness i1 x)))
  :rule-classes :congruence
  :enable floor-witness)

(defrule floor-witness-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (floor-witness i x0)
                  (floor-witness i x1)))
  :rule-classes :congruence
  :enable floor-witness)

(defrule inp-of-floor-witness
  (implies (and (integerp i)
                (inp i (floor x)))
           (inp (floor-witness i x) x))
  :enable floor-witness)

(defrule floor-of-floor-witness
  (implies (and (integerp i)
                (inp i (floor x)))
           (equal (acl2::floor (floor-witness i x) 1)
                  i))
  :enable floor-witness
  :use (:instance lemma
                  (r (arbitrary (intersect x (interval (closed i)
                                                       (open (acl2::+ 1 i)))))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (integerp i)
                   (rationalp r)
                   (inp r (interval (closed i)
                                    (open (acl2::+ 1 i)))))
              (equal (acl2::floor r 1)
                     i))
     :rule-classes nil)))
