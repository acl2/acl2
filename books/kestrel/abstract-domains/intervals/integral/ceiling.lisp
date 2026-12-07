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
(include-book "../negate-defs")
(include-book "type-defs")
(include-book "floor-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/type"))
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
(local (include-book "../negate"))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel ceiling-of-arg1-and-1-when-<-and-<=
  (implies (and (< (acl2::+ -1 i) r)
                (<= r i)
                (integerp i)
                (rationalp r))
           (equal (acl2::ceiling r 1)
                  i))
  :enable (acl2::ceiling-in-terms-of-floor
           acl2::floor-unique))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ceiling ((x intervalp))
  :returns (ceiling intervalp)
  :parents (arithmetic integral-intervals)
  :short "Take the ceiling of an interval."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result contains the ceiling
     of every rational that the interval contains.
     For instance, the ceiling of @($(1/2, 3)$) is @($[1, 3]$).
     The ceiling of a rational is the least integer not below it,
     written @('(acl2::ceiling r 1)').")
   (xdoc::p
    "The result is integral (see @(tsee integralp)).
     Every integer that it contains
     is the ceiling of some rational in the interval
     (see @(tsee ceiling-witness)).
     An integral interval is its own ceiling."))
  (if (emptyp x)
      (empty)
    (interval (lower-tighten (lower x))
              (bound-ceiling (upper x)))))

;;;;;;;;;;;;;;;;;;;;

(defrule ceiling-type-prescription
  (intervalp (ceiling x))
  :rule-classes ((:type-prescription :typed-term (ceiling x))))

(defrule ceiling-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (ceiling x0)
                  (ceiling x1)))
  :rule-classes :congruence
  :enable ceiling)

(defrule equal-of-ceiling-and-empty
  (equal (equal (ceiling x) (empty))
         (equal x (empty)))
  :enable ceiling)

(defrule lower-of-ceiling
  (equal (lower (ceiling x))
         (lower-tighten (lower x)))
  :enable ceiling)

(defrule upper-of-ceiling
  (equal (upper (ceiling x))
         (bound-ceiling (upper x)))
  :enable ceiling)

(defrule ceiling-of-empty
  (equal (ceiling (empty))
         (empty))
  :enable ceiling)

(defruled ceiling-of-interval
  (equal (ceiling (interval lower upper))
         (if (consistentp lower upper)
             (interval (lower-tighten lower)
                       (bound-ceiling upper))
           (empty)))
  :enable ceiling)

(defrule ceiling-of-interval-when-consistentp
  (implies (consistentp lower upper)
           (equal (ceiling (interval lower upper))
                  (interval (lower-tighten lower)
                            (bound-ceiling upper))))
  :enable ceiling-of-interval)

(defrule ceiling-of-exact
  (equal (ceiling (exact value))
         (exact (acl2::ceiling (rfix value) 1)))
  :enable exact)

(defrule ceiling-of-interval-nil-nil
  (equal (ceiling (interval nil nil))
         (interval nil nil)))

(defrule integralp-of-ceiling
  (integralp (ceiling x))
  :enable ceiling)

(defrule ceiling-when-integralp
  (implies (integralp x)
           (equal (ceiling x)
                  (fix x)))
  :enable (ceiling
           integralp))

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-ceiling-and-ceiling
  (implies (and (rationalp r)
                (inp (double-rewrite r) x))
           (inp (acl2::ceiling r 1)
                (ceiling x)))
  :enable (ceiling
           inp))

(defrule monotonicity-of-ceiling
  (implies (subintervalp x y)
           (subintervalp (ceiling x)
                         (ceiling y)))
  :enable (ceiling
           subintervalp))

;;;;;;;;;;;;;;;;;;;;

(defrule floor-of--
  (equal (floor (- x))
         (- (ceiling x)))
  :enable (floor
           ceiling))

(defrule ceiling-of--
  (equal (ceiling (- x))
         (- (floor x)))
  :enable (floor
           ceiling))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel not-equal-of-intersect-and-empty-when-inp-of-arg1-and-ceiling
  (implies (and (integerp i)
                (inp i (ceiling x)))
           (not (equal (intersect x (interval (open (acl2::+ -1 i))
                                              (closed i)))
                       (empty))))
  :enable (ceiling
           inp
           equal-of-intersect-and-empty
           upper-inp-of-arg1-and-bound-ceiling
           consistentp-of-arg1-and-closed))

(define ceiling-witness
  ((i integerp)
   (x intervalp))
  :guard (inp i (ceiling x))
  :returns (r rationalp :rule-classes :type-prescription)
  :parents (ceiling)
  :short "A rational in an interval whose ceiling is a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(ceiling x)'),
    then the result is in @('x'), and its ceiling is @('i').
    So every integer in the ceiling of an interval
    is the ceiling of some rational in the interval.")
  (let ((i (mbe :logic (rfix i) :exec i)))
    (arbitrary (intersect x (interval (open (acl2::+ -1 i))
                                      (closed i))))))

;;;;;;;;;;;;;;;;;;;;

(defrule ceiling-witness-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (ceiling-witness i0 x)
                  (ceiling-witness i1 x)))
  :rule-classes :congruence
  :enable ceiling-witness)

(defrule ceiling-witness-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (ceiling-witness i x0)
                  (ceiling-witness i x1)))
  :rule-classes :congruence
  :enable ceiling-witness)

(defrule inp-of-ceiling-witness
  (implies (and (integerp i)
                (inp i (ceiling x)))
           (inp (ceiling-witness i x) x))
  :enable ceiling-witness)

(defrule ceiling-of-ceiling-witness
  (implies (and (integerp i)
                (inp i (ceiling x)))
           (equal (acl2::ceiling (ceiling-witness i x) 1)
                  i))
  :enable ceiling-witness
  :use (:instance lemma
                  (r (arbitrary (intersect x (interval (open (acl2::+ -1 i))
                                                       (closed i))))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (integerp i)
                   (rationalp r)
                   (inp r (interval (open (acl2::+ -1 i))
                                    (closed i))))
              (equal (acl2::ceiling r 1)
                     i))
     :rule-classes nil)))
