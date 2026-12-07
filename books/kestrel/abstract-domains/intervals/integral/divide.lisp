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
(include-book "../type-defs")
(include-book "../interval-defs")
(include-book "../exact-defs")
(include-book "../inp-defs")
(include-book "../subintervalp-defs")
(include-book "../intersect-defs")
(include-book "../hull-defs")
(include-book "../negate-defs")
(include-book "../multiply-defs")
(include-book "../reciprocal-defs")
(include-book "../divide-defs")
(include-book "type-defs")
(include-book "floor-defs")
(include-book "truncate-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/order"))
(local (include-book "../bounds/inp"))
(local (include-book "../bounds/consistent"))
(local (include-book "../bounds/negate"))
(local (include-book "../bounds/integral"))
(local (include-book "../bounds/tighten"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../exact"))
(local (include-book "../inp"))
(local (include-book "../subintervalp"))
(local (include-book "../intersect"))
(local (include-book "../hull"))
(local (include-book "../negate"))
(local (include-book "../multiply"))
(local (include-book "../reciprocal"))
(local (include-book "../divide"))
(local (include-book "type"))
(local (include-book "hull"))
(local (include-book "negate"))
(local (include-book "floor"))
(local (include-book "ceiling"))
(local (include-book "truncate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel truncate-of-*-of-/-and-1
  (implies (integerp i)
           (equal (acl2::truncate (acl2::* i (acl2::/ j)) 1)
                  (acl2::truncate i j)))
  :enable acl2::truncate)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruledl not-equal-of-arg1-and-exact-when-not-inp
  (implies (not (inp value x))
           (not (equal x (exact value)))))

;;;;;;;;;;;;;;;;;;;;

;; The divisors at or below -1 and those at or above 1.

(defruledl tighten-of--
  (equal (tighten (- x))
         (- (tighten x))))

(defruledl intersect-of-interval-nil-closed--1-and--
  (equal (intersect (interval nil (closed -1)) (- x))
         (- (intersect (interval (closed 1) nil) x))))

(defruledl intersect-of-interval-closed-1-nil-and--
  (equal (intersect (interval (closed 1) nil) (- x))
         (- (intersect (interval nil (closed -1)) x))))

(defruledl lower<=-of-closed-when-bound-integralp
  (implies (and (bound-integralp bound)
                (integerp i))
           (equal (lower<= (closed i) bound)
                  (not (lower-inp (acl2::+ -1 i) bound))))
  :enable (bound-integralp
           lower<=
           lower-inp))

(defruledl upper<=-of-arg1-and-closed-when-bound-integralp
  (implies (and (bound-integralp bound)
                (integerp i))
           (equal (upper<= bound (closed i))
                  (not (upper-inp (acl2::+ 1 i) bound))))
  :enable (bound-integralp
           upper<=
           upper-inp))

(defruledl intersect-of-interval-nil-closed--1-when-lower<=
  (implies (lower<= (closed 1) (lower x))
           (equal (intersect (interval nil (closed -1)) x)
                  (empty)))
  :enable (equal-of-intersect-and-empty
           consistentp
           lower<=))

(defruledl intersect-of-interval-closed-1-nil-when-lower<=
  (implies (lower<= (closed 1) (lower x))
           (equal (intersect (interval (closed 1) nil) x)
                  (fix x)))
  :enable (intersect-when-subintervalp-arg2-arg1
           subintervalp))

(defruledl intersect-of-interval-nil-closed--1-when-upper<=
  (implies (upper<= (upper x) (closed -1))
           (equal (intersect (interval nil (closed -1)) x)
                  (fix x)))
  :enable (intersect-when-subintervalp-arg2-arg1
           subintervalp))

(defruledl intersect-of-interval-closed-1-nil-when-upper<=
  (implies (upper<= (upper x) (closed -1))
           (equal (intersect (interval (closed 1) nil) x)
                  (empty)))
  :enable (equal-of-intersect-and-empty
           consistentp
           upper<=))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ifloor
  ((x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y))
  :returns (quotient intervalp)
  :parents (integral-intervals)
  :short "Divide one integral interval by another, rounding down."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result contains @('(acl2::floor a b)')
     for every integer @('a') in @('x')
     and every nonzero integer @('b') in @('y').
     For instance, dividing @($[1, 10]$) by @($[-1, 2]$)
     gives @($[-10, 10]$).
     A divisor of @('0') contributes nothing,
     as for the rational division @(tsee binary-/):
     dividing by @($[0, 0]$) gives the empty interval.")
   (xdoc::p
    "The result is integral (see @(tsee integralp)).
     Logically, both arguments are first tightened
     (see @(tsee tighten)),
     so only the integers that they contain matter.")
   (xdoc::p
    "This is integer division, with two arguments.
     It is not the integral counterpart of @(tsee floor),
     which rounds each rational in a single interval.
     The two are related through the rational division:
     the divisor is split into its part at or below @('-1')
     and its part at or above @('1'),
     and the result is the hull of the @(tsee floor)
     of the quotient by each part."))
  (let ((x (integral-fix x))
        (y (integral-fix y)))
    (hull (floor (/ x (intersect y (interval nil (closed -1)))))
          (floor (/ x (intersect y (interval (closed 1) nil)))))))

;;;;;;;;;;;;;;;;;;;;

(defrule ifloor-type-prescription
  (intervalp (ifloor x y))
  :rule-classes ((:type-prescription :typed-term (ifloor x y))))

(defrule ifloor-when-integral-equiv-of-arg1-congruence
  (implies (integral-equiv x0 x1)
           (equal (ifloor x0 y)
                  (ifloor x1 y)))
  :rule-classes :congruence
  :enable ifloor)

(defrule ifloor-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv y0 y1)
           (equal (ifloor x y0)
                  (ifloor x y1)))
  :rule-classes :congruence
  :enable ifloor)

(defrule integralp-of-ifloor
  (integralp (ifloor x y))
  :enable ifloor)

(defrule ifloor-of-empty
  (equal (ifloor (empty) y)
         (empty))
  :enable ifloor)

(defrule ifloor-of-arg1-and-empty
  (equal (ifloor x (empty))
         (empty))
  :enable ifloor)

(defrule ifloor-of-arg1-and-exact
  (equal (ifloor x (exact value))
         (if (and (integerp (rfix value))
                  (not (equal (rfix value) 0)))
             (floor (* (tighten x) (exact (acl2::/ (rfix value)))))
           (empty)))
  :enable ifloor)

(defrule ifloor-of-arg1-and--
  (equal (ifloor x (- y))
         (ifloor (- x) y))
  :enable (ifloor
           tighten-of--
           intersect-of-interval-nil-closed--1-and--
           intersect-of-interval-closed-1-nil-and--)
  :disable (--of-tighten
            --of-intersect))

(defruled ifloor-when-not-inp-of-0
  (implies (not (inp 0 y))
           (equal (ifloor x y)
                  (floor (/ (tighten x) (tighten y)))))
  :cases ((equal (tighten y) (empty))
          (lower<= (closed 1) (lower (tighten y)))
          (upper<= (upper (tighten y)) (closed -1)))
  :enable (ifloor
           inp
           lower<=-of-closed-when-bound-integralp
           upper<=-of-arg1-and-closed-when-bound-integralp
           bound-integralp-of-lower-when-integralp
           bound-integralp-of-upper-when-integralp
           intersect-of-interval-nil-closed--1-when-lower<=
           intersect-of-interval-closed-1-nil-when-lower<=
           intersect-of-interval-nil-closed--1-when-upper<=
           intersect-of-interval-closed-1-nil-when-upper<=))

(defrule equal-of-ifloor-and-empty
  (equal (equal (ifloor x y) (empty))
         (or (equal (tighten x) (empty))
             (equal (tighten y) (empty))
             (equal (tighten y) (exact 0))))
  :enable ifloor
  :use (:instance lemma
                  (x (tighten x))
                  (y (tighten y)))
  :prep-lemmas
  ((defrule lemma
     (implies (integralp y)
              (let ((y- (intersect y (interval nil (closed -1))))
                    (y+ (intersect y (interval (closed 1) nil))))
                (equal (equal (hull (floor (/ x y-))
                                    (floor (/ x y+)))
                              (empty))
                       (or (equal x (empty))
                           (equal y (empty))
                           (equal y (exact 0))))))
     :rule-classes nil
     :enable (equal-of-intersect-and-empty
              consistentp-of-closed
              consistentp-of-arg1-and-closed
              not-equal-of-arg1-and-exact-when-not-inp
              equal-of-exact-0-when-lower<=-and-upper<=
              lower<=-of-closed-when-bound-integralp
              upper<=-of-arg1-and-closed-when-bound-integralp))))

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-floor-and-ifloor
  (implies (and (integerp a)
                (integerp b)
                (not (equal b 0))
                (inp (double-rewrite a) x)
                (inp (double-rewrite b) y))
           (inp (acl2::floor a b)
                (ifloor x y)))
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (and (integerp a)
                   (integerp b)
                   (not (equal b 0))
                   (inp a x)
                   (inp b y))
              (inp (acl2::floor (acl2::* a (acl2::/ b)) 1)
                   (ifloor x y)))
     :rule-classes nil
     :cases ((<= 1 b))
     :enable ifloor
     :disable acl2::floor-of-*-of-/-and-1)))

(defrule monotonicity-of-ifloor
  (implies (and (subintervalp x0 x1)
                (subintervalp y0 y1))
           (subintervalp (ifloor x0 y0)
                         (ifloor x1 y1)))
  :enable ifloor)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define itruncate
  ((x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y))
  :returns (quotient intervalp)
  :parents (integral-intervals)
  :short "Divide one integral interval by another, rounding toward @('0')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result contains @('(acl2::truncate a b)')
     for every integer @('a') in @('x')
     and every nonzero integer @('b') in @('y').
     For instance, dividing @($[-7, 7]$) by @($[2, 3]$)
     gives @($[-3, 3]$).
     A divisor of @('0') contributes nothing, as for @(tsee ifloor).")
   (xdoc::p
    "The result is integral (see @(tsee integralp)).
     Logically, both arguments are first tightened
     (see @(tsee tighten)),
     so only the integers that they contain matter.")
   (xdoc::p
    "This is integer division, with two arguments.
     It is not the integral counterpart of @(tsee truncate),
     which rounds each rational in a single interval.
     The two are related as for @(tsee ifloor):
     the result is the hull of the @(tsee truncate)
     of the quotient by each part of the divisor."))
  (let ((x (integral-fix x))
        (y (integral-fix y)))
    (hull (truncate (/ x (intersect y (interval nil (closed -1)))))
          (truncate (/ x (intersect y (interval (closed 1) nil)))))))

;;;;;;;;;;;;;;;;;;;;

(defrule itruncate-type-prescription
  (intervalp (itruncate x y))
  :rule-classes ((:type-prescription :typed-term (itruncate x y))))

(defrule itruncate-when-integral-equiv-of-arg1-congruence
  (implies (integral-equiv x0 x1)
           (equal (itruncate x0 y)
                  (itruncate x1 y)))
  :rule-classes :congruence
  :enable itruncate)

(defrule itruncate-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv y0 y1)
           (equal (itruncate x y0)
                  (itruncate x y1)))
  :rule-classes :congruence
  :enable itruncate)

(defrule integralp-of-itruncate
  (integralp (itruncate x y))
  :enable itruncate)

(defrule itruncate-of-empty
  (equal (itruncate (empty) y)
         (empty))
  :enable itruncate)

(defrule itruncate-of-arg1-and-empty
  (equal (itruncate x (empty))
         (empty))
  :enable itruncate)

(defrule itruncate-of-arg1-and-exact
  (equal (itruncate x (exact value))
         (if (and (integerp (rfix value))
                  (not (equal (rfix value) 0)))
             (truncate (* (tighten x) (exact (acl2::/ (rfix value)))))
           (empty)))
  :enable itruncate)

(defrule itruncate-of--
  (equal (itruncate (- x) y)
         (- (itruncate x y)))
  :enable (itruncate
           tighten-of--)
  :disable --of-tighten)

(defrule itruncate-of-arg1-and--
  (equal (itruncate x (- y))
         (- (itruncate x y)))
  :enable (itruncate
           tighten-of--
           intersect-of-interval-nil-closed--1-and--
           intersect-of-interval-closed-1-nil-and--)
  :disable (--of-tighten
            --of-intersect))

(defruled itruncate-when-not-inp-of-0
  (implies (not (inp 0 y))
           (equal (itruncate x y)
                  (truncate (/ (tighten x) (tighten y)))))
  :cases ((equal (tighten y) (empty))
          (lower<= (closed 1) (lower (tighten y)))
          (upper<= (upper (tighten y)) (closed -1)))
  :enable (itruncate
           inp
           lower<=-of-closed-when-bound-integralp
           upper<=-of-arg1-and-closed-when-bound-integralp
           bound-integralp-of-lower-when-integralp
           bound-integralp-of-upper-when-integralp
           intersect-of-interval-nil-closed--1-when-lower<=
           intersect-of-interval-closed-1-nil-when-lower<=
           intersect-of-interval-nil-closed--1-when-upper<=
           intersect-of-interval-closed-1-nil-when-upper<=))

(defrule equal-of-itruncate-and-empty
  (equal (equal (itruncate x y) (empty))
         (or (equal (tighten x) (empty))
             (equal (tighten y) (empty))
             (equal (tighten y) (exact 0))))
  :enable itruncate
  :use (:instance lemma
                  (x (tighten x))
                  (y (tighten y)))
  :prep-lemmas
  ((defrule lemma
     (implies (integralp y)
              (let ((y- (intersect y (interval nil (closed -1))))
                    (y+ (intersect y (interval (closed 1) nil))))
                (equal (equal (hull (truncate (/ x y-))
                                    (truncate (/ x y+)))
                              (empty))
                       (or (equal x (empty))
                           (equal y (empty))
                           (equal y (exact 0))))))
     :rule-classes nil
     :enable (equal-of-intersect-and-empty
              consistentp-of-closed
              consistentp-of-arg1-and-closed
              not-equal-of-arg1-and-exact-when-not-inp
              equal-of-exact-0-when-lower<=-and-upper<=
              lower<=-of-closed-when-bound-integralp
              upper<=-of-arg1-and-closed-when-bound-integralp))))

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-truncate-and-itruncate
  (implies (and (integerp a)
                (integerp b)
                (not (equal b 0))
                (inp (double-rewrite a) x)
                (inp (double-rewrite b) y))
           (inp (acl2::truncate a b)
                (itruncate x y)))
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (and (integerp a)
                   (integerp b)
                   (not (equal b 0))
                   (inp a x)
                   (inp b y))
              (inp (acl2::truncate (acl2::* a (acl2::/ b)) 1)
                   (itruncate x y)))
     :rule-classes nil
     :cases ((<= 1 b))
     :enable itruncate
     :disable truncate-of-*-of-/-and-1)))

(defrule monotonicity-of-itruncate
  (implies (and (subintervalp x0 x1)
                (subintervalp y0 y1))
           (subintervalp (itruncate x0 y0)
                         (itruncate x1 y1)))
  :enable itruncate)
