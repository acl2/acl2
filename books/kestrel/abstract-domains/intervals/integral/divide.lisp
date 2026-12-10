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
(include-book "iarbitrary-defs")
(include-book "floor-defs")
(include-book "truncate-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/divide" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/truncate" :dir :system))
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
(local (include-book "iarbitrary"))
(local (include-book "intersect"))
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

(defruledl truncate-weak-monotone
  (implies (and (<= i1 i2)
                (rationalp i1)
                (rationalp i2))
           (<= (acl2::truncate i1 1) (acl2::truncate i2 1)))
  :enable acl2::truncate-becomes-floor-other
  :disable acl2::floor-weak-monotone
  :use (:instance acl2::floor-weak-monotone
                  (j 1)))

(defruledl <=-of-/-and-/-when-same-sign
  (implies (and (rationalp x0)
                (rationalp x)
                (<= x0 x)
                (or (< 0 x0)
                    (< x 0)))
           (<= (acl2::/ x) (acl2::/ x0)))
  :use (:instance acl2::<=-of-/-linear
                  (x0 (acl2::- x))
                  (x (acl2::- x0))))

(defrulel <=-of-*-and-*-same
  (implies (and (rationalp a)
                (rationalp b0)
                (rationalp b)
                (or (and (<= 0 a)
                         (<= b0 b))
                    (and (<= a 0)
                         (<= b b0))))
           (and (<= (acl2::* a b0) (acl2::* a b))
                (<= (acl2::* b0 a) (acl2::* b a))))
  :rule-classes nil
  :nonlinearp t)

(defrulel <=-of-*-of-/-and-*-of-/-same
  (implies (and (rationalp a)
                (rationalp b0)
                (rationalp b)
                (or (and (<= 0 a)
                         (<= b b0))
                    (and (<= a 0)
                         (<= b0 b)))
                (or (and (< 0 b0)
                         (< 0 b))
                    (and (< b0 0)
                         (< b 0))))
           (<= (acl2::* a (acl2::/ b0)) (acl2::* a (acl2::/ b))))
  :rule-classes nil
  :in-theory (theory 'minimal-theory)
  :use ((:instance <=-of-*-and-*-same
                   (b0 (acl2::/ b0))
                   (b (acl2::/ b)))
        (:instance <=-of-/-and-/-when-same-sign
                   (x0 b)
                   (x b0))
        (:instance <=-of-/-and-/-when-same-sign
                   (x0 b0)
                   (x b))))

(defrulel <=-of-*-of-/-and-*-of-/
  (implies (and (rationalp a0)
                (rationalp b0)
                (rationalp a)
                (rationalp b)
                (if (< 0 b)
                    (<= a0 a)
                  (<= a a0))
                (or (and (<= 0 a0)
                         (<= b b0))
                    (and (<= a0 0)
                         (<= b0 b)))
                (or (and (< 0 b0)
                         (< 0 b))
                    (and (< b0 0)
                         (< b 0))))
           (<= (acl2::* a0 (acl2::/ b0)) (acl2::* a (acl2::/ b))))
  :rule-classes nil
  :in-theory (theory 'minimal-theory)
  :use ((:instance <=-of-*-of-/-and-*-of-/-same
                   (a a0))
        (:instance <=-of-*-and-*-same
                   (a (acl2::/ b))
                   (b0 a0)
                   (b a))
        (:instance <=-of-*-and-*-same
                   (a (acl2::/ b))
                   (b0 a)
                   (b a0))))

(defrulel <=-of-*-of-/-of-floor-or-ceiling-and-*-of-/
  (implies (and (rationalp a)
                (rationalp b)
                (not (equal (acl2::floor b 1) 0))
                (not (equal (acl2::ceiling b 1) 0)))
           (<= (acl2::* (if (< 0 b)
                            (acl2::floor a 1)
                          (acl2::ceiling a 1))
                        (acl2::/ (if (< 0 a)
                                     (acl2::ceiling b 1)
                                   (acl2::floor b 1))))
               (acl2::* a (acl2::/ b))))
  :rule-classes nil
  :disable (acl2::<-of-*-of-/-arg1
            acl2::<-of-*-of-/-arg1-alt
            acl2::<-of-*-of-/-arg2
            acl2::<-of-*-of-/-arg2-alt
            acl2::ceiling-upper-bound)
  :use ((:instance acl2::ceiling-upper-bound
                   (i b)
                   (j 1))
        (:instance <=-of-*-of-/-and-*-of-/
                   (a0 (if (< 0 b)
                           (acl2::floor a 1)
                         (acl2::ceiling a 1)))
                   (b0 (if (< 0 a)
                           (acl2::ceiling b 1)
                         (acl2::floor b 1))))))

(defrulel <=-of-*-of-/-and-*-of-/-of-ceiling-or-floor
  (implies (and (rationalp a)
                (rationalp b)
                (not (equal (acl2::floor b 1) 0))
                (not (equal (acl2::ceiling b 1) 0)))
           (<= (acl2::* a (acl2::/ b))
               (acl2::* (if (< 0 b)
                            (acl2::ceiling a 1)
                          (acl2::floor a 1))
                        (acl2::/ (if (< 0 a)
                                     (acl2::floor b 1)
                                   (acl2::ceiling b 1))))))
  :rule-classes nil
  :disable (acl2::<-of-*-of-/-arg1
            acl2::<-of-*-of-/-arg1-alt
            acl2::<-of-*-of-/-arg2
            acl2::<-of-*-of-/-arg2-alt
            acl2::ceiling-upper-bound)
  :use ((:instance acl2::ceiling-upper-bound
                   (i b)
                   (j 1))
        (:instance <=-of-*-of-/-and-*-of-/
                   (a0 a)
                   (b0 b)
                   (a (if (< 0 b)
                          (acl2::ceiling a 1)
                        (acl2::floor a 1)))
                   (b (if (< 0 a)
                          (acl2::floor b 1)
                        (acl2::ceiling b 1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruledl not-equal-of-arg1-and-exact-when-not-inp
  (implies (not (inp value (double-rewrite x)))
           (not (equal x (exact value)))))

;;;;;;;;;;;;;;;;;;;;

(defruledl upper<=-of-upper-and-closed-0-when-not-inp-of-0
  (implies (and (not (inp 0 x))
                (not (equal x (empty)))
                (not (lower<= (closed 0) (lower x))))
           (upper<= (upper x) (closed 0)))
  :enable (inp
           lower<=
           upper<=
           lower-inp
           upper-inp))

(defruledl inp-of-/-of-*-witness-right-of-arg1-and-/-when-not-inp-of-0
  (implies (and (inp product (* x (/ y)))
                (not (inp 0 y)))
           (inp (acl2::/ (*-witness-right product x (/ y)))
                y))
  :cases ((equal y (empty)))
  :enable upper<=-of-upper-and-closed-0-when-not-inp-of-0)

(defruledl not-equal-of-*-witness-right-of-arg1-and-/-and-0-when-not-inp-of-0
  (implies (and (inp product (* x (/ y)))
                (not (inp 0 y)))
           (not (equal (*-witness-right product x (/ y)) 0)))
  :enable upper<=-of-upper-and-closed-0-when-not-inp-of-0)

;;;;;;;;;;;;;;;;;;;;

;; An element of a hull is at or above some element of one of the two
;; intervals, and at or below some element of one of them.

(defruledl not-equal-of-intersect-and-empty-when-inp-of-hull-below
  (implies (and (rationalp r)
                (inp r (hull x y))
                (equal (intersect y (interval nil (closed r))) (empty)))
           (not (equal (intersect x (interval nil (closed r))) (empty))))
  :disable inp-of-arg1-and-intersect
  :use ((:instance inp-of-arg1-and-hull-when-inp-left-and-inp-right
                   (a (arbitrary x))
                   (b (arbitrary y)))
        (:instance inp-of-arg1-and-intersect
                   (y (interval nil (closed r))))
        (:instance inp-of-arg1-and-intersect
                   (x y)
                   (y (interval nil (closed r))))
        (:instance inp-of-arg1-and-intersect
                   (r (arbitrary x))
                   (y (interval nil (closed r))))
        (:instance inp-of-arg1-and-intersect
                   (r (arbitrary y))
                   (x y)
                   (y (interval nil (closed r))))))

(defruledl not-equal-of-intersect-and-empty-when-inp-of-hull-above
  (implies (and (rationalp r)
                (inp r (hull x y))
                (equal (intersect y (interval (closed r) nil)) (empty)))
           (not (equal (intersect x (interval (closed r) nil)) (empty))))
  :disable inp-of-arg1-and-intersect
  :use ((:instance inp-of-arg1-and-hull-when-inp-left-and-inp-right
                   (a (arbitrary x))
                   (b (arbitrary y)))
        (:instance inp-of-arg1-and-intersect
                   (y (interval (closed r) nil)))
        (:instance inp-of-arg1-and-intersect
                   (x y)
                   (y (interval (closed r) nil)))
        (:instance inp-of-arg1-and-intersect
                   (r (arbitrary x))
                   (y (interval (closed r) nil)))
        (:instance inp-of-arg1-and-intersect
                   (r (arbitrary y))
                   (x y)
                   (y (interval (closed r) nil)))))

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

(define i/-below-witness-left
  ((quotient rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (not (inp 0 y))
              (inp quotient (/ x y)))
  :returns (dividend integerp :rule-classes :type-prescription)
  :parents (integral-intervals /)
  :short "An integer in the first of two integral intervals
          whose quotient by some integer in the second
          is at most a given rational."
  :long
  (xdoc::topstring-p
   "If @('quotient') is in @('(/ x y)'),
    for integral intervals @('x') and @('y') with 0 not in @('y'),
    then the result is in @('x'),
    @(tsee i/-below-witness-right) is in @('y'),
    and the quotient of the two integers is at most @('quotient').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee i/-above-witness-left).")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left quotient x (/ y)))
         (right (*-witness-right quotient x (/ y))))
    (if (< 0 right)
        (acl2::floor left 1)
      (acl2::ceiling left 1))))

(define i/-below-witness-right
  ((quotient rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (not (inp 0 y))
              (inp quotient (/ x y)))
  :returns (divisor integerp :rule-classes :type-prescription)
  :parents (integral-intervals /)
  :short "An integer in the second of two integral intervals
          by which the quotient of some integer in the first
          is at most a given rational."
  :long
  (xdoc::topstring-p
   "If @('quotient') is in @('(/ x y)'),
    for integral intervals @('x') and @('y') with 0 not in @('y'),
    then the result is in @('y'),
    and the quotient of @(tsee i/-below-witness-left) by it
    is at most @('quotient').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee i/-above-witness-right).")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left quotient x (/ y)))
         (right (acl2::/ (*-witness-right quotient x (/ y)))))
    (if (< 0 left)
        (acl2::ceiling right 1)
      (acl2::floor right 1)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable
     not-equal-of-*-witness-right-of-arg1-and-/-and-0-when-not-inp-of-0))))

(define i/-above-witness-left
  ((quotient rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (not (inp 0 y))
              (inp quotient (/ x y)))
  :returns (dividend integerp :rule-classes :type-prescription)
  :parents (integral-intervals /)
  :short "An integer in the first of two integral intervals
          whose quotient by some integer in the second
          is at least a given rational."
  :long
  (xdoc::topstring-p
   "If @('quotient') is in @('(/ x y)'),
    for integral intervals @('x') and @('y') with 0 not in @('y'),
    then the result is in @('x'),
    @(tsee i/-above-witness-right) is in @('y'),
    and the quotient of the two integers is at least @('quotient').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee i/-below-witness-left).")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left quotient x (/ y)))
         (right (*-witness-right quotient x (/ y))))
    (if (< 0 right)
        (acl2::ceiling left 1)
      (acl2::floor left 1))))

(define i/-above-witness-right
  ((quotient rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (not (inp 0 y))
              (inp quotient (/ x y)))
  :returns (divisor integerp :rule-classes :type-prescription)
  :parents (integral-intervals /)
  :short "An integer in the second of two integral intervals
          by which the quotient of some integer in the first
          is at least a given rational."
  :long
  (xdoc::topstring-p
   "If @('quotient') is in @('(/ x y)'),
    for integral intervals @('x') and @('y') with 0 not in @('y'),
    then the result is in @('y'),
    and the quotient of @(tsee i/-above-witness-left) by it
    is at least @('quotient').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee i/-below-witness-right).")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left quotient x (/ y)))
         (right (acl2::/ (*-witness-right quotient x (/ y)))))
    (if (< 0 left)
        (acl2::floor right 1)
      (acl2::ceiling right 1)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable
     not-equal-of-*-witness-right-of-arg1-and-/-and-0-when-not-inp-of-0))))

;;;;;;;;;;;;;;;;;;;;

(defrule i/-below-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv quotient0 quotient1)
           (equal (i/-below-witness-left quotient0 x y)
                  (i/-below-witness-left quotient1 x y)))
  :rule-classes :congruence
  :enable i/-below-witness-left)

(defrule i/-below-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i/-below-witness-left quotient x0 y)
                  (i/-below-witness-left quotient x1 y)))
  :rule-classes :congruence
  :enable i/-below-witness-left)

(defrule i/-below-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i/-below-witness-left quotient x y0)
                  (i/-below-witness-left quotient x y1)))
  :rule-classes :congruence
  :enable i/-below-witness-left)

(defrule i/-below-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv quotient0 quotient1)
           (equal (i/-below-witness-right quotient0 x y)
                  (i/-below-witness-right quotient1 x y)))
  :rule-classes :congruence
  :enable i/-below-witness-right)

(defrule i/-below-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i/-below-witness-right quotient x0 y)
                  (i/-below-witness-right quotient x1 y)))
  :rule-classes :congruence
  :enable i/-below-witness-right)

(defrule i/-below-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i/-below-witness-right quotient x y0)
                  (i/-below-witness-right quotient x y1)))
  :rule-classes :congruence
  :enable i/-below-witness-right)

(defrule i/-above-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv quotient0 quotient1)
           (equal (i/-above-witness-left quotient0 x y)
                  (i/-above-witness-left quotient1 x y)))
  :rule-classes :congruence
  :enable i/-above-witness-left)

(defrule i/-above-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i/-above-witness-left quotient x0 y)
                  (i/-above-witness-left quotient x1 y)))
  :rule-classes :congruence
  :enable i/-above-witness-left)

(defrule i/-above-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i/-above-witness-left quotient x y0)
                  (i/-above-witness-left quotient x y1)))
  :rule-classes :congruence
  :enable i/-above-witness-left)

(defrule i/-above-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv quotient0 quotient1)
           (equal (i/-above-witness-right quotient0 x y)
                  (i/-above-witness-right quotient1 x y)))
  :rule-classes :congruence
  :enable i/-above-witness-right)

(defrule i/-above-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i/-above-witness-right quotient x0 y)
                  (i/-above-witness-right quotient x1 y)))
  :rule-classes :congruence
  :enable i/-above-witness-right)

(defrule i/-above-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i/-above-witness-right quotient x y0)
                  (i/-above-witness-right quotient x y1)))
  :rule-classes :congruence
  :enable i/-above-witness-right)

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-i/-below-witness-left
  (implies (inp quotient (* (tighten x) (/ (tighten y))))
           (inp (i/-below-witness-left quotient x y) x))
  :enable (i/-below-witness-left
           inp-of-floor-when-inp-of-arg1-and-tighten
           inp-of-ceiling-when-inp-of-arg1-and-tighten))

(defrule inp-of-i/-below-witness-right
  (implies (and (inp quotient (* (tighten x) (/ (tighten y))))
                (not (inp 0 y)))
           (inp (i/-below-witness-right quotient x y) y))
  :enable (i/-below-witness-right
           inp-of-/-of-*-witness-right-of-arg1-and-/-when-not-inp-of-0
           inp-of-floor-when-inp-of-arg1-and-tighten
           inp-of-ceiling-when-inp-of-arg1-and-tighten))

(defrule inp-of-i/-above-witness-left
  (implies (inp quotient (* (tighten x) (/ (tighten y))))
           (inp (i/-above-witness-left quotient x y) x))
  :enable (i/-above-witness-left
           inp-of-floor-when-inp-of-arg1-and-tighten
           inp-of-ceiling-when-inp-of-arg1-and-tighten))

(defrule inp-of-i/-above-witness-right
  (implies (and (inp quotient (* (tighten x) (/ (tighten y))))
                (not (inp 0 y)))
           (inp (i/-above-witness-right quotient x y) y))
  :enable (i/-above-witness-right
           inp-of-/-of-*-witness-right-of-arg1-and-/-when-not-inp-of-0
           inp-of-floor-when-inp-of-arg1-and-tighten
           inp-of-ceiling-when-inp-of-arg1-and-tighten))

(defrule <=-of-*-of-i/-below-witnesses
  (implies (and (inp quotient (* (tighten x) (/ (tighten y))))
                (not (inp 0 y)))
           (<= (acl2::* (i/-below-witness-left quotient x y)
                        (acl2::/ (i/-below-witness-right quotient x y)))
               (rfix quotient)))
  :rule-classes :linear
  :enable (i/-below-witness-left
           i/-below-witness-right
           inp-of-/-of-*-witness-right-of-arg1-and-/-when-not-inp-of-0
           not-equal-of-*-witness-right-of-arg1-and-/-and-0-when-not-inp-of-0)
  :disable acl2::equal-of-0-and-floor-gen
  :use ((:instance <=-of-*-of-/-of-floor-or-ceiling-and-*-of-/
                   (a (*-witness-left quotient (tighten x) (/ (tighten y))))
                   (b (acl2::/ (*-witness-right quotient
                                                (tighten x)
                                                (/ (tighten y))))))
        (:instance inp-of-floor-when-inp-of-arg1-and-tighten
                   (r (acl2::/ (*-witness-right quotient
                                                (tighten x)
                                                (/ (tighten y)))))
                   (interval y))
        (:instance inp-of-ceiling-when-inp-of-arg1-and-tighten
                   (r (acl2::/ (*-witness-right quotient
                                                (tighten x)
                                                (/ (tighten y)))))
                   (interval y))))

(defrule <=-of-arg1-and-*-of-i/-above-witnesses
  (implies (and (inp quotient (* (tighten x) (/ (tighten y))))
                (not (inp 0 y)))
           (<= (rfix quotient)
               (acl2::* (i/-above-witness-left quotient x y)
                        (acl2::/ (i/-above-witness-right quotient x y)))))
  :rule-classes :linear
  :enable (i/-above-witness-left
           i/-above-witness-right
           inp-of-/-of-*-witness-right-of-arg1-and-/-when-not-inp-of-0
           not-equal-of-*-witness-right-of-arg1-and-/-and-0-when-not-inp-of-0)
  :disable acl2::equal-of-0-and-floor-gen
  :use ((:instance <=-of-*-of-/-and-*-of-/-of-ceiling-or-floor
                   (a (*-witness-left quotient (tighten x) (/ (tighten y))))
                   (b (acl2::/ (*-witness-right quotient
                                                (tighten x)
                                                (/ (tighten y))))))
        (:instance inp-of-floor-when-inp-of-arg1-and-tighten
                   (r (acl2::/ (*-witness-right quotient
                                                (tighten x)
                                                (/ (tighten y)))))
                   (interval y))
        (:instance inp-of-ceiling-when-inp-of-arg1-and-tighten
                   (r (acl2::/ (*-witness-right quotient
                                                (tighten x)
                                                (/ (tighten y)))))
                   (interval y))))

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
     No smaller interval contains all these quotients
     (see @(tsee ifloor-below-witness-left)
     and @(tsee ifloor-above-witness-left)).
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ifloor-below-witness-left
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (ifloor x y)))
  :returns (dividend integerp :rule-classes :type-prescription)
  :parents (ifloor)
  :short "An integer in the first of two integral intervals
          whose floored quotient by some nonzero integer in the second
          is at most a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(ifloor x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('x'),
    @(tsee ifloor-below-witness-right) is in @('y') and is not 0,
    and the floor of the quotient of the two integers is at most @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee ifloor-above-witness-left).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval nil (closed i)))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (floor (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (floor (/ x y)) quotients))))
    (i/-below-witness-left (floor-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

(define ifloor-below-witness-right
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (ifloor x y)))
  :returns (divisor integerp :rule-classes :type-prescription)
  :parents (ifloor)
  :short "A nonzero integer in the second of two integral intervals
          by which the floored quotient of some integer in the first
          is at most a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(ifloor x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('y') and is not 0,
    and the floor of the quotient
    of @(tsee ifloor-below-witness-left) by it
    is at most @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee ifloor-above-witness-right).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval nil (closed i)))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (floor (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (floor (/ x y)) quotients))))
    (i/-below-witness-right (floor-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

(define ifloor-above-witness-left
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (ifloor x y)))
  :returns (dividend integerp :rule-classes :type-prescription)
  :parents (ifloor)
  :short "An integer in the first of two integral intervals
          whose floored quotient by some nonzero integer in the second
          is at least a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(ifloor x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('x'),
    @(tsee ifloor-above-witness-right) is in @('y') and is not 0,
    and the floor of the quotient of the two integers is at least @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee ifloor-below-witness-left).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval (closed i) nil))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (floor (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (floor (/ x y)) quotients))))
    (i/-above-witness-left (floor-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

(define ifloor-above-witness-right
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (ifloor x y)))
  :returns (divisor integerp :rule-classes :type-prescription)
  :parents (ifloor)
  :short "A nonzero integer in the second of two integral intervals
          by which the floored quotient of some integer in the first
          is at least a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(ifloor x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('y') and is not 0,
    and the floor of the quotient
    of @(tsee ifloor-above-witness-left) by it
    is at least @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee ifloor-below-witness-right).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval (closed i) nil))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (floor (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (floor (/ x y)) quotients))))
    (i/-above-witness-right (floor-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

;;;;;;;;;;;;;;;;;;;;

;; The divisors that the witnesses draw from, and a rational quotient by one of
;; them whose floor is in a given interval of quotients.

(local
 (defund ifloor-divisors (quotients x y)
   (let* ((x (tighten x))
          (y (tighten y))
          (positive (intersect y (interval (closed 1) nil))))
     (if (emptyp (intersect (floor (/ x positive)) quotients))
         (intersect y (interval nil (closed -1)))
       positive))))

(local
 (defund ifloor-quotient (quotients x y)
   (let* ((x (tighten x))
          (y (ifloor-divisors quotients x y)))
     (floor-witness (iarbitrary (intersect (floor (/ x y)) quotients))
                    (/ x y)))))

(defrulel ifloor-divisors-when-equiv-of-arg1-congruence
  (implies (equiv quotients0 quotients1)
           (equal (ifloor-divisors quotients0 x y)
                  (ifloor-divisors quotients1 x y)))
  :rule-classes :congruence
  :enable ifloor-divisors)

(defrulel ifloor-divisors-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (ifloor-divisors quotients x0 y)
                  (ifloor-divisors quotients x1 y)))
  :rule-classes :congruence
  :enable ifloor-divisors)

(defrulel ifloor-divisors-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (ifloor-divisors quotients x y0)
                  (ifloor-divisors quotients x y1)))
  :rule-classes :congruence
  :enable ifloor-divisors)

(defrulel integralp-of-ifloor-divisors
  (integralp (ifloor-divisors quotients x y))
  :enable ifloor-divisors)

(defrulel inp-of-0-and-ifloor-divisors
  (not (inp 0 (ifloor-divisors quotients x y)))
  :enable ifloor-divisors)

(defrulel inp-when-inp-of-ifloor-divisors
  (implies (and (inp i (ifloor-divisors quotients x y))
                (integerp i))
           (inp i y))
  :rule-classes nil
  :enable ifloor-divisors)

(defrulel ifloor-quotient-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (ifloor-quotient quotients x0 y)
                  (ifloor-quotient quotients x1 y)))
  :rule-classes :congruence
  :enable ifloor-quotient)

(defrulel ifloor-quotient-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (ifloor-quotient quotients x y0)
                  (ifloor-quotient quotients x y1)))
  :rule-classes :congruence
  :enable ifloor-quotient)

(defrulel inp-of-ifloor-quotient
  (implies (and (integralp quotients)
                (not (equal (intersect
                             (floor (/ (tighten x)
                                       (ifloor-divisors quotients x y)))
                             quotients)
                            (empty))))
           (inp (ifloor-quotient quotients x y)
                (* (tighten x) (/ (ifloor-divisors quotients x y)))))
  :enable ifloor-quotient)

(defrulel inp-of-floor-of-ifloor-quotient
  (implies (and (integralp quotients)
                (not (equal (intersect
                             (floor (/ (tighten x)
                                       (ifloor-divisors quotients x y)))
                             quotients)
                            (empty))))
           (inp (acl2::floor (ifloor-quotient quotients x y) 1)
                quotients))
  :enable ifloor-quotient)

(defruledl not-equal-of-intersect-and-empty-when-inp-of-ifloor-below
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (not (equal (intersect
                        (floor
                         (/ (tighten x)
                            (ifloor-divisors (interval nil (closed i))
                                             x
                                             y)))
                        (interval nil (closed i)))
                       (empty))))
  :enable (ifloor
           ifloor-divisors)
  :use (:instance not-equal-of-intersect-and-empty-when-inp-of-hull-below
                  (r i)
                  (x (floor (/ (tighten x)
                               (intersect (tighten y)
                                          (interval nil (closed -1))))))
                  (y (floor (/ (tighten x)
                               (intersect (tighten y)
                                          (interval (closed 1) nil)))))))

(defruledl not-equal-of-intersect-and-empty-when-inp-of-ifloor-above
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (not (equal (intersect
                        (floor
                         (/ (tighten x)
                            (ifloor-divisors (interval (closed i) nil)
                                             x
                                             y)))
                        (interval (closed i) nil))
                       (empty))))
  :enable (ifloor
           ifloor-divisors)
  :use (:instance not-equal-of-intersect-and-empty-when-inp-of-hull-above
                  (r i)
                  (x (floor (/ (tighten x)
                               (intersect (tighten y)
                                          (interval nil (closed -1))))))
                  (y (floor (/ (tighten x)
                               (intersect (tighten y)
                                          (interval (closed 1) nil)))))))

;;;;;;;;;;;;;;;;;;;;

(defrule ifloor-below-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (ifloor-below-witness-left i0 x y)
                  (ifloor-below-witness-left i1 x y)))
  :rule-classes :congruence
  :enable ifloor-below-witness-left)

(defrule ifloor-below-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (ifloor-below-witness-left i x0 y)
                  (ifloor-below-witness-left i x1 y)))
  :rule-classes :congruence
  :enable ifloor-below-witness-left)

(defrule ifloor-below-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (ifloor-below-witness-left i x y0)
                  (ifloor-below-witness-left i x y1)))
  :rule-classes :congruence
  :enable ifloor-below-witness-left)

(defrule ifloor-below-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (ifloor-below-witness-right i0 x y)
                  (ifloor-below-witness-right i1 x y)))
  :rule-classes :congruence
  :enable ifloor-below-witness-right)

(defrule ifloor-below-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (ifloor-below-witness-right i x0 y)
                  (ifloor-below-witness-right i x1 y)))
  :rule-classes :congruence
  :enable ifloor-below-witness-right)

(defrule ifloor-below-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (ifloor-below-witness-right i x y0)
                  (ifloor-below-witness-right i x y1)))
  :rule-classes :congruence
  :enable ifloor-below-witness-right)

(defrule ifloor-above-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (ifloor-above-witness-left i0 x y)
                  (ifloor-above-witness-left i1 x y)))
  :rule-classes :congruence
  :enable ifloor-above-witness-left)

(defrule ifloor-above-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (ifloor-above-witness-left i x0 y)
                  (ifloor-above-witness-left i x1 y)))
  :rule-classes :congruence
  :enable ifloor-above-witness-left)

(defrule ifloor-above-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (ifloor-above-witness-left i x y0)
                  (ifloor-above-witness-left i x y1)))
  :rule-classes :congruence
  :enable ifloor-above-witness-left)

(defrule ifloor-above-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (ifloor-above-witness-right i0 x y)
                  (ifloor-above-witness-right i1 x y)))
  :rule-classes :congruence
  :enable ifloor-above-witness-right)

(defrule ifloor-above-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (ifloor-above-witness-right i x0 y)
                  (ifloor-above-witness-right i x1 y)))
  :rule-classes :congruence
  :enable ifloor-above-witness-right)

(defrule ifloor-above-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (ifloor-above-witness-right i x y0)
                  (ifloor-above-witness-right i x y1)))
  :rule-classes :congruence
  :enable ifloor-above-witness-right)

;;;;;;;;;;;;;;;;;;;;

(defruledl ifloor-below-witness-left-becomes-i/-below-witness-left
  (equal (ifloor-below-witness-left i x y)
         (let ((quotients (interval nil (closed (rfix i)))))
           (i/-below-witness-left (ifloor-quotient quotients x y)
                                  x
                                  (ifloor-divisors quotients x y))))
  :enable (ifloor-below-witness-left
           ifloor-quotient
           ifloor-divisors))

(defruledl ifloor-below-witness-right-becomes-i/-below-witness-right
  (equal (ifloor-below-witness-right i x y)
         (let ((quotients (interval nil (closed (rfix i)))))
           (i/-below-witness-right (ifloor-quotient quotients x y)
                                   x
                                   (ifloor-divisors quotients x y))))
  :enable (ifloor-below-witness-right
           ifloor-quotient
           ifloor-divisors))

(defruledl ifloor-above-witness-left-becomes-i/-above-witness-left
  (equal (ifloor-above-witness-left i x y)
         (let ((quotients (interval (closed (rfix i)) nil)))
           (i/-above-witness-left (ifloor-quotient quotients x y)
                                  x
                                  (ifloor-divisors quotients x y))))
  :enable (ifloor-above-witness-left
           ifloor-quotient
           ifloor-divisors))

(defruledl ifloor-above-witness-right-becomes-i/-above-witness-right
  (equal (ifloor-above-witness-right i x y)
         (let ((quotients (interval (closed (rfix i)) nil)))
           (i/-above-witness-right (ifloor-quotient quotients x y)
                                   x
                                   (ifloor-divisors quotients x y))))
  :enable (ifloor-above-witness-right
           ifloor-quotient
           ifloor-divisors))

(defrule inp-of-ifloor-below-witness-left
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (inp (ifloor-below-witness-left i x y) x))
  :enable ifloor-below-witness-left-becomes-i/-below-witness-left
  :use not-equal-of-intersect-and-empty-when-inp-of-ifloor-below)

(defrule inp-of-ifloor-below-witness-right
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (inp (ifloor-below-witness-right i x y) y))
  :enable ifloor-below-witness-right-becomes-i/-below-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-below
        (:instance inp-when-inp-of-ifloor-divisors
                   (i (ifloor-below-witness-right i x y))
                   (quotients (interval nil (closed i))))))

(defrule not-equal-of-ifloor-below-witness-right-and-0
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (not (equal (ifloor-below-witness-right i x y) 0)))
  :enable ifloor-below-witness-right-becomes-i/-below-witness-right
  :disable inp-of-i/-below-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-below
        (:instance inp-of-i/-below-witness-right
                   (quotient
                    (ifloor-quotient (interval nil (closed i)) x y))
                   (y (ifloor-divisors (interval nil (closed i)) x y)))))

(defrule inp-of-ifloor-above-witness-left
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (inp (ifloor-above-witness-left i x y) x))
  :enable ifloor-above-witness-left-becomes-i/-above-witness-left
  :use not-equal-of-intersect-and-empty-when-inp-of-ifloor-above)

(defrule inp-of-ifloor-above-witness-right
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (inp (ifloor-above-witness-right i x y) y))
  :enable ifloor-above-witness-right-becomes-i/-above-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-above
        (:instance inp-when-inp-of-ifloor-divisors
                   (i (ifloor-above-witness-right i x y))
                   (quotients (interval (closed i) nil)))))

(defrule not-equal-of-ifloor-above-witness-right-and-0
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (not (equal (ifloor-above-witness-right i x y) 0)))
  :enable ifloor-above-witness-right-becomes-i/-above-witness-right
  :disable inp-of-i/-above-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-above
        (:instance inp-of-i/-above-witness-right
                   (quotient
                    (ifloor-quotient (interval (closed i) nil) x y))
                   (y (ifloor-divisors (interval (closed i) nil) x y)))))

(defrule <=-of-floor-of-ifloor-below-witnesses
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (<= (acl2::floor (ifloor-below-witness-left i x y)
                            (ifloor-below-witness-right i x y))
               i))
  :rule-classes :linear
  :enable (ifloor-below-witness-left-becomes-i/-below-witness-left
           ifloor-below-witness-right-becomes-i/-below-witness-right)
  :disable (inp-of-floor-of-ifloor-quotient
            not-equal-of-ifloor-below-witness-right-and-0
            acl2::floor-weak-monotone)
  :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-below
        not-equal-of-ifloor-below-witness-right-and-0
        (:instance inp-of-floor-of-ifloor-quotient
                   (quotients (interval nil (closed i))))
        (:instance acl2::floor-weak-monotone
                   (i1 (acl2::*
                        (ifloor-below-witness-left i x y)
                        (acl2::/ (ifloor-below-witness-right i x y))))
                   (i2 (ifloor-quotient (interval nil (closed i)) x y))
                   (j 1))))

(defrule <=-of-arg1-and-floor-of-ifloor-above-witnesses
  (implies (and (integerp i)
                (inp i (ifloor x y)))
           (<= i
               (acl2::floor (ifloor-above-witness-left i x y)
                            (ifloor-above-witness-right i x y))))
  :rule-classes :linear
  :enable (ifloor-above-witness-left-becomes-i/-above-witness-left
           ifloor-above-witness-right-becomes-i/-above-witness-right)
  :disable (inp-of-floor-of-ifloor-quotient
            not-equal-of-ifloor-above-witness-right-and-0
            acl2::floor-weak-monotone)
  :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-above
        not-equal-of-ifloor-above-witness-right-and-0
        (:instance inp-of-floor-of-ifloor-quotient
                   (quotients (interval (closed i) nil)))
        (:instance acl2::floor-weak-monotone
                   (i1 (ifloor-quotient (interval (closed i) nil) x y))
                   (i2 (acl2::*
                        (ifloor-above-witness-left i x y)
                        (acl2::/ (ifloor-above-witness-right i x y))))
                   (j 1))))

;;;;;;;;;;;;;;;;;;;;

(verify-guards ifloor-below-witness-left
  :hints (("Goal"
           :in-theory (e/d (ifloor-divisors)
                           (inp-of-ifloor-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-below
                 (:instance inp-of-ifloor-quotient
                            (quotients (interval nil (closed i))))))))

(verify-guards ifloor-below-witness-right
  :hints (("Goal"
           :in-theory (e/d (ifloor-divisors)
                           (inp-of-ifloor-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-below
                 (:instance inp-of-ifloor-quotient
                            (quotients (interval nil (closed i))))))))

(verify-guards ifloor-above-witness-left
  :hints (("Goal"
           :in-theory (e/d (ifloor-divisors)
                           (inp-of-ifloor-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-above
                 (:instance inp-of-ifloor-quotient
                            (quotients (interval (closed i) nil)))))))

(verify-guards ifloor-above-witness-right
  :hints (("Goal"
           :in-theory (e/d (ifloor-divisors)
                           (inp-of-ifloor-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-ifloor-above
                 (:instance inp-of-ifloor-quotient
                            (quotients (interval (closed i) nil)))))))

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
     No smaller interval contains all these quotients
     (see @(tsee itruncate-below-witness-left)
     and @(tsee itruncate-above-witness-left)).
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define itruncate-below-witness-left
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (itruncate x y)))
  :returns (dividend integerp :rule-classes :type-prescription)
  :parents (itruncate)
  :short "An integer in the first of two integral intervals
          whose truncated quotient by some nonzero integer in the second
          is at most a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(itruncate x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('x'),
    @(tsee itruncate-below-witness-right) is in @('y') and is not 0,
    and the truncation of the quotient of the two integers is at most @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee itruncate-above-witness-left).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval nil (closed i)))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (truncate (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (truncate (/ x y)) quotients))))
    (i/-below-witness-left (truncate-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

(define itruncate-below-witness-right
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (itruncate x y)))
  :returns (divisor integerp :rule-classes :type-prescription)
  :parents (itruncate)
  :short "A nonzero integer in the second of two integral intervals
          by which the truncated quotient of some integer in the first
          is at most a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(itruncate x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('y') and is not 0,
    and the truncation of the quotient
    of @(tsee itruncate-below-witness-left) by it
    is at most @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee itruncate-above-witness-right).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval nil (closed i)))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (truncate (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (truncate (/ x y)) quotients))))
    (i/-below-witness-right (truncate-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

(define itruncate-above-witness-left
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (itruncate x y)))
  :returns (dividend integerp :rule-classes :type-prescription)
  :parents (itruncate)
  :short "An integer in the first of two integral intervals
          whose truncated quotient by some nonzero integer in the second
          is at least a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(itruncate x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('x'),
    @(tsee itruncate-above-witness-right) is in @('y') and is not 0,
    and the truncation of the quotient of the two integers is at least @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee itruncate-below-witness-left).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval (closed i) nil))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (truncate (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (truncate (/ x y)) quotients))))
    (i/-above-witness-left (truncate-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

(define itruncate-above-witness-right
  ((i integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp i (itruncate x y)))
  :returns (divisor integerp :rule-classes :type-prescription)
  :parents (itruncate)
  :short "A nonzero integer in the second of two integral intervals
          by which the truncated quotient of some integer in the first
          is at least a given integer."
  :long
  (xdoc::topstring-p
   "If the integer @('i') is in @('(itruncate x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('y') and is not 0,
    and the truncation of the quotient
    of @(tsee itruncate-above-witness-left) by it
    is at least @('i').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee itruncate-below-witness-right).")
  (let* ((i (mbe :logic (rfix i) :exec i))
         (x (integral-fix x))
         (y (integral-fix y))
         (quotients (interval (closed i) nil))
         (positive (intersect y (interval (closed 1) nil)))
         (y (if (emptyp (intersect (truncate (/ x positive)) quotients))
                (intersect y (interval nil (closed -1)))
              positive))
         (quotient (iarbitrary (intersect (truncate (/ x y)) quotients))))
    (i/-above-witness-right (truncate-witness quotient (/ x y)) x y))
  ;; Verified below
  :verify-guards nil)

;;;;;;;;;;;;;;;;;;;;

;; The divisors that the witnesses draw from, and a rational quotient by one of
;; them whose truncation is in a given interval of quotients.

(local
 (defund itruncate-divisors (quotients x y)
   (let* ((x (tighten x))
          (y (tighten y))
          (positive (intersect y (interval (closed 1) nil))))
     (if (emptyp (intersect (truncate (/ x positive)) quotients))
         (intersect y (interval nil (closed -1)))
       positive))))

(local
 (defund itruncate-quotient (quotients x y)
   (let* ((x (tighten x))
          (y (itruncate-divisors quotients x y)))
     (truncate-witness (iarbitrary (intersect (truncate (/ x y)) quotients))
                       (/ x y)))))

(defrulel itruncate-divisors-when-equiv-of-arg1-congruence
  (implies (equiv quotients0 quotients1)
           (equal (itruncate-divisors quotients0 x y)
                  (itruncate-divisors quotients1 x y)))
  :rule-classes :congruence
  :enable itruncate-divisors)

(defrulel itruncate-divisors-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (itruncate-divisors quotients x0 y)
                  (itruncate-divisors quotients x1 y)))
  :rule-classes :congruence
  :enable itruncate-divisors)

(defrulel itruncate-divisors-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (itruncate-divisors quotients x y0)
                  (itruncate-divisors quotients x y1)))
  :rule-classes :congruence
  :enable itruncate-divisors)

(defrulel integralp-of-itruncate-divisors
  (integralp (itruncate-divisors quotients x y))
  :enable itruncate-divisors)

(defrulel inp-of-0-and-itruncate-divisors
  (not (inp 0 (itruncate-divisors quotients x y)))
  :enable itruncate-divisors)

(defrulel inp-when-inp-of-itruncate-divisors
  (implies (and (inp i (itruncate-divisors quotients x y))
                (integerp i))
           (inp i y))
  :rule-classes nil
  :enable itruncate-divisors)

(defrulel itruncate-quotient-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (itruncate-quotient quotients x0 y)
                  (itruncate-quotient quotients x1 y)))
  :rule-classes :congruence
  :enable itruncate-quotient)

(defrulel itruncate-quotient-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (itruncate-quotient quotients x y0)
                  (itruncate-quotient quotients x y1)))
  :rule-classes :congruence
  :enable itruncate-quotient)

(defrulel inp-of-itruncate-quotient
  (implies (and (integralp quotients)
                (not (equal (intersect
                             (truncate (/ (tighten x)
                                          (itruncate-divisors quotients x y)))
                             quotients)
                            (empty))))
           (inp (itruncate-quotient quotients x y)
                (* (tighten x) (/ (itruncate-divisors quotients x y)))))
  :enable itruncate-quotient)

(defrulel inp-of-truncate-of-itruncate-quotient
  (implies (and (integralp quotients)
                (not (equal (intersect
                             (truncate (/ (tighten x)
                                          (itruncate-divisors quotients x y)))
                             quotients)
                            (empty))))
           (inp (acl2::truncate (itruncate-quotient quotients x y) 1)
                quotients))
  :enable itruncate-quotient)

(defruledl not-equal-of-intersect-and-empty-when-inp-of-itruncate-below
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (not (equal (intersect
                        (truncate
                         (/ (tighten x)
                            (itruncate-divisors (interval nil (closed i))
                                                x
                                                y)))
                        (interval nil (closed i)))
                       (empty))))
  :enable (itruncate
           itruncate-divisors)
  :use (:instance not-equal-of-intersect-and-empty-when-inp-of-hull-below
                  (r i)
                  (x (truncate (/ (tighten x)
                                  (intersect (tighten y)
                                             (interval nil (closed -1))))))
                  (y (truncate (/ (tighten x)
                                  (intersect (tighten y)
                                             (interval (closed 1) nil)))))))

(defruledl not-equal-of-intersect-and-empty-when-inp-of-itruncate-above
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (not (equal (intersect
                        (truncate
                         (/ (tighten x)
                            (itruncate-divisors (interval (closed i) nil)
                                                x
                                                y)))
                        (interval (closed i) nil))
                       (empty))))
  :enable (itruncate
           itruncate-divisors)
  :use (:instance not-equal-of-intersect-and-empty-when-inp-of-hull-above
                  (r i)
                  (x (truncate (/ (tighten x)
                                  (intersect (tighten y)
                                             (interval nil (closed -1))))))
                  (y (truncate (/ (tighten x)
                                  (intersect (tighten y)
                                             (interval (closed 1) nil)))))))

;;;;;;;;;;;;;;;;;;;;

(defrule itruncate-below-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (itruncate-below-witness-left i0 x y)
                  (itruncate-below-witness-left i1 x y)))
  :rule-classes :congruence
  :enable itruncate-below-witness-left)

(defrule itruncate-below-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (itruncate-below-witness-left i x0 y)
                  (itruncate-below-witness-left i x1 y)))
  :rule-classes :congruence
  :enable itruncate-below-witness-left)

(defrule itruncate-below-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (itruncate-below-witness-left i x y0)
                  (itruncate-below-witness-left i x y1)))
  :rule-classes :congruence
  :enable itruncate-below-witness-left)

(defrule itruncate-below-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (itruncate-below-witness-right i0 x y)
                  (itruncate-below-witness-right i1 x y)))
  :rule-classes :congruence
  :enable itruncate-below-witness-right)

(defrule itruncate-below-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (itruncate-below-witness-right i x0 y)
                  (itruncate-below-witness-right i x1 y)))
  :rule-classes :congruence
  :enable itruncate-below-witness-right)

(defrule itruncate-below-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (itruncate-below-witness-right i x y0)
                  (itruncate-below-witness-right i x y1)))
  :rule-classes :congruence
  :enable itruncate-below-witness-right)

(defrule itruncate-above-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (itruncate-above-witness-left i0 x y)
                  (itruncate-above-witness-left i1 x y)))
  :rule-classes :congruence
  :enable itruncate-above-witness-left)

(defrule itruncate-above-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (itruncate-above-witness-left i x0 y)
                  (itruncate-above-witness-left i x1 y)))
  :rule-classes :congruence
  :enable itruncate-above-witness-left)

(defrule itruncate-above-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (itruncate-above-witness-left i x y0)
                  (itruncate-above-witness-left i x y1)))
  :rule-classes :congruence
  :enable itruncate-above-witness-left)

(defrule itruncate-above-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv i0 i1)
           (equal (itruncate-above-witness-right i0 x y)
                  (itruncate-above-witness-right i1 x y)))
  :rule-classes :congruence
  :enable itruncate-above-witness-right)

(defrule itruncate-above-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (itruncate-above-witness-right i x0 y)
                  (itruncate-above-witness-right i x1 y)))
  :rule-classes :congruence
  :enable itruncate-above-witness-right)

(defrule itruncate-above-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (itruncate-above-witness-right i x y0)
                  (itruncate-above-witness-right i x y1)))
  :rule-classes :congruence
  :enable itruncate-above-witness-right)

;;;;;;;;;;;;;;;;;;;;

(defruledl itruncate-below-witness-left-becomes-i/-below-witness-left
  (equal (itruncate-below-witness-left i x y)
         (let ((quotients (interval nil (closed (rfix i)))))
           (i/-below-witness-left (itruncate-quotient quotients x y)
                                  x
                                  (itruncate-divisors quotients x y))))
  :enable (itruncate-below-witness-left
           itruncate-quotient
           itruncate-divisors))

(defruledl itruncate-below-witness-right-becomes-i/-below-witness-right
  (equal (itruncate-below-witness-right i x y)
         (let ((quotients (interval nil (closed (rfix i)))))
           (i/-below-witness-right (itruncate-quotient quotients x y)
                                   x
                                   (itruncate-divisors quotients x y))))
  :enable (itruncate-below-witness-right
           itruncate-quotient
           itruncate-divisors))

(defruledl itruncate-above-witness-left-becomes-i/-above-witness-left
  (equal (itruncate-above-witness-left i x y)
         (let ((quotients (interval (closed (rfix i)) nil)))
           (i/-above-witness-left (itruncate-quotient quotients x y)
                                  x
                                  (itruncate-divisors quotients x y))))
  :enable (itruncate-above-witness-left
           itruncate-quotient
           itruncate-divisors))

(defruledl itruncate-above-witness-right-becomes-i/-above-witness-right
  (equal (itruncate-above-witness-right i x y)
         (let ((quotients (interval (closed (rfix i)) nil)))
           (i/-above-witness-right (itruncate-quotient quotients x y)
                                   x
                                   (itruncate-divisors quotients x y))))
  :enable (itruncate-above-witness-right
           itruncate-quotient
           itruncate-divisors))

(defrule inp-of-itruncate-below-witness-left
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (inp (itruncate-below-witness-left i x y) x))
  :enable itruncate-below-witness-left-becomes-i/-below-witness-left
  :use not-equal-of-intersect-and-empty-when-inp-of-itruncate-below)

(defrule inp-of-itruncate-below-witness-right
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (inp (itruncate-below-witness-right i x y) y))
  :enable itruncate-below-witness-right-becomes-i/-below-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-below
        (:instance inp-when-inp-of-itruncate-divisors
                   (i (itruncate-below-witness-right i x y))
                   (quotients (interval nil (closed i))))))

(defrule not-equal-of-itruncate-below-witness-right-and-0
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (not (equal (itruncate-below-witness-right i x y) 0)))
  :enable itruncate-below-witness-right-becomes-i/-below-witness-right
  :disable inp-of-i/-below-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-below
        (:instance inp-of-i/-below-witness-right
                   (quotient
                    (itruncate-quotient (interval nil (closed i)) x y))
                   (y (itruncate-divisors (interval nil (closed i)) x y)))))

(defrule inp-of-itruncate-above-witness-left
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (inp (itruncate-above-witness-left i x y) x))
  :enable itruncate-above-witness-left-becomes-i/-above-witness-left
  :use not-equal-of-intersect-and-empty-when-inp-of-itruncate-above)

(defrule inp-of-itruncate-above-witness-right
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (inp (itruncate-above-witness-right i x y) y))
  :enable itruncate-above-witness-right-becomes-i/-above-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-above
        (:instance inp-when-inp-of-itruncate-divisors
                   (i (itruncate-above-witness-right i x y))
                   (quotients (interval (closed i) nil)))))

(defrule not-equal-of-itruncate-above-witness-right-and-0
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (not (equal (itruncate-above-witness-right i x y) 0)))
  :enable itruncate-above-witness-right-becomes-i/-above-witness-right
  :disable inp-of-i/-above-witness-right
  :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-above
        (:instance inp-of-i/-above-witness-right
                   (quotient
                    (itruncate-quotient (interval (closed i) nil) x y))
                   (y (itruncate-divisors (interval (closed i) nil) x y)))))

(defrule <=-of-truncate-of-itruncate-below-witnesses
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (<= (acl2::truncate (itruncate-below-witness-left i x y)
                               (itruncate-below-witness-right i x y))
               i))
  :rule-classes :linear
  :enable (itruncate-below-witness-left-becomes-i/-below-witness-left
           itruncate-below-witness-right-becomes-i/-below-witness-right)
  :disable (inp-of-truncate-of-itruncate-quotient
            not-equal-of-itruncate-below-witness-right-and-0
            acl2::<-of-*-of-/-arg1
            acl2::<-of-*-of-/-arg1-alt
            acl2::<-of-*-of-/-arg2
            acl2::<-of-*-of-/-arg2-alt)
  :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-below
        not-equal-of-itruncate-below-witness-right-and-0
        (:instance inp-of-truncate-of-itruncate-quotient
                   (quotients (interval nil (closed i))))
        (:instance truncate-weak-monotone
                   (i1 (acl2::*
                        (itruncate-below-witness-left i x y)
                        (acl2::/ (itruncate-below-witness-right i x y))))
                   (i2 (itruncate-quotient (interval nil (closed i)) x y)))))

(defrule <=-of-arg1-and-truncate-of-itruncate-above-witnesses
  (implies (and (integerp i)
                (inp i (itruncate x y)))
           (<= i
               (acl2::truncate (itruncate-above-witness-left i x y)
                               (itruncate-above-witness-right i x y))))
  :rule-classes :linear
  :enable (itruncate-above-witness-left-becomes-i/-above-witness-left
           itruncate-above-witness-right-becomes-i/-above-witness-right)
  :disable (inp-of-truncate-of-itruncate-quotient
            not-equal-of-itruncate-above-witness-right-and-0
            acl2::<-of-*-of-/-arg1
            acl2::<-of-*-of-/-arg1-alt
            acl2::<-of-*-of-/-arg2
            acl2::<-of-*-of-/-arg2-alt)
  :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-above
        not-equal-of-itruncate-above-witness-right-and-0
        (:instance inp-of-truncate-of-itruncate-quotient
                   (quotients (interval (closed i) nil)))
        (:instance truncate-weak-monotone
                   (i1 (itruncate-quotient (interval (closed i) nil) x y))
                   (i2 (acl2::*
                        (itruncate-above-witness-left i x y)
                        (acl2::/ (itruncate-above-witness-right i x y)))))))

;;;;;;;;;;;;;;;;;;;;

(verify-guards itruncate-below-witness-left
  :hints (("Goal"
           :in-theory (e/d (itruncate-divisors)
                           (inp-of-itruncate-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-below
                 (:instance inp-of-itruncate-quotient
                            (quotients (interval nil (closed i))))))))

(verify-guards itruncate-below-witness-right
  :hints (("Goal"
           :in-theory (e/d (itruncate-divisors)
                           (inp-of-itruncate-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-below
                 (:instance inp-of-itruncate-quotient
                            (quotients (interval nil (closed i))))))))

(verify-guards itruncate-above-witness-left
  :hints (("Goal"
           :in-theory (e/d (itruncate-divisors)
                           (inp-of-itruncate-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-above
                 (:instance inp-of-itruncate-quotient
                            (quotients (interval (closed i) nil)))))))

(verify-guards itruncate-above-witness-right
  :hints (("Goal"
           :in-theory (e/d (itruncate-divisors)
                           (inp-of-itruncate-quotient))
           :use (not-equal-of-intersect-and-empty-when-inp-of-itruncate-above
                 (:instance inp-of-itruncate-quotient
                            (quotients (interval (closed i) nil)))))))
