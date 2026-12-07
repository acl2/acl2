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

(include-book "../type-defs")
(include-book "../inp-defs")
(include-book "../multiply-defs")
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/integral"))
(local (include-book "../type"))
(local (include-book "../inp"))
(local (include-book "../multiply"))
(local (include-book "type"))
(local (include-book "intersect"))
(local (include-book "hull"))
(local (include-book "negate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defruledl <=-of-*-and-*-when-toward-0
  (implies (and (rationalp a)
                (rationalp b)
                (rationalp a0)
                (rationalp b0)
                (if (<= 0 a)
                    (and (<= 0 a0)
                         (<= a0 a))
                  (and (<= a a0)
                       (<= a0 0)))
                (if (<= 0 b)
                    (and (<= 0 b0)
                         (<= b0 b))
                  (and (<= b b0)
                       (<= b0 0))))
           (if (equal (<= 0 a) (<= 0 b))
               (<= (acl2::* a0 b0) (acl2::* a b))
             (<= (acl2::* a b) (acl2::* a0 b0))))
  :hints (("Goal" :nonlinearp t)))

(defruledl <=-of-*-and-*-when-away-from-0
  (implies (and (rationalp a)
                (rationalp b)
                (rationalp a0)
                (rationalp b0)
                (if (<= 0 a)
                    (<= a a0)
                  (<= a0 a))
                (if (<= 0 b)
                    (<= b b0)
                  (<= b0 b)))
           (if (equal (<= 0 a) (<= 0 b))
               (<= (acl2::* a b) (acl2::* a0 b0))
             (<= (acl2::* a0 b0) (acl2::* a b))))
  :hints (("Goal" :nonlinearp t)))

(defrulel <=-of-*-of-floor-or-ceiling-and-*
  (implies (and (rationalp a)
                (rationalp b))
           (<= (acl2::* (if (<= 0 b) (acl2::floor a 1) (acl2::ceiling a 1))
                        (if (<= 0 a) (acl2::floor b 1) (acl2::ceiling b 1)))
               (acl2::* a b)))
  :rule-classes nil
  :use ((:instance <=-of-*-and-*-when-toward-0
                   (a0 (if (<= 0 a) (acl2::floor a 1) (acl2::ceiling a 1)))
                   (b0 (if (<= 0 b) (acl2::floor b 1) (acl2::ceiling b 1))))
        (:instance <=-of-*-and-*-when-away-from-0
                   (a0 (if (<= 0 a) (acl2::ceiling a 1) (acl2::floor a 1)))
                   (b0 (if (<= 0 b) (acl2::ceiling b 1) (acl2::floor b 1))))))

(defrulel <=-of-*-and-*-of-ceiling-or-floor
  (implies (and (rationalp a)
                (rationalp b))
           (<= (acl2::* a b)
               (acl2::* (if (<= 0 b) (acl2::ceiling a 1) (acl2::floor a 1))
                        (if (<= 0 a) (acl2::ceiling b 1) (acl2::floor b 1)))))
  :rule-classes nil
  :use ((:instance <=-of-*-and-*-when-toward-0
                   (a0 (if (<= 0 a) (acl2::floor a 1) (acl2::ceiling a 1)))
                   (b0 (if (<= 0 b) (acl2::floor b 1) (acl2::ceiling b 1))))
        (:instance <=-of-*-and-*-when-away-from-0
                   (a0 (if (<= 0 a) (acl2::ceiling a 1) (acl2::floor a 1)))
                   (b0 (if (<= 0 b) (acl2::ceiling b 1) (acl2::floor b 1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule integralp-of-nonnegative-part
  (implies (integralp x)
           (integralp (nonnegative-part x)))
  :enable nonnegative-part)

(defrule integralp-of-nonnegative-*
  (implies (and (integralp x)
                (integralp y))
           (integralp (nonnegative-* x y)))
  :enable nonnegative-*)

(defrule integralp-of-*
  (implies (and (integralp x)
                (integralp y))
           (integralp (* x y)))
  :enable *)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define i*-below-witness-left
  ((product rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp product (* x y)))
  :returns (factor integerp :rule-classes :type-prescription)
  :parents (integral-intervals *)
  :short "An integer in the first of two integral intervals
          whose product with some integer in the second
          is at most a given rational."
  :long
  (xdoc::topstring-p
   "If @('product') is in @('(* x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('x'),
    @(tsee i*-below-witness-right) is in @('y'),
    and the product of the two integers is at most @('product').
    With @(tsee i*-above-witness-left) and @(tsee i*-above-witness-right),
    this shows that every rational
    in a product of integral intervals
    lies between two products of an integer from each.
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee *-witness-left), which may return any rational.")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left product x y))
         (right (*-witness-right product x y)))
    (if (<= 0 right)
        (acl2::floor left 1)
      (acl2::ceiling left 1))))

(define i*-below-witness-right
  ((product rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp product (* x y)))
  :returns (factor integerp :rule-classes :type-prescription)
  :parents (integral-intervals *)
  :short "An integer in the second of two integral intervals
          whose product with some integer in the first
          is at most a given rational."
  :long
  (xdoc::topstring-p
   "If @('product') is in @('(* x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('y'),
    and its product with @(tsee i*-below-witness-left)
    is at most @('product').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee *-witness-right), which may return any rational.")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left product x y))
         (right (*-witness-right product x y)))
    (if (<= 0 left)
        (acl2::floor right 1)
      (acl2::ceiling right 1))))

(define i*-above-witness-left
  ((product rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp product (* x y)))
  :returns (factor integerp :rule-classes :type-prescription)
  :parents (integral-intervals *)
  :short "An integer in the first of two integral intervals
          whose product with some integer in the second
          is at least a given rational."
  :long
  (xdoc::topstring-p
   "If @('product') is in @('(* x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('x'),
    @(tsee i*-above-witness-right) is in @('y'),
    and the product of the two integers is at least @('product').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee i*-below-witness-left).")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left product x y))
         (right (*-witness-right product x y)))
    (if (<= 0 right)
        (acl2::ceiling left 1)
      (acl2::floor left 1))))

(define i*-above-witness-right
  ((product rationalp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp product (* x y)))
  :returns (factor integerp :rule-classes :type-prescription)
  :parents (integral-intervals *)
  :short "An integer in the second of two integral intervals
          whose product with some integer in the first
          is at least a given rational."
  :long
  (xdoc::topstring-p
   "If @('product') is in @('(* x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('y'),
    and its product with @(tsee i*-above-witness-left)
    is at least @('product').
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee i*-below-witness-right).")
  (let* ((x (integral-fix x))
         (y (integral-fix y))
         (left (*-witness-left product x y))
         (right (*-witness-right product x y)))
    (if (<= 0 left)
        (acl2::ceiling right 1)
      (acl2::floor right 1))))

;;;;;;;;;;;;;;;;;;;;

(defrule i*-below-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv product0 product1)
           (equal (i*-below-witness-left product0 x y)
                  (i*-below-witness-left product1 x y)))
  :rule-classes :congruence
  :enable i*-below-witness-left)

(defrule i*-below-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i*-below-witness-left product x0 y)
                  (i*-below-witness-left product x1 y)))
  :rule-classes :congruence
  :enable i*-below-witness-left)

(defrule i*-below-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i*-below-witness-left product x y0)
                  (i*-below-witness-left product x y1)))
  :rule-classes :congruence
  :enable i*-below-witness-left)

(defrule i*-below-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv product0 product1)
           (equal (i*-below-witness-right product0 x y)
                  (i*-below-witness-right product1 x y)))
  :rule-classes :congruence
  :enable i*-below-witness-right)

(defrule i*-below-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i*-below-witness-right product x0 y)
                  (i*-below-witness-right product x1 y)))
  :rule-classes :congruence
  :enable i*-below-witness-right)

(defrule i*-below-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i*-below-witness-right product x y0)
                  (i*-below-witness-right product x y1)))
  :rule-classes :congruence
  :enable i*-below-witness-right)

(defrule i*-above-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv product0 product1)
           (equal (i*-above-witness-left product0 x y)
                  (i*-above-witness-left product1 x y)))
  :rule-classes :congruence
  :enable i*-above-witness-left)

(defrule i*-above-witness-left-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i*-above-witness-left product x0 y)
                  (i*-above-witness-left product x1 y)))
  :rule-classes :congruence
  :enable i*-above-witness-left)

(defrule i*-above-witness-left-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i*-above-witness-left product x y0)
                  (i*-above-witness-left product x y1)))
  :rule-classes :congruence
  :enable i*-above-witness-left)

(defrule i*-above-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv product0 product1)
           (equal (i*-above-witness-right product0 x y)
                  (i*-above-witness-right product1 x y)))
  :rule-classes :congruence
  :enable i*-above-witness-right)

(defrule i*-above-witness-right-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i*-above-witness-right product x0 y)
                  (i*-above-witness-right product x1 y)))
  :rule-classes :congruence
  :enable i*-above-witness-right)

(defrule i*-above-witness-right-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i*-above-witness-right product x y0)
                  (i*-above-witness-right product x y1)))
  :rule-classes :congruence
  :enable i*-above-witness-right)

;;;;;;;;;;;;;;;;;;;;

(defrulel inp-of-floor-when-inp-of-arg1-and-tighten
  (implies (and (rationalp r)
                (inp (double-rewrite r) (tighten (double-rewrite x))))
           (inp (acl2::floor r 1) x))
  :disable inp-of-floor-when-integralp
  :use (:instance inp-of-floor-when-integralp
                  (interval (tighten x))))

(defrulel inp-of-ceiling-when-inp-of-arg1-and-tighten
  (implies (and (rationalp r)
                (inp (double-rewrite r) (tighten (double-rewrite x))))
           (inp (acl2::ceiling r 1) x))
  :disable inp-of-ceiling-when-integralp
  :use (:instance inp-of-ceiling-when-integralp
                  (interval (tighten x))))

(defrule inp-of-i*-below-witness-left
  (implies (inp product (* (tighten x) (tighten y)))
           (inp (i*-below-witness-left product x y) x))
  :enable i*-below-witness-left)

(defrule inp-of-i*-below-witness-right
  (implies (inp product (* (tighten x) (tighten y)))
           (inp (i*-below-witness-right product x y) y))
  :enable i*-below-witness-right)

(defrule inp-of-i*-above-witness-left
  (implies (inp product (* (tighten x) (tighten y)))
           (inp (i*-above-witness-left product x y) x))
  :enable i*-above-witness-left)

(defrule inp-of-i*-above-witness-right
  (implies (inp product (* (tighten x) (tighten y)))
           (inp (i*-above-witness-right product x y) y))
  :enable i*-above-witness-right)

(defrule <=-of-*-of-i*-below-witness-left-and-i*-below-witness-right
  (implies (inp product (* (tighten x) (tighten y)))
           (<= (acl2::* (i*-below-witness-left product x y)
                        (i*-below-witness-right product x y))
               (rfix product)))
  :rule-classes :linear
  :enable (i*-below-witness-left
           i*-below-witness-right)
  :use (:instance <=-of-*-of-floor-or-ceiling-and-*
                  (a (*-witness-left product (tighten x) (tighten y)))
                  (b (*-witness-right product (tighten x) (tighten y)))))

(defrule <=-of-arg1-and-*-of-i*-above-witness-left-and-i*-above-witness-right
  (implies (inp product (* (tighten x) (tighten y)))
           (<= (rfix product)
               (acl2::* (i*-above-witness-left product x y)
                        (i*-above-witness-right product x y))))
  :rule-classes :linear
  :enable (i*-above-witness-left
           i*-above-witness-right)
  :use (:instance <=-of-*-and-*-of-ceiling-or-floor
                  (a (*-witness-left product (tighten x) (tighten y)))
                  (b (*-witness-right product (tighten x) (tighten y)))))
