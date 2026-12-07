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
(include-book "../exact-defs")
(include-book "../inp-defs")
(include-book "../intersect-defs")
(include-book "../add-defs")
(include-book "../negate-defs")
(include-book "type-defs")
(include-book "iarbitrary-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/add"))
(local (include-book "../bounds/integral"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../exact"))
(local (include-book "../inp"))
(local (include-book "../subintervalp"))
(local (include-book "../intersect"))
(local (include-book "../add"))
(local (include-book "../negate"))
(local (include-book "../add-precise"))
(local (include-book "type"))
(local (include-book "iarbitrary"))
(local (include-book "intersect"))
(local (include-book "negate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule integralp-of-+
  (implies (and (integralp x)
                (integralp y))
           (integralp (+ x y)))
  :enable integralp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define i+-witness
  ((sum integerp)
   (x intervalp)
   (y intervalp))
  :guard (and (integralp x)
              (integralp y)
              (inp sum (+ x y)))
  :returns (addend integerp :rule-classes :type-prescription)
  :parents (integral-intervals +)
  :short "An integer in the first of two integral intervals
          that some integer in the second adds to a given sum."
  :long
  (xdoc::topstring-p
   "If the integer @('sum') is in @('(+ x y)'),
    for integral intervals @('x') and @('y'),
    then the result is in @('x'),
    and the difference of @('sum') and the result is in @('y').
    So every integer in a sum of integral intervals
    is the sum of an integer from each.
    Logically, the two intervals are first tightened (see @(tsee tighten)).
    Compare @(tsee +-witness), which may return any rational.")
  (iarbitrary (intersect (integral-fix x)
                         (- (exact sum) (integral-fix y))))
  :guard-hints (("Goal" :in-theory (enable inp-of-arg1-and-+))))

;;;;;;;;;;;;;;;;;;;;

(defrule i+-witness-when-rational-equiv-congruence
  (implies (rational-equiv sum0 sum1)
           (equal (i+-witness sum0 x y)
                  (i+-witness sum1 x y)))
  :rule-classes :congruence
  :enable i+-witness)

(defrule i+-witness-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv x0 x1)
           (equal (i+-witness sum x0 y)
                  (i+-witness sum x1 y)))
  :rule-classes :congruence
  :enable i+-witness)

(defrule i+-witness-when-integral-equiv-of-arg3-congruence
  (implies (integral-equiv y0 y1)
           (equal (i+-witness sum x y0)
                  (i+-witness sum x y1)))
  :rule-classes :congruence
  :enable i+-witness)

(defrule inp-of-i+-witness
  (implies (and (integerp sum)
                (inp sum (+ (tighten x) (tighten y))))
           (inp (i+-witness sum x y) x))
  :enable (i+-witness
           inp-of-arg1-and-+))

(defrule inp-of---of-i+-witness
  (implies (and (integerp sum)
                (inp sum (+ (tighten x) (tighten y))))
           (inp (acl2::- sum (i+-witness sum x y)) y))
  :enable (i+-witness
           inp-of-arg1-and-+)
  :disable inp-of-iarbitrary-when-subintervalp
  :use (:instance inp-of-iarbitrary-when-subintervalp
                  (x (intersect x (+ (exact sum) (tighten (- y)))))
                  (y (+ (exact sum) (tighten (- y))))))
