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

(include-book "interval-defs")
(include-book "exact-defs")
(include-book "in-defs")
(include-book "intersect-defs")
(include-book "add-defs")
(include-book "negate-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/bound"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/in"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/add"))
(local (include-book "bounds/negate"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "in"))
(local (include-book "subinterval"))
(local (include-book "intersect"))
(local (include-book "add"))
(local (include-book "negate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled in-of-arg1-and-+
  (equal (in sum (+ x y))
         (not (equal (intersect x (+ (exact sum) (- y)))
                     (empty))))
  :enable (in
           not
           equal-of-intersect-and-empty
           consistentp-of-arg1-and-bound-+-of-closed-and-bound--
           consistentp-of-bound-+-of-closed-and-bound--))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define +-witness
  ((sum rationalp)
   (x intervalp)
   (y intervalp))
  :guard (in sum (+ x y))
  :returns (addend rationalp :rule-classes :type-prescription)
  :parents (+)
  :short "A rational in the first of two intervals
          that some rational in the second adds to a given sum."
  :long
  (xdoc::topstring-p
   "If @('sum') is in @('(+ x y)'),
    then the result is in @('x'),
    and the difference of @('sum') and the result is in @('y').
    So every rational in a sum of intervals
    is the sum of a rational from each.")
  (arbitrary (intersect x (- (exact sum) y)))
  :guard-hints (("Goal" :in-theory (enable in-of-arg1-and-+))))

;;;;;;;;;;;;;;;;;;;;

(defrule +-witness-when-rational-equiv-congruence
  (implies (rational-equiv sum0 sum1)
           (equal (+-witness sum0 x y)
                  (+-witness sum1 x y)))
  :rule-classes :congruence
  :enable +-witness)

(defrule +-witness-when-equiv-of-arg2-congruence
  (implies (equiv x0 x1)
           (equal (+-witness sum x0 y)
                  (+-witness sum x1 y)))
  :rule-classes :congruence
  :enable +-witness)

(defrule +-witness-when-equiv-of-arg3-congruence
  (implies (equiv y0 y1)
           (equal (+-witness sum x y0)
                  (+-witness sum x y1)))
  :rule-classes :congruence
  :enable +-witness)

(defrule in-of-+-witness
  (implies (in sum (+ x y))
           (in (+-witness sum x y) x))
  :enable (+-witness
           in-of-arg1-and-+))

(defrule in-of---of-+-witness
  (implies (and (rationalp sum)
                (in sum (+ x y)))
           (in (acl2::- sum (+-witness sum x y)) y))
  :enable (+-witness
           in-of-arg1-and-+)
  :disable in-of-arbitrary-when-subinterval
  :use (:instance in-of-arbitrary-when-subinterval
                  (x (intersect x (+ (exact sum) (- y))))
                  (y (+ (exact sum) (- y)))))
