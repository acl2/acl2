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

(include-book "bounds/bound-defs")
(include-book "bounds/consistent-defs")
(include-book "bounds/add-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "in-defs")
(include-book "subinterval-defs")
(include-book "hull-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/bound"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/in"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/add"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "in"))
(local (include-book "subinterval"))
(local (include-book "hull"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc +
  :parents (arithmetic)
  :short "Add two or more intervals."
  :long
  (xdoc::topstring
   (xdoc::p
    "The sum contains exactly the sums of a rational from each argument.
     Its lower bound is the sum of the lower bounds,
     and its upper bound is the sum of the upper bounds
     (see @(tsee bound-+)).
     It is empty when any argument is empty.")
   (xdoc::p
    "@('+') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-+).
     With no arguments, it returns @('(exact 0)');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-+
  ((x intervalp)
   (y intervalp))
  :returns (sum intervalp)
  :parents (+)
  :short "Add two intervals."
  (if (or (emptyp x)
          (emptyp y))
      (empty)
    (interval (bound-+ (lower x) (lower y))
              (bound-+ (upper x) (upper y)))))

(defmacro + (&rest intervals)
  (if (endp intervals)
      '(exact 0)
    (if (rest intervals)
        (xxxjoin 'binary-+ intervals)
      (list 'fix (first intervals)))))

(add-macro-fn + binary-+ t)

;;;;;;;;;;;;;;;;;;;;

(defrule +-type-prescription
  (intervalp (+ x y))
  :rule-classes ((:type-prescription :typed-term (+ x y))))

(defrule +-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (+ x0 y)
                  (+ x1 y)))
  :rule-classes :congruence
  :enable +)

(defrule +-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (+ x y0)
                  (+ x y1)))
  :rule-classes :congruence
  :enable +)

(defrule equal-of-+-and-empty
  (equal (equal (+ x y) (empty))
         (or (equal x (empty))
             (equal y (empty))))
  :enable +)

(defrule lower-of-+
  (equal (lower (+ x y))
         (bound-+ (lower x) (lower y)))
  :enable +)

(defrule upper-of-+
  (equal (upper (+ x y))
         (bound-+ (upper x) (upper y)))
  :enable +)

(defrule in-of-+-and-+
  (implies (and (rationalp a)
                (rationalp b)
                (in (double-rewrite a) x)
                (in (double-rewrite b) y))
           (in (acl2::+ a b)
               (+ x y)))
  :enable in)

(defrule in-of-arg1-and-+-of-exact
  (equal (in r (+ (exact value) y))
         (in (acl2::- (rfix r) (rfix value)) y))
  :enable in)

(defrule in-of-arg1-and-+-of-arg1-and-exact
  (equal (in r (+ x (exact value)))
         (in (acl2::- (rfix r) (rfix value)) x))
  :enable in)

;;;;;;;;;;;;;;;;;;;;

(defrule associativity-of-+
  (equal (+ (+ x y) z)
         (+ x y z))
  :enable equal-of-intervals)

(defrule commutativity-of-+
  (equal (+ y x)
         (+ x y))
  :enable equal-of-intervals)

(defrule commutativity-2-of-+
  (equal (+ y x z)
         (+ x y z))
  :enable equal-of-intervals)

(defruled monotonicity-of-+-left
  (implies (subinterval x0 x1)
           (subinterval (+ x0 y)
                        (+ x1 y)))
  :enable subinterval)

(defruled monotonicity-of-+-right
  (implies (subinterval y0 y1)
           (subinterval (+ x y0)
                        (+ x y1)))
  :enable subinterval)

(defrule monotonicity-of-+
  (implies (and (subinterval x0 x1)
                (subinterval y0 y1))
           (subinterval (+ x0 y0)
                        (+ x1 y1)))
  :enable subinterval)

(defrule monotonicity-of-+-crossed
  (implies (and (subinterval x0 y1)
                (subinterval y0 x1))
           (subinterval (+ x0 y0)
                        (+ x1 y1)))
  :disable monotonicity-of-+
  :use (:instance monotonicity-of-+
                  (x1 y1)
                  (y1 x1)))

(defrule +-of-empty
  (equal (+ (empty) y)
         (empty)))

(defrule +-of-arg1-and-empty
  (equal (+ x (empty))
         (empty)))

(defrule +-of-exact-0
  (equal (+ (exact 0) y)
         (fix y))
  :enable equal-of-intervals)

(defrule +-of-arg1-and-exact-0
  (equal (+ x (exact 0))
         (fix x)))

(defrule +-of-exact-and-exact
  (equal (+ (exact x) (exact y))
         (exact (acl2::+ (rfix x) (rfix y))))
  :enable equal-of-intervals)

(defruled +-of-interval-nil-nil
  (equal (+ (interval nil nil) y)
         (if (equal y (empty))
             (empty)
           (interval nil nil)))
  :enable +)

(defrule +-of-interval-nil-nil-when-not-emptyp
  (implies (not (equal y (empty)))
           (equal (+ (interval nil nil) y)
                  (interval nil nil)))
  :enable +-of-interval-nil-nil)

(defruled +-of-arg1-and-interval-nil-nil
  (equal (+ x (interval nil nil))
         (if (equal x (empty))
             (empty)
           (interval nil nil)))
  :enable +)

(defrule +-of-arg1-and-interval-nil-nil-when-not-emptyp
  (implies (not (equal x (empty)))
           (equal (+ x (interval nil nil))
                  (interval nil nil))))

;;;;;;;;;;;;;;;;;;;;

(defruled +-of-arg1-and-hull
  (equal (+ x (hull y z))
         (hull (+ x y) (+ x z)))
  :enable (equal-of-intervals
           lower-of-hull
           upper-of-hull
           bound-+-of-arg1-and-lower-min
           bound-+-of-arg1-and-upper-max))

(defruled +-of-hull
  (equal (+ (hull x y) z)
         (hull (+ x z) (+ y z)))
  :enable +-of-arg1-and-hull)
