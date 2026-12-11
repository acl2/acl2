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
(include-book "bounds/min-max-defs")
(include-book "bounds/consistent-defs")
(include-book "interval-defs")
(include-book "in-defs")
(include-book "subinterval-defs")
(include-book "intersect-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bounds/bound"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/in"))
(local (include-book "bounds/consistent"))
(local (include-book "interval"))
(local (include-book "in"))
(local (include-book "subinterval"))
(local (include-book "intersect"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel consistentp-of-lower-min-and-upper-max-of-lower-and-upper
  (consistentp (lower-min (lower x) (lower y))
               (upper-max (upper x) (upper y)))
  :enable (consistentp-of-lower-min
           consistentp-of-arg1-and-upper-max))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc hull
  :parents (intervals)
  :short "The hull of two or more intervals."
  :long
  (xdoc::topstring
   (xdoc::p
    "The hull is the smallest interval that contains every argument.
     This is the join under @(tsee subinterval).
     It contains every rational that some argument contains,
     and the rationals that lie between the arguments.")
   (xdoc::p
    "@('hull') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-hull).
     With no arguments, it returns @('(empty)');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-hull
  ((x intervalp)
   (y intervalp))
  :returns (hull intervalp)
  :parents (hull)
  :short "The hull of two intervals."
  (cond ((emptyp x) (fix y))
        ((emptyp y) (fix x))
        (t (interval (lower-min (lower x) (lower y))
                     (upper-max (upper x) (upper y))))))

(defmacro hull (&rest intervals)
  (if (endp intervals)
      '(empty)
    (if (rest intervals)
        (xxxjoin 'binary-hull intervals)
      (list 'fix (first intervals)))))

(add-macro-fn hull binary-hull t)

;;;;;;;;;;;;;;;;;;;;

(defrule hull-type-prescription
  (intervalp (hull x y))
  :rule-classes ((:type-prescription :typed-term (hull x y))))

(defrule hull-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (hull x0 y)
                  (hull x1 y)))
  :rule-classes :congruence
  :enable hull)

(defrule hull-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (hull x y0)
                  (hull x y1)))
  :rule-classes :congruence
  :enable hull)

(defrule equal-of-hull-and-empty
  (equal (equal (hull x y) (empty))
         (and (equal x (empty))
              (equal y (empty))))
  :enable hull)

(defruled lower-of-hull
  (equal (lower (hull x y))
         (cond ((equal x (empty)) (lower y))
               ((equal y (empty)) (lower x))
               (t (lower-min (lower x) (lower y)))))
  :enable hull)

(defrule lower-of-hull-when-not-emptyp
  (implies (and (not (equal x (empty)))
                (not (equal y (empty))))
           (equal (lower (hull x y))
                  (lower-min (lower x) (lower y))))
  :enable lower-of-hull)

(defruled upper-of-hull
  (equal (upper (hull x y))
         (cond ((equal x (empty)) (upper y))
               ((equal y (empty)) (upper x))
               (t (upper-max (upper x) (upper y)))))
  :enable hull)

(defrule upper-of-hull-when-not-emptyp
  (implies (and (not (equal x (empty)))
                (not (equal y (empty))))
           (equal (upper (hull x y))
                  (upper-max (upper x) (upper y))))
  :enable upper-of-hull)

;;;;;;;;;;;;;;;;;;;;

(defrule subinterval-of-arg1-and-hull-left
  (subinterval x (hull x y))
  :enable (subinterval
           hull))

(defrule subinterval-of-arg1-and-hull-right
  (subinterval y (hull x y))
  :enable (subinterval
           hull))

(defrule subinterval-of-hull
  (equal (subinterval (hull x y) z)
         (and (subinterval x z)
              (subinterval y z)))
  :enable (subinterval
           hull))

(defrule in-of-arg1-and-hull-when-in-left
  (implies (in r x)
           (in r (hull x y)))
  :disable in-when-subinterval
  :use (:instance in-when-subinterval
                  (y (hull x y))))

(defrule in-of-arg1-and-hull-when-in-right
  (implies (in r y)
           (in r (hull x y)))
  :disable in-when-subinterval
  :use (:instance in-when-subinterval
                  (x y)
                  (y (hull x y))))

(defruled in-of-arg1-and-hull-when-in-and-in
  (implies (and (in c x)
                (in c y))
           (equal (in r (hull x y))
                  (or (in r x)
                      (in r y))))
  :cases ((<= (rfix r) (rfix c)))
  :enable (in
           lower-in-of-arg1-and-lower-min
           upper-in-of-arg1-and-upper-max
           lower-in-when-lower-in-and-<=
           upper-in-when-upper-in-and-<=))

(defruled in-of-arg1-and-hull-when-in-left-and-in-right
  (implies (and (in a x)
                (in b y))
           (equal (in r (hull x y))
                  (or (in r x)
                      (in r y)
                      (and (<= (rfix a) (rfix r))
                           (<= (rfix r) (rfix b)))
                      (and (<= (rfix b) (rfix r))
                           (<= (rfix r) (rfix a))))))
  :enable (in
           lower-in-of-arg1-and-lower-min
           upper-in-of-arg1-and-upper-max
           lower-in-when-lower-in-and-<=
           upper-in-when-upper-in-and-<=))

(defrule associativity-of-hull
  (equal (hull (hull x y) z)
         (hull x y z))
  :enable (equal-of-intervals
           lower-of-hull
           upper-of-hull))

(defrule commutativity-of-hull
  (equal (hull y x)
         (hull x y))
  :enable (equal-of-intervals
           lower-of-hull
           upper-of-hull))

(defrule commutativity-2-of-hull
  (equal (hull y x z)
         (hull x y z))
  :enable (equal-of-intervals
           lower-of-hull
           upper-of-hull))

(defrule idempotence-of-hull
  (equal (hull x x)
         (fix x))
  :enable (equal-of-intervals
           lower-of-hull
           upper-of-hull))

(defrule hull-contraction
  (equal (hull x x y)
         (hull x y))
  :enable (equal-of-intervals
           lower-of-hull
           upper-of-hull))

(defruled monotonicity-of-hull-left
  (implies (subinterval x0 x1)
           (subinterval (hull x0 y)
                        (hull x1 y))))

(defruled monotonicity-of-hull-right
  (implies (subinterval y0 y1)
           (subinterval (hull x y0)
                        (hull x y1))))

(defrule monotonicity-of-hull
  (implies (and (subinterval x0 x1)
                (subinterval y0 y1))
           (subinterval (hull x0 y0)
                        (hull x1 y1))))

(defruled hull-when-subinterval-arg1-arg2
  (implies (subinterval x y)
           (equal (hull x y)
                  (fix y)))
  :enable antisymmetry-of-subinterval)

(defrule hull-when-subinterval-arg1-arg2-cheap
  (implies (subinterval x y)
           (equal (hull x y)
                  (fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by hull-when-subinterval-arg1-arg2)

(defruled hull-when-subinterval-arg2-arg1
  (implies (subinterval y x)
           (equal (hull x y)
                  (fix x)))
  :enable antisymmetry-of-subinterval)

(defrule hull-when-subinterval-arg2-arg1-cheap
  (implies (subinterval y x)
           (equal (hull x y)
                  (fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by hull-when-subinterval-arg2-arg1)

(defrule hull-of-empty
  (equal (hull (empty) y)
         (fix y))
  :enable hull)

(defrule hull-of-arg1-and-empty
  (equal (hull x (empty))
         (fix x)))

(defrule hull-of-interval-nil-nil
  (equal (hull (interval nil nil) y)
         (interval nil nil))
  :enable hull-when-subinterval-arg2-arg1)

(defrule hull-of-arg1-and-interval-nil-nil
  (equal (hull x (interval nil nil))
         (interval nil nil)))

;;;;;;;;;;;;;;;;;;;;

(defrule absorption-of-intersect
  (equal (intersect x (hull x y))
         (fix x))
  :enable intersect-when-subinterval-arg1-arg2)

(defrule absorption-of-hull
  (equal (hull x (intersect x y))
         (fix x))
  :enable hull-when-subinterval-arg2-arg1)
