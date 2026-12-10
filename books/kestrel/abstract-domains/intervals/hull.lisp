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

(include-book "bounds/type-defs")
(include-book "bounds/min-max-defs")
(include-book "bounds/consistent-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "inp-defs")
(include-book "subintervalp-defs")
(include-book "intersect-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bounds/type"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/inp"))
(local (include-book "bounds/consistent"))
(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "inp"))
(local (include-book "subintervalp"))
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
     This is the join under @(tsee subintervalp).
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

(defrule subintervalp-of-arg1-and-hull-left
  (subintervalp x (hull x y))
  :enable (subintervalp
           hull))

(defrule subintervalp-of-arg1-and-hull-right
  (subintervalp y (hull x y))
  :enable (subintervalp
           hull))

(defrule subintervalp-of-hull
  (equal (subintervalp (hull x y) z)
         (and (subintervalp x z)
              (subintervalp y z)))
  :enable (subintervalp
           hull))

(defrule inp-of-arg1-and-hull-when-inp-left
  (implies (inp r x)
           (inp r (hull x y)))
  :disable inp-when-subintervalp
  :use (:instance inp-when-subintervalp
                  (y (hull x y))))

(defrule inp-of-arg1-and-hull-when-inp-right
  (implies (inp r y)
           (inp r (hull x y)))
  :disable inp-when-subintervalp
  :use (:instance inp-when-subintervalp
                  (x y)
                  (y (hull x y))))

(defruled inp-of-arg1-and-hull-when-inp-and-inp
  (implies (and (inp c x)
                (inp c y))
           (equal (inp r (hull x y))
                  (or (inp r x)
                      (inp r y))))
  :cases ((<= (rfix r) (rfix c)))
  :enable (inp
           lower-inp-of-arg1-and-lower-min
           upper-inp-of-arg1-and-upper-max
           lower-inp-when-lower-inp-and-<=
           upper-inp-when-upper-inp-and-<=))

(defruled inp-of-arg1-and-hull-when-inp-left-and-inp-right
  (implies (and (inp a x)
                (inp b y))
           (equal (inp r (hull x y))
                  (or (inp r x)
                      (inp r y)
                      (and (<= (rfix a) (rfix r))
                           (<= (rfix r) (rfix b)))
                      (and (<= (rfix b) (rfix r))
                           (<= (rfix r) (rfix a))))))
  :enable (inp
           lower-inp-of-arg1-and-lower-min
           upper-inp-of-arg1-and-upper-max
           lower-inp-when-lower-inp-and-<=
           upper-inp-when-upper-inp-and-<=))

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
  (implies (subintervalp x0 x1)
           (subintervalp (hull x0 y)
                         (hull x1 y))))

(defruled monotonicity-of-hull-right
  (implies (subintervalp y0 y1)
           (subintervalp (hull x y0)
                         (hull x y1))))

(defrule monotonicity-of-hull
  (implies (and (subintervalp x0 x1)
                (subintervalp y0 y1))
           (subintervalp (hull x0 y0)
                         (hull x1 y1))))

(defruled hull-when-subintervalp-arg1-arg2
  (implies (subintervalp x y)
           (equal (hull x y)
                  (fix y)))
  :enable antisymmetry-of-subintervalp)

(defrule hull-when-subintervalp-arg1-arg2-cheap
  (implies (subintervalp x y)
           (equal (hull x y)
                  (fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by hull-when-subintervalp-arg1-arg2)

(defruled hull-when-subintervalp-arg2-arg1
  (implies (subintervalp y x)
           (equal (hull x y)
                  (fix x)))
  :enable antisymmetry-of-subintervalp)

(defrule hull-when-subintervalp-arg2-arg1-cheap
  (implies (subintervalp y x)
           (equal (hull x y)
                  (fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by hull-when-subintervalp-arg2-arg1)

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
  :enable hull-when-subintervalp-arg2-arg1)

(defrule hull-of-arg1-and-interval-nil-nil
  (equal (hull x (interval nil nil))
         (interval nil nil)))

;;;;;;;;;;;;;;;;;;;;

(defrule absorption-of-intersect
  (equal (intersect x (hull x y))
         (fix x))
  :enable intersect-when-subintervalp-arg1-arg2)

(defrule absorption-of-hull
  (equal (hull x (intersect x y))
         (fix x))
  :enable hull-when-subintervalp-arg2-arg1)
