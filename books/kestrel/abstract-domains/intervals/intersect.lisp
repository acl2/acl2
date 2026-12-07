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
(include-book "exact-defs")
(include-book "inp-defs")
(include-book "subintervalp-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bounds/type"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/inp"))
(local (include-book "bounds/consistent"))
(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "inp"))
(local (include-book "subintervalp"))
(local (include-book "extensionality"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc intersect
  :parents (intervals)
  :short "The intersection of two or more intervals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the meet under @(tsee subintervalp).
     It contains a rational when every argument does.")
   (xdoc::p
    "@('intersect') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-intersect).
     With no arguments, it returns @('(full)');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-intersect
  ((x intervalp)
   (y intervalp))
  :returns (intersect intervalp)
  :parents (intersect)
  :short "The intersection of two intervals."
  (if (or (emptyp x)
          (emptyp y))
      (empty)
    (interval$ (lower-max (lower x) (lower y))
               (upper-min (upper x) (upper y)))))

(defmacro intersect (&rest intervals)
  (if (endp intervals)
      '(full)
    (if (rest intervals)
        (xxxjoin 'binary-intersect intervals)
      (list 'fix (first intervals)))))

(add-macro-fn intersect binary-intersect t)

;;;;;;;;;;;;;;;;;;;;

(defrule intersect-type-prescription
  (intervalp (intersect x y))
  :rule-classes ((:type-prescription :typed-term (intersect x y))))

(defrule intersect-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (intersect x0 y)
                  (intersect x1 y)))
  :rule-classes :congruence
  :enable intersect)

(defrule intersect-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (intersect x y0)
                  (intersect x y1)))
  :rule-classes :congruence
  :enable intersect)

(defrule inp-of-arg1-and-intersect
  (equal (inp r (intersect x y))
         (and (inp r x)
              (inp r y)))
  :enable (intersect
           inp))

(defruled equal-of-intersect-and-empty
  (equal (equal (intersect x y) (empty))
         (or (equal x (empty))
             (equal y (empty))
             (not (consistentp (lower x) (upper y)))
             (not (consistentp (lower y) (upper x)))))
  :enable intersect)

(defruled lower-of-intersect
  (equal (lower (intersect x y))
         (if (equal (intersect x y) (empty))
             nil
           (lower-max (lower x) (lower y))))
  :enable (intersect
           lower-of-interval))

(defrule lower-of-intersect-when-not-emptyp
  (implies (not (equal (intersect x y) (empty)))
           (equal (lower (intersect x y))
                  (lower-max (lower x) (lower y))))
  :enable lower-of-intersect)

(defruled upper-of-intersect
  (equal (upper (intersect x y))
         (if (equal (intersect x y) (empty))
             nil
           (upper-min (upper x) (upper y))))
  :enable (intersect
           upper-of-interval))

(defrule upper-of-intersect-when-not-emptyp
  (implies (not (equal (intersect x y) (empty)))
           (equal (upper (intersect x y))
                  (upper-min (upper x) (upper y))))
  :enable upper-of-intersect)

;;;;;;;;;;;;;;;;;;;;

(defrule subintervalp-of-intersect-left
  (subintervalp (intersect x y) x)
  :enable pick-a-point)

(defrule subintervalp-of-intersect-right
  (subintervalp (intersect x y) y)
  :enable pick-a-point)

(defrule subintervalp-of-arg1-and-intersect
  (equal (subintervalp z (intersect x y))
         (and (subintervalp z x)
              (subintervalp z y)))
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (and (subintervalp z x)
                   (subintervalp z y))
              (subintervalp z (intersect x y)))
     :rule-classes nil
     :enable pick-a-point-polar)))

(defrule associativity-of-intersect
  (equal (intersect (intersect x y) z)
         (intersect x y z))
  :enable extensionality)

(defrule commutativity-of-intersect
  (equal (intersect y x)
         (intersect x y))
  :enable extensionality)

(defrule commutativity-2-of-intersect
  (equal (intersect y x z)
         (intersect x y z))
  :enable extensionality)

(defrule idempotence-of-intersect
  (equal (intersect x x)
         (fix x))
  :enable extensionality)

(defrule intersect-contraction
  (equal (intersect x x y)
         (intersect x y))
  :enable extensionality)

(defruled monotonicity-of-intersect-left
  (implies (subintervalp x0 x1)
           (subintervalp (intersect x0 y)
                         (intersect x1 y)))
  :enable pick-a-point-polar)

(defruled monotonicity-of-intersect-right
  (implies (subintervalp y0 y1)
           (subintervalp (intersect x y0)
                         (intersect x y1)))
  :enable pick-a-point-polar)

(defrule monotonicity-of-intersect
  (implies (and (subintervalp x0 x1)
                (subintervalp y0 y1))
           (subintervalp (intersect x0 y0)
                         (intersect x1 y1)))
  :enable pick-a-point-polar)

(defruled intersect-when-subintervalp-arg1-arg2
  (implies (subintervalp x y)
           (equal (intersect x y)
                  (fix x)))
  :enable extensionality)

(defrule intersect-when-subintervalp-arg1-arg2-cheap
  (implies (subintervalp x y)
           (equal (intersect x y)
                  (fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by intersect-when-subintervalp-arg1-arg2)

(defruled intersect-when-subintervalp-arg2-arg1
  (implies (subintervalp y x)
           (equal (intersect x y)
                  (fix y)))
  :enable extensionality)

(defrule intersect-when-subintervalp-arg2-arg1-cheap
  (implies (subintervalp y x)
           (equal (intersect x y)
                  (fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by intersect-when-subintervalp-arg2-arg1)

(defrule intersect-of-empty
  (equal (intersect (empty) y)
         (empty))
  :enable intersect)

(defrule intersect-of-arg1-and-empty
  (equal (intersect x (empty))
         (empty)))

(defrule intersect-of-interval-nil-nil
  (equal (intersect (interval nil nil) y)
         (fix y))
  :enable extensionality)

(defrule intersect-of-arg1-and-interval-nil-nil
  (equal (intersect x (interval nil nil))
         (fix x)))

(defrule intersect-of-exact
  (equal (intersect (exact value) y)
         (if (inp value y)
             (exact value)
           (empty)))
  :cases ((inp value y))
  :enable (intersect-when-subintervalp-arg2-arg1
           equal-of-intersect-and-empty
           inp
           consistentp-of-closed
           consistentp-of-arg1-and-closed))

(defrule intersect-of-arg1-and-exact
  (equal (intersect x (exact value))
         (if (inp value x)
             (exact value)
           (empty)))
  :disable commutativity-of-intersect
  :use (:instance commutativity-of-intersect
                  (x (exact value))
                  (y x)))
