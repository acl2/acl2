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

(include-book "bound-defs")
(include-book "order-defs")
(include-book "inp-defs")
(include-book "consistent-defs")
(include-book "negate-defs")
(include-book "reciprocal-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/divide" :dir :system))
(local (include-book "kestrel/arithmetic-light/times" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "inp"))
(local (include-book "consistent"))
(local (include-book "negate"))
(local (include-book "reciprocal"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc bound-*
  :parents (bounds)
  :short "Multiply two or more bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "A closed bound with value @('0') absorbs every bound,
     including the infinite one.
     Otherwise, the product is finite when every bound is finite,
     in which case its value is the product of their values,
     and it is closed when every bound is closed.")
   (xdoc::p
    "Whether the product of two bounds is a lower or an upper bound
     on the products of the rationals they admit
     depends on the signs of those rationals.
     For instance, the product of lower bounds with nonnegative values
     is the greatest lower bound
     on the products of the rationals they admit.
     See @(tsee *) for the general case.")
   (xdoc::p
    "@('bound-*') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-bound-*$inline).
     With no arguments, it returns the closed bound @('1');
     with one, it returns the @(tsee bound-fix) of that argument.")))

(define binary-bound-*$inline
  ((x boundp)
   (y boundp))
  :returns (product boundp)
  :parents (bound-*)
  :short "Multiply two bounds."
  (cond ((or (and (bound-closedp x)
                  (= (bound-value x) 0))
             (and (bound-closedp y)
                  (= (bound-value y) 0)))
         (closed 0))
        ((or (not (bound-finitep x))
             (not (bound-finitep y)))
         nil)
        ((and (bound-closedp x)
              (bound-closedp y))
         (closed (acl2::* (bound-value x) (bound-value y))))
        (t (open (acl2::* (bound-value x) (bound-value y))))))

(defmacro bound-* (&rest bounds)
  (if (endp bounds)
      '(closed 1)
    (if (rest bounds)
        (xxxjoin 'binary-bound-*$inline bounds)
      (list 'bound-fix (first bounds)))))

(add-macro-fn bound-* binary-bound-*$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-*-type-prescription
  (boundp (bound-* x y))
  :rule-classes ((:type-prescription :typed-term (bound-* x y))))

(defrule bound-*-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (bound-* x0 y)
                  (bound-* x1 y)))
  :rule-classes :congruence
  :enable bound-*)

(defrule bound-*-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (bound-* x y0)
                  (bound-* x y1)))
  :rule-classes :congruence
  :enable bound-*)

(defruled bound-finitep-of-bound-*
  (equal (bound-finitep (bound-* x y))
         (or (and (bound-closedp x)
                  (equal (bound-value x) 0))
             (and (bound-closedp y)
                  (equal (bound-value y) 0))
             (and (bound-finitep x)
                  (bound-finitep y))))
  :enable bound-*)

(defrule bound-finitep-of-bound-*-when-bound-finitep
  (implies (and (bound-finitep x)
                (bound-finitep y))
           (bound-finitep (bound-* x y)))
  :enable bound-finitep-of-bound-*)

(defruled bound-closedp-of-bound-*
  (equal (bound-closedp (bound-* x y))
         (or (and (bound-closedp x)
                  (equal (bound-value x) 0))
             (and (bound-closedp y)
                  (equal (bound-value y) 0))
             (and (bound-closedp x)
                  (bound-closedp y))))
  :enable bound-*)

(defrule bound-closedp-of-bound-*-when-bound-closedp
  (implies (and (bound-closedp x)
                (bound-closedp y))
           (bound-closedp (bound-* x y)))
  :enable bound-closedp-of-bound-*)

(defrule bound-value-of-bound-*
  (equal (bound-value (bound-* x y))
         (acl2::* (bound-value x) (bound-value y)))
  :enable bound-*)

(defrule associativity-of-bound-*
  (equal (bound-* (bound-* x y) z)
         (bound-* x y z))
  :enable (equal-of-bounds
           bound-finitep-of-bound-*
           bound-closedp-of-bound-*))

(defrule commutativity-of-bound-*
  (equal (bound-* y x)
         (bound-* x y))
  :enable (equal-of-bounds
           bound-finitep-of-bound-*
           bound-closedp-of-bound-*))

(defrule commutativity-2-of-bound-*
  (equal (bound-* y x z)
         (bound-* x y z))
  :enable (equal-of-bounds
           bound-finitep-of-bound-*
           bound-closedp-of-bound-*))

(defrule bound-*-of-closed-0
  (equal (bound-* (closed 0) y)
         (closed 0))
  :enable bound-*)

(defrule bound-*-of-arg1-and-closed-0
  (equal (bound-* x (closed 0))
         (closed 0)))

(defrule bound-*-of-closed-1
  (equal (bound-* (closed 1) y)
         (bound-fix y))
  :enable (equal-of-bounds
           bound-finitep-of-bound-*
           bound-closedp-of-bound-*))

(defrule bound-*-of-arg1-and-closed-1
  (equal (bound-* x (closed 1))
         (bound-fix x)))

(defruled bound-*-of-nil
  (equal (bound-* nil y)
         (if (and (bound-closedp y)
                  (equal (bound-value y) 0))
             (closed 0)
           nil))
  :enable bound-*)

(defruled bound-*-of-arg1-and-nil
  (equal (bound-* x nil)
         (if (and (bound-closedp x)
                  (equal (bound-value x) 0))
             (closed 0)
           nil))
  :enable bound-*)

(defrule bound-*-of-closed-and-closed
  (equal (bound-* (closed x) (closed y))
         (closed (acl2::* (rfix x) (rfix y))))
  :enable bound-*)

(defrule bound-*-of-closed-and-open
  (equal (bound-* (closed x) (open y))
         (if (equal (rfix x) 0)
             (closed 0)
           (open (acl2::* (rfix x) (rfix y)))))
  :enable bound-*)

(defrule bound-*-of-open-and-closed
  (equal (bound-* (open x) (closed y))
         (if (equal (rfix y) 0)
             (closed 0)
           (open (acl2::* (rfix x) (rfix y))))))

(defrule bound-*-of-open-and-open
  (equal (bound-* (open x) (open y))
         (open (acl2::* (rfix x) (rfix y))))
  :enable bound-*)

(defrule bound-*-of-bound--
  (equal (bound-* (bound-- x) y)
         (bound-- (bound-* x y)))
  :enable (equal-of-bounds
           bound-finitep-of-bound-*
           bound-closedp-of-bound-*))

(defrule bound-*-of-arg1-and-bound--
  (equal (bound-* x (bound-- y))
         (bound-- (bound-* x y)))
  :enable (equal-of-bounds
           bound-finitep-of-bound-*
           bound-closedp-of-bound-*))

;;;;;;;;;;;;;;;;;;;;

(defrule lower-inp-of-*-and-bound-*
  (implies (and (rationalp a)
                (rationalp b)
                (lower-inp (double-rewrite a) x)
                (lower-inp (double-rewrite b) y)
                (lower<= (closed 0) x)
                (lower<= (closed 0) y))
           (lower-inp (acl2::* a b)
                      (bound-* x y)))
  :enable (lower-inp
           bound-*))

(defrule upper-inp-of-*-and-bound-*
  (implies (and (rationalp a)
                (rationalp b)
                (<= 0 a)
                (<= 0 b)
                (upper-inp (double-rewrite a) x)
                (upper-inp (double-rewrite b) y))
           (upper-inp (acl2::* a b)
                      (bound-* x y)))
  :enable (upper-inp
           bound-*))

;;;;;;;;;;;;;;;;;;;;

(defrule consistentp-of-bound-*-and-bound-*
  (implies (and (consistentp lower0 upper0)
                (consistentp lower1 upper1)
                (lower<= (closed 0) lower0)
                (lower<= (closed 0) lower1))
           (consistentp (bound-* lower0 lower1)
                        (bound-* upper0 upper1)))
  :enable (consistentp
           lower<=
           bound-*))

;;;;;;;;;;;;;;;;;;;;

;; The sign of a product, from the sides and signs of the two bounds.

(defrule lower<=-of-closed-0-and-bound-*
  (implies (and (lower<= (closed 0) x)
                (lower<= (closed 0) y))
           (lower<= (closed 0) (bound-* x y)))
  :enable (lower<=
           bound-*))

(defrule upper<=-of-closed-0-and-bound-*-when-upper<=
  (implies (and (upper<= (closed 0) x)
                (upper<= (closed 0) y))
           (upper<= (closed 0) (bound-* x y)))
  :enable (upper<=
           bound-*))

(defrule upper<=-of-closed-0-and-bound-*-when-lower<=
  (implies (and (lower<= x (closed 0))
                (lower<= y (closed 0)))
           (upper<= (closed 0) (bound-* x y)))
  :enable (upper<=
           lower<=
           bound-*))

(defrule lower<=-of-bound-*-and-closed-0-when-upper<=-and-lower<=
  (implies (and (upper<= (closed 0) x)
                (lower<= y (closed 0)))
           (lower<= (bound-* x y) (closed 0)))
  :enable (upper<=
           lower<=
           bound-*))

(defrule lower<=-of-bound-*-and-closed-0-when-lower<=-and-upper<=
  (implies (and (lower<= x (closed 0))
                (upper<= (closed 0) y))
           (lower<= (bound-* x y) (closed 0)))
  :enable (upper<=
           lower<=
           bound-*))

(defrule lower-inp-of-0-and-bound-*
  (implies (and (lower<= (closed 0) x)
                (lower<= (closed 0) y))
           (equal (lower-inp 0 (bound-* x y))
                  (or (lower-inp 0 x)
                      (lower-inp 0 y))))
  :enable (lower-inp
           lower<=
           bound-*))

;;;;;;;;;;;;;;;;;;;;

;; The product with a positive closed bound.

(defrule lower-inp-of-arg1-and-bound-*-of-closed
  (implies (< 0 (rfix c))
           (equal (lower-inp r (bound-* (closed c) y))
                  (lower-inp (acl2::/ (rfix r) (rfix c)) y)))
  :enable (lower-inp
           bound-*))

(defrule upper-inp-of-arg1-and-bound-*-of-closed
  (implies (< 0 (rfix c))
           (equal (upper-inp r (bound-* (closed c) y))
                  (upper-inp (acl2::/ (rfix r) (rfix c)) y)))
  :enable (upper-inp
           bound-*))

(defrule consistentp-of-bound-*-of-closed-and-bound-*-of-closed
  (implies (< 0 (rfix c))
           (equal (consistentp (bound-* (closed c) lower)
                               (bound-* (closed c) upper))
                  (consistentp lower upper)))
  :enable (consistentp
           bound-*))

;;;;;;;;;;;;;;;;;;;;

;; A positive rational that a product of two bounds admits lies between one
;; bound and the rational divided by the other.

(defruled consistentp-of-arg1-and-bound-*-of-closed-and-bound-/
  (implies (and (< 0 (rfix r))
                (lower<= (closed 0) x)
                (lower<= (closed 0) y)
                (lower-inp r (bound-* x y)))
           (consistentp x (bound-* (closed r) (bound-/ y))))
  :enable (consistentp
           lower-inp
           lower<=
           bound-*
           bound-/))

(defruled consistentp-of-bound-*-of-closed-and-bound-/
  (implies (and (< 0 (rfix r))
                (upper<= (closed 0) x)
                (upper<= (closed 0) y)
                (upper-inp r (bound-* x y)))
           (consistentp (bound-* (closed r) (bound-/ y)) x))
  :enable (consistentp
           upper-inp
           upper<=
           bound-*
           bound-/))
