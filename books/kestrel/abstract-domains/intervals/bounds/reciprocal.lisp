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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel rfix-of-/
  (equal (rfix (acl2::/ x))
         (acl2::/ (rfix (double-rewrite x))))
  :enable rfix)

(defrulel equal-of---and-0
  (implies (rationalp x)
           (equal (equal (acl2::- x) 0)
                  (equal x 0))))

;; An order comparison against a reciprocal, as a comparison of a product
;; against 1.

(defrulel <-of-/
  (implies (and (rationalp x)
                (rationalp y))
           (equal (< (acl2::/ x) y)
                  (cond ((< 0 x) (< 1 (acl2::* x y)))
                        ((equal x 0) (< 0 y))
                        (t (< (acl2::* x y) 1)))))
  :disable acl2::<-of-*-of-/-arg1
  :use (:instance acl2::<-of-*-of-/-arg1
                  (x 1)
                  (y x)
                  (z y)))

(defrulel <-of-arg1-and-/
  (implies (and (rationalp x)
                (rationalp y))
           (equal (< y (acl2::/ x))
                  (cond ((< 0 x) (< (acl2::* x y) 1))
                        ((equal x 0) (< y 0))
                        (t (< 1 (acl2::* x y))))))
  :disable acl2::<-of-*-of-/-arg2
  :use (:instance acl2::<-of-*-of-/-arg2
                  (x 1)
                  (y x)
                  (z y)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-/ ((x boundp))
  :returns (reciprocal boundp)
  :parents (bounds)
  :short "Take the reciprocal of a bound."
  :long
  (xdoc::topstring
   (xdoc::p
    "The reciprocal of a finite bound with a nonzero value
     has the reciprocal of that value,
     and it is closed when the bound is closed.
     The reciprocal of the infinite bound is the open bound @('0').
     The reciprocal of a bound with value @('0'), closed or open,
     is the infinite bound.")
   (xdoc::p
    "Like negation (see @(tsee bound--)),
     the reciprocal exchanges the two sides,
     but only among rationals of one sign.
     For instance, the reciprocal of a lower bound at or above @('0')
     is an upper bound,
     which admits a positive rational exactly when
     the lower bound admits the reciprocal of that rational.
     See @(tsee /) for the general case."))
  (cond ((not (bound-finitep x))
         (open 0))
        ((= (bound-value x) 0)
         nil)
        ((bound-closedp x)
         (closed (acl2::/ (bound-value x))))
        (t (open (acl2::/ (bound-value x)))))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e bound-/)))

(defrule bound-/-type-prescription
  (boundp (bound-/ x))
  :rule-classes ((:type-prescription :typed-term (bound-/ x))))

(defrule bound-/-when-bound-equiv-congruence
  (implies (bound-equiv x0 x1)
           (equal (bound-/ x0)
                  (bound-/ x1)))
  :rule-classes :congruence
  :enable bound-/)

(defruled bound-finitep-of-bound-/
  (equal (bound-finitep (bound-/ x))
         (or (not (bound-finitep x))
             (not (equal (bound-value x) 0))))
  :enable bound-/)

(defruled bound-closedp-of-bound-/
  (equal (bound-closedp (bound-/ x))
         (and (bound-closedp x)
              (not (equal (bound-value x) 0))))
  :enable bound-/)

(defrule bound-value-of-bound-/
  (equal (bound-value (bound-/ x))
         (acl2::/ (bound-value x)))
  :enable bound-/)

(defrule bound-/-of-nil
  (equal (bound-/ nil)
         (open 0))
  :enable bound-/)

(defrule bound-/-of-closed
  (equal (bound-/ (closed value))
         (if (equal (rfix value) 0)
             nil
           (closed (acl2::/ (rfix value)))))
  :enable bound-/)

(defrule bound-/-of-open
  (equal (bound-/ (open value))
         (if (equal (rfix value) 0)
             nil
           (open (acl2::/ (rfix value)))))
  :enable bound-/)

(defruled bound-/-of-bound-/
  (equal (bound-/ (bound-/ x))
         (if (and (bound-closedp x)
                  (equal (bound-value x) 0))
             (open 0)
           (bound-fix x)))
  :enable (equal-of-bounds
           bound-finitep-of-bound-/
           bound-closedp-of-bound-/))

(defrule bound-/-of-bound--
  (equal (bound-/ (bound-- x))
         (bound-- (bound-/ x)))
  :enable (equal-of-bounds
           bound-finitep-of-bound-/
           bound-closedp-of-bound-/))

;;;;;;;;;;;;;;;;;;;;

;; The side of 0 that a reciprocal lies on.

(defrule lower<=-of-closed-0-and-bound-/
  (equal (lower<= (closed 0) (bound-/ x))
         (not (upper<= x (closed 0))))
  :enable (lower<=
           upper<=
           bound-/))

(defrule upper<=-of-bound-/-and-closed-0
  (equal (upper<= (bound-/ x) (closed 0))
         (not (lower<= (closed 0) x)))
  :enable (lower<=
           upper<=
           bound-/))

;;;;;;;;;;;;;;;;;;;;

(defrule upper-inp-of-arg1-and-bound-/-when-lower<=
  (implies (lower<= (closed 0) x)
           (equal (upper-inp r (bound-/ x))
                  (or (<= (rfix r) 0)
                      (lower-inp (acl2::/ r) x))))
  :enable (upper-inp
           lower-inp
           lower<=
           bound-/))

(defrule upper-inp-of-arg1-and-bound-/-when-not-lower<=
  (implies (not (lower<= (closed 0) x))
           (equal (upper-inp r (bound-/ x))
                  (and (< (rfix r) 0)
                       (lower-inp (acl2::/ r) x))))
  :enable (upper-inp
           lower-inp
           lower<=
           bound-/))

(defrule lower-inp-of-arg1-and-bound-/-when-upper<=
  (implies (upper<= x (closed 0))
           (equal (lower-inp r (bound-/ x))
                  (or (<= 0 (rfix r))
                      (upper-inp (acl2::/ r) x))))
  :enable (lower-inp
           upper-inp
           upper<=
           bound-/))

(defrule lower-inp-of-arg1-and-bound-/-when-not-upper<=
  (implies (not (upper<= x (closed 0)))
           (equal (lower-inp r (bound-/ x))
                  (and (< 0 (rfix r))
                       (upper-inp (acl2::/ r) x))))
  :enable (lower-inp
           upper-inp
           upper<=
           bound-/))

;;;;;;;;;;;;;;;;;;;;

(defrule consistentp-of-bound-/-and-bound-/-when-lower<=
  (implies (and (consistentp lower upper)
                (lower<= (closed 0) lower))
           (consistentp (bound-/ upper) (bound-/ lower)))
  :enable (consistentp
           lower<=
           bound-/))

(defrule consistentp-of-bound-/-and-bound-/-when-upper<=
  (implies (and (consistentp lower upper)
                (upper<= upper (closed 0)))
           (consistentp (bound-/ upper) (bound-/ lower)))
  :enable (consistentp
           upper<=
           bound-/))
