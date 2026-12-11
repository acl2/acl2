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
(include-book "min-max-defs")
(include-book "inp-defs")
(include-book "consistent-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "min-max"))
(local (include-book "inp"))
(local (include-book "consistent"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel <-of-+-of-arg1-and--
  (equal (< (acl2::+ x (acl2::- y)) z)
         (< x (acl2::+ y z)))
  :cases ((< (acl2::+ x (acl2::- y)) z)))

(defrulel <-of-arg1-and-+-of-arg1-and--
  (equal (< z (acl2::+ x (acl2::- y)))
         (< (acl2::+ y z) x))
  :cases ((< z (acl2::+ x (acl2::- y)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc bound-+
  :parents (bounds)
  :short "Add two or more bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "The sum is finite when every bound is finite,
     in which case its value is the sum of their values.
     It is closed when every bound is closed.")
   (xdoc::p
    "The sum of lower bounds
     is the greatest lower bound on the sums of the rationals they admit,
     and likewise for upper bounds.")
   (xdoc::p
    "@('bound-+') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-bound-+$inline).
     With no arguments, it returns the closed bound @('0');
     with one, it returns the @(tsee bound-fix) of that argument.")))

(define binary-bound-+$inline
  ((x boundp)
   (y boundp))
  :returns (sum boundp)
  :parents (bound-+)
  :short "Add two bounds."
  (cond ((or (not (bound-finitep x))
             (not (bound-finitep y)))
         nil)
        ((and (bound-closedp x)
              (bound-closedp y))
         (closed (acl2::+ (bound-value x) (bound-value y))))
        (t (open (acl2::+ (bound-value x) (bound-value y))))))

(defmacro bound-+ (&rest bounds)
  (if (endp bounds)
      '(closed 0)
    (if (rest bounds)
        (xxxjoin 'binary-bound-+$inline bounds)
      (list 'bound-fix (first bounds)))))

(add-macro-fn bound-+ binary-bound-+$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-+-type-prescription
  (boundp (bound-+ x y))
  :rule-classes ((:type-prescription :typed-term (bound-+ x y))))

(defrule bound-+-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (bound-+ x0 y)
                  (bound-+ x1 y)))
  :rule-classes :congruence
  :enable bound-+)

(defrule bound-+-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (bound-+ x y0)
                  (bound-+ x y1)))
  :rule-classes :congruence
  :enable bound-+)

(defrule bound-finitep-of-bound-+
  (equal (bound-finitep (bound-+ x y))
         (and (bound-finitep x)
              (bound-finitep y)))
  :enable bound-+)

(defrule bound-closedp-of-bound-+
  (equal (bound-closedp (bound-+ x y))
         (and (bound-closedp x)
              (bound-closedp y)))
  :enable bound-+)

(defruled bound-value-of-bound-+
  (equal (bound-value (bound-+ x y))
         (if (and (bound-finitep x)
                  (bound-finitep y))
             (acl2::+ (bound-value x) (bound-value y))
           0))
  :enable bound-+)

(defrule bound-value-of-bound-+-when-bound-finitep
  (implies (and (bound-finitep x)
                (bound-finitep y))
           (equal (bound-value (bound-+ x y))
                  (acl2::+ (bound-value x) (bound-value y))))
  :enable bound-value-of-bound-+)

(defrule associativity-of-bound-+
  (equal (bound-+ (bound-+ x y) z)
         (bound-+ x y z))
  :enable (equal-of-bounds
           bound-value-of-bound-+))

(defrule commutativity-of-bound-+
  (equal (bound-+ y x)
         (bound-+ x y))
  :enable (equal-of-bounds
           bound-value-of-bound-+))

(defrule commutativity-2-of-bound-+
  (equal (bound-+ y x z)
         (bound-+ x y z))
  :enable (equal-of-bounds
           bound-value-of-bound-+))

(defrule bound-+-of-nil
  (equal (bound-+ nil y)
         nil)
  :enable bound-+)

(defrule bound-+-of-arg1-and-nil
  (equal (bound-+ x nil)
         nil))

(defrule bound-+-of-closed-0
  (equal (bound-+ (closed 0) y)
         (bound-fix y))
  :enable (equal-of-bounds
           bound-value-of-bound-+))

(defrule bound-+-of-arg1-and-closed-0
  (equal (bound-+ x (closed 0))
         (bound-fix x)))

(defrule bound-+-of-closed-and-closed
  (equal (bound-+ (closed x) (closed y))
         (closed (acl2::+ (rfix x) (rfix y))))
  :enable bound-+)

(defrule bound-+-of-closed-and-open
  (equal (bound-+ (closed x) (open y))
         (open (acl2::+ (rfix x) (rfix y))))
  :enable bound-+)

(defrule bound-+-of-open-and-closed
  (equal (bound-+ (open x) (closed y))
         (open (acl2::+ (rfix x) (rfix y)))))

(defrule bound-+-of-open-and-open
  (equal (bound-+ (open x) (open y))
         (open (acl2::+ (rfix x) (rfix y))))
  :enable bound-+)

;;;;;;;;;;;;;;;;;;;;

(defruled lower-monotonicity-of-bound-+-left
  (implies (lower<= x0 x1)
           (lower<= (bound-+ x0 y)
                    (bound-+ x1 y)))
  :enable lower<=)

(defruled lower-monotonicity-of-bound-+-right
  (implies (lower<= y0 y1)
           (lower<= (bound-+ x y0)
                    (bound-+ x y1)))
  :enable lower<=)

(defrule lower-monotonicity-of-bound-+
  (implies (and (lower<= x0 x1)
                (lower<= y0 y1))
           (lower<= (bound-+ x0 y0)
                    (bound-+ x1 y1)))
  :enable lower<=)

(defrule lower-inp-of-+-and-bound-+
  (implies (and (rationalp a)
                (rationalp b)
                (lower-inp (double-rewrite a) x)
                (lower-inp (double-rewrite b) y))
           (lower-inp (acl2::+ a b)
                      (bound-+ x y)))
  :enable lower-inp)

;;;;;;;;;;;;;;;;;;;;

(defruled upper-monotonicity-of-bound-+-left
  (implies (upper<= x0 x1)
           (upper<= (bound-+ x0 y)
                    (bound-+ x1 y)))
  :enable upper<=)

(defruled upper-monotonicity-of-bound-+-right
  (implies (upper<= y0 y1)
           (upper<= (bound-+ x y0)
                    (bound-+ x y1)))
  :enable upper<=)

(defrule upper-monotonicity-of-bound-+
  (implies (and (upper<= x0 x1)
                (upper<= y0 y1))
           (upper<= (bound-+ x0 y0)
                    (bound-+ x1 y1)))
  :enable upper<=)

(defrule upper-inp-of-+-and-bound-+
  (implies (and (rationalp a)
                (rationalp b)
                (upper-inp (double-rewrite a) x)
                (upper-inp (double-rewrite b) y))
           (upper-inp (acl2::+ a b)
                      (bound-+ x y)))
  :enable upper-inp)

;;;;;;;;;;;;;;;;;;;;

(defrule consistentp-of-bound-+-and-bound-+
  (implies (and (consistentp lower0 upper0)
                (consistentp lower1 upper1))
           (consistentp (bound-+ lower0 lower1)
                        (bound-+ upper0 upper1)))
  :enable consistentp)

;;;;;;;;;;;;;;;;;;;;

(defrule lower-inp-of-arg1-and-bound-+-of-closed
  (equal (lower-inp r (bound-+ (closed value) y))
         (lower-inp (acl2::- (rfix r) (rfix value)) y))
  :enable lower-inp)

(defrule lower-inp-of-arg1-and-bound-+-of-arg1-and-closed
  (equal (lower-inp r (bound-+ x (closed value)))
         (lower-inp (acl2::- (rfix r) (rfix value)) x))
  :enable lower-inp)

(defrule upper-inp-of-arg1-and-bound-+-of-closed
  (equal (upper-inp r (bound-+ (closed value) y))
         (upper-inp (acl2::- (rfix r) (rfix value)) y))
  :enable upper-inp)

(defrule upper-inp-of-arg1-and-bound-+-of-arg1-and-closed
  (equal (upper-inp r (bound-+ x (closed value)))
         (upper-inp (acl2::- (rfix r) (rfix value)) x))
  :enable upper-inp)

;;;;;;;;;;;;;;;;;;;;

(defruled bound-+-of-arg1-and-lower-min
  (equal (bound-+ x (lower-min y z))
         (lower-min (bound-+ x y) (bound-+ x z)))
  :enable (lower-min
           bound-equiv)
  :use (:instance antisymmetry-of-lower<=-weak
                  (x (bound-+ x y))
                  (y (bound-+ x z))))

(defruled bound-+-of-arg1-and-lower-max
  (equal (bound-+ x (lower-max y z))
         (lower-max (bound-+ x y) (bound-+ x z)))
  :enable (lower-max
           bound-equiv)
  :use (:instance antisymmetry-of-lower<=-weak
                  (x (bound-+ x y))
                  (y (bound-+ x z))))

(defruled bound-+-of-arg1-and-upper-min
  (equal (bound-+ x (upper-min y z))
         (upper-min (bound-+ x y) (bound-+ x z)))
  :enable (upper-min
           bound-equiv)
  :use (:instance antisymmetry-of-upper<=-weak
                  (x (bound-+ x y))
                  (y (bound-+ x z))))

(defruled bound-+-of-arg1-and-upper-max
  (equal (bound-+ x (upper-max y z))
         (upper-max (bound-+ x y) (bound-+ x z)))
  :enable (upper-max
           bound-equiv)
  :use (:instance antisymmetry-of-upper<=-weak
                  (x (bound-+ x y))
                  (y (bound-+ x z))))
