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

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "min-max"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lower-inp
  ((r rationalp)
   (bound boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "Check that a rational satisfies a lower bound."
  :long
  (xdoc::topstring-p
   "The infinite bound admits every rational.
    A closed bound admits the rationals greater than or equal to its value.
    An open bound admits the rationals strictly greater than its value.")
  (or (not (bound-finitep bound))
      (let ((value (bound-value bound))
            (r (rational-fix r)))
        (if (bound-closedp bound)
            (<= value r)
          (< value r)))))

;;;;;;;;;;;;;;;;;;;;

(defrule lower-inp-when-rational-equiv-congruence
  (implies (rational-equiv r0 r1)
           (equal (lower-inp r0 bound)
                  (lower-inp r1 bound)))
  :rule-classes :congruence
  :enable lower-inp)

(defrule lower-inp-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (lower-inp r bound0)
                  (lower-inp r bound1)))
  :rule-classes :congruence
  :enable lower-inp)

(defrule lower-inp-of-arg1-and-nil
  (lower-inp r nil)
  :enable lower-inp)

(defrule lower-inp-of-arg1-and-closed
  (equal (lower-inp r (closed value))
         (<= (rfix value) (rfix r)))
  :enable lower-inp)

(defrule lower-inp-of-arg1-and-open
  (equal (lower-inp r (open value))
         (< (rfix value) (rfix r)))
  :enable lower-inp)

(defruled lower-inp-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (lower-inp r bound))
  :enable lower-inp)

(defrule lower-inp-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (lower-inp r bound))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-inp-when-not-bound-finitep)

(defrule lower-inp-of-bound-value
  (equal (lower-inp (bound-value bound) bound)
         (or (bound-closedp bound)
             (not (bound-finitep bound))))
  :enable lower-inp)

(defruled lower-inp-becomes-lower<=
  (equal (lower-inp r bound)
         (lower<= bound (closed r)))
  :enable (lower-inp
           lower<=))

(defrule lower-inp-when-lower<=
  (implies (and (lower<= x y)
                (lower-inp r y))
           (lower-inp r x))
  :enable (lower-inp
           lower<=))

(defruled lower-inp-when-lower-inp-and-<=
  (implies (and (lower-inp r bound)
                (<= (rfix r) (rfix s)))
           (lower-inp s bound))
  :enable lower-inp)

(defruled lower-inp-of-arg1-and-lower-min
  (equal (lower-inp r (lower-min x y))
         (or (lower-inp r x)
             (lower-inp r y)))
  :enable (lower-min
           lower-inp))

(defrule lower-inp-of-arg1-and-lower-max
  (equal (lower-inp r (lower-max x y))
         (and (lower-inp r x)
              (lower-inp r y)))
  :enable (lower-max
           lower-inp
           lower<=))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define upper-inp
  ((r rationalp)
   (bound boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "Check that a rational satisfies an upper bound."
  :long
  (xdoc::topstring-p
   "The infinite bound admits every rational.
    A closed bound admits the rationals less than or equal to its value.
    An open bound admits the rationals strictly less than its value.")
  (or (not (bound-finitep bound))
      (let ((value (bound-value bound))
            (r (rational-fix r)))
        (if (bound-closedp bound)
            (<= r value)
          (< r value)))))

;;;;;;;;;;;;;;;;;;;;

(defrule upper-inp-when-rational-equiv-congruence
  (implies (rational-equiv r0 r1)
           (equal (upper-inp r0 bound)
                  (upper-inp r1 bound)))
  :rule-classes :congruence
  :enable upper-inp)

(defrule upper-inp-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (upper-inp r bound0)
                  (upper-inp r bound1)))
  :rule-classes :congruence
  :enable upper-inp)

(defrule upper-inp-of-arg1-and-nil
  (upper-inp r nil)
  :enable upper-inp)

(defrule upper-inp-of-arg1-and-closed
  (equal (upper-inp r (closed value))
         (<= (rfix r) (rfix value)))
  :enable upper-inp)

(defrule upper-inp-of-arg1-and-open
  (equal (upper-inp r (open value))
         (< (rfix r) (rfix value)))
  :enable upper-inp)

(defruled upper-inp-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (upper-inp r bound))
  :enable upper-inp)

(defrule upper-inp-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (upper-inp r bound))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-inp-when-not-bound-finitep)

(defrule upper-inp-of-bound-value
  (equal (upper-inp (bound-value bound) bound)
         (or (bound-closedp bound)
             (not (bound-finitep bound))))
  :enable upper-inp)

(defruled upper-inp-becomes-upper<=
  (equal (upper-inp r bound)
         (upper<= (closed r) bound))
  :enable (upper-inp
           upper<=))

(defrule upper-inp-when-upper<=
  (implies (and (upper<= x y)
                (upper-inp r x))
           (upper-inp r y))
  :enable (upper-inp
           upper<=))

(defruled upper-inp-when-upper-inp-and-<=
  (implies (and (upper-inp r bound)
                (<= (rfix s) (rfix r)))
           (upper-inp s bound))
  :enable upper-inp)

(defrule upper-inp-of-arg1-and-upper-min
  (equal (upper-inp r (upper-min x y))
         (and (upper-inp r x)
              (upper-inp r y)))
  :enable (upper-min
           upper-inp
           upper<=))

(defruled upper-inp-of-arg1-and-upper-max
  (equal (upper-inp r (upper-max x y))
         (or (upper-inp r x)
             (upper-inp r y)))
  :enable (upper-max
           upper-inp))
