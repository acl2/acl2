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

(define lower-in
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

(defrule lower-in-when-rational-equiv-congruence
  (implies (rational-equiv r0 r1)
           (equal (lower-in r0 bound)
                  (lower-in r1 bound)))
  :rule-classes :congruence
  :enable lower-in)

(defrule lower-in-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (lower-in r bound0)
                  (lower-in r bound1)))
  :rule-classes :congruence
  :enable lower-in)

(defrule lower-in-of-arg1-and-nil
  (lower-in r nil)
  :enable lower-in)

(defrule lower-in-of-arg1-and-closed
  (equal (lower-in r (closed value))
         (<= (rfix value) (rfix r)))
  :enable lower-in)

(defrule lower-in-of-arg1-and-open
  (equal (lower-in r (open value))
         (< (rfix value) (rfix r)))
  :enable lower-in)

(defruled lower-in-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (lower-in r bound))
  :enable lower-in)

(defrule lower-in-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (lower-in r bound))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-in-when-not-bound-finitep)

(defrule lower-in-of-bound-value
  (equal (lower-in (bound-value bound) bound)
         (or (bound-closedp bound)
             (not (bound-finitep bound))))
  :enable lower-in)

(defruled lower-in-becomes-lower<=
  (equal (lower-in r bound)
         (lower<= bound (closed r)))
  :enable (lower-in
           lower<=))

(defrule lower-in-when-lower<=
  (implies (and (lower<= x y)
                (lower-in r y))
           (lower-in r x))
  :enable (lower-in
           lower<=))

(defruled lower-in-when-lower-in-and-<=
  (implies (and (lower-in r bound)
                (<= (rfix r) (rfix s)))
           (lower-in s bound))
  :enable lower-in)

(defruled lower-in-of-arg1-and-lower-min
  (equal (lower-in r (lower-min x y))
         (or (lower-in r x)
             (lower-in r y)))
  :enable (lower-min
           lower-in))

(defrule lower-in-of-arg1-and-lower-max
  (equal (lower-in r (lower-max x y))
         (and (lower-in r x)
              (lower-in r y)))
  :enable (lower-max
           lower-in
           lower<=))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define upper-in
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

(defrule upper-in-when-rational-equiv-congruence
  (implies (rational-equiv r0 r1)
           (equal (upper-in r0 bound)
                  (upper-in r1 bound)))
  :rule-classes :congruence
  :enable upper-in)

(defrule upper-in-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (upper-in r bound0)
                  (upper-in r bound1)))
  :rule-classes :congruence
  :enable upper-in)

(defrule upper-in-of-arg1-and-nil
  (upper-in r nil)
  :enable upper-in)

(defrule upper-in-of-arg1-and-closed
  (equal (upper-in r (closed value))
         (<= (rfix r) (rfix value)))
  :enable upper-in)

(defrule upper-in-of-arg1-and-open
  (equal (upper-in r (open value))
         (< (rfix r) (rfix value)))
  :enable upper-in)

(defruled upper-in-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (upper-in r bound))
  :enable upper-in)

(defrule upper-in-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (upper-in r bound))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-in-when-not-bound-finitep)

(defrule upper-in-of-bound-value
  (equal (upper-in (bound-value bound) bound)
         (or (bound-closedp bound)
             (not (bound-finitep bound))))
  :enable upper-in)

(defruled upper-in-becomes-upper<=
  (equal (upper-in r bound)
         (upper<= (closed r) bound))
  :enable (upper-in
           upper<=))

(defrule upper-in-when-upper<=
  (implies (and (upper<= x y)
                (upper-in r x))
           (upper-in r y))
  :enable (upper-in
           upper<=))

(defruled upper-in-when-upper-in-and-<=
  (implies (and (upper-in r bound)
                (<= (rfix s) (rfix r)))
           (upper-in s bound))
  :enable upper-in)

(defrule upper-in-of-arg1-and-upper-min
  (equal (upper-in r (upper-min x y))
         (and (upper-in r x)
              (upper-in r y)))
  :enable (upper-min
           upper-in
           upper<=))

(defruled upper-in-of-arg1-and-upper-max
  (equal (upper-in r (upper-max x y))
         (or (upper-in r x)
             (upper-in r y)))
  :enable (upper-max
           upper-in))
