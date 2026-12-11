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

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "inp"))
(local (include-book "consistent"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-complement ((bound boundp))
  :guard (bound-finitep bound)
  :returns (complement boundp)
  :parents (bounds)
  :short "The bound that admits exactly the rationals a finite bound excludes."
  :long
  (xdoc::topstring-p
   "The complement of a closed bound is the open bound with the same value,
    and the complement of an open bound
    is the closed bound with the same value.
    Read as an upper bound,
    the complement of a lower bound admits a rational
    exactly when the lower bound does not,
    and likewise with the two sides exchanged
    (see @(tsee lower-inp) and @(tsee upper-inp)).
    The infinite bound excludes no rational, so it has no complement.
    If the bound is infinite (contrary to the guard),
    we logically return the infinite bound.")
  (mbe :logic (cond ((bound-closedp bound) (open (bound-value bound)))
                    ((bound-finitep bound) (closed (bound-value bound)))
                    (t nil))
       :exec (if (bound-closedp bound)
                 (open (bound-value bound))
               (closed (bound-value bound))))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-complement-type-prescription
  (boundp (bound-complement bound))
  :rule-classes ((:type-prescription :typed-term (bound-complement bound))))

(defrule bound-complement-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-complement bound0)
                  (bound-complement bound1)))
  :rule-classes :congruence
  :enable bound-complement)

(defrule bound-complement-of-closed
  (equal (bound-complement (closed value))
         (open value))
  :enable bound-complement)

(defrule bound-complement-of-open
  (equal (bound-complement (open value))
         (closed value))
  :enable bound-complement)

(defruled bound-complement-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (equal (bound-complement bound)
                  nil))
  :enable bound-complement)

(defrule bound-complement-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (equal (bound-complement bound)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-complement-when-not-bound-finitep)

(defrule bound-finitep-of-bound-complement
  (equal (bound-finitep (bound-complement bound))
         (bound-finitep bound))
  :enable bound-complement)

(defrule bound-closedp-of-bound-complement
  (equal (bound-closedp (bound-complement bound))
         (and (bound-finitep bound)
              (not (bound-closedp bound))))
  :enable bound-complement)

(defrule bound-value-of-bound-complement
  (equal (bound-value (bound-complement bound))
         (bound-value bound))
  :enable bound-complement)

(defrule bound-complement-of-bound-complement
  (equal (bound-complement (bound-complement bound))
         (bound-fix bound))
  :enable bound-complement)

;;;;;;;;;;;;;;;;;;;;

(defrule upper-inp-of-arg1-and-bound-complement
  (equal (upper-inp r (bound-complement bound))
         (not (and (bound-finitep bound)
                   (lower-inp r bound))))
  :enable (upper-inp
           lower-inp))

(defrule lower-inp-of-arg1-and-bound-complement
  (equal (lower-inp r (bound-complement bound))
         (not (and (bound-finitep bound)
                   (upper-inp r bound))))
  :enable (lower-inp
           upper-inp))

(defrule upper<=-of-bound-complement-and-bound-complement
  (implies (and (bound-finitep x)
                (bound-finitep y))
           (equal (upper<= (bound-complement x) (bound-complement y))
                  (lower<= x y)))
  :enable (upper<=
           lower<=))

(defrule lower<=-of-bound-complement-and-bound-complement
  (implies (and (bound-finitep x)
                (bound-finitep y))
           (equal (lower<= (bound-complement x) (bound-complement y))
                  (upper<= x y)))
  :enable (lower<=
           upper<=))

(defrule consistentp-of-arg1-and-bound-complement
  (equal (consistentp lower (bound-complement bound))
         (not (and (bound-finitep bound)
                   (lower<= bound lower))))
  :enable (consistentp
           lower<=))

(defrule consistentp-of-bound-complement
  (equal (consistentp (bound-complement bound) upper)
         (not (and (bound-finitep bound)
                   (upper<= upper bound))))
  :enable (consistentp
           upper<=))

(defrule lower-inp-of-consistentp-witness-when-upper<=-of-bound-complement
  (implies (and (consistentp lower upper)
                (upper<= upper (bound-complement bound)))
           (equal (lower-inp (consistentp-witness lower upper) bound)
                  (not (bound-finitep bound))))
  :disable upper-inp-of-consistentp-witness-when-upper<=
  :use (:instance upper-inp-of-consistentp-witness-when-upper<=
                  (upper0 upper)
                  (upper1 (bound-complement bound))))

(defrule upper-inp-of-consistentp-witness-when-lower<=-of-bound-complement
  (implies (and (consistentp lower upper)
                (lower<= (bound-complement bound) lower))
           (equal (upper-inp (consistentp-witness lower upper) bound)
                  (not (bound-finitep bound))))
  :disable lower-inp-of-consistentp-witness-when-lower<=
  :use (:instance lower-inp-of-consistentp-witness-when-lower<=
                  (lower0 (bound-complement bound))
                  (lower1 lower)))
