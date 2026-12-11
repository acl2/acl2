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
(include-book "min-max-defs")
(include-book "inp-defs")
(include-book "add-defs")
(include-book "negate-defs")
(include-book "multiply-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "min-max"))
(local (include-book "inp"))
(local (include-book "add"))
(local (include-book "negate"))
(local (include-book "multiply"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-integralp ((bound boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "Check that a bound is infinite, or closed with an integer value."
  :long
  (xdoc::topstring-p
   "Among the integers, every bound admits the same integers
    as some integral bound (see @(tsee lower-tighten)
    and @(tsee upper-tighten)).
    An interval whose bounds are integral
    is an integral interval (see @(tsee integralp)).")
  (or (not (bound-finitep bound))
      (and (bound-closedp bound)
           (integerp (bound-value bound))))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-integralp-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-integralp bound0)
                  (bound-integralp bound1)))
  :rule-classes :congruence
  :enable bound-integralp)

(defrule bound-integralp-of-nil
  (bound-integralp nil))

(defrule bound-integralp-of-closed
  (equal (bound-integralp (closed value))
         (integerp (rfix value)))
  :enable bound-integralp)

(defrule bound-integralp-of-open
  (not (bound-integralp (open value)))
  :enable bound-integralp)

(defruled bound-integralp-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (bound-integralp bound))
  :enable bound-integralp)

(defrule bound-integralp-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (bound-integralp bound))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-integralp-when-not-bound-finitep)

(defruled bound-closedp-when-bound-integralp
  (implies (bound-integralp bound)
           (equal (bound-closedp bound)
                  (bound-finitep bound)))
  :enable bound-integralp)

(defrule bound-closedp-when-bound-integralp-cheap
  (implies (bound-integralp bound)
           (equal (bound-closedp bound)
                  (bound-finitep bound)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-closedp-when-bound-integralp)

(defrule integerp-of-bound-value-when-bound-integralp
  (implies (bound-integralp bound)
           (integerp (bound-value bound)))
  :enable bound-integralp)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-integralp-of-bound-+
  (implies (and (bound-integralp x)
                (bound-integralp y))
           (bound-integralp (bound-+ x y)))
  :enable bound-integralp)

(defrule bound-integralp-of-bound--
  (equal (bound-integralp (bound-- x))
         (bound-integralp x))
  :enable bound-integralp)

(defrule bound-integralp-of-bound-*
  (implies (and (bound-integralp x)
                (bound-integralp y))
           (bound-integralp (bound-* x y)))
  :enable (bound-integralp
           bound-*))

(defrule bound-integralp-of-lower-min
  (implies (and (bound-integralp x)
                (bound-integralp y))
           (bound-integralp (lower-min x y)))
  :enable lower-min)

(defrule bound-integralp-of-lower-max
  (implies (and (bound-integralp x)
                (bound-integralp y))
           (bound-integralp (lower-max x y)))
  :enable lower-max)

(defrule bound-integralp-of-upper-min
  (implies (and (bound-integralp x)
                (bound-integralp y))
           (bound-integralp (upper-min x y)))
  :enable upper-min)

(defrule bound-integralp-of-upper-max
  (implies (and (bound-integralp x)
                (bound-integralp y))
           (bound-integralp (upper-max x y)))
  :enable upper-max)

;;;;;;;;;;;;;;;;;;;;

(defrule lower-inp-of-floor-when-bound-integralp
  (implies (and (bound-integralp bound)
                (rationalp r)
                (lower-inp (double-rewrite r) bound))
           (lower-inp (acl2::floor r 1) bound))
  :enable (bound-integralp
           lower-inp
           acl2::<-of-floor-arg1))

(defrule lower-inp-of-ceiling
  (implies (and (rationalp r)
                (lower-inp (double-rewrite r) bound))
           (lower-inp (acl2::ceiling r 1) bound))
  :enable lower-inp)

(defrule upper-inp-of-floor
  (implies (and (rationalp r)
                (upper-inp (double-rewrite r) bound))
           (upper-inp (acl2::floor r 1) bound))
  :enable upper-inp)

(defrule upper-inp-of-ceiling-when-bound-integralp
  (implies (and (bound-integralp bound)
                (rationalp r)
                (upper-inp (double-rewrite r) bound))
           (upper-inp (acl2::ceiling r 1) bound))
  :enable upper-inp)
