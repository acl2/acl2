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
(include-book "bounds/order-defs")
(include-book "interval-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/bound"))
(local (include-book "bounds/consistent"))
(local (include-book "interval"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define exactp ((interval intervalp))
  :guard (not (emptyp interval))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (intervals)
  :short "Check that an interval contains exactly one rational."
  :long
  (xdoc::topstring-p
   "Such an interval has the form @($[a, a]$):
    its lower bound is closed, and equal to its upper bound.
    See @(tsee exact).")
  (let ((lower (lower interval)))
    (and (bound-closedp lower)
         (equal lower (upper interval)))))

;;;;;;;;;;;;;;;;;;;;

(defrule exactp-compound-recognizer
  (implies (exactp interval)
           (consp interval))
  :rule-classes :compound-recognizer
  :enable exactp)

(defrule exactp-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (exactp interval0)
                  (exactp interval1)))
  :rule-classes :congruence
  :enable exactp)

(defrule exactp-of-empty
  (not (exactp (empty))))

(defruled intervalp-when-exactp
  (implies (exactp (double-rewrite interval))
           (intervalp interval))
  :enable exactp)

(defrule intervalp-when-exactp-forward-chaining
  (implies (exactp interval)
           (intervalp interval))
  :rule-classes :forward-chaining
  :enable intervalp-when-exactp)

(defruled exactp-when-not-intervalp
  (implies (not (intervalp interval))
           (not (exactp interval))))

(defrule exactp-when-not-intervalp-cheap
  (implies (not (intervalp interval))
           (not (exactp interval)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by exactp-when-not-intervalp)

(defruled bound-closedp-of-lower-when-exactp
  (implies (exactp interval)
           (bound-closedp (lower interval)))
  :enable exactp)

(defrule bound-closedp-of-lower-when-exactp-forward-chaining
  (implies (exactp interval)
           (bound-closedp (lower interval)))
  :rule-classes :forward-chaining
  :by bound-closedp-of-lower-when-exactp)

(defruled upper-when-exactp
  (implies (exactp interval)
           (equal (upper interval)
                  (lower interval)))
  :enable exactp)

(defrule upper-when-exactp-cheap
  (implies (exactp interval)
           (equal (upper interval)
                  (lower interval)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-when-exactp)

(defrule upper-when-exactp-forward-chaining
  (implies (exactp interval)
           (equal (upper interval)
                  (lower interval)))
  :rule-classes :forward-chaining
  :by upper-when-exactp)

(defruled exactp-when-not-bound-closedp-of-lower
  (implies (not (bound-closedp (lower interval)))
           (not (exactp interval))))

(defrule exactp-when-not-bound-closedp-of-lower-cheap
  (implies (not (bound-closedp (lower interval)))
           (not (exactp interval)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by exactp-when-not-bound-closedp-of-lower)

(defruled exactp-when-not-equal-lower-upper
  (implies (not (equal (lower interval) (upper interval)))
           (not (exactp interval))))

(defrule exactp-when-not-equal-lower-upper-cheap
  (implies (not (equal (lower interval) (upper interval)))
           (not (exactp interval)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by exactp-when-not-equal-lower-upper)

(defrule exactp-of-interval
  (equal (exactp (interval lower upper))
         (and (bound-closedp lower)
              (equal (bound-fix upper) lower)))
  :enable (exactp
           lower-of-interval))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define exact ((value rationalp))
  :returns (interval intervalp)
  :parents (intervals)
  :short "Construct the interval containing exactly one rational."
  :long
  (xdoc::topstring-p
   "For a rational @($a$), this is the interval @($[a, a]$).")
  (interval (closed value) (closed value))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e exact)))

(defrule exact-type-prescription
  (consp (exact value))
  :rule-classes :type-prescription
  :enable (exact
           interval))

(defrule exact-when-rational-equiv-congruence
  (implies (rational-equiv value0 value1)
           (equal (exact value0)
                  (exact value1)))
  :rule-classes :congruence
  :enable exact)

(defrule exact-under-iff
  (exact value))

(defrule exactp-of-exact
  (exactp (exact value))
  :enable exact)

(defrule lower-of-exact
  (equal (lower (exact value))
         (closed value))
  :enable exact)

(defrule upper-of-exact
  (equal (upper (exact value))
         (closed value))
  :enable exact)

(defrule equal-of-exact-and-exact
  (equal (equal (exact x) (exact y))
         (equal (rfix x) (rfix y)))
  :enable equal-of-intervals)

(defrule exact-of-bound-value-of-lower-when-exactp
  (implies (exactp interval)
           (equal (exact (bound-value (lower interval)))
                  interval))
  :enable equal-of-intervals)

(defruled equal-of-exact-0-when-lower<=-and-upper<=
  (implies (and (equiv x$ (double-rewrite x))
                (lower<= (closed 0) (lower x$))
                (upper<= (upper x$) (closed 0)))
           (equal (equal x (exact 0))
                  t))
  :enable (equal-of-intervals
           equal-of-bounds
           consistentp
           lower<=
           upper<=)
  :disable consistentp-of-lower-and-upper
  :use (:instance consistentp-of-lower-and-upper
                  (interval x)))
