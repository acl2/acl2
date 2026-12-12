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
(include-book "bounds/in-defs")
(include-book "bounds/consistent-defs")
(include-book "interval-defs")
(include-book "exact-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/bound"))
(local (include-book "bounds/order"))
(local (include-book "bounds/in"))
(local (include-book "bounds/consistent"))
(local (include-book "interval"))
(local (include-book "exact"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define in
  ((r rationalp)
   (interval intervalp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (intervals)
  :short "Check that a rational is contained in an interval."
  :long
  (xdoc::topstring-p
   "A nonempty interval contains the rationals
    that satisfy both its lower bound and its upper bound
    (see @(tsee lower-in) and @(tsee upper-in)).")
  (and (not (emptyp interval))
       (lower-in r (lower interval))
       (upper-in r (upper interval))))

;;;;;;;;;;;;;;;;;;;;

(defrule in-when-rational-equiv-congruence
  (implies (rational-equiv r0 r1)
           (equal (in r0 interval)
                  (in r1 interval)))
  :rule-classes :congruence
  :enable in)

(defrule in-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (in r interval0)
                  (in r interval1)))
  :rule-classes :congruence
  :enable in)

(defrule in-of-arg1-and-empty
  (not (in r (empty)))
  :enable in)

(defruled in-when-not-intervalp
  (implies (not (intervalp interval))
           (in r interval))
  :enable in)

(defrule in-when-not-intervalp-cheap
  (implies (not (intervalp interval))
           (in r interval))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by in-when-not-intervalp)

(defrule in-of-arg1-and-interval
  (equal (in r (interval lower upper))
         (and (lower-in r lower)
              (upper-in r upper)))
  :enable in)

(defrule in-of-arg1-and-exact
  (equal (in r (exact value))
         (equal (rfix r) (rfix value)))
  :enable in)

(defruled lower-in-of-lower-when-in
  (implies (in r interval)
           (lower-in r (lower interval)))
  :enable in)

(defrule lower-in-of-lower-when-in-forward-chaining
  (implies (in r interval)
           (lower-in r (lower interval)))
  :rule-classes :forward-chaining
  :by lower-in-of-lower-when-in)

(defruled upper-in-of-upper-when-in
  (implies (in r interval)
           (upper-in r (upper interval)))
  :enable in)

(defrule upper-in-of-upper-when-in-forward-chaining
  (implies (in r interval)
           (upper-in r (upper interval)))
  :rule-classes :forward-chaining
  :by upper-in-of-upper-when-in)

(defruled not-equal-of-empty-when-in
  (implies (and (equiv interval$ (double-rewrite interval))
                (in r interval$))
           (not (equal interval (empty)))))

(defrule not-equal-of-empty-when-in-forward-chaining
  (implies (in r interval)
           (not (equal interval (empty))))
  :rule-classes :forward-chaining)

(defruled in-when-in-and-in-and-<=
  (implies (and (in r0 interval)
                (in r1 interval)
                (<= (rfix r0) (rfix r))
                (<= (rfix r) (rfix r1)))
           (in r interval))
  :enable (in
           lower-in-when-lower-in-and-<=
           upper-in-when-upper-in-and-<=))

(defruled in-when-not-lower<=-and-not-upper<=
  (implies (and (not (equal interval (empty)))
                (not (lower<= (closed r) (lower interval)))
                (not (upper<= (upper interval) (closed r))))
           (in r interval))
  :enable in)

(defrule in-of-bound-value-of-lower-when-bound-closedp
  (implies (bound-closedp (lower interval))
           (in (bound-value (lower interval)) interval))
  :enable in)

(defrule in-of-bound-value-of-upper-when-bound-closedp
  (implies (bound-closedp (upper interval))
           (in (bound-value (upper interval)) interval))
  :enable in)

(defruled in-when-exactp
  (implies (exactp interval)
           (equal (in r interval)
                  (equal (rfix r) (bound-value (lower interval)))))
  :use (:instance in-of-arg1-and-exact
                  (value (bound-value (lower interval))))
  :disable in-of-arg1-and-exact)

(defrule in-when-exactp-cheap
  (implies (exactp interval)
           (equal (in r interval)
                  (equal (rfix r) (bound-value (lower interval)))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by in-when-exactp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define arbitrary ((interval intervalp))
  :guard (not (emptyp interval))
  :returns (r rationalp :rule-classes :type-prescription)
  :parents (intervals)
  :short "Get an arbitrary rational contained in an interval."
  :long
  (xdoc::topstring-p
   "The result is contained in the interval unless the interval is empty.")
  (consistentp-witness (lower interval) (upper interval)))

;;;;;;;;;;;;;;;;;;;;

(defrule arbitrary-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (arbitrary interval0)
                  (arbitrary interval1)))
  :rule-classes :congruence
  :enable arbitrary)

(defrule in-of-arbitrary
  (equal (in (arbitrary interval) interval)
         (not (equal interval (empty))))
  :enable (in
           arbitrary))

(defruled arbitrary-when-exactp
  (implies (exactp interval)
           (equal (arbitrary interval)
                  (bound-value (lower interval))))
  :enable (arbitrary
           consistentp-witness))

(defrule arbitrary-when-exactp-cheap
  (implies (exactp interval)
           (equal (arbitrary interval)
                  (bound-value (lower interval))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by arbitrary-when-exactp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define get ((interval intervalp))
  :guard (and (not (emptyp interval))
              (exactp interval))
  :returns (value rationalp :rule-classes :type-prescription)
  :parents (exact)
  :short "Get the rational contained in an @(see exact) interval."
  :long
  (xdoc::topstring-p
   "Logically, this is @(tsee arbitrary), and it is enabled by default.
    It differs by requiring the interval to be exact,
    which makes it faster to execute.")
  (mbe :logic (arbitrary interval)
       :exec (bound-value (lower interval)))
  :inline t
  :enabled t)
