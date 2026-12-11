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
(include-book "bounds/inp-defs")
(include-book "bounds/consistent-defs")
(include-book "interval-defs")
(include-book "exact-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/bound"))
(local (include-book "bounds/order"))
(local (include-book "bounds/inp"))
(local (include-book "bounds/consistent"))
(local (include-book "interval"))
(local (include-book "exact"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define inp
  ((r rationalp)
   (interval intervalp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (intervals)
  :short "Check that a rational is contained in an interval."
  :long
  (xdoc::topstring-p
   "A nonempty interval contains the rationals
    that satisfy both its lower bound and its upper bound
    (see @(tsee lower-inp) and @(tsee upper-inp)).")
  (and (not (emptyp interval))
       (lower-inp r (lower interval))
       (upper-inp r (upper interval))))

;;;;;;;;;;;;;;;;;;;;

(defrule inp-when-rational-equiv-congruence
  (implies (rational-equiv r0 r1)
           (equal (inp r0 interval)
                  (inp r1 interval)))
  :rule-classes :congruence
  :enable inp)

(defrule inp-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (inp r interval0)
                  (inp r interval1)))
  :rule-classes :congruence
  :enable inp)

(defrule inp-of-arg1-and-empty
  (not (inp r (empty)))
  :enable inp)

(defruled inp-when-not-intervalp
  (implies (not (intervalp interval))
           (inp r interval))
  :enable inp)

(defrule inp-when-not-intervalp-cheap
  (implies (not (intervalp interval))
           (inp r interval))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by inp-when-not-intervalp)

(defrule inp-of-arg1-and-interval
  (equal (inp r (interval lower upper))
         (and (lower-inp r lower)
              (upper-inp r upper)))
  :enable inp)

(defrule inp-of-arg1-and-exact
  (equal (inp r (exact value))
         (equal (rfix r) (rfix value)))
  :enable inp)

(defruled lower-inp-of-lower-when-inp
  (implies (inp r interval)
           (lower-inp r (lower interval)))
  :enable inp)

(defrule lower-inp-of-lower-when-inp-forward-chaining
  (implies (inp r interval)
           (lower-inp r (lower interval)))
  :rule-classes :forward-chaining
  :by lower-inp-of-lower-when-inp)

(defruled upper-inp-of-upper-when-inp
  (implies (inp r interval)
           (upper-inp r (upper interval)))
  :enable inp)

(defrule upper-inp-of-upper-when-inp-forward-chaining
  (implies (inp r interval)
           (upper-inp r (upper interval)))
  :rule-classes :forward-chaining
  :by upper-inp-of-upper-when-inp)

(defruled not-equal-of-empty-when-inp
  (implies (and (equiv interval$ (double-rewrite interval))
                (inp r interval$))
           (not (equal interval (empty)))))

(defrule not-equal-of-empty-when-inp-forward-chaining
  (implies (inp r interval)
           (not (equal interval (empty))))
  :rule-classes :forward-chaining)

(defruled inp-when-inp-and-inp-and-<=
  (implies (and (inp r0 interval)
                (inp r1 interval)
                (<= (rfix r0) (rfix r))
                (<= (rfix r) (rfix r1)))
           (inp r interval))
  :enable (inp
           lower-inp-when-lower-inp-and-<=
           upper-inp-when-upper-inp-and-<=))

(defruled inp-when-not-lower<=-and-not-upper<=
  (implies (and (not (equal interval (empty)))
                (not (lower<= (closed r) (lower interval)))
                (not (upper<= (upper interval) (closed r))))
           (inp r interval))
  :enable inp)

(defrule inp-of-bound-value-of-lower-when-bound-closedp
  (implies (bound-closedp (lower interval))
           (inp (bound-value (lower interval)) interval))
  :enable inp)

(defrule inp-of-bound-value-of-upper-when-bound-closedp
  (implies (bound-closedp (upper interval))
           (inp (bound-value (upper interval)) interval))
  :enable inp)

(defruled inp-when-exactp
  (implies (exactp interval)
           (equal (inp r interval)
                  (equal (rfix r) (bound-value (lower interval)))))
  :use (:instance inp-of-arg1-and-exact
                  (value (bound-value (lower interval))))
  :disable inp-of-arg1-and-exact)

(defrule inp-when-exactp-cheap
  (implies (exactp interval)
           (equal (inp r interval)
                  (equal (rfix r) (bound-value (lower interval)))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by inp-when-exactp)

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

(defrule inp-of-arbitrary
  (equal (inp (arbitrary interval) interval)
         (not (equal interval (empty))))
  :enable (inp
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
