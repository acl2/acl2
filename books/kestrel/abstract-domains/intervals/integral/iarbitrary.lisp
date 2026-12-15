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

(include-book "../bounds/bound-defs")
(include-book "../interval-defs")
(include-book "../exact-defs")
(include-book "../in-defs")
(include-book "../subinterval-defs")
(include-book "integral-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/bound"))
(local (include-book "../bounds/in"))
(local (include-book "../bounds/integral"))
(local (include-book "../bounds/tighten"))
(local (include-book "../interval"))
(local (include-book "../exact"))
(local (include-book "../in"))
(local (include-book "../subinterval"))
(local (include-book "integral"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define iarbitrary ((interval intervalp))
  :guard (and (integralp interval)
              (not (emptyp interval)))
  :returns (i integerp
              :rule-classes :type-prescription
              :hints (("Goal"
                       :in-theory
                       (enable bound-integralp-of-lower-when-integralp
                               bound-integralp-of-upper-when-integralp))))
  :parents (integral-intervals)
  :short "Get an arbitrary integer contained in an integral interval."
  :long
  (xdoc::topstring-p
   "The result is contained in the interval
    unless the interval contains no integer.
    Logically, the interval is first tightened (see @(tsee tighten)),
    so this holds of any interval, integral or not.
    Compare @(tsee arbitrary), which may return any rational.")
  (let* ((interval (integral-fix interval))
         (lower (lower interval))
         (upper (upper interval)))
    (cond ((bound-finitep lower) (bound-value lower))
          ((bound-finitep upper) (bound-value upper))
          (t 0))))

;;;;;;;;;;;;;;;;;;;;

(defrule iarbitrary-when-integral-equiv-congruence
  (implies (integral-equiv interval0 interval1)
           (equal (iarbitrary interval0)
                  (iarbitrary interval1)))
  :rule-classes :congruence
  :enable iarbitrary)

(defrule in-of-iarbitrary
  (equal (in (iarbitrary interval) interval)
         (not (equal (tighten interval) (empty))))
  :disable in-of-arg1-and-tighten
  :use ((:instance in-of-arg1-and-tighten
                   (i (iarbitrary interval)))
        (:instance lemma
                   (interval (tighten interval))))
  :prep-lemmas
  ((defrule lemma
     (implies (integralp interval)
              (equal (in (iarbitrary interval) interval)
                     (not (equal interval (empty)))))
     :rule-classes nil
     :enable (iarbitrary
              in
              bound-closedp-when-bound-integralp))))

(defrule in-of-iarbitrary-when-subinterval
  (implies (and (subinterval x y)
                (not (equal (tighten x) (empty))))
           (in (iarbitrary x) y)))

(defruled iarbitrary-when-exactp
  (implies (and (exactp interval)
                (integralp interval))
           (equal (iarbitrary interval)
                  (bound-value (lower interval))))
  :enable iarbitrary)

(defrule iarbitrary-when-exactp-cheap
  (implies (and (exactp interval)
                (integralp interval))
           (equal (iarbitrary interval)
                  (bound-value (lower interval))))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by iarbitrary-when-exactp)
