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

(include-book "../bounds/type-defs")
(include-book "../type-defs")
(include-book "../interval-defs")
(include-book "../exact-defs")
(include-book "../inp-defs")
(include-book "../subintervalp-defs")
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/inp"))
(local (include-book "../bounds/integral"))
(local (include-book "../bounds/tighten"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../exact"))
(local (include-book "../inp"))
(local (include-book "../subintervalp"))
(local (include-book "type"))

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

(defrule inp-of-iarbitrary
  (equal (inp (iarbitrary interval) interval)
         (not (equal (tighten interval) (empty))))
  :disable inp-of-arg1-and-tighten
  :use ((:instance inp-of-arg1-and-tighten
                   (i (iarbitrary interval)))
        (:instance lemma
                   (interval (tighten interval))))
  :prep-lemmas
  ((defrule lemma
     (implies (integralp interval)
              (equal (inp (iarbitrary interval) interval)
                     (not (equal interval (empty)))))
     :rule-classes nil
     :enable (iarbitrary
              inp
              bound-closedp-when-bound-integralp))))

(defrule inp-of-iarbitrary-when-subintervalp
  (implies (and (subintervalp x y)
                (not (equal (tighten x) (empty))))
           (inp (iarbitrary x) y)))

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
