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
(include-book "in-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "min-max"))
(local (include-book "in"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define consistentp
  ((lower boundp)
   (upper boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "Check that some rational satisfies both a lower bound and an upper
          bound."
  :long
  (xdoc::topstring-p
   "Two finite bounds are consistent
    when the value of the lower bound is less
    than the value of the upper bound,
    or when the values are equal and both bounds are closed.
    An infinite bound is consistent with every bound.")
  (or (not (bound-finitep lower))
      (not (bound-finitep upper))
      (let ((lower-value (bound-value lower))
            (upper-value (bound-value upper)))
        (or (< lower-value upper-value)
            (and (= lower-value upper-value)
                 (bound-closedp lower)
                 (bound-closedp upper))))))

;;;;;;;;;;;;;;;;;;;;

(defrule consistentp-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv lower0 lower1)
           (equal (consistentp lower0 upper)
                  (consistentp lower1 upper)))
  :rule-classes :congruence
  :enable consistentp)

(defrule consistentp-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv upper0 upper1)
           (equal (consistentp lower upper0)
                  (consistentp lower upper1)))
  :rule-classes :congruence
  :enable consistentp)

(defrule consistentp-of-nil
  (consistentp nil upper)
  :enable consistentp)

(defrule consistentp-of-arg1-and-nil
  (consistentp lower nil)
  :enable consistentp)

(defrule consistentp-of-closed-and-closed
  (equal (consistentp (closed lower) (closed upper))
         (<= (rfix lower) (rfix upper)))
  :enable consistentp)

(defrule consistentp-of-closed-and-open
  (equal (consistentp (closed lower) (open upper))
         (< (rfix lower) (rfix upper)))
  :enable consistentp)

(defrule consistentp-of-open-and-closed
  (equal (consistentp (open lower) (closed upper))
         (< (rfix lower) (rfix upper)))
  :enable consistentp)

(defrule consistentp-of-open-and-open
  (equal (consistentp (open lower) (open upper))
         (< (rfix lower) (rfix upper)))
  :enable consistentp)

(defruled consistentp-of-closed
  (equal (consistentp (closed lower) upper)
         (upper-in lower upper))
  :enable (consistentp
           upper-in))

(defruled consistentp-of-arg1-and-closed
  (equal (consistentp lower (closed upper))
         (lower-in upper lower))
  :enable (consistentp
           lower-in))

(defrule consistentp-of-same
  (equal (consistentp bound bound)
         (or (not (bound-finitep bound))
             (bound-closedp bound)))
  :enable consistentp)

(defruled consistentp-when-not-bound-finitep-of-arg1
  (implies (not (bound-finitep lower))
           (consistentp lower upper))
  :enable consistentp)

(defrule consistentp-when-not-bound-finitep-of-arg1-cheap
  (implies (not (bound-finitep lower))
           (consistentp lower upper))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by consistentp-when-not-bound-finitep-of-arg1)

(defruled consistentp-when-not-bound-finitep-of-arg2
  (implies (not (bound-finitep upper))
           (consistentp lower upper))
  :enable consistentp)

(defrule consistentp-when-not-bound-finitep-of-arg2-cheap
  (implies (not (bound-finitep upper))
           (consistentp lower upper))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by consistentp-when-not-bound-finitep-of-arg2)

(defrule consistentp-when-lower-in-and-upper-in
  (implies (and (lower-in r lower)
                (upper-in r upper))
           (consistentp lower upper))
  :enable (consistentp
           lower-in
           upper-in))

(defrule upper-in-of-bound-value-when-consistentp
  (implies (and (consistentp lower upper)
                (bound-closedp lower))
           (upper-in (bound-value lower) upper))
  :enable (consistentp
           upper-in))

(defrule lower-in-of-bound-value-when-consistentp
  (implies (and (consistentp lower upper)
                (bound-closedp upper))
           (lower-in (bound-value upper) lower))
  :enable (consistentp
           lower-in))

(defruled consistentp-when-consistentp-and-lower<=
  (implies (and (consistentp lower1 upper)
                (lower<= lower0 lower1))
           (consistentp lower0 upper))
  :enable (consistentp
           lower<=))

(defruled consistentp-when-consistentp-and-upper<=
  (implies (and (consistentp lower upper0)
                (upper<= upper0 upper1))
           (consistentp lower upper1))
  :enable (consistentp
           upper<=))

(defruled consistentp-of-lower-min
  (equal (consistentp (lower-min x y) upper)
         (or (consistentp x upper)
             (consistentp y upper)))
  :enable (lower-min
           consistentp
           lower<=))

(defrule consistentp-of-lower-max
  (equal (consistentp (lower-max x y) upper)
         (and (consistentp x upper)
              (consistentp y upper)))
  :enable (lower-max
           consistentp
           lower<=))

(defrule consistentp-of-arg1-and-upper-min
  (equal (consistentp lower (upper-min x y))
         (and (consistentp lower x)
              (consistentp lower y)))
  :enable (upper-min
           consistentp
           upper<=))

(defruled consistentp-of-arg1-and-upper-max
  (equal (consistentp lower (upper-max x y))
         (or (consistentp lower x)
             (consistentp lower y)))
  :enable (upper-max
           consistentp
           upper<=))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define consistentp-witness
  ((lower boundp)
   (upper boundp))
  :guard (consistentp lower upper)
  :returns (r rationalp :rule-classes :type-prescription)
  :parents (bounds)
  :short "A rational that satisfies both a lower bound and an upper bound."
  :long
  (xdoc::topstring-p
   "The result satisfies both bounds whenever they are consistent
    (see @(tsee consistentp)).
    If they are not (contrary to the guard), no rational does.")
  (cond ((and (bound-finitep lower)
              (bound-finitep upper))
         (acl2::/ (acl2::+ (bound-value lower) (bound-value upper)) 2))
        ((bound-finitep lower)
         (acl2::+ (bound-value lower) 1))
        ((bound-finitep upper)
         (acl2::- (bound-value upper) 1))
        (t 0)))

;;;;;;;;;;;;;;;;;;;;

(defrule consistentp-witness-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv lower0 lower1)
           (equal (consistentp-witness lower0 upper)
                  (consistentp-witness lower1 upper)))
  :rule-classes :congruence
  :enable consistentp-witness)

(defrule consistentp-witness-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv upper0 upper1)
           (equal (consistentp-witness lower upper0)
                  (consistentp-witness lower upper1)))
  :rule-classes :congruence
  :enable consistentp-witness)

(defrule lower-in-of-consistentp-witness-when-lower<=
  (implies (and (consistentp lower1 upper)
                (lower<= lower0 lower1))
           (lower-in (consistentp-witness lower1 upper) lower0))
  :disable lower-in-when-lower<=
  :use (:instance lower-in-when-lower<=
                  (x lower0)
                  (y lower1)
                  (r (consistentp-witness lower1 upper)))
  :prep-lemmas
  ((defrule lemma
     (implies (consistentp lower upper)
              (lower-in (consistentp-witness lower upper) lower))
     :enable (consistentp-witness
              consistentp
              lower-in))))

(defrule upper-in-of-consistentp-witness-when-upper<=
  (implies (and (consistentp lower upper0)
                (upper<= upper0 upper1))
           (upper-in (consistentp-witness lower upper0) upper1))
  :disable upper-in-when-upper<=
  :use (:instance upper-in-when-upper<=
                  (x upper0)
                  (y upper1)
                  (r (consistentp-witness lower upper0)))
  :prep-lemmas
  ((defrule lemma
     (implies (consistentp lower upper)
              (upper-in (consistentp-witness lower upper) upper))
     :enable (consistentp-witness
              consistentp
              upper-in))))
