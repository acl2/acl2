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

(include-book "bounds/type-defs")
(include-book "bounds/consistent-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bounds/type"))
(local (include-book "bounds/consistent"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define intervalp (x)
  :parents (intervals)
  :short "Recognizer for @(see intervals)."
  :long
  (xdoc::topstring-p
   "An interval is either empty,
    or it has a lower bound and an upper bound
    that are consistent (see @(tsee consistentp)).
    The empty interval is @('nil').")
  (if (consp x)
      (and (boundp (car x))
           (boundp (cdr x))
           (consistentp (car x) (cdr x)))
    (null x)))

;;;;;;;;;;;;;;;;;;;;

(defrule intervalp-type-prescription
  (booleanp (intervalp x))
  :rule-classes ((:type-prescription :typed-term (intervalp x)))
  :enable intervalp)

(defrule intervalp-compound-recognizer
  (if (intervalp x)
      (or (consp x)
          (equal x nil))
    (not (equal x nil)))
  :rule-classes :compound-recognizer
  :enable intervalp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define empty ()
  :returns (empty intervalp)
  :parents (intervals)
  :short "The empty interval."
  :long
  (xdoc::topstring-p
   "This is the interval which contains no rational,
    written @($\\emptyset$).
    There is exactly one empty interval.")
  nil
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e empty)))

(defrule empty-type-prescription
  (equal (empty) nil)
  :rule-classes :type-prescription
  :enable empty)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define full ()
  :returns (full intervalp
                 :hints (("Goal" :in-theory (enable intervalp))))
  :parents (intervals)
  :short "The full interval."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the interval which contains every rational,
     written @($(-\\infty, \\infty)$).
     Both of its bounds are infinite.")
   (xdoc::p
    "We tend to avoid @('(full)'), using @('(interval nil nil)') instead.
     Indeed, we rewrite the former into the latter by default."))
  (cons nil nil)
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e full)))

(defrule full-type-prescription
  (consp (full))
  :rule-classes :type-prescription
  :enable full)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define fix ((interval intervalp))
  :returns (interval$ intervalp)
  :parents (intervals)
  :short "Fixing function for @(see intervals)."
  :long
  (xdoc::topstring-p
   "If the argument is not an interval, we default to @('(full)'),
    which imposes no constraint.")
  (mbe :logic (if (intervalp interval)
                  interval
                (full))
       :exec interval)
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule fix-type-prescription
  (intervalp (fix interval))
  :rule-classes ((:type-prescription :typed-term (fix interval))))

(defrule fix-when-intervalp
  (implies (intervalp interval)
           (equal (fix interval)
                  interval))
  :enable fix)

(defruled fix-when-not-intervalp
  (implies (not (intervalp interval))
           (equal (fix interval)
                  (full)))
  :enable fix)

(defrule fix-when-not-intervalp-cheap
  (implies (not (intervalp interval))
           (equal (fix interval)
                  (full)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by fix-when-not-intervalp)

(defrule fix-under-iff
  (iff (fix interval)
       (not (equal interval (empty))))
  :enable (fix
           empty))

(defrule equal-of-fix-and-empty
  (equal (equal (fix interval) (empty))
         (equal interval (empty)))
  :enable (fix
           empty))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define equiv
  ((x intervalp)
   (y intervalp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (intervals)
  :short "Equivalence of @(see intervals)."
  :long
  (xdoc::topstring-p
   "This is a typical equality of fixers.")
  (equal (fix x)
         (fix y))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defequiv equiv
  :hints (("Goal" :in-theory (enable equiv))))

(defrule fix-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (fix interval0)
                  (fix interval1)))
  :rule-classes :congruence
  :enable equiv)

(defrule fix-under-equiv
  (equiv (fix interval)
         interval)
  :enable equiv)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emptyp ((interval intervalp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (intervals)
  :short "Check that an interval is empty."
  :long
  (xdoc::topstring-p
   "This function is intended for execution, not as a logical form.
    It is enabled by default,
    and theorems compare an interval to @('(empty)') directly.")
  (mbe :logic (equal interval (empty))
       :exec (endp interval))
  :inline t
  :enabled t)

;;;;;;;;;;;;;;;;;;;;

(defrule emptyp-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (emptyp interval0)
                  (emptyp interval1)))
  :rule-classes :congruence
  :enable (equiv
           fix))
