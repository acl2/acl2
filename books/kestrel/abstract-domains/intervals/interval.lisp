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
(include-book "bounds/min-max-defs")
(include-book "bounds/consistent-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bounds/bound"))
(local (include-book "bounds/min-max"))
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

(define interval
  ((lower boundp)
   (upper boundp))
  :guard (consistentp lower upper)
  :returns (interval intervalp
                     :hints (("Goal" :in-theory (enable intervalp))))
  :parents (intervals)
  :short "Construct an interval from a lower bound and an upper bound."
  :long
  (xdoc::topstring
   (xdoc::p
    "For instance, @('(interval (closed 0) (open 1))') is @($[0, 1)$),
     and @('(interval nil (closed 5))') is @($(-\\infty, 5]$).")
   (xdoc::p
    "The bounds must be consistent (see @(tsee consistentp)).
     If they are not (contrary to the guard),
     we logically return the @(see empty) interval.
     See @(tsee interval$) for a variant without this guard.")
   (xdoc::p
    "A closed bound happens to be its value,
     so @('(interval 0 1)') satisfies the guard.
     However, rules about bounds are stated in terms of
     @(tsee closed) and @(tsee open),
     so bounds should always be written with these constructors."))
  (mbe :logic (let ((lower (bound-fix lower))
                    (upper (bound-fix upper)))
                (if (consistentp lower upper)
                    (cons lower upper)
                  (empty)))
       :exec (cons lower upper))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e interval)))

(defrule interval-type-prescription
  (intervalp (interval lower upper))
  :rule-classes ((:type-prescription :typed-term (interval lower upper))))

(defrule interval-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv lower0 lower1)
           (equal (interval lower0 upper)
                  (interval lower1 upper)))
  :rule-classes :congruence
  :enable interval)

(defrule interval-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv upper0 upper1)
           (equal (interval lower upper0)
                  (interval lower upper1)))
  :rule-classes :congruence
  :enable interval)

(defrule equal-of-interval-and-empty
  (equal (equal (interval lower upper) (empty))
         (not (consistentp lower upper)))
  :enable (interval
           empty))

(defrule interval-under-iff
  (iff (interval lower upper)
       (consistentp lower upper))
  :enable interval)

(defruled interval-when-not-consistentp
  (implies (not (consistentp lower upper))
           (equal (interval lower upper)
                  (empty))))

(defrule interval-when-not-consistentp-cheap
  (implies (not (consistentp lower upper))
           (equal (interval lower upper)
                  (empty)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by interval-when-not-consistentp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define full ()
  :returns (full intervalp)
  :parents (intervals)
  :short "The full interval."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the interval which contains every rational,
     written @($(-\\infty, \\infty)$).
     Both of its bounds are infinite.")
   (xdoc::p
    "Logically, this is @('(interval nil nil)'),
     and it is enabled by default."))
  (mbe :logic (interval nil nil)
       :exec '(nil))
  :inline t
  :enabled t
  :guard-hints (("Goal" :in-theory (enable interval))))

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e full)))

(defrule full-type-prescription
  (consp (full))
  :rule-classes :type-prescription
  :enable interval)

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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define interval$
  ((lower boundp)
   (upper boundp))
  :returns (interval intervalp)
  :parents (intervals)
  :short "Variant of @(tsee interval) with a weaker guard."
  :long
  (xdoc::topstring-p
   "Logically, this is @(tsee interval), and it is enabled by default.
    It differs by checking that the bounds are consistent in the function body,
    instead of requiring it in the guard.")
  (mbe :logic (interval lower upper)
       :exec (if (consistentp lower upper)
                 (interval lower upper)
               (empty)))
  :inline t
  :enabled t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lower ((interval intervalp))
  :guard (not (emptyp interval))
  :returns (lower boundp
                  :hints (("Goal" :in-theory (enable fix
                                                     interval
                                                     intervalp))))
  :parents (intervals)
  :short "Get the lower bound of an interval."
  :long
  (xdoc::topstring
   (xdoc::p
    "The interval is bounded below
     when its lower bound is finite (see @(tsee bound-finitep)).
     It has a minimum when its lower bound is closed
     (see @(tsee bound-closedp)),
     in which case the minimum is the value of the bound
     (see @(tsee bound-value)).")
   (xdoc::p
    "If the interval is empty (contrary to the guard),
     we logically return the infinite bound, @('nil')."))
  (car (fix interval))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule lower-type-prescription
  (boundp (lower interval))
  :rule-classes ((:type-prescription :typed-term (lower interval))))

(defrule lower-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (lower interval0)
                  (lower interval1)))
  :rule-classes :congruence
  :enable lower)

(defrule lower-of-empty
  (equal (lower (empty))
         nil)
  :enable (lower
           empty))

(defruled lower-when-not-intervalp
  (implies (not (intervalp interval))
           (equal (lower interval)
                  nil))
  :enable (lower
           interval))

(defrule lower-when-not-intervalp-cheap
  (implies (not (intervalp interval))
           (equal (lower interval)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-when-not-intervalp)

(defruled lower-of-interval
  (equal (lower (interval lower upper))
         (if (consistentp lower upper)
             (bound-fix lower)
           nil))
  :enable (lower
           interval
           fix
           intervalp))

(defrule lower-of-interval-when-consistentp
  (implies (consistentp lower upper)
           (equal (lower (interval lower upper))
                  (bound-fix lower)))
  :enable lower-of-interval)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define upper ((interval intervalp))
  :guard (not (emptyp interval))
  :returns (upper boundp
                  :hints (("Goal" :in-theory (enable fix
                                                     interval
                                                     intervalp))))
  :parents (intervals)
  :short "Get the upper bound of an interval."
  :long
  (xdoc::topstring
   (xdoc::p
    "The interval is bounded above
     when its upper bound is finite (see @(tsee bound-finitep)).
     It has a maximum when its upper bound is closed
     (see @(tsee bound-closedp)),
     in which case the maximum is the value of the bound
     (see @(tsee bound-value)).")
   (xdoc::p
    "If the interval is empty (contrary to the guard),
     we logically return the infinite bound, @('nil')."))
  (cdr (fix interval))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule upper-type-prescription
  (boundp (upper interval))
  :rule-classes ((:type-prescription :typed-term (upper interval))))

(defrule upper-when-equiv-congruence
  (implies (equiv interval0 interval1)
           (equal (upper interval0)
                  (upper interval1)))
  :rule-classes :congruence
  :enable upper)

(defrule upper-of-empty
  (equal (upper (empty))
         nil)
  :enable (upper
           empty))

(defruled upper-when-not-intervalp
  (implies (not (intervalp interval))
           (equal (upper interval)
                  nil))
  :enable (upper
           interval))

(defrule upper-when-not-intervalp-cheap
  (implies (not (intervalp interval))
           (equal (upper interval)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-when-not-intervalp)

(defruled upper-of-interval
  (equal (upper (interval lower upper))
         (if (consistentp lower upper)
             (bound-fix upper)
           nil))
  :enable (upper
           interval
           fix
           intervalp))

(defrule upper-of-interval-when-consistentp
  (implies (consistentp lower upper)
           (equal (upper (interval lower upper))
                  (bound-fix upper)))
  :enable upper-of-interval)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule consistentp-of-lower-and-upper
  (consistentp (lower interval) (upper interval))
  :enable (lower
           upper
           fix
           interval
           intervalp))

(defrule consistentp-of-lower-min-and-upper-max-of-lower-and-upper
  (consistentp (lower-min (lower x) (lower y))
               (upper-max (upper x) (upper y)))
  :enable (consistentp-of-lower-min
           consistentp-of-arg1-and-upper-max))

(defrule interval-of-lower-and-upper
  (implies (not (equal interval (empty)))
           (equal (interval (lower interval) (upper interval))
                  (fix interval)))
  :enable (interval
           lower
           upper
           fix
           intervalp
           empty))

(defrule interval-elim
  (implies (and (intervalp interval)
                (not (equal interval (empty))))
           (equal (interval (lower interval) (upper interval))
                  interval))
  :rule-classes :elim)

(defrule equal-of-fix-and-interval-nil-nil
  (equal (equal (fix interval) (interval nil nil))
         (and (not (equal interval (empty)))
              (not (bound-finitep (lower interval)))
              (not (bound-finitep (upper interval)))))
  :enable (interval
           lower
           upper
           fix
           intervalp
           empty
           bound-finitep))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled equiv-of-intervals
  (equal (equiv x y)
         (and (equal (equal x (empty)) (equal y (empty)))
              (equal (lower x) (lower y))
              (equal (upper x) (upper y))))
  :enable (equiv
           lower
           upper
           fix
           interval))

(defruled equal-of-intervals-no-backchain-limit
  (implies (and (syntaxp (and (not (equal x ''nil))
                              (not (equal x '(empty$inline)))
                              (not (equal y ''nil))
                              (not (equal y '(empty$inline)))))
                (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (equal (equal x (empty)) (equal y (empty)))
                       (equal (lower x$) (lower y$))
                       (equal (upper x$) (upper y$)))))
  :use (:instance equiv-of-intervals
                  (x x$)
                  (y y$))
  :enable equiv)

(defruled equal-of-intervals
  (implies (and (syntaxp (and (not (equal x ''nil))
                              (not (equal x '(empty$inline)))
                              (not (equal y ''nil))
                              (not (equal y '(empty$inline)))))
                (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (equal (equal x (empty)) (equal y (empty)))
                       (equal (lower x$) (lower y$))
                       (equal (upper x$) (upper y$)))))
  :rule-classes ((:rewrite :backchain-limit-lst (nil 1 1 nil nil)))
  :by equal-of-intervals-no-backchain-limit)
