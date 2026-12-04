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
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bounds/type"))
(local (include-book "bounds/consistent"))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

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
                                                     full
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
  (mbe :logic (car (fix interval))
       :exec (car interval))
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
           full))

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
                                                     full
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
  (mbe :logic (cdr (fix interval))
       :exec (cdr interval))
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
           full))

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
           full
           intervalp))

(defrule interval-of-lower-and-upper
  (implies (not (equal interval (empty)))
           (equal (interval (lower interval) (upper interval))
                  (fix interval)))
  :enable (interval
           lower
           upper
           fix
           full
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
           full
           intervalp
           empty
           bound-finitep)
  :disable bound-fix-under-iff)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled equiv-extensionality
  (equal (equiv x y)
         (and (equal (equal x (empty)) (equal y (empty)))
              (equal (lower x) (lower y))
              (equal (upper x) (upper y))))
  :enable (equiv
           lower
           upper
           fix))

(defruled extensionality-no-backchain-limit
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
  :use (:instance equiv-extensionality
                  (x x$)
                  (y y$))
  :enable equiv)

(defruled extensionality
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
  :parents (intervals)
  :short "Extensional equality of @(see intervals)."
  :long
  (xdoc::topstring-p
   "Two intervals are equal exactly when they are both empty or both nonempty,
    and they agree on @(tsee lower) and @(tsee upper).
    Enable this rule to prove an equality that way.
    It does not apply to a comparison with @('(empty)').")
  :rule-classes ((:rewrite :backchain-limit-lst (nil 1 1 nil nil)))
  :by extensionality-no-backchain-limit)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule full-becomes-interval
  (equal (full)
         (interval nil nil))
  :rule-classes :definition
  :enable (full
           interval))
