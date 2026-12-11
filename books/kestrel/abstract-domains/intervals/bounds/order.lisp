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

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bound"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lower<=
  ((x boundp)
   (y boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "The order on lower bounds."
  :long
  (xdoc::topstring-p
   "One lower bound is below another
    when it admits every rational that the other admits
    (see @(tsee lower-inp)).
    This is a total order.
    The infinite bound is the least element.
    Of a closed bound and an open bound with the same value,
    the closed bound is the lesser.")
  (or (not (bound-finitep x))
      (and (bound-finitep y)
           (let ((x-value (bound-value x))
                 (y-value (bound-value y)))
             (or (< x-value y-value)
                 (and (= x-value y-value)
                      (or (bound-closedp x)
                          (not (bound-closedp y)))))))))

;;;;;;;;;;;;;;;;;;;;

(defrule lower<=-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (lower<= x0 y)
                  (lower<= x1 y)))
  :rule-classes :congruence
  :enable lower<=)

(defrule lower<=-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (lower<= x y0)
                  (lower<= x y1)))
  :rule-classes :congruence
  :enable lower<=)

(defrule lower<=-of-nil
  (lower<= nil y)
  :enable lower<=)

(defrule lower<=-of-arg1-and-nil
  (equal (lower<= x nil)
         (not (bound-finitep x)))
  :enable lower<=)

(defruled lower<=-when-not-bound-finitep-of-arg1
  (implies (not (bound-finitep x))
           (lower<= x y))
  :enable lower<=)

(defrule lower<=-when-not-bound-finitep-of-arg1-cheap
  (implies (not (bound-finitep x))
           (lower<= x y))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower<=-when-not-bound-finitep-of-arg1)

(defrule lower<=-of-closed-and-closed
  (equal (lower<= (closed x) (closed y))
         (<= (rfix x) (rfix y)))
  :enable lower<=)

(defrule lower<=-of-closed-and-open
  (equal (lower<= (closed x) (open y))
         (<= (rfix x) (rfix y)))
  :enable lower<=)

(defrule lower<=-of-open-and-closed
  (equal (lower<= (open x) (closed y))
         (< (rfix x) (rfix y)))
  :enable lower<=)

(defrule lower<=-of-open-and-open
  (equal (lower<= (open x) (open y))
         (<= (rfix x) (rfix y)))
  :enable lower<=)

(defrule reflexivity-of-lower<=
  (lower<= x x)
  :enable lower<=)

(defruled antisymmetry-of-lower<=-weak
  (implies (and (lower<= x y)
                (lower<= y x))
           (bound-equiv x y))
  :enable (lower<=
           bound-equiv-of-bounds))

(defruled antisymmetry-of-lower<=
  (equal (and (lower<= x y)
              (lower<= y x))
         (bound-equiv x y))
  :use antisymmetry-of-lower<=-weak)

(defrule antisymmetry-of-lower<=-forward-chaining
  (implies (and (lower<= x y)
                (lower<= y x))
           (bound-equiv x y))
  :rule-classes :forward-chaining
  :by antisymmetry-of-lower<=-weak)

(defrule transitivity-of-lower<=
  (implies (and (lower<= x y)
                (lower<= y z))
           (lower<= x z))
  :enable lower<=)

(defruled totality-of-lower<=
  (implies (not (lower<= x y))
           (lower<= y x))
  :enable lower<=)

(defrule totality-of-lower<=-forward-chaining
  (implies (not (lower<= x y))
           (lower<= y x))
  :rule-classes :forward-chaining
  :by totality-of-lower<=)

(defrule bound-finitep-when-lower<=-and-bound-finitep
  (implies (and (lower<= x y)
                (bound-finitep x))
           (bound-finitep y))
  :enable lower<=)

(defrule <=-of-bound-value-when-lower<=
  (implies (and (lower<= x y)
                (bound-finitep x))
           (<= (bound-value x) (bound-value y)))
  :rule-classes :linear
  :enable lower<=)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define upper<=
  ((x boundp)
   (y boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "The order on upper bounds."
  :long
  (xdoc::topstring-p
   "One upper bound is below another
    when every rational that it admits is admitted by the other
    (see @(tsee upper-inp)).
    This is a total order.
    The infinite bound is the greatest element.
    Of a closed bound and an open bound with the same value,
    the open bound is the lesser.")
  (or (not (bound-finitep y))
      (and (bound-finitep x)
           (let ((x-value (bound-value x))
                 (y-value (bound-value y)))
             (or (< x-value y-value)
                 (and (= x-value y-value)
                      (or (not (bound-closedp x))
                          (bound-closedp y))))))))

;;;;;;;;;;;;;;;;;;;;

(defrule upper<=-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (upper<= x0 y)
                  (upper<= x1 y)))
  :rule-classes :congruence
  :enable upper<=)

(defrule upper<=-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (upper<= x y0)
                  (upper<= x y1)))
  :rule-classes :congruence
  :enable upper<=)

(defrule upper<=-of-nil
  (equal (upper<= nil y)
         (not (bound-finitep y)))
  :enable upper<=)

(defrule upper<=-of-arg1-and-nil
  (upper<= x nil)
  :enable upper<=)

(defruled upper<=-when-not-bound-finitep-of-arg2
  (implies (not (bound-finitep y))
           (upper<= x y))
  :enable upper<=)

(defrule upper<=-when-not-bound-finitep-of-arg2-cheap
  (implies (not (bound-finitep y))
           (upper<= x y))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper<=-when-not-bound-finitep-of-arg2)

(defrule upper<=-of-closed-and-closed
  (equal (upper<= (closed x) (closed y))
         (<= (rfix x) (rfix y)))
  :enable upper<=)

(defrule upper<=-of-closed-and-open
  (equal (upper<= (closed x) (open y))
         (< (rfix x) (rfix y)))
  :enable upper<=)

(defrule upper<=-of-open-and-closed
  (equal (upper<= (open x) (closed y))
         (<= (rfix x) (rfix y)))
  :enable upper<=)

(defrule upper<=-of-open-and-open
  (equal (upper<= (open x) (open y))
         (<= (rfix x) (rfix y)))
  :enable upper<=)

(defrule reflexivity-of-upper<=
  (upper<= x x)
  :enable upper<=)

(defruled antisymmetry-of-upper<=-weak
  (implies (and (upper<= x y)
                (upper<= y x))
           (bound-equiv x y))
  :enable (upper<=
           bound-equiv-of-bounds))

(defruled antisymmetry-of-upper<=
  (equal (and (upper<= x y)
              (upper<= y x))
         (bound-equiv x y))
  :use antisymmetry-of-upper<=-weak)

(defrule antisymmetry-of-upper<=-forward-chaining
  (implies (and (upper<= x y)
                (upper<= y x))
           (bound-equiv x y))
  :rule-classes :forward-chaining
  :by antisymmetry-of-upper<=-weak)

(defrule transitivity-of-upper<=
  (implies (and (upper<= x y)
                (upper<= y z))
           (upper<= x z))
  :enable upper<=)

(defruled totality-of-upper<=
  (implies (not (upper<= x y))
           (upper<= y x))
  :enable upper<=)

(defrule totality-of-upper<=-forward-chaining
  (implies (not (upper<= x y))
           (upper<= y x))
  :rule-classes :forward-chaining
  :by totality-of-upper<=)

(defrule bound-finitep-when-upper<=-and-bound-finitep
  (implies (and (upper<= x y)
                (bound-finitep y))
           (bound-finitep x))
  :enable upper<=)

(defrule <=-of-bound-value-when-upper<=
  (implies (and (upper<= x y)
                (bound-finitep y))
           (<= (bound-value x) (bound-value y)))
  :rule-classes :linear
  :enable upper<=)
