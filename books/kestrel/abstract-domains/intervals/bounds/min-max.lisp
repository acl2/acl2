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

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "bound"))
(local (include-book "order"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc lower-min
  :parents (bounds)
  :short "The lesser of two or more lower bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the meet under @(tsee lower<=).
     It admits a rational when either argument does.")
   (xdoc::p
    "@('lower-min') is a macro taking one or more arguments,
     which it nests to the right using @(tsee binary-lower-min$inline).
     With one argument, it returns the @(tsee bound-fix) of that argument.")))

(define binary-lower-min$inline
  ((x boundp)
   (y boundp))
  :returns (min boundp)
  :parents (lower-min)
  :short "The lesser of two lower bounds."
  (if (lower<= x y)
      (bound-fix x)
    (bound-fix y)))

(defmacro lower-min (bound &rest bounds)
  (if (endp bounds)
      (list 'bound-fix bound)
    (xxxjoin 'binary-lower-min$inline (cons bound bounds))))

(add-macro-fn lower-min binary-lower-min$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule lower-min-type-prescription
  (boundp (lower-min x y))
  :rule-classes ((:type-prescription :typed-term (lower-min x y))))

(defrule lower-min-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (lower-min x0 y)
                  (lower-min x1 y)))
  :rule-classes :congruence
  :enable lower-min)

(defrule lower-min-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (lower-min x y0)
                  (lower-min x y1)))
  :rule-classes :congruence
  :enable lower-min)

(defruled lower-min-when-lower<=
  (implies (lower<= x y)
           (equal (lower-min x y)
                  (bound-fix x)))
  :enable lower-min)

(defrule lower-min-when-lower<=-cheap
  (implies (lower<= x y)
           (equal (lower-min x y)
                  (bound-fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-min-when-lower<=)

(defruled lower-min-when-not-lower<=
  (implies (not (lower<= x y))
           (equal (lower-min x y)
                  (bound-fix y)))
  :enable lower-min)

(defrule lower-min-when-not-lower<=-cheap
  (implies (not (lower<= x y))
           (equal (lower-min x y)
                  (bound-fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-min-when-not-lower<=)

(defruled lower-min-when-lower<=-arg2-arg1
  (implies (lower<= y x)
           (equal (lower-min x y)
                  (bound-fix y)))
  :enable lower-min)

(defrule lower-min-when-lower<=-arg2-arg1-cheap
  (implies (lower<= y x)
           (equal (lower-min x y)
                  (bound-fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-min-when-lower<=-arg2-arg1)

(defrule lower<=-of-lower-min-left
  (lower<= (lower-min x y) x)
  :enable lower-min)

(defrule lower<=-of-lower-min-right
  (lower<= (lower-min x y) y)
  :enable lower-min)

(defrule lower<=-of-arg1-and-lower-min
  (equal (lower<= z (lower-min x y))
         (and (lower<= z x)
              (lower<= z y)))
  :enable lower-min)

(defruled lower<=-of-lower-min
  (equal (lower<= (lower-min x y) z)
         (or (lower<= x z)
             (lower<= y z)))
  :enable lower-min)

(defrule associativity-of-lower-min
  (equal (lower-min (lower-min x y) z)
         (lower-min x y z))
  :enable lower-min)

(defrule commutativity-of-lower-min
  (equal (lower-min y x)
         (lower-min x y))
  :enable (lower-min
           equal-of-bounds))

(defrule commutativity-2-of-lower-min
  (equal (lower-min y x z)
         (lower-min x y z))
  :enable lower-min)

(defrule idempotence-of-lower-min
  (equal (lower-min x x)
         (bound-fix x))
  :enable lower-min)

(defrule lower-min-contraction
  (equal (lower-min x x y)
         (lower-min x y))
  :enable lower-min)

(defruled monotonicity-of-lower-min-left
  (implies (lower<= x0 x1)
           (lower<= (lower-min x0 y)
                    (lower-min x1 y)))
  :enable lower<=-of-lower-min)

(defruled monotonicity-of-lower-min-right
  (implies (lower<= y0 y1)
           (lower<= (lower-min x y0)
                    (lower-min x y1)))
  :enable lower<=-of-lower-min)

(defrule monotonicity-of-lower-min
  (implies (and (lower<= x0 x1)
                (lower<= y0 y1))
           (lower<= (lower-min x0 y0)
                    (lower-min x1 y1)))
  :enable lower<=-of-lower-min)

(defrule lower-min-of-nil
  (equal (lower-min nil y)
         nil)
  :enable lower-min)

(defrule lower-min-of-arg1-and-nil
  (equal (lower-min x nil)
         nil))

(defrule bound-finitep-of-lower-min
  (equal (bound-finitep (lower-min x y))
         (and (bound-finitep x)
              (bound-finitep y)))
  :enable lower-min)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc lower-max
  :parents (bounds)
  :short "The greater of two or more lower bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the join under @(tsee lower<=).
     It admits a rational when both arguments do.")
   (xdoc::p
    "@('lower-max') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-lower-max$inline).
     With no arguments, it returns the infinite bound;
     with one, it returns the @(tsee bound-fix) of that argument.")))

(define binary-lower-max$inline
  ((x boundp)
   (y boundp))
  :returns (max boundp)
  :parents (lower-max)
  :short "The greater of two lower bounds."
  (if (lower<= x y)
      (bound-fix y)
    (bound-fix x)))

(defmacro lower-max (&rest bounds)
  (if (endp bounds)
      nil
    (if (rest bounds)
        (xxxjoin 'binary-lower-max$inline bounds)
      (list 'bound-fix (first bounds)))))

(add-macro-fn lower-max binary-lower-max$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule lower-max-type-prescription
  (boundp (lower-max x y))
  :rule-classes ((:type-prescription :typed-term (lower-max x y))))

(defrule lower-max-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (lower-max x0 y)
                  (lower-max x1 y)))
  :rule-classes :congruence
  :enable lower-max)

(defrule lower-max-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (lower-max x y0)
                  (lower-max x y1)))
  :rule-classes :congruence
  :enable lower-max)

(defruled lower-max-when-lower<=
  (implies (lower<= x y)
           (equal (lower-max x y)
                  (bound-fix y)))
  :enable lower-max)

(defrule lower-max-when-lower<=-cheap
  (implies (lower<= x y)
           (equal (lower-max x y)
                  (bound-fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-max-when-lower<=)

(defruled lower-max-when-not-lower<=
  (implies (not (lower<= x y))
           (equal (lower-max x y)
                  (bound-fix x)))
  :enable lower-max)

(defrule lower-max-when-not-lower<=-cheap
  (implies (not (lower<= x y))
           (equal (lower-max x y)
                  (bound-fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-max-when-not-lower<=)

(defruled lower-max-when-lower<=-arg2-arg1
  (implies (lower<= y x)
           (equal (lower-max x y)
                  (bound-fix x)))
  :enable lower-max)

(defrule lower-max-when-lower<=-arg2-arg1-cheap
  (implies (lower<= y x)
           (equal (lower-max x y)
                  (bound-fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by lower-max-when-lower<=-arg2-arg1)

(defrule lower<=-of-arg1-and-lower-max-left
  (lower<= x (lower-max x y))
  :enable lower-max)

(defrule lower<=-of-arg1-and-lower-max-right
  (lower<= y (lower-max x y))
  :enable lower-max)

(defrule lower<=-of-lower-max
  (equal (lower<= (lower-max x y) z)
         (and (lower<= x z)
              (lower<= y z)))
  :enable lower-max)

(defruled lower<=-of-arg1-and-lower-max
  (equal (lower<= z (lower-max x y))
         (or (lower<= z x)
             (lower<= z y)))
  :enable lower-max)

(defrule associativity-of-lower-max
  (equal (lower-max (lower-max x y) z)
         (lower-max x y z))
  :enable lower-max)

(defrule commutativity-of-lower-max
  (equal (lower-max y x)
         (lower-max x y))
  :enable (lower-max
           equal-of-bounds))

(defrule commutativity-2-of-lower-max
  (equal (lower-max y x z)
         (lower-max x y z))
  :enable lower-max)

(defrule idempotence-of-lower-max
  (equal (lower-max x x)
         (bound-fix x))
  :enable lower-max)

(defrule lower-max-contraction
  (equal (lower-max x x y)
         (lower-max x y))
  :enable lower-max)

(defruled monotonicity-of-lower-max-left
  (implies (lower<= x0 x1)
           (lower<= (lower-max x0 y)
                    (lower-max x1 y))))

(defruled monotonicity-of-lower-max-right
  (implies (lower<= y0 y1)
           (lower<= (lower-max x y0)
                    (lower-max x y1))))

(defrule monotonicity-of-lower-max
  (implies (and (lower<= x0 x1)
                (lower<= y0 y1))
           (lower<= (lower-max x0 y0)
                    (lower-max x1 y1))))

(defrule lower-max-of-nil
  (equal (lower-max nil y)
         (bound-fix y))
  :enable lower-max)

(defrule lower-max-of-arg1-and-nil
  (equal (lower-max x nil)
         (bound-fix x)))

(defrule bound-finitep-of-lower-max
  (equal (bound-finitep (lower-max x y))
         (or (bound-finitep x)
             (bound-finitep y)))
  :enable lower-max)

;;;;;;;;;;;;;;;;;;;;

(defrule absorption-of-lower-min
  (equal (lower-min x (lower-max x y))
         (bound-fix x))
  :enable lower-min)

(defrule absorption-of-lower-max
  (equal (lower-max x (lower-min x y))
         (bound-fix x))
  :enable lower-max)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc upper-min
  :parents (bounds)
  :short "The lesser of two or more upper bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the meet under @(tsee upper<=).
     It admits a rational when both arguments do.")
   (xdoc::p
    "@('upper-min') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-upper-min$inline).
     With no arguments, it returns the infinite bound;
     with one, it returns the @(tsee bound-fix) of that argument.")))

(define binary-upper-min$inline
  ((x boundp)
   (y boundp))
  :returns (min boundp)
  :parents (upper-min)
  :short "The lesser of two upper bounds."
  (if (upper<= x y)
      (bound-fix x)
    (bound-fix y)))

(defmacro upper-min (&rest bounds)
  (if (endp bounds)
      nil
    (if (rest bounds)
        (xxxjoin 'binary-upper-min$inline bounds)
      (list 'bound-fix (first bounds)))))

(add-macro-fn upper-min binary-upper-min$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule upper-min-type-prescription
  (boundp (upper-min x y))
  :rule-classes ((:type-prescription :typed-term (upper-min x y))))

(defrule upper-min-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (upper-min x0 y)
                  (upper-min x1 y)))
  :rule-classes :congruence
  :enable upper-min)

(defrule upper-min-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (upper-min x y0)
                  (upper-min x y1)))
  :rule-classes :congruence
  :enable upper-min)

(defruled upper-min-when-upper<=
  (implies (upper<= x y)
           (equal (upper-min x y)
                  (bound-fix x)))
  :enable upper-min)

(defrule upper-min-when-upper<=-cheap
  (implies (upper<= x y)
           (equal (upper-min x y)
                  (bound-fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-min-when-upper<=)

(defruled upper-min-when-not-upper<=
  (implies (not (upper<= x y))
           (equal (upper-min x y)
                  (bound-fix y)))
  :enable upper-min)

(defrule upper-min-when-not-upper<=-cheap
  (implies (not (upper<= x y))
           (equal (upper-min x y)
                  (bound-fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-min-when-not-upper<=)

(defruled upper-min-when-upper<=-arg2-arg1
  (implies (upper<= y x)
           (equal (upper-min x y)
                  (bound-fix y)))
  :enable upper-min)

(defrule upper-min-when-upper<=-arg2-arg1-cheap
  (implies (upper<= y x)
           (equal (upper-min x y)
                  (bound-fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-min-when-upper<=-arg2-arg1)

(defrule upper<=-of-upper-min-left
  (upper<= (upper-min x y) x)
  :enable upper-min)

(defrule upper<=-of-upper-min-right
  (upper<= (upper-min x y) y)
  :enable upper-min)

(defrule upper<=-of-arg1-and-upper-min
  (equal (upper<= z (upper-min x y))
         (and (upper<= z x)
              (upper<= z y)))
  :enable upper-min)

(defruled upper<=-of-upper-min
  (equal (upper<= (upper-min x y) z)
         (or (upper<= x z)
             (upper<= y z)))
  :enable upper-min)

(defrule associativity-of-upper-min
  (equal (upper-min (upper-min x y) z)
         (upper-min x y z))
  :enable upper-min)

(defrule commutativity-of-upper-min
  (equal (upper-min y x)
         (upper-min x y))
  :enable (upper-min
           equal-of-bounds))

(defrule commutativity-2-of-upper-min
  (equal (upper-min y x z)
         (upper-min x y z))
  :enable upper-min)

(defrule idempotence-of-upper-min
  (equal (upper-min x x)
         (bound-fix x))
  :enable upper-min)

(defrule upper-min-contraction
  (equal (upper-min x x y)
         (upper-min x y))
  :enable upper-min)

(defruled monotonicity-of-upper-min-left
  (implies (upper<= x0 x1)
           (upper<= (upper-min x0 y)
                    (upper-min x1 y)))
  :enable upper<=-of-upper-min)

(defruled monotonicity-of-upper-min-right
  (implies (upper<= y0 y1)
           (upper<= (upper-min x y0)
                    (upper-min x y1)))
  :enable upper<=-of-upper-min)

(defrule monotonicity-of-upper-min
  (implies (and (upper<= x0 x1)
                (upper<= y0 y1))
           (upper<= (upper-min x0 y0)
                    (upper-min x1 y1)))
  :enable upper<=-of-upper-min)

(defrule upper-min-of-nil
  (equal (upper-min nil y)
         (bound-fix y))
  :enable upper-min)

(defrule upper-min-of-arg1-and-nil
  (equal (upper-min x nil)
         (bound-fix x)))

(defrule bound-finitep-of-upper-min
  (equal (bound-finitep (upper-min x y))
         (or (bound-finitep x)
             (bound-finitep y)))
  :enable upper-min)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc upper-max
  :parents (bounds)
  :short "The greater of two or more upper bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the join under @(tsee upper<=).
     It admits a rational when either argument does.")
   (xdoc::p
    "@('upper-max') is a macro taking one or more arguments,
     which it nests to the right using @(tsee binary-upper-max$inline).
     With one argument, it returns the @(tsee bound-fix) of that argument.")))

(define binary-upper-max$inline
  ((x boundp)
   (y boundp))
  :returns (max boundp)
  :parents (upper-max)
  :short "The greater of two upper bounds."
  (if (upper<= x y)
      (bound-fix y)
    (bound-fix x)))

(defmacro upper-max (bound &rest bounds)
  (if (endp bounds)
      (list 'bound-fix bound)
    (xxxjoin 'binary-upper-max$inline (cons bound bounds))))

(add-macro-fn upper-max binary-upper-max$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule upper-max-type-prescription
  (boundp (upper-max x y))
  :rule-classes ((:type-prescription :typed-term (upper-max x y))))

(defrule upper-max-when-bound-equiv-of-arg1-congruence
  (implies (bound-equiv x0 x1)
           (equal (upper-max x0 y)
                  (upper-max x1 y)))
  :rule-classes :congruence
  :enable upper-max)

(defrule upper-max-when-bound-equiv-of-arg2-congruence
  (implies (bound-equiv y0 y1)
           (equal (upper-max x y0)
                  (upper-max x y1)))
  :rule-classes :congruence
  :enable upper-max)

(defruled upper-max-when-upper<=
  (implies (upper<= x y)
           (equal (upper-max x y)
                  (bound-fix y)))
  :enable upper-max)

(defrule upper-max-when-upper<=-cheap
  (implies (upper<= x y)
           (equal (upper-max x y)
                  (bound-fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-max-when-upper<=)

(defruled upper-max-when-not-upper<=
  (implies (not (upper<= x y))
           (equal (upper-max x y)
                  (bound-fix x)))
  :enable upper-max)

(defrule upper-max-when-not-upper<=-cheap
  (implies (not (upper<= x y))
           (equal (upper-max x y)
                  (bound-fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-max-when-not-upper<=)

(defruled upper-max-when-upper<=-arg2-arg1
  (implies (upper<= y x)
           (equal (upper-max x y)
                  (bound-fix x)))
  :enable upper-max)

(defrule upper-max-when-upper<=-arg2-arg1-cheap
  (implies (upper<= y x)
           (equal (upper-max x y)
                  (bound-fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by upper-max-when-upper<=-arg2-arg1)

(defrule upper<=-of-arg1-and-upper-max-left
  (upper<= x (upper-max x y))
  :enable upper-max)

(defrule upper<=-of-arg1-and-upper-max-right
  (upper<= y (upper-max x y))
  :enable upper-max)

(defrule upper<=-of-upper-max
  (equal (upper<= (upper-max x y) z)
         (and (upper<= x z)
              (upper<= y z)))
  :enable upper-max)

(defruled upper<=-of-arg1-and-upper-max
  (equal (upper<= z (upper-max x y))
         (or (upper<= z x)
             (upper<= z y)))
  :enable upper-max)

(defrule associativity-of-upper-max
  (equal (upper-max (upper-max x y) z)
         (upper-max x y z))
  :enable upper-max)

(defrule commutativity-of-upper-max
  (equal (upper-max y x)
         (upper-max x y))
  :enable (upper-max
           equal-of-bounds))

(defrule commutativity-2-of-upper-max
  (equal (upper-max y x z)
         (upper-max x y z))
  :enable upper-max)

(defrule idempotence-of-upper-max
  (equal (upper-max x x)
         (bound-fix x))
  :enable upper-max)

(defrule upper-max-contraction
  (equal (upper-max x x y)
         (upper-max x y))
  :enable upper-max)

(defruled monotonicity-of-upper-max-left
  (implies (upper<= x0 x1)
           (upper<= (upper-max x0 y)
                    (upper-max x1 y))))

(defruled monotonicity-of-upper-max-right
  (implies (upper<= y0 y1)
           (upper<= (upper-max x y0)
                    (upper-max x y1))))

(defrule monotonicity-of-upper-max
  (implies (and (upper<= x0 x1)
                (upper<= y0 y1))
           (upper<= (upper-max x0 y0)
                    (upper-max x1 y1))))

(defrule upper-max-of-nil
  (equal (upper-max nil y)
         nil)
  :enable upper-max)

(defrule upper-max-of-arg1-and-nil
  (equal (upper-max x nil)
         nil))

(defrule bound-finitep-of-upper-max
  (equal (bound-finitep (upper-max x y))
         (and (bound-finitep x)
              (bound-finitep y)))
  :enable upper-max)

;;;;;;;;;;;;;;;;;;;;

(defrule absorption-of-upper-min
  (equal (upper-min x (upper-max x y))
         (bound-fix x))
  :enable upper-min)

(defrule absorption-of-upper-max
  (equal (upper-max x (upper-min x y))
         (bound-fix x))
  :enable upper-max)
