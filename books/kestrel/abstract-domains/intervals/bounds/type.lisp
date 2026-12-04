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

(include-book "kestrel/utilities/arith-fix-and-equiv-defs" :dir :system)

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define boundp (x)
  :parents (bounds)
  :short "Recognizer for @(see bounds)."
  (or (null x)
      (rationalp x)
      (and (consp x)
           (rationalp (car x))
           (null (cdr x)))))

;;;;;;;;;;;;;;;;;;;;

(defrule boundp-type-prescription
  (booleanp (boundp x))
  :rule-classes ((:type-prescription :typed-term (boundp x)))
  :enable boundp)

(defrule boundp-compound-recognizer
  (implies (boundp x)
           (or (equal x nil)
               (rationalp x)
               (consp x)))
  :rule-classes :compound-recognizer
  :enable boundp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-fix ((bound boundp))
  :returns (bound$ boundp)
  :parents (bounds)
  :short "Fixing function for @(see bounds)."
  :long
  (xdoc::topstring-p
   "If the argument is not a bound, we default to the infinite bound,
    which imposes no constraint.")
  (mbe :logic (if (boundp bound)
                  bound
                nil)
       :exec bound)
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-fix-type-prescription
  (boundp (bound-fix bound))
  :rule-classes ((:type-prescription :typed-term (bound-fix bound))))

(defrule bound-fix-when-boundp
  (implies (boundp bound)
           (equal (bound-fix bound)
                  bound))
  :enable bound-fix)

(defruled bound-fix-when-not-boundp
  (implies (not (boundp bound))
           (equal (bound-fix bound)
                  nil))
  :enable bound-fix)

(defrule bound-fix-when-not-boundp-cheap
  (implies (not (boundp bound))
           (equal (bound-fix bound)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-fix-when-not-boundp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-equiv
  ((x boundp)
   (y boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "Equivalence of @(see bounds)."
  :long
  (xdoc::topstring-p
   "This is a typical equality of fixers.")
  (equal (bound-fix x)
         (bound-fix y))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defequiv bound-equiv
  :hints (("Goal" :in-theory (enable bound-equiv))))

(defrule bound-fix-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-fix bound0)
                  (bound-fix bound1)))
  :rule-classes :congruence
  :enable bound-equiv)

(defrule bound-fix-under-bound-equiv
  (bound-equiv (bound-fix bound)
               bound)
  :enable bound-equiv)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define closed ((value rationalp))
  :returns (bound boundp
                  :hints (("Goal" :in-theory (enable boundp))))
  :parents (bounds)
  :short "Construct a closed bound."
  :long
  (xdoc::topstring-p
   "A closed bound admits its value.")
  (rational-fix value)
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e closed)))

(defrule closed-type-prescription
  (boundp (closed value))
  :rule-classes ((:type-prescription :typed-term (closed value))))

(defrule closed-when-rational-equiv-congruence
  (implies (rational-equiv value0 value1)
           (equal (closed value0)
                  (closed value1)))
  :rule-classes :congruence
  :enable closed)

(defrule closed-under-iff
  (closed value)
  :enable closed)

(defrule equal-of-closed-and-closed
  (equal (equal (closed x) (closed y))
         (equal (rfix x) (rfix y)))
  :enable closed)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define open ((value rationalp))
  :returns (bound boundp
                  :hints (("Goal" :in-theory (enable boundp))))
  :parents (bounds)
  :short "Construct an open bound."
  :long
  (xdoc::topstring-p
   "An open bound does not admit its value.")
  (list (rational-fix value))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(in-theory (disable (:e open)))

(defrule open-type-prescription
  (boundp (open value))
  :rule-classes ((:type-prescription :typed-term (open value))))

(defrule open-when-rational-equiv-congruence
  (implies (rational-equiv value0 value1)
           (equal (open value0)
                  (open value1)))
  :rule-classes :congruence
  :enable open)

(defrule open-under-iff
  (open value)
  :enable open)

(defrule equal-of-open-and-open
  (equal (equal (open x) (open y))
         (equal (rfix x) (rfix y)))
  :enable open)

(defrule equal-of-closed-and-open
  (not (equal (closed x) (open y)))
  :enable (closed
           open))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-finitep ((bound boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "Check that a bound is finite."
  :long
  (xdoc::topstring-p
   "A bound is finite when it is not the infinite bound, @('nil').
    A finite bound has a value (see @(tsee bound-value)),
    and is either closed or open (see @(tsee bound-closedp)).")
  (mbe :logic (and (bound-fix bound) t)
       :exec (and bound t))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-finitep-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-finitep bound0)
                  (bound-finitep bound1)))
  :rule-classes :congruence
  :enable bound-finitep)

(defrule bound-finitep-of-closed
  (bound-finitep (closed value))
  :enable bound-finitep)

(defrule bound-finitep-of-open
  (bound-finitep (open value))
  :enable bound-finitep)

(defrule bound-fix-under-iff
  (iff (bound-fix bound)
       (bound-finitep bound))
  :enable bound-finitep)

(theory-invariant (incompatible! (:rewrite bound-fix-under-iff)
                                 (:definition bound-finitep$inline)))

(defruled bound-fix-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (equal (bound-fix bound)
                  nil))
  :enable bound-finitep
  :disable bound-fix-under-iff)

(defrule bound-fix-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (equal (bound-fix bound)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-fix-when-not-bound-finitep)

(defruled bound-finitep-when-not-boundp
  (implies (not (boundp bound))
           (not (bound-finitep bound)))
  :enable bound-finitep
  :disable bound-fix-under-iff)

(defrule bound-finitep-when-not-boundp-cheap
  (implies (not (boundp bound))
           (not (bound-finitep bound)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-finitep-when-not-boundp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-closedp ((bound boundp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (bounds)
  :short "Check that a bound is finite and closed."
  :long
  (xdoc::topstring-p
   "A finite bound that is not closed is open.
    The infinite bound is not closed.")
  (rationalp bound)
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule bound-closedp-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-closedp bound0)
                  (bound-closedp bound1)))
  :rule-classes :congruence
  :enable (bound-closedp
           bound-equiv
           bound-fix
           boundp))

(defrule bound-closedp-of-closed
  (bound-closedp (closed value))
  :enable (bound-closedp
           closed))

(defrule bound-closedp-of-open
  (not (bound-closedp (open value)))
  :enable (bound-closedp
           open))

(defruled bound-finitep-when-bound-closedp
  (implies (bound-closedp bound)
           (bound-finitep bound))
  :enable (bound-closedp
           bound-finitep
           boundp)
  :disable bound-fix-under-iff)

(defrule bound-finitep-when-bound-closedp-forward-chaining
  (implies (bound-closedp bound)
           (bound-finitep bound))
  :rule-classes :forward-chaining
  :by bound-finitep-when-bound-closedp)

(defruled boundp-when-bound-closedp
  (implies (bound-closedp (double-rewrite bound))
           (boundp bound))
  :enable (bound-closedp
           boundp))

(defrule boundp-when-bound-closedp-forward-chaining
  (implies (bound-closedp bound)
           (boundp bound))
  :rule-classes :forward-chaining
  :enable boundp-when-bound-closedp)

(defruled bound-closedp-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (not (bound-closedp bound))))

(defrule bound-closedp-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (not (bound-closedp bound)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-closedp-when-not-bound-finitep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bound-value ((bound boundp))
  :guard (bound-finitep bound)
  :returns (value rationalp
                  :rule-classes :type-prescription
                  :hints (("Goal" :in-theory (e/d (bound-finitep
                                                   bound-fix
                                                   boundp)
                                                  (bound-fix-under-iff)))))
  :parents (bounds)
  :short "Get the value of a finite bound."
  :long
  (xdoc::topstring-p
   "If the bound is infinite (contrary to the guard),
    we logically return @('0').")
  (mbe :logic (cond ((rationalp bound) bound)
                    ((bound-finitep bound) (car bound))
                    (t 0))
       :exec (if (consp bound)
                 (car bound)
               bound))
  :inline t
  :guard-hints (("Goal" :in-theory (e/d (bound-finitep
                                         bound-fix
                                         boundp)
                                        (bound-fix-under-iff)))))

;;;;;;;;;;;;;;;;;;;;

(defrule bound-value-when-bound-equiv-congruence
  (implies (bound-equiv bound0 bound1)
           (equal (bound-value bound0)
                  (bound-value bound1)))
  :rule-classes :congruence
  :enable (bound-value
           bound-equiv
           bound-finitep
           bound-fix
           boundp)
  :disable bound-fix-under-iff)

(defrule bound-value-of-closed
  (equal (bound-value (closed value))
         (rfix value))
  :enable (bound-value
           closed))

(defrule bound-value-of-open
  (equal (bound-value (open value))
         (rfix value))
  :enable (bound-value
           bound-finitep
           boundp
           open)
  :disable bound-fix-under-iff)

(defruled bound-value-when-not-bound-finitep
  (implies (not (bound-finitep bound))
           (equal (bound-value bound)
                  0))
  :enable (bound-value
           bound-finitep
           boundp)
  :disable bound-fix-under-iff)

(defrule bound-value-when-not-bound-finitep-cheap
  (implies (not (bound-finitep bound))
           (equal (bound-value bound)
                  0))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound-value-when-not-bound-finitep)

;;;;;;;;;;;;;;;;;;;;

(defrule closed-of-bound-value-when-bound-closedp
  (implies (bound-closedp bound)
           (equal (closed (bound-value bound))
                  bound))
  :enable (closed
           bound-value
           bound-closedp))

(defrule open-of-bound-value-when-not-bound-closedp
  (implies (and (bound-finitep bound)
                (not (bound-closedp bound)))
           (equal (open (bound-value bound))
                  (bound-fix bound)))
  :enable (open
           bound-value
           bound-closedp
           bound-finitep
           bound-fix
           boundp)
  :disable bound-fix-under-iff)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled bound-equiv-extensionality
  (equal (bound-equiv x y)
         (and (equal (bound-finitep x) (bound-finitep y))
              (equal (bound-closedp x) (bound-closedp y))
              (equal (bound-value x) (bound-value y))))
  :enable (bound-equiv
           bound-value
           bound-closedp
           bound-finitep
           bound-fix
           boundp)
  :disable bound-fix-under-iff)

(defruled bound-extensionality-no-backchain-limit
  (implies (and (boundp x)
                (boundp y)
                (bound-equiv x$ (double-rewrite x))
                (bound-equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (equal (bound-finitep x$) (bound-finitep y$))
                       (equal (bound-closedp x$) (bound-closedp y$))
                       (equal (bound-value x$) (bound-value y$)))))
  :use (:instance bound-equiv-extensionality
                  (x x$)
                  (y y$))
  :enable bound-equiv)

(defruled bound-extensionality
  (implies (and (boundp x)
                (boundp y)
                (bound-equiv x$ (double-rewrite x))
                (bound-equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (equal (bound-finitep x$) (bound-finitep y$))
                       (equal (bound-closedp x$) (bound-closedp y$))
                       (equal (bound-value x$) (bound-value y$)))))
  :parents (bounds)
  :short "Extensional equality of @(see bounds)."
  :long
  (xdoc::topstring-p
   "Two bounds are equal exactly when they agree on
    @(tsee bound-finitep), @(tsee bound-closedp), and @(tsee bound-value).
    Enable this rule to prove an equality that way.")
  :rule-classes ((:rewrite :backchain-limit-lst (1 1 nil nil)))
  :by bound-extensionality-no-backchain-limit)
