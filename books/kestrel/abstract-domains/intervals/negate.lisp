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
(include-book "bounds/add-defs")
(include-book "bounds/negate-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "inp-defs")
(include-book "subintervalp-defs")
(include-book "intersect-defs")
(include-book "hull-defs")
(include-book "add-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/type"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/inp"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/add"))
(local (include-book "bounds/negate"))
(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "inp"))
(local (include-book "subintervalp"))
(local (include-book "extensionality"))
(local (include-book "intersect"))
(local (include-book "hull"))
(local (include-book "add"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc -
  :parents (arithmetic)
  :short "Negate an interval, or subtract one interval from another."
  :long
  (xdoc::topstring
   (xdoc::p
    "With one argument, @('-') negates an interval (see @(tsee unary--)).
     The negation contains exactly the negations of the rationals
     that the interval contains.
     Its lower bound is the negation of the interval's upper bound,
     and its upper bound is the negation of the interval's lower bound
     (see @(tsee bound--)).")
   (xdoc::p
    "With two arguments, @('-') subtracts the second from the first
     (see @(tsee binary--)).
     This is the sum of the first and the negation of the second,
     so the difference contains exactly the differences
     of a rational from the first and a rational from the second.")))

(define unary-- ((x intervalp))
  :returns (negation intervalp)
  :parents (-)
  :short "Negate an interval."
  (if (emptyp x)
      (empty)
    (interval (bound-- (upper x))
              (bound-- (lower x)))))

(defmacro - (x &optional (y 'nil binaryp))
  (if binaryp
      (list 'binary-- x y)
    (list 'unary-- x)))

(add-macro-fn - unary--)

(define binary--
  ((x intervalp)
   (y intervalp))
  :returns (difference intervalp)
  :parents (-)
  :short "Subtract one interval from another."
  :long
  (xdoc::topstring-p
   "Logically, this is @('(+ x (- y))'),
    and it is enabled by default.
    It exists to compute the difference directly.
    Theorems are stated in terms of @(tsee +) and the negation.")
  (mbe :logic (+ x (- y))
       :exec (if (or (emptyp x)
                     (emptyp y))
                 (empty)
               (interval (bound-- (lower x) (upper y))
                         (bound-- (upper x) (lower y)))))
  :enabled t
  :guard-hints (("Goal" :in-theory (enable + -))))

;;;;;;;;;;;;;;;;;;;;

(defrule --type-prescription
  (intervalp (- x))
  :rule-classes ((:type-prescription :typed-term (- x))))

(defrule --when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (- x0)
                  (- x1)))
  :rule-classes :congruence
  :enable -)

(defrule equal-of---and-empty
  (equal (equal (- x) (empty))
         (equal x (empty)))
  :enable -)

(defrule lower-of--
  (equal (lower (- x))
         (bound-- (upper x)))
  :enable -)

(defrule upper-of--
  (equal (upper (- x))
         (bound-- (lower x)))
  :enable -)

(defrule inp-of-arg1-and--
  (equal (inp r (- x))
         (inp (acl2::- r) x))
  :enable inp)

(defrule --of--
  (equal (- (- x))
         (fix x))
  :enable equal-of-intervals)

(defrule equal-of---and--
  (equal (equal (- x) (- y))
         (equiv x y))
  :enable (equal-of-intervals
           equiv-of-intervals
           bound-equiv))

(defrule exactp-of--
  (equal (exactp (- x))
         (exactp x))
  :enable (exactp
           bound-equiv))

(defrule subintervalp-of---and--
  (equal (subintervalp (- x) (- y))
         (subintervalp x y))
  :enable subintervalp)

(defrule --of-empty
  (equal (- (empty))
         (empty)))

(defrule --of-exact
  (equal (- (exact value))
         (exact (acl2::- (rfix value))))
  :enable equal-of-intervals)

(defrule --of-interval
  (equal (- (interval lower upper))
         (interval (bound-- upper) (bound-- lower)))
  :enable -)

(defrule --of-interval-nil-nil
  (equal (- (interval nil nil))
         (interval nil nil)))

;;;;;;;;;;;;;;;;;;;;

(defrule --of-+
  (equal (- (+ x y))
         (+ (- x) (- y)))
  :enable equal-of-intervals)

(defrule --of-intersect
  (equal (- (intersect x y))
         (intersect (- x) (- y)))
  :enable extensionality)

(defrule --of-hull
  (equal (- (hull x y))
         (hull (- x) (- y)))
  :enable (equal-of-intervals
           lower-of-hull
           upper-of-hull))
