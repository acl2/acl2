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
(include-book "bounds/order-defs")
(include-book "bounds/consistent-defs")
(include-book "bounds/reciprocal-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "inp-defs")
(include-book "subintervalp-defs")
(include-book "negate-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/divide" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/type"))
(local (include-book "bounds/order"))
(local (include-book "bounds/inp"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/negate"))
(local (include-book "bounds/reciprocal"))
(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "inp"))
(local (include-book "subintervalp"))
(local (include-book "extensionality"))
(local (include-book "negate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel rfix-of-/
  (equal (rfix (acl2::/ x))
         (acl2::/ (rfix (double-rewrite x))))
  :enable rfix)

(defrulel equal-of-/-and-/
  (implies (and (rationalp x)
                (rationalp y))
           (equal (equal (acl2::/ x) (acl2::/ y))
                  (equal x y)))
  :disable acl2::/-of-/
  :use ((:instance acl2::/-of-/
                   (x x))
        (:instance acl2::/-of-/
                   (x y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc /
  :parents (arithmetic)
  :short "Take the reciprocal of an interval,
          or divide one interval by another."
  :long
  (xdoc::topstring
   (xdoc::p
    "With one argument, @('/') takes the reciprocal of an interval
     (see @(tsee unary-/)).
     The reciprocal contains the reciprocal
     of every nonzero rational that the interval contains.
     A @('0') in the interval contributes nothing,
     so the reciprocal of @($[0, 3]$) is @($[1/3, \\infty)$),
     as is the reciprocal of @($(0, 3]$),
     and the reciprocal of @('(exact 0)') is empty.")
   (xdoc::p
    "When the interval contains no two rationals of opposite signs,
     the reciprocal contains nothing else:
     every rational in it is the reciprocal of a rational in the interval.
     Otherwise, the reciprocals lie on both sides of @('0'),
     arbitrarily far out,
     and the reciprocal is the interval of all rationals.
     For instance, that is the reciprocal of @($[-2, 3]$).")
   (xdoc::p
    "Note that this differs from the reciprocal on rationals,
     @('acl2::/'), for which the reciprocal of @('0') is @('0').
     To account for that value,
     take the @(tsee hull) of the reciprocal with @('(exact 0)')
     when the interval contains @('0').")
   (xdoc::p
    "With two arguments, @('/') divides the first by the second
     (see @(tsee binary-/)).
     This is the product of the first and the reciprocal of the second,
     so the quotient contains every quotient
     of a rational from the first by a nonzero rational from the second.
     For instance, the quotient of @($[1, 2]$) by @($[0, 4]$)
     is @($[1/4, \\infty)$).
     When the second contains no two rationals of opposite signs,
     the quotient contains nothing else.
     Otherwise it is the interval of all rationals,
     unless the first is empty or @('(exact 0)').")))

(define unary-/ ((x intervalp))
  :returns (reciprocal intervalp)
  :parents (/)
  :short "Take the reciprocal of an interval."
  :long
  (xdoc::topstring-p
   "For an interval on one side of @('0'),
    the lower bound of the reciprocal
    is the reciprocal of the interval's upper bound,
    and the upper bound of the reciprocal
    is the reciprocal of the interval's lower bound
    (see @(tsee bound-/)).")
  (if (emptyp x)
      (empty)
    (let* ((lower (lower x))
           (upper (upper x))
           (nonnegativep (lower<= (closed 0) lower))
           (nonpositivep (upper<= upper (closed 0))))
      (cond ((and nonnegativep nonpositivep)
             (empty))
            ((or nonnegativep nonpositivep)
             (interval (bound-/ upper)
                       (bound-/ lower)))
            (t (full))))))

(defmacro / (x &optional (y 'nil binaryp))
  (if binaryp
      (list 'binary-/ x y)
    (list 'unary-/ x)))

(add-macro-fn / unary-/)

;;;;;;;;;;;;;;;;;;;;

(defrule /-type-prescription
  (intervalp (/ x))
  :rule-classes ((:type-prescription :typed-term (/ x))))

(defrule /-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (/ x0)
                  (/ x1)))
  :rule-classes :congruence
  :enable /)

(defruled inp-of-arg1-and-/
  (equal (inp r (/ x))
         (if (or (lower<= (closed 0) (lower x))
                 (upper<= (upper x) (closed 0)))
             (and (not (equal (rfix r) 0))
                  (inp (acl2::/ r) x))
           (not (equal x (empty)))))
  :enable (/
           inp)
  :disable (lower-inp-when-lower<=
            upper-inp-when-upper<=)
  :use ((:instance lower-inp-when-lower<=
                   (r (acl2::/ r))
                   (x (closed 0))
                   (y (lower x)))
        (:instance upper-inp-when-upper<=
                   (r (acl2::/ r))
                   (x (upper x))
                   (y (closed 0)))))

(defrule inp-of-arg1-and-/-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (inp r (/ x))
                  (and (not (equal (rfix r) 0))
                       (inp (acl2::/ r) x))))
  :enable inp-of-arg1-and-/)

(defrule inp-of-arg1-and-/-when-upper<=
  (implies (upper<= (upper x) (closed 0))
           (equal (inp r (/ x))
                  (and (not (equal (rfix r) 0))
                       (inp (acl2::/ r) x))))
  :enable inp-of-arg1-and-/)

(defrule inp-of-arg1-and-/-when-not-inp-of-0
  (implies (not (inp 0 x))
           (equal (inp r (/ x))
                  (and (not (equal (rfix r) 0))
                       (inp (acl2::/ r) x))))
  :enable (inp-of-arg1-and-/
           inp))

(defrule inp-of-/-and-/
  (implies (and (rationalp a)
                (not (equal a 0))
                (inp (double-rewrite a) x))
           (inp (acl2::/ a)
                (/ x)))
  :enable inp-of-arg1-and-/)

(defrule equal-of-/-and-empty
  (equal (equal (/ x) (empty))
         (or (equal x (empty))
             (equal x (exact 0))))
  :enable (/
           equal-of-exact-0-when-lower<=-and-upper<=))

(defrule /-of-empty
  (equal (/ (empty))
         (empty)))

(defrule /-of-exact
  (equal (/ (exact value))
         (if (equal (rfix value) 0)
             (empty)
           (exact (acl2::/ (rfix value)))))
  :enable (/
           equal-of-intervals))

(defrule /-of-interval-nil-nil
  (equal (/ (interval nil nil))
         (interval nil nil))
  :enable /)

(defrule /-of--
  (equal (/ (- x))
         (- (/ x)))
  :enable /)

(defrule inp-of-0-and-/
  (equal (inp 0 (/ x))
         (and (not (equal x (empty)))
              (not (lower<= (closed 0) (lower x)))
              (not (upper<= (upper x) (closed 0)))))
  :enable inp-of-arg1-and-/)

(defruled /-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (/ x)
                  (if (equal x (exact 0))
                      (empty)
                    (interval (bound-/ (upper x))
                              (bound-/ (lower x))))))
  :enable (/
           equal-of-exact-0-when-lower<=-and-upper<=))

(defruled /-when-upper<=
  (implies (upper<= (upper x) (closed 0))
           (equal (/ x)
                  (if (equal x (exact 0))
                      (empty)
                    (interval (bound-/ (upper x))
                              (bound-/ (lower x))))))
  :enable (/
           equal-of-exact-0-when-lower<=-and-upper<=))

(defruled /-when-not-lower<=-and-not-upper<=
  (implies (and (not (equal x (empty)))
                (not (lower<= (closed 0) (lower x)))
                (not (upper<= (upper x) (closed 0))))
           (equal (/ x)
                  (interval nil nil)))
  :enable /)

(defrule /-of-/-when-not-inp-of-0
  (implies (not (inp 0 x))
           (equal (/ (/ x))
                  (fix x)))
  :enable extensionality
  :use (:instance lemma
                  (r (rfix (ext-equal-witness (/ (/ x)) (fix x)))))
  :prep-lemmas
  ((defruled lemma
     (implies (and (rationalp r)
                   (not (inp 0 x)))
              (equal (inp r (/ (/ x)))
                     (inp r x)))
     :use (:instance inp-when-not-lower<=-and-not-upper<=
                     (r 0)
                     (interval x)))))

(defrule /-of-/-of-/
  (equal (/ (/ (/ x)))
         (/ x))
  :cases ((inp 0 (/ x)))
  :enable /-when-not-lower<=-and-not-upper<=)

(defrule exactp-of-/
  (equal (exactp (/ x))
         (and (exactp x)
              (not (equal x (exact 0)))))
  :enable (/
           equal-of-exact-0-when-lower<=-and-upper<=
           equal-of-bounds
           bound-finitep-of-bound-/
           bound-closedp-of-bound-/
           lower<=
           upper<=))

;;;;;;;;;;;;;;;;;;;;

(defrule monotonicity-of-/
  (implies (subintervalp x0 x1)
           (subintervalp (/ x0)
                         (/ x1)))
  :enable (pick-a-point-polar
           inp-of-arg1-and-/)
  :disable transitivity-of-upper<=
  :use (:instance transitivity-of-upper<=
                  (x (upper x0))
                  (y (upper x1))
                  (z (closed 0))))
