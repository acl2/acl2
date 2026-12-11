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
(include-book "inp-defs")
(include-book "consistent-defs")
(include-book "complement-defs")
(include-book "add-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bound"))
(local (include-book "order"))
(local (include-book "min-max"))
(local (include-book "inp"))
(local (include-book "consistent"))
(local (include-book "complement"))
(local (include-book "add"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel rfix-of--
  (equal (rfix (acl2::- x))
         (acl2::- (rfix (double-rewrite x))))
  :enable rfix)

(defrulel <-of--
  (equal (< (acl2::- x) y)
         (< 0 (acl2::+ x y)))
  :cases ((< (acl2::- x) y)))

(defrulel <-of-arg1-and--
  (equal (< x (acl2::- y))
         (< (acl2::+ x y) 0))
  :cases ((< x (acl2::- y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc bound--
  :parents (bounds)
  :short "Negate a bound, or subtract one bound from another."
  :long
  (xdoc::topstring
   (xdoc::p
    "With one argument, @('bound--') negates a bound
     (see @(tsee unary-bound--$inline)).
     The negation is finite when the bound is finite,
     in which case its value is the negation of the bound's value.
     It is closed when the bound is closed.")
   (xdoc::p
    "Negation exchanges the two sides.
     The negation of a lower bound is an upper bound,
     which admits a rational exactly when
     the lower bound admits the negation of that rational,
     and likewise for the negation of an upper bound.")
   (xdoc::p
    "With two arguments, @('bound--') subtracts the second from the first
     (see @(tsee binary-bound--$inline)).
     This is the sum of the first and the negation of the second,
     so the two arguments are bounds of opposite sides,
     and the difference is a bound of the first argument's side.")))

(define unary-bound--$inline ((x boundp))
  :returns (negation boundp)
  :parents (bound--)
  :short "Negate a bound."
  (cond ((not (bound-finitep x))
         nil)
        ((bound-closedp x)
         (closed (acl2::- (bound-value x))))
        (t (open (acl2::- (bound-value x))))))

(defmacro bound-- (x &optional (y 'nil binaryp))
  (if binaryp
      (list 'binary-bound--$inline x y)
    (list 'unary-bound--$inline x)))

(add-macro-fn bound-- unary-bound--$inline)

(define binary-bound--$inline
  ((x boundp)
   (y boundp))
  :returns (difference boundp)
  :parents (bound--)
  :short "Subtract one bound from another."
  :long
  (xdoc::topstring-p
   "Logically, this is @('(bound-+ x (bound-- y))'),
    and it is enabled by default.
    It exists to compute the difference directly.
    Theorems are stated in terms of @(tsee bound-+)
    and the negation.")
  (mbe :logic (bound-+ x (bound-- y))
       :exec (cond ((or (not (bound-finitep x))
                        (not (bound-finitep y)))
                    nil)
                   ((and (bound-closedp x)
                         (bound-closedp y))
                    (closed (acl2::- (bound-value x) (bound-value y))))
                   (t (open (acl2::- (bound-value x) (bound-value y))))))
  :enabled t
  :guard-hints (("Goal" :in-theory (enable bound-+ bound--))))

;;;;;;;;;;;;;;;;;;;;

(defrule bound---type-prescription
  (boundp (bound-- x))
  :rule-classes ((:type-prescription :typed-term (bound-- x))))

(defrule bound---when-bound-equiv-congruence
  (implies (bound-equiv x0 x1)
           (equal (bound-- x0)
                  (bound-- x1)))
  :rule-classes :congruence
  :enable bound--)

(defrule bound---of-nil
  (equal (bound-- nil)
         nil))

(defrule bound---of-closed
  (equal (bound-- (closed value))
         (closed (acl2::- (rfix value))))
  :enable bound--)

(defrule bound---of-open
  (equal (bound-- (open value))
         (open (acl2::- (rfix value))))
  :enable bound--)

(defruled bound---when-not-bound-finitep
  (implies (not (bound-finitep x))
           (equal (bound-- x)
                  nil))
  :enable bound--)

(defrule bound---when-not-bound-finitep-cheap
  (implies (not (bound-finitep x))
           (equal (bound-- x)
                  nil))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by bound---when-not-bound-finitep)

(defrule bound-finitep-of-bound--
  (equal (bound-finitep (bound-- x))
         (bound-finitep x))
  :enable bound--)

(defrule bound-closedp-of-bound--
  (equal (bound-closedp (bound-- x))
         (bound-closedp x))
  :enable bound--)

(defrule bound-value-of-bound--
  (equal (bound-value (bound-- x))
         (acl2::- (bound-value x)))
  :enable bound--)

(defrule bound---of-bound--
  (equal (bound-- (bound-- x))
         (bound-fix x))
  :enable equal-of-bounds)

(defrule equal-of-bound---and-bound--
  (equal (equal (bound-- x) (bound-- y))
         (bound-equiv x y))
  :enable (equal-of-bounds
           bound-equiv-of-bounds))

(defrule bound---of-bound-+
  (equal (bound-- (bound-+ x y))
         (bound-+ (bound-- x) (bound-- y)))
  :enable (equal-of-bounds
           bound-value-of-bound-+))

(defrule bound---of-bound-complement
  (equal (bound-- (bound-complement x))
         (bound-complement (bound-- x)))
  :enable equal-of-bounds)

;;;;;;;;;;;;;;;;;;;;

(defrule upper<=-of-bound---and-bound--
  (equal (upper<= (bound-- x) (bound-- y))
         (lower<= y x))
  :enable (upper<=
           lower<=))

(defrule lower<=-of-bound---and-bound--
  (equal (lower<= (bound-- x) (bound-- y))
         (upper<= y x))
  :enable (lower<=
           upper<=))

(defrule upper<=-of-closed-and-bound--
  (equal (upper<= (closed value) (bound-- y))
         (lower<= y (closed (acl2::- (rfix value)))))
  :enable (upper<=
           lower<=))

(defrule upper<=-of-open-and-bound--
  (equal (upper<= (open value) (bound-- y))
         (lower<= y (open (acl2::- (rfix value)))))
  :enable (upper<=
           lower<=))

(defrule upper<=-of-bound---and-closed
  (equal (upper<= (bound-- x) (closed value))
         (lower<= (closed (acl2::- (rfix value))) x))
  :enable (upper<=
           lower<=))

(defrule upper<=-of-bound---and-open
  (equal (upper<= (bound-- x) (open value))
         (lower<= (open (acl2::- (rfix value))) x))
  :enable (upper<=
           lower<=))

(defrule lower<=-of-closed-and-bound--
  (equal (lower<= (closed value) (bound-- y))
         (upper<= y (closed (acl2::- (rfix value)))))
  :enable (lower<=
           upper<=))

(defrule lower<=-of-open-and-bound--
  (equal (lower<= (open value) (bound-- y))
         (upper<= y (open (acl2::- (rfix value)))))
  :enable (lower<=
           upper<=))

(defrule lower<=-of-bound---and-closed
  (equal (lower<= (bound-- x) (closed value))
         (upper<= (closed (acl2::- (rfix value))) x))
  :enable (lower<=
           upper<=))

(defrule lower<=-of-bound---and-open
  (equal (lower<= (bound-- x) (open value))
         (upper<= (open (acl2::- (rfix value))) x))
  :enable (lower<=
           upper<=))

(defrule upper-inp-of-arg1-and-bound--
  (equal (upper-inp r (bound-- x))
         (lower-inp (acl2::- r) x))
  :enable (upper-inp
           lower-inp))

(defrule lower-inp-of-arg1-and-bound--
  (equal (lower-inp r (bound-- x))
         (upper-inp (acl2::- r) x))
  :enable (lower-inp
           upper-inp))

(defrule consistentp-of-bound---and-bound--
  (equal (consistentp (bound-- upper) (bound-- lower))
         (consistentp lower upper))
  :enable consistentp)

(defrule bound---of-lower-min
  (equal (bound-- (lower-min x y))
         (upper-max (bound-- x) (bound-- y)))
  :enable (lower-min
           upper-max))

(defrule bound---of-lower-max
  (equal (bound-- (lower-max x y))
         (upper-min (bound-- x) (bound-- y)))
  :enable (lower-max
           upper-min))

(defrule bound---of-upper-min
  (equal (bound-- (upper-min x y))
         (lower-max (bound-- x) (bound-- y)))
  :enable (upper-min
           lower-max))

(defrule bound---of-upper-max
  (equal (bound-- (upper-max x y))
         (lower-min (bound-- x) (bound-- y)))
  :enable (upper-max
           lower-min))

;;;;;;;;;;;;;;;;;;;;

(defruled consistentp-of-arg1-and-bound-+-of-closed-and-bound--
  (equal (consistentp lower (bound-+ (closed sum) (bound-- lower0)))
         (lower-inp sum (bound-+ lower lower0)))
  :enable (consistentp
           lower-inp))

(defruled consistentp-of-bound-+-of-closed-and-bound--
  (equal (consistentp (bound-+ (closed sum) (bound-- upper0)) upper)
         (upper-inp sum (bound-+ upper upper0)))
  :enable (consistentp
           upper-inp))
