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
(include-book "bounds/order-defs")
(include-book "bounds/min-max-defs")
(include-book "bounds/consistent-defs")
(include-book "bounds/multiply-defs")
(include-book "bounds/reciprocal-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "in-defs")
(include-book "subinterval-defs")
(include-book "intersect-defs")
(include-book "hull-defs")
(include-book "add-defs")
(include-book "negate-defs")
(include-book "reciprocal-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/divide" :dir :system))
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/arithmetic-light/times" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/bound"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/in"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/negate"))
(local (include-book "bounds/multiply"))
(local (include-book "bounds/reciprocal"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "in"))
(local (include-book "subinterval"))
(local (include-book "extensionality"))
(local (include-book "intersect"))
(local (include-book "hull"))
(local (include-book "add"))
(local (include-book "negate"))
(local (include-book "add-precise"))
(local (include-book "reciprocal"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defrulel <-of-*-and-*-cancel-arg1-and-arg1-gen
  (implies (and (rationalp x1)
                (rationalp x2)
                (rationalp y))
           (equal (< (acl2::* y x1) (acl2::* y x2))
                  (if (< 0 y)
                      (< x1 x2)
                    (if (equal 0 y)
                        nil
                      (< x2 x1)))))
  :disable acl2::<-of-*-and-*-cancel-gen
  :use (:instance acl2::<-of-*-and-*-cancel-gen
                  (acl2::x1 x1)
                  (acl2::x2 x2)
                  (acl2::y y)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc *
  :parents (arithmetic)
  :short "Multiply two or more intervals."
  :long
  (xdoc::topstring
   (xdoc::p
    "The product contains every product of a rational from each argument,
     and nothing else:
     every rational in @('(* x y)') is the product
     of a rational in @('x') and a rational in @('y')
     (see @(tsee *-witness-left) and @(tsee *-witness-right)).
     It is empty when any argument is empty.")
   (xdoc::p
    "Which bounds of the arguments give each bound of the product
     depends on the signs of the arguments.
     For instance, the product of @($[2, 3]$) and @($[4, 5]$)
     is @($[8, 15]$),
     but the product of @($[-2, 3]$) and @($[4, 5]$)
     is @($[-10, 15]$).
     Negation moves out of a product:
     @('(* (- x) y)') is @('(- (* x y))').")
   (xdoc::p
    "Multiplication does not distribute over addition.
     The product @('(* x (+ y z))') is contained in
     the sum @('(+ (* x y) (* x z))'),
     and the two are equal when @('x') is an @(tsee exact) interval,
     but the sum may be larger.
     For instance, when @('x') is @($[-1, 1]$),
     @('y') is @($[1, 1]$) and @('z') is @($[-1, -1]$),
     the product is @($[0, 0]$) and the sum is @($[-2, 2]$).")
   (xdoc::p
    "@('*') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-*).
     With no arguments, it returns @('(exact 1)');
     with one, it returns the @(tsee fix) of that argument.")))

(define nonnegative-part ((x intervalp))
  :returns (part intervalp)
  :parents (*)
  :short "The part of an interval at or above @('0')."
  :long
  (xdoc::topstring-p
   "This is the intersection of the interval with @($[0, \\infty)$).
    It is used to define @(tsee binary-*).")
  (intersect x (interval (closed 0) nil)))

;;;;;;;;;;;;;;;;;;;;

(defrule nonnegative-part-type-prescription
  (intervalp (nonnegative-part x))
  :rule-classes ((:type-prescription :typed-term (nonnegative-part x))))

(defrule nonnegative-part-when-equiv-congruence
  (implies (equiv x0 x1)
           (equal (nonnegative-part x0)
                  (nonnegative-part x1)))
  :rule-classes :congruence
  :enable nonnegative-part)

(defrule in-of-arg1-and-nonnegative-part
  (equal (in r (nonnegative-part x))
         (and (<= 0 (rfix r))
              (in r x)))
  :enable nonnegative-part)

(defrule nonnegative-part-of-empty
  (equal (nonnegative-part (empty))
         (empty))
  :enable nonnegative-part)

(defrule lower<=-of-closed-0-and-lower-of-nonnegative-part
  (equal (lower<= (closed 0) (lower (nonnegative-part x)))
         (not (equal (nonnegative-part x) (empty))))
  :enable (nonnegative-part
           lower-of-intersect))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nonnegative-*
  ((x intervalp)
   (y intervalp))
  :guard (and (or (emptyp x)
                  (lower<= (closed 0) (lower x)))
              (or (emptyp y)
                  (lower<= (closed 0) (lower y))))
  :returns (product intervalp)
  :parents (*)
  :short "Multiply two intervals that are at or above @('0')."
  :long
  (xdoc::topstring-p
   "The lower bound of the product is the product of the lower bounds,
    and its upper bound is the product of the upper bounds
    (see @(tsee bound-*)).
    This is used to define @(tsee binary-*).")
  (if (or (emptyp x)
          (emptyp y))
      (empty)
    (interval (bound-* (lower x) (lower y))
              (bound-* (upper x) (upper y)))))

;;;;;;;;;;;;;;;;;;;;

(defrule nonnegative-*-type-prescription
  (intervalp (nonnegative-* x y))
  :rule-classes ((:type-prescription :typed-term (nonnegative-* x y))))

(defrule nonnegative-*-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (nonnegative-* x0 y)
                  (nonnegative-* x1 y)))
  :rule-classes :congruence
  :enable nonnegative-*)

(defrule nonnegative-*-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (nonnegative-* x y0)
                  (nonnegative-* x y1)))
  :rule-classes :congruence
  :enable nonnegative-*)

(defrule commutativity-of-nonnegative-*
  (equal (nonnegative-* y x)
         (nonnegative-* x y))
  :enable nonnegative-*)

(defrule nonnegative-*-of-empty
  (equal (nonnegative-* (empty) y)
         (empty))
  :enable nonnegative-*)

(defrule nonnegative-*-of-arg1-and-empty
  (equal (nonnegative-* x (empty))
         (empty)))

(defrule in-of-*-and-nonnegative-*
  (implies (and (rationalp a)
                (rationalp b)
                (in (double-rewrite a) x)
                (in (double-rewrite b) y)
                (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y)))
           (in (acl2::* a b)
               (nonnegative-* x y)))
  :enable nonnegative-*
  :disable lower-in-when-lower<=
  :use ((:instance lower-in-when-lower<=
                   (x (closed 0))
                   (y (lower x))
                   (r a))
        (:instance lower-in-when-lower<=
                   (x (closed 0))
                   (y (lower y))
                   (r b))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binary-*
  ((x intervalp)
   (y intervalp))
  :returns (product intervalp)
  :parents (*)
  :short "Multiply two intervals."
  :long
  (xdoc::topstring
   (xdoc::p
    "Logically, each argument is split at @('0'):
     @('x') into its @(tsee nonnegative-part) and that of @('(- x)'),
     and likewise for @('y').
     The parts are multiplied with @(tsee nonnegative-*),
     the two products that involve one negated part are negated,
     and the result is the hull of the four products.")
   (xdoc::p
    "For execution, the bounds of the product are selected directly
     by the signs of the arguments.
     Each argument is at or above @('0'), at or below @('0'),
     or contains rationals of both signs."))
  (mbe :logic (let ((x+ (nonnegative-part x))
                    (x- (nonnegative-part (- x)))
                    (y+ (nonnegative-part y))
                    (y- (nonnegative-part (- y))))
                (hull (nonnegative-* x+ y+)
                      (- (nonnegative-* x+ y-))
                      (- (nonnegative-* x- y+))
                      (nonnegative-* x- y-)))
       :exec
       (if (or (emptyp x)
               (emptyp y))
           (empty)
         (let ((lx (lower x))
               (ux (upper x))
               (ly (lower y))
               (uy (upper y)))
           (cond ((lower<= (closed 0) lx)
                  (cond ((lower<= (closed 0) ly)
                         (interval (bound-* lx ly) (bound-* ux uy)))
                        ((upper<= uy (closed 0))
                         (interval (bound-* ux ly) (bound-* lx uy)))
                        (t (interval (bound-* ux ly) (bound-* ux uy)))))
                 ((upper<= ux (closed 0))
                  (cond ((lower<= (closed 0) ly)
                         (interval (bound-* lx uy) (bound-* ux ly)))
                        ((upper<= uy (closed 0))
                         (interval (bound-* ux uy) (bound-* lx ly)))
                        (t (interval (bound-* lx uy) (bound-* lx ly)))))
                 (t
                  (cond ((lower<= (closed 0) ly)
                         (interval (bound-* lx uy) (bound-* ux uy)))
                        ((upper<= uy (closed 0))
                         (interval (bound-* ux ly) (bound-* lx ly)))
                        (t (interval (lower-min (bound-* lx uy)
                                                (bound-* ux ly))
                                     (upper-max (bound-* lx ly)
                                                (bound-* ux uy))))))))))
  ;; Verified below
  :verify-guards nil)

(defmacro * (&rest intervals)
  (if (endp intervals)
      '(exact 1)
    (if (rest intervals)
        (xxxjoin 'binary-* intervals)
      (list 'fix (first intervals)))))

(add-macro-fn * binary-* t)

;;;;;;;;;;;;;;;;;;;;

(defrule *-type-prescription
  (intervalp (* x y))
  :rule-classes ((:type-prescription :typed-term (* x y))))

(defrule *-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (* x0 y)
                  (* x1 y)))
  :rule-classes :congruence
  :enable *)

(defrule *-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (* x y0)
                  (* x y1)))
  :rule-classes :congruence
  :enable *)

(defrule in-of-*-and-*
  (implies (and (rationalp a)
                (rationalp b)
                (in (double-rewrite a) x)
                (in (double-rewrite b) y))
           (in (acl2::* a b)
               (* x y)))
  :enable *
  :use (lemma
        (:instance lemma
                   (b (acl2::- b))
                   (y (- y)))
        (:instance lemma
                   (a (acl2::- a))
                   (x (- x)))
        (:instance lemma
                   (a (acl2::- a))
                   (b (acl2::- b))
                   (x (- x))
                   (y (- y))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (rationalp a)
                   (rationalp b)
                   (<= 0 a)
                   (<= 0 b)
                   (in a x)
                   (in b y))
              (in (acl2::* a b)
                  (nonnegative-* (nonnegative-part x)
                                 (nonnegative-part y))))
     :rule-classes nil
     :use ((:instance not-equal-of-empty-when-in
                      (r a)
                      (interval (nonnegative-part x))
                      (interval$ (nonnegative-part x)))
           (:instance not-equal-of-empty-when-in
                      (r b)
                      (interval (nonnegative-part y))
                      (interval$ (nonnegative-part y)))))))

(defrule equal-of-*-and-empty
  (equal (equal (* x y) (empty))
         (or (equal x (empty))
             (equal y (empty))))
  :enable *
  :disable in-of-*-and-*
  :use (:instance in-of-*-and-*
                  (a (arbitrary x))
                  (b (arbitrary y))))

(defrule *-of-empty
  (equal (* (empty) y)
         (empty)))

(defrule *-of-arg1-and-empty
  (equal (* x (empty))
         (empty)))

;;;;;;;;;;;;;;;;;;;;

(defrule commutativity-of-*
  (equal (* y x)
         (* x y))
  :enable *)

(defrule *-of--
  (equal (* (- x) y)
         (- (* x y)))
  :enable *)

(defrule *-of-arg1-and--
  (equal (* x (- y))
         (- (* x y)))
  :enable *)

;;;;;;;;;;;;;;;;;;;;

;; The product by the signs of the arguments, to verify the guards of binary-*.

(defruled nonnegative-part-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (nonnegative-part x)
                  (fix x)))
  :enable (nonnegative-part
           intersect-when-subinterval-arg1-arg2
           subinterval))

(defruled nonnegative-part-of---when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (nonnegative-part (- x))
                  (if (in 0 x)
                      (exact 0)
                    (empty))))
  :enable extensionality
  :use (:instance lemma
                  (r (rfix (ext-equal-witness (nonnegative-part (- x))
                                              (if (in 0 x)
                                                  (exact 0)
                                                (empty))))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (rationalp r)
                   (lower<= (closed 0) (lower x)))
              (equal (in r (nonnegative-part (- x)))
                     (and (equal r 0)
                          (in 0 x))))
     :rule-classes nil
     :disable lower-in-when-lower<=
     :use (:instance lower-in-when-lower<=
                     (x (closed 0))
                     (y (lower x))
                     (r (acl2::- r))))))

(defruled nonnegative-part-when-in-of-0
  (implies (in 0 x)
           (equal (nonnegative-part x)
                  (interval (closed 0) (upper x))))
  :enable (extensionality
           in
           lower-in-when-lower-in-and-<=))

(defrulel nonnegative-*-of-exact-0
  (equal (nonnegative-* (exact 0) y)
         (if (equal y (empty))
             (empty)
           (exact 0)))
  :enable (nonnegative-*
           exact))

(defrulel nonnegative-*-of-arg1-and-exact-0
  (equal (nonnegative-* x (exact 0))
         (if (equal x (empty))
             (empty)
           (exact 0)))
  :disable commutativity-of-nonnegative-*
  :use (:instance commutativity-of-nonnegative-*
                  (y (exact 0))))

(defrulel in-of-0-and-nonnegative-*-when-in-left
  (implies (and (in 0 x)
                (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y)))
           (in 0 (nonnegative-* x y)))
  :disable in-of-*-and-nonnegative-*
  :use (:instance in-of-*-and-nonnegative-*
                  (a 0)
                  (b (arbitrary y))))

(defrulel in-of-0-and-nonnegative-*-when-in-right
  (implies (and (in 0 y)
                (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y)))
           (in 0 (nonnegative-* x y)))
  :disable in-of-*-and-nonnegative-*
  :use (:instance in-of-*-and-nonnegative-*
                  (a (arbitrary x))
                  (b 0)))

(defruledl *-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (* x y)
                  (hull (nonnegative-* x (nonnegative-part y))
                        (- (nonnegative-* x (nonnegative-part (- y)))))))
  :enable (*
           nonnegative-part-when-lower<=
           nonnegative-part-of---when-lower<=
           hull-when-subinterval-arg1-arg2))

(defrulel upper<=-of-closed-0-and-upper-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (upper<= (closed 0) (upper x)))
  :enable (consistentp-of-closed
           upper-in-becomes-upper<=)
  :use (:instance consistentp-when-consistentp-and-lower<=
                  (lower0 (closed 0))
                  (lower1 (lower x))
                  (upper (upper x))))

(defruledl *-when-lower<=-and-lower<=
  (implies (and (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y)))
           (equal (* x y)
                  (interval (bound-* (lower x) (lower y))
                            (bound-* (upper x) (upper y)))))
  :enable nonnegative-*
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (and (lower<= (closed 0) (lower x))
                   (lower<= (closed 0) (lower y)))
              (equal (* x y)
                     (nonnegative-* x y)))
     :rule-classes nil
     :enable (*-when-lower<=
              nonnegative-part-when-lower<=
              nonnegative-part-of---when-lower<=
              hull-when-subinterval-arg1-arg2))))

(defruledl *-when-lower<=-and-in-of-0
  (implies (and (lower<= (closed 0) (lower x))
                (in 0 y))
           (equal (* x y)
                  (interval (bound-* (upper x) (lower y))
                            (bound-* (upper x) (upper y)))))
  :enable (*-when-lower<=
           nonnegative-part-when-in-of-0
           nonnegative-*
           in
           lower-in-becomes-lower<=
           upper-in-becomes-upper<=
           consistentp-of-closed
           equal-of-intervals
           lower-of-hull
           upper-of-hull
           lower-min-when-lower<=-arg2-arg1
           upper-max-when-upper<=)
  :disable consistentp-when-lower-in-and-upper-in
  :use (:instance consistentp-when-lower-in-and-upper-in
                  (r 0)
                  (lower (bound-* (upper x) (lower y)))
                  (upper (bound-* (upper x) (upper y)))))

(defruledl *-when-in-of-0-and-lower<=
  (implies (and (in 0 x)
                (lower<= (closed 0) (lower y)))
           (equal (* x y)
                  (interval (bound-* (lower x) (upper y))
                            (bound-* (upper x) (upper y)))))
  :use (:instance *-when-lower<=-and-in-of-0
                  (x y)
                  (y x)))

(defruledl *-when-in-of-0-and-in-of-0
  (implies (and (in 0 x)
                (in 0 y))
           (equal (* x y)
                  (interval (lower-min (bound-* (lower x) (upper y))
                                       (bound-* (upper x) (lower y)))
                            (upper-max (bound-* (lower x) (lower y))
                                       (bound-* (upper x) (upper y))))))
  :enable (*
           nonnegative-part-when-in-of-0
           nonnegative-*
           in
           lower-in-becomes-lower<=
           upper-in-becomes-upper<=
           consistentp-of-closed
           consistentp-of-arg1-and-closed
           equal-of-intervals
           lower-of-hull
           upper-of-hull
           lower-min-when-lower<=-arg2-arg1
           upper-max-when-upper<=
           upper<=-of-arg1-and-upper-max
           consistentp-of-lower-min
           consistentp-of-arg1-and-upper-max)
  :disable consistentp-when-lower-in-and-upper-in
  :use (:instance consistentp-when-lower-in-and-upper-in
                  (r 0)
                  (lower (bound-* (lower x) (upper y)))
                  (upper (bound-* (upper x) (upper y)))))

(defruledl *-becomes---of-*-of--
  (implies (upper<= (upper x) (closed 0))
           (equal (* x y)
                  (- (* (- x) y)))))

(defruledl *-becomes---of-*-of-arg1-and--
  (implies (upper<= (upper y) (closed 0))
           (equal (* x y)
                  (- (* x (- y))))))

(local
  (theory-invariant
    (incompatible! (:rewrite *-of--)
                   (:rewrite *-becomes---of-*-of--))))

(local
  (theory-invariant
    (incompatible! (:rewrite *-of-arg1-and--)
                   (:rewrite *-becomes---of-*-of-arg1-and--))))

(defruled *-becomes-sign-cases
  (equal (* x y)
         (if (or (equal x (empty))
                 (equal y (empty)))
             (empty)
           (let ((lx (lower x))
                 (ux (upper x))
                 (ly (lower y))
                 (uy (upper y)))
             (cond ((lower<= (closed 0) lx)
                    (cond ((lower<= (closed 0) ly)
                           (interval (bound-* lx ly) (bound-* ux uy)))
                          ((upper<= uy (closed 0))
                           (interval (bound-* ux ly) (bound-* lx uy)))
                          (t (interval (bound-* ux ly) (bound-* ux uy)))))
                   ((upper<= ux (closed 0))
                    (cond ((lower<= (closed 0) ly)
                           (interval (bound-* lx uy) (bound-* ux ly)))
                          ((upper<= uy (closed 0))
                           (interval (bound-* ux uy) (bound-* lx ly)))
                          (t (interval (bound-* lx uy) (bound-* lx ly)))))
                   (t
                    (cond ((lower<= (closed 0) ly)
                           (interval (bound-* lx uy) (bound-* ux uy)))
                          ((upper<= uy (closed 0))
                           (interval (bound-* ux ly) (bound-* lx ly)))
                          (t (interval (lower-min (bound-* lx uy)
                                                  (bound-* ux ly))
                                       (upper-max (bound-* lx ly)
                                                  (bound-* ux uy))))))))))
  :enable (*-when-lower<=-and-lower<=
           *-when-lower<=-and-in-of-0
           *-when-in-of-0-and-lower<=
           *-when-in-of-0-and-in-of-0
           *-becomes---of-*-of--
           *-becomes---of-*-of-arg1-and--
           in-when-not-lower<=-and-not-upper<=)
  :disable (*-of--
            *-of-arg1-and--))

(verify-guards binary-*
  :hints (("Goal" :in-theory (e/d (binary-*)
                                  (equal-of-*-and-empty))
                  :use (*-becomes-sign-cases
                        equal-of-*-and-empty))))

;;;;;;;;;;;;;;;;;;;;

(defrule *-of-exact-and-exact
  (equal (* (exact x) (exact y))
         (exact (acl2::* (rfix x) (rfix y))))
  :enable (*-becomes-sign-cases
           exact))

(defrule *-of-exact-1
  (equal (* (exact 1) y)
         (fix y))
  :enable *-becomes-sign-cases)

(defrule *-of-arg1-and-exact-1
  (equal (* x (exact 1))
         (fix x)))

(defruled *-of-exact-0
  (equal (* (exact 0) y)
         (if (equal y (empty))
             (empty)
           (exact 0)))
  :enable (*-becomes-sign-cases
           exact))

(defrule *-of-exact-0-when-not-emptyp
  (implies (not (equal y (empty)))
           (equal (* (exact 0) y)
                  (exact 0)))
  :enable *-of-exact-0)

(defruled *-of-arg1-and-exact-0
  (equal (* x (exact 0))
         (if (equal x (empty))
             (empty)
           (exact 0)))
  :enable *-of-exact-0)

(defrule *-of-arg1-and-exact-0-when-not-emptyp
  (implies (not (equal x (empty)))
           (equal (* x (exact 0))
                  (exact 0))))

(defruled *-of-interval-nil-nil
  (equal (* (interval nil nil) y)
         (cond ((equal y (empty)) (empty))
               ((equal y (exact 0)) (exact 0))
               (t (interval nil nil))))
  :enable (*-becomes-sign-cases
           bound-*-of-nil
           equal-of-intervals
           equal-of-bounds
           consistentp
           lower<=
           upper<=)
  :disable consistentp-of-lower-and-upper
  :use (:instance consistentp-of-lower-and-upper
                  (interval y)))

(defruled *-of-arg1-and-interval-nil-nil
  (equal (* x (interval nil nil))
         (cond ((equal x (empty)) (empty))
               ((equal x (exact 0)) (exact 0))
               (t (interval nil nil))))
  :enable *-of-interval-nil-nil)

;;;;;;;;;;;;;;;;;;;;

(defruledl *-of-exact-when-<-of-0
  (implies (< 0 (rfix c))
           (equal (* (exact c) y)
                  (if (equal y (empty))
                      (empty)
                    (interval (bound-* (closed c) (lower y))
                              (bound-* (closed c) (upper y))))))
  :enable *-becomes-sign-cases)

(defrulel *-of-exact-of--
  (implies (rationalp c)
           (equal (* (exact (acl2::- c)) y)
                  (- (* (exact (double-rewrite c)) y))))
  :disable *-of--
  :use (:instance *-of--
                  (x (exact c))))

(defrule in-of-arg1-and-*-of-exact
  (implies (not (equal (rfix c) 0))
           (equal (in r (* (exact c) y))
                  (in (acl2::/ (rfix r) (rfix c)) y)))
  :use ((:instance lemma
                   (r (rfix r))
                   (c (rfix c)))
        (:instance lemma
                   (r (acl2::- (rfix r)))
                   (c (acl2::- (rfix c)))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (rationalp r)
                   (rationalp c)
                   (< 0 c))
              (equal (in r (* (exact c) y))
                     (in (acl2::/ r c) y)))
     :rule-classes nil
     :enable (*-of-exact-when-<-of-0
              in))))

(defrule in-of-arg1-and-*-of-arg1-and-exact
  (implies (not (equal (rfix c) 0))
           (equal (in r (* x (exact c)))
                  (in (acl2::/ (rfix r) (rfix c)) x)))
  :disable commutativity-of-*
  :use (:instance commutativity-of-*
                  (y (exact c))))

;;;;;;;;;;;;;;;;;;;;

;; The product as the hull of two products, one for each side of 0 in the
;; first argument.

(defruledl *-of-nonnegative-part
  (equal (* (nonnegative-part x) y)
         (hull (nonnegative-* (nonnegative-part x)
                              (nonnegative-part y))
               (- (nonnegative-* (nonnegative-part x)
                                 (nonnegative-part (- y))))))
  :cases ((equal (nonnegative-part x) (empty)))
  :enable *-when-lower<=)

(defrulel hull-of-*-of-nonnegative-part-and---of-*-of-nonnegative-part
  (equal (hull (* (nonnegative-part x) y)
               (- (* (nonnegative-part (- x)) y)))
         (* x y))
  :enable (*
           *-of-nonnegative-part))

(defrulel in-of-0-when-not-emptyp-of-nonnegative-parts
  (implies (and (not (equal (nonnegative-part x) (empty)))
                (not (equal (nonnegative-part (- x)) (empty))))
           (in 0 x))
  :disable in-of-arbitrary
  :use ((:instance in-of-arbitrary
                   (interval (nonnegative-part x)))
        (:instance in-of-arbitrary
                   (interval (nonnegative-part (- x))))
        (:instance in-when-in-and-in-and-<=
                   (r0 (acl2::- (arbitrary (nonnegative-part (- x)))))
                   (r1 (arbitrary (nonnegative-part x)))
                   (r 0)
                   (interval x))))

(defrulel in-of-0-and-*-when-in-left
  (implies (and (in 0 x)
                (not (equal y (empty))))
           (in 0 (* x y)))
  :disable in-of-*-and-*
  :use (:instance in-of-*-and-*
                  (a 0)
                  (b (arbitrary y))))

(defrulel in-of-0-and-*-when-in-right
  (implies (and (in 0 y)
                (not (equal x (empty))))
           (in 0 (* x y)))
  :disable in-of-0-and-*-when-in-left
  :use (:instance in-of-0-and-*-when-in-left
                  (x y)
                  (y x)))

(defrulel in-of-arg1-and-*-becomes-nonnegative-part-cases
  (equal (in r (* x y))
         (or (in r (* (nonnegative-part x) y))
             (in (acl2::- r) (* (nonnegative-part (- x)) y))))
  :rule-classes nil
  :use (:instance lemma
                  (x (* (nonnegative-part x) y))
                  (y (- (* (nonnegative-part (- x)) y))))
  :prep-lemmas
  ((defrule lemma
     (implies (or (equal x (empty))
                  (equal y (empty))
                  (and (in 0 x)
                       (in 0 y)))
              (equal (in r (hull x y))
                     (or (in r x)
                         (in r y))))
     :rule-classes nil
     :enable in-of-arg1-and-hull-when-in-and-in)))

;;;;;;;;;;;;;;;;;;;;

;; For a nonzero rational in a product whose second interval is at or above
;; 0, the rationals of the first interval that some rational of the second
;; multiplies to it are those of this intersection.

(defrulel not-emptyp-of-intersect-when-in-of-*
  (implies (and (rationalp r)
                (not (equal r 0))
                (lower<= (closed 0) (lower y))
                (in r (* x y)))
           (not (equal (intersect x (* (exact r) (/ y)))
                       (empty))))
  :rule-classes nil
  :disable in-of-arbitrary
  :use (in-of-arg1-and-*-becomes-nonnegative-part-cases
        (:instance lemma0
                   (x (nonnegative-part x)))
        (:instance lemma0
                   (r (acl2::- r))
                   (x (nonnegative-part (- x))))
        (:instance lemma1
                   (x (nonnegative-part x)))
        (:instance lemma1
                   (r (acl2::- r))
                   (x (nonnegative-part (- x))))
        (:instance in-of-arbitrary
                   (interval (intersect (nonnegative-part x)
                                        (* (exact r) (/ y)))))
        (:instance in-of-arbitrary
                   (interval (intersect (nonnegative-part (- x))
                                        (* (exact (acl2::- r)) (/ y)))))
        (:instance lemma2
                   (r (arbitrary (intersect (nonnegative-part x)
                                            (* (exact r) (/ y)))))
                   (y (* (exact r) (/ y))))
        (:instance lemma2
                   (r (acl2::- (arbitrary
                                 (intersect (nonnegative-part (- x))
                                            (* (exact (acl2::- r)) (/ y))))))
                   (y (* (exact r) (/ y)))))
  :prep-lemmas
  ((defrule lemma0
     (implies (and (lower<= (closed 0) (lower x))
                   (lower<= (closed 0) (lower y))
                   (in r (* x y)))
              (<= 0 (rfix r)))
     :rule-classes nil
     :enable *-when-lower<=-and-lower<=
     :disable lower-in-when-lower<=
     :use (:instance lower-in-when-lower<=
                     (x (closed 0))
                     (y (bound-* (lower x) (lower y)))))
   (defrule lemma1
     (implies (and (rationalp r)
                   (< 0 r)
                   (lower<= (closed 0) (lower x))
                   (lower<= (closed 0) (lower y))
                   (in r (* x y)))
              (not (equal (intersect x (* (exact r) (/ y)))
                          (empty))))
     :rule-classes nil
     :enable (*-when-lower<=-and-lower<=
              *-of-exact-when-<-of-0
              /-when-lower<=
              equal-of-intersect-and-empty
              consistentp-of-arg1-and-bound-*-of-closed-and-bound-/
              consistentp-of-bound-*-of-closed-and-bound-/))
   (defrule lemma2
     (implies (and (in r x)
                   (in r y))
              (not (equal (intersect x y) (empty))))
     :rule-classes nil
     :disable in-of-arg1-and-intersect
     :use in-of-arg1-and-intersect)))

;;;;;;;;;;;;;;;;;;;;

(defrule in-of-0-and-*
  (equal (in 0 (* x y))
         (and (not (equal x (empty)))
              (not (equal y (empty)))
              (or (in 0 x)
                  (in 0 y))))
  :cases ((equal x (empty))
          (equal y (empty)))
  :use lemma2
  :prep-lemmas
  ((defrule lemma0
     (implies (and (lower<= (closed 0) (lower x))
                   (lower<= (closed 0) (lower y))
                   (in 0 (* x y)))
              (or (in 0 x)
                  (in 0 y)))
     :rule-classes nil
     :enable (*-when-lower<=-and-lower<=
              in
              upper-in-becomes-upper<=))
   (defrule lemma1
     (implies (and (lower<= (closed 0) (lower y))
                   (in 0 (* x y)))
              (or (in 0 x)
                  (in 0 y)))
     :rule-classes nil
     :use ((:instance in-of-arg1-and-*-becomes-nonnegative-part-cases
                      (r 0))
           (:instance lemma0
                      (x (nonnegative-part x)))
           (:instance lemma0
                      (x (nonnegative-part (- x))))))
   (defrule lemma2
     (implies (in 0 (* x y))
              (or (in 0 x)
                  (in 0 y)))
     :rule-classes nil
     :use ((:instance in-of-arg1-and-*-becomes-nonnegative-part-cases
                      (r 0)
                      (x y)
                      (y x))
           (:instance lemma1
                      (y (nonnegative-part y)))
           (:instance lemma1
                      (y (nonnegative-part (- y))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define *-witness-left
  ((product rationalp)
   (x intervalp)
   (y intervalp))
  :guard (in product (* x y))
  :returns (factor rationalp :rule-classes :type-prescription)
  :parents (*)
  :short "A rational in the first of two intervals
          that some rational in the second multiplies to a given product."
  :long
  (xdoc::topstring-p
   "If @('product') is in @('(* x y)'),
    then the result is in @('x'),
    @(tsee *-witness-right) is in @('y'),
    and the product of the two is @('product').
    So every rational in a product of intervals
    is the product of a rational from each.")
  (let ((product (mbe :logic (rfix product) :exec product)))
    (if (= product 0)
        (if (in 0 x)
            0
          (arbitrary x))
      (let ((candidates (intersect x (* (exact product)
                                        (/ (nonnegative-part y))))))
        (if (emptyp candidates)
            (arbitrary (intersect x (* (exact (acl2::- product))
                                       (/ (nonnegative-part (- y))))))
          (arbitrary candidates)))))
  ;; Verified below
  :verify-guards nil)

(define *-witness-right
  ((product rationalp)
   (x intervalp)
   (y intervalp))
  :guard (in product (* x y))
  :returns (factor rationalp :rule-classes :type-prescription)
  :parents (*)
  :short "A rational in the second of two intervals
          that some rational in the first multiplies to a given product."
  :long
  (xdoc::topstring-p
   "This is the rational that @(tsee *-witness-left) multiplies
    to @('product').")
  (let ((product (mbe :logic (rfix product) :exec product)))
    (if (= product 0)
        (if (in 0 y)
            0
          (arbitrary y))
      (acl2::/ product (*-witness-left product x y))))
  ;; Verified below
  :verify-guards nil)

;;;;;;;;;;;;;;;;;;;;

(defrule *-witness-left-when-rational-equiv-congruence
  (implies (rational-equiv product0 product1)
           (equal (*-witness-left product0 x y)
                  (*-witness-left product1 x y)))
  :rule-classes :congruence
  :enable *-witness-left)

(defrule *-witness-left-when-equiv-of-arg2-congruence
  (implies (equiv x0 x1)
           (equal (*-witness-left product x0 y)
                  (*-witness-left product x1 y)))
  :rule-classes :congruence
  :enable *-witness-left)

(defrule *-witness-left-when-equiv-of-arg3-congruence
  (implies (equiv y0 y1)
           (equal (*-witness-left product x y0)
                  (*-witness-left product x y1)))
  :rule-classes :congruence
  :enable *-witness-left)

(defrule *-witness-right-when-rational-equiv-congruence
  (implies (rational-equiv product0 product1)
           (equal (*-witness-right product0 x y)
                  (*-witness-right product1 x y)))
  :rule-classes :congruence
  :enable *-witness-right)

(defrule *-witness-right-when-equiv-of-arg2-congruence
  (implies (equiv x0 x1)
           (equal (*-witness-right product x0 y)
                  (*-witness-right product x1 y)))
  :rule-classes :congruence
  :enable *-witness-right)

(defrule *-witness-right-when-equiv-of-arg3-congruence
  (implies (equiv y0 y1)
           (equal (*-witness-right product x y0)
                  (*-witness-right product x y1)))
  :rule-classes :congruence
  :enable *-witness-right)

;; For a nonzero product, one of the two intersections that *-witness-left
;; chooses from is not empty.

(defrulel *-witness-left-candidates
  (implies (and (rationalp r)
                (not (equal r 0))
                (in r (* x y))
                (equal (intersect x (* (exact r)
                                       (/ (nonnegative-part y))))
                       (empty)))
           (not (equal (intersect x (* (exact (acl2::- r))
                                       (/ (nonnegative-part (- y)))))
                       (empty))))
  :rule-classes nil
  :use ((:instance in-of-arg1-and-*-becomes-nonnegative-part-cases
                   (x y)
                   (y x))
        (:instance not-emptyp-of-intersect-when-in-of-*
                   (y (nonnegative-part y)))
        (:instance not-emptyp-of-intersect-when-in-of-*
                   (r (acl2::- r))
                   (y (nonnegative-part (- y))))))

(defrulel *-witness-left-when-not-equal-0
  (implies (and (rationalp r)
                (not (equal r 0))
                (in r (* x y)))
           (let ((a (*-witness-left r x y)))
             (and (in a x)
                  (not (equal a 0))
                  (in (acl2::/ r a) y))))
  :rule-classes nil
  :enable (*-witness-left
           in-of-arg1-and-/)
  :disable in-of-arbitrary
  :use (*-witness-left-candidates
        (:instance in-of-arbitrary
                   (interval (intersect x (* (exact r)
                                             (/ (nonnegative-part y))))))
        (:instance in-of-arbitrary
                   (interval (intersect x (* (exact (acl2::- r))
                                             (/ (nonnegative-part (- y)))))))))

(defrulel *-witness-left-and-*-witness-right-when-rationalp
  (implies (and (rationalp r)
                (in r (* x y)))
           (and (in (*-witness-left r x y) x)
                (in (*-witness-right r x y) y)
                (equal (acl2::* (*-witness-left r x y)
                                (*-witness-right r x y))
                       r)))
  :rule-classes nil
  :enable *-witness-right
  :use (*-witness-left-when-not-equal-0
        lemma)
  :prep-lemmas
  ((defrule lemma
     (implies (in 0 (* x y))
              (and (in (*-witness-left 0 x y) x)
                   (in (*-witness-right 0 x y) y)
                   (equal (acl2::* (*-witness-left 0 x y)
                                   (*-witness-right 0 x y))
                          0)))
     :rule-classes nil
     :enable (*-witness-left
              *-witness-right))))

(defrule in-of-*-witness-left
  (implies (in product (* x y))
           (in (*-witness-left product x y) x))
  :use (:instance *-witness-left-and-*-witness-right-when-rationalp
                  (r (rfix product))))

(defrule in-of-*-witness-right
  (implies (in product (* x y))
           (in (*-witness-right product x y) y))
  :use (:instance *-witness-left-and-*-witness-right-when-rationalp
                  (r (rfix product))))

(defrule *-of-*-witness-left-and-*-witness-right
  (implies (in product (* x y))
           (equal (acl2::* (*-witness-left product x y)
                           (*-witness-right product x y))
                  (rfix product)))
  :use (:instance *-witness-left-and-*-witness-right-when-rationalp
                  (r (rfix product))))

(defrule not-equal-of-*-witness-left-and-0-when-not-in-of-0
  (implies (and (in product (* x y))
                (not (in 0 x)))
           (not (equal (*-witness-left product x y) 0)))
  :disable in-of-*-witness-left
  :use in-of-*-witness-left)

(defrule not-equal-of-*-witness-right-and-0-when-not-in-of-0
  (implies (and (in product (* x y))
                (not (in 0 y)))
           (not (equal (*-witness-right product x y) 0)))
  :disable in-of-*-witness-right
  :use in-of-*-witness-right)

(verify-guards *-witness-left
  :hints (("Goal" :use (:instance *-witness-left-candidates
                                  (r product)))))

(verify-guards *-witness-right
  :hints (("Goal" :use (:instance *-witness-left-when-not-equal-0
                                  (r product)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule monotonicity-of-*
  (implies (and (subinterval x0 x1)
                (subinterval y0 y1))
           (subinterval (* x0 y0)
                        (* x1 y1)))
  :enable pick-a-point-polar
  :use (:instance lemma
                  (r (subinterval-sk-witness (* x0 y0) (* x1 y1))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (subinterval x0 x1)
                   (subinterval y0 y1)
                   (in r (* x0 y0)))
              (in r (* x1 y1)))
     :rule-classes nil
     :disable in-of-*-and-*
     :use (:instance in-of-*-and-*
                     (a (*-witness-left r x0 y0))
                     (b (*-witness-right r x0 y0))
                     (x x1)
                     (y y1)))))

(defruled monotonicity-of-*-left
  (implies (subinterval x0 x1)
           (subinterval (* x0 y)
                        (* x1 y))))

(defruled monotonicity-of-*-right
  (implies (subinterval y0 y1)
           (subinterval (* x y0)
                        (* x y1))))

(defrule monotonicity-of-*-crossed
  (implies (and (subinterval x0 y1)
                (subinterval y0 x1))
           (subinterval (* x0 y0)
                        (* x1 y1)))
  :disable monotonicity-of-*
  :use (:instance monotonicity-of-*
                  (x1 y1)
                  (y1 x1)))

;;;;;;;;;;;;;;;;;;;;

(defrule associativity-of-*
  (equal (* (* x y) z)
         (* x y z))
  :enable extensionality
  :use ((:instance lemma1
                   (r (ext-equal-witness (* (* x y) z) (* x y z))))
        (:instance lemma1
                   (r (ext-equal-witness (* (* x y) z) (* x y z)))
                   (x z)
                   (z x)))
  :prep-lemmas
  ((defrule lemma0
     (implies (and (rationalp a)
                   (rationalp b)
                   (rationalp c)
                   (in a x)
                   (in b y)
                   (in c z)
                   (equal ab (acl2::* a b))
                   (equal r (acl2::* ab c)))
              (in r (* x y z)))
     :rule-classes nil
     :disable in-of-*-and-*
     :use ((:instance in-of-*-and-*
                      (a b)
                      (b c)
                      (x y)
                      (y z))
           (:instance in-of-*-and-*
                      (b (acl2::* b c))
                      (y (* y z)))))
   (defrule lemma1
     (implies (in r (* (* x y) z))
              (in r (* x y z)))
     :rule-classes nil
     :use (:instance lemma0
                     (a (*-witness-left (*-witness-left r (* x y) z) x y))
                     (b (*-witness-right (*-witness-left r (* x y) z) x y))
                     (c (*-witness-right r (* x y) z))
                     (ab (*-witness-left r (* x y) z))
                     (r (rfix r))))))

(defrule commutativity-2-of-*
  (equal (* y x z)
         (* x y z))
  :disable associativity-of-*
  :use (associativity-of-*
        (:instance associativity-of-*
                   (x y)
                   (y x))))

;;;;;;;;;;;;;;;;;;;;

(defrule subinterval-of-*-of-arg1-and-+
  (subinterval (* x (+ y z))
               (+ (* x y) (* x z)))
  :enable pick-a-point-polar
  :use (:instance lemma1
                  (r (subinterval-sk-witness (* x (+ y z))
                                             (+ (* x y) (* x z)))))
  :prep-lemmas
  ((defrule lemma0
     (implies (and (rationalp a)
                   (rationalp b)
                   (rationalp c)
                   (in a x)
                   (in b y)
                   (in c z)
                   (equal b+c (acl2::+ b c))
                   (equal r (acl2::* a b+c)))
              (in r (+ (* x y) (* x z))))
     :rule-classes nil
     :disable in-of-+-and-+
     :use (:instance in-of-+-and-+
                     (a (acl2::* a b))
                     (b (acl2::* a c))
                     (x (* x y))
                     (y (* x z))))
   (defrule lemma1
     (implies (in r (* x (+ y z)))
              (in r (+ (* x y) (* x z))))
     :rule-classes nil
     :use (:instance lemma0
                     (a (*-witness-left r x (+ y z)))
                     (b (+-witness (*-witness-right r x (+ y z)) y z))
                     (c (acl2::- (*-witness-right r x (+ y z))
                                 (+-witness (*-witness-right r x (+ y z))
                                            y z)))
                     (b+c (*-witness-right r x (+ y z)))
                     (r (rfix r))))))

(defrule subinterval-of-*-of-+
  (subinterval (* (+ x y) z)
               (+ (* x z) (* y z)))
  :disable subinterval-of-*-of-arg1-and-+
  :use (:instance subinterval-of-*-of-arg1-and-+
                  (x z)
                  (y x)
                  (z y)))

(defruled *-of-exact-and-+
  (equal (* (exact c) (+ y z))
         (+ (* (exact c) y)
            (* (exact c) z)))
  :use (:instance lemma1
                  (c (rfix c)))
  :prep-lemmas
  ((defrule lemma0
     (implies (and (rationalp c)
                   (not (equal c 0))
                   (in r (+ (* (exact c) y)
                            (* (exact c) z))))
              (in r (* (exact c) (+ y z))))
     :rule-classes nil
     :disable (in-of-+-and-+
               in-of-+-witness
               in-of---of-+-witness)
     :use ((:instance in-of-+-witness
                      (sum r)
                      (x (* (exact c) y))
                      (y (* (exact c) z)))
           (:instance in-of---of-+-witness
                      (sum (rfix r))
                      (x (* (exact c) y))
                      (y (* (exact c) z)))
           (:instance in-of-+-and-+
                      (a (acl2::/ (+-witness r
                                             (* (exact c) y)
                                             (* (exact c) z))
                                  c))
                      (b (acl2::/ (acl2::- (rfix r)
                                           (+-witness r
                                                      (* (exact c) y)
                                                      (* (exact c) z)))
                                  c))
                      (x y)
                      (y z))))
   (defrule lemma1
     (implies (rationalp c)
              (equal (* (exact c) (+ y z))
                     (+ (* (exact c) y)
                        (* (exact c) z))))
     :rule-classes nil
     :cases ((equal c 0))
     :enable (antisymmetry-of-subinterval
              pick-a-point-polar
              *-of-exact-0)
     :disable subinterval-of-*-of-arg1-and-+
     :use ((:instance subinterval-of-*-of-arg1-and-+
                      (x (exact c)))
           (:instance lemma0
                      (r (subinterval-sk-witness
                           (+ (* (exact c) y)
                              (* (exact c) z))
                           (* (exact c) (+ y z)))))))))

(defruled *-of-+-and-exact
  (equal (* (+ x y) (exact c))
         (+ (* x (exact c))
            (* y (exact c))))
  :use (:instance *-of-exact-and-+
                  (y x)
                  (z y)))

;;;;;;;;;;;;;;;;;;;;

(defruled *-of-arg1-and-hull
  (equal (* x (hull y z))
         (hull (* x y) (* x z)))
  :enable (antisymmetry-of-subinterval
           pick-a-point-polar)
  :use (:instance lemma1
                  (r (subinterval-sk-witness (* x (hull y z))
                                             (hull (* x y) (* x z)))))
  :prep-lemmas
  ((defrule lemma0
     (implies (and (rationalp a)
                   (rationalp b)
                   (rationalp c)
                   (rationalp s)
                   (in a x)
                   (in b y)
                   (in c z)
                   (or (and (<= b s)
                            (<= s c))
                       (and (<= c s)
                            (<= s b)))
                   (equal r (acl2::* a s)))
              (in r (hull (* x y) (* x z))))
     :rule-classes nil
     :use ((:instance in-when-in-and-in-and-<=
                      (r0 (acl2::* a b))
                      (r1 (acl2::* a c))
                      (interval (hull (* x y) (* x z))))
           (:instance in-when-in-and-in-and-<=
                      (r0 (acl2::* a c))
                      (r1 (acl2::* a b))
                      (interval (hull (* x y) (* x z))))))
   (defrule lemma1
     (implies (in r (* x (hull y z)))
              (in r (hull (* x y) (* x z))))
     :rule-classes nil
     :disable in-of-*-and-*
     :use ((:instance in-of-*-and-*
                      (a (*-witness-left r x (hull y z)))
                      (b (*-witness-right r x (hull y z))))
           (:instance in-of-*-and-*
                      (a (*-witness-left r x (hull y z)))
                      (b (*-witness-right r x (hull y z)))
                      (y z))
           (:instance in-of-arg1-and-hull-when-in-left-and-in-right
                      (r (*-witness-right r x (hull y z)))
                      (a (arbitrary y))
                      (b (arbitrary z))
                      (x y)
                      (y z))
           (:instance lemma0
                      (a (*-witness-left r x (hull y z)))
                      (b (arbitrary y))
                      (c (arbitrary z))
                      (s (*-witness-right r x (hull y z)))
                      (r (rfix r)))))))

(defruled *-of-hull
  (equal (* (hull x y) z)
         (hull (* x z) (* y z)))
  :enable *-of-arg1-and-hull)
