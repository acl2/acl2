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
(include-book "bounds/min-max-defs")
(include-book "bounds/consistent-defs")
(include-book "bounds/multiply-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "inp-defs")
(include-book "intersect-defs")
(include-book "hull-defs")
(include-book "negate-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/arithmetic-light/times" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/type"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/inp"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/negate"))
(local (include-book "bounds/multiply"))
(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "inp"))
(local (include-book "subintervalp"))
(local (include-book "extensionality"))
(local (include-book "intersect"))
(local (include-book "hull"))
(local (include-book "negate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc *
  :parents (arithmetic)
  :short "Multiply two or more intervals."
  :long
  (xdoc::topstring
   (xdoc::p
    "The product contains every product of a rational from each argument.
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

(defrule inp-of-arg1-and-nonnegative-part
  (equal (inp r (nonnegative-part x))
         (and (<= 0 (rfix r))
              (inp r x)))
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

(defrule inp-of-*-and-nonnegative-*
  (implies (and (rationalp a)
                (rationalp b)
                (inp (double-rewrite a) x)
                (inp (double-rewrite b) y)
                (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y)))
           (inp (acl2::* a b)
                (nonnegative-* x y)))
  :enable nonnegative-*
  :disable lower-inp-when-lower<=
  :use ((:instance lower-inp-when-lower<=
                   (x (closed 0))
                   (y (lower x))
                   (r a))
        (:instance lower-inp-when-lower<=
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

(defrule inp-of-*-and-*
  (implies (and (rationalp a)
                (rationalp b)
                (inp (double-rewrite a) x)
                (inp (double-rewrite b) y))
           (inp (acl2::* a b)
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
                   (inp a x)
                   (inp b y))
              (inp (acl2::* a b)
                   (nonnegative-* (nonnegative-part x)
                                  (nonnegative-part y))))
     :rule-classes nil
     :use ((:instance not-equal-of-empty-when-inp
                      (r a)
                      (interval (nonnegative-part x)))
           (:instance not-equal-of-empty-when-inp
                      (r b)
                      (interval (nonnegative-part y)))))))

(defrule equal-of-*-and-empty
  (equal (equal (* x y) (empty))
         (or (equal x (empty))
             (equal y (empty))))
  :enable *
  :disable inp-of-*-and-*
  :use (:instance inp-of-*-and-*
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

(defruledl nonnegative-part-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (nonnegative-part x)
                  (fix x)))
  :enable (nonnegative-part
           intersect-when-subintervalp-arg1-arg2
           subintervalp))

(defruledl nonnegative-part-of---when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (equal (nonnegative-part (- x))
                  (if (inp 0 x)
                      (exact 0)
                    (empty))))
  :enable extensionality
  :use (:instance lemma
                  (r (rfix (ext-equal-witness (nonnegative-part (- x))
                                              (if (inp 0 x)
                                                  (exact 0)
                                                (empty))))))
  :prep-lemmas
  ((defrule lemma
     (implies (and (rationalp r)
                   (lower<= (closed 0) (lower x)))
              (equal (inp r (nonnegative-part (- x)))
                     (and (equal r 0)
                          (inp 0 x))))
     :rule-classes nil
     :disable lower-inp-when-lower<=
     :use (:instance lower-inp-when-lower<=
                     (x (closed 0))
                     (y (lower x))
                     (r (acl2::- r))))))

(defruledl nonnegative-part-when-inp-of-0
  (implies (inp 0 x)
           (equal (nonnegative-part x)
                  (interval (closed 0) (upper x))))
  :enable (extensionality
           inp
           lower-inp-when-lower-inp-and-<=))

(defruledl inp-of-0-when-not-lower<=-and-not-upper<=
  (implies (and (not (equal x (empty)))
                (not (lower<= (closed 0) (lower x)))
                (not (upper<= (upper x) (closed 0))))
           (inp 0 x))
  :enable inp)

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

(defrulel inp-of-0-and-nonnegative-*-when-inp-left
  (implies (and (inp 0 x)
                (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y)))
           (inp 0 (nonnegative-* x y)))
  :disable inp-of-*-and-nonnegative-*
  :use (:instance inp-of-*-and-nonnegative-*
                  (a 0)
                  (b (arbitrary y))))

(defrulel inp-of-0-and-nonnegative-*-when-inp-right
  (implies (and (inp 0 y)
                (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y)))
           (inp 0 (nonnegative-* x y)))
  :disable inp-of-*-and-nonnegative-*
  :use (:instance inp-of-*-and-nonnegative-*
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
           hull-when-subintervalp-arg1-arg2))

(defrulel upper<=-of-closed-0-and-upper-when-lower<=
  (implies (lower<= (closed 0) (lower x))
           (upper<= (closed 0) (upper x)))
  :enable (consistentp-of-closed
           upper-inp-becomes-upper<=)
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
              hull-when-subintervalp-arg1-arg2))))

(defruledl *-when-lower<=-and-inp-of-0
  (implies (and (lower<= (closed 0) (lower x))
                (inp 0 y))
           (equal (* x y)
                  (interval (bound-* (upper x) (lower y))
                            (bound-* (upper x) (upper y)))))
  :enable (*-when-lower<=
           nonnegative-part-when-inp-of-0
           nonnegative-*
           inp
           lower-inp-becomes-lower<=
           upper-inp-becomes-upper<=
           consistentp-of-closed
           equal-of-intervals
           lower-of-hull
           upper-of-hull
           lower-min-when-lower<=-arg2-arg1
           upper-max-when-upper<=)
  :disable consistentp-when-lower-inp-and-upper-inp
  :use (:instance consistentp-when-lower-inp-and-upper-inp
                  (r 0)
                  (lower (bound-* (upper x) (lower y)))
                  (upper (bound-* (upper x) (upper y)))))

(defruledl *-when-inp-of-0-and-lower<=
  (implies (and (inp 0 x)
                (lower<= (closed 0) (lower y)))
           (equal (* x y)
                  (interval (bound-* (lower x) (upper y))
                            (bound-* (upper x) (upper y)))))
  :use (:instance *-when-lower<=-and-inp-of-0
                  (x y)
                  (y x)))

(defruledl *-when-inp-of-0-and-inp-of-0
  (implies (and (inp 0 x)
                (inp 0 y))
           (equal (* x y)
                  (interval (lower-min (bound-* (lower x) (upper y))
                                       (bound-* (upper x) (lower y)))
                            (upper-max (bound-* (lower x) (lower y))
                                       (bound-* (upper x) (upper y))))))
  :enable (*
           nonnegative-part-when-inp-of-0
           nonnegative-*
           inp
           lower-inp-becomes-lower<=
           upper-inp-becomes-upper<=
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
  :disable consistentp-when-lower-inp-and-upper-inp
  :use (:instance consistentp-when-lower-inp-and-upper-inp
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

(defruledl *-becomes-sign-cases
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
           *-when-lower<=-and-inp-of-0
           *-when-inp-of-0-and-lower<=
           *-when-inp-of-0-and-inp-of-0
           *-becomes---of-*-of--
           *-becomes---of-*-of-arg1-and--
           inp-of-0-when-not-lower<=-and-not-upper<=)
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
