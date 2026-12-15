; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "value-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")
(include-book "xor-defs")
(include-book "implies-defs")
(include-book "iff-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "or"))
(local (include-book "xor"))
(local (include-book "implies"))
(local (include-book "iff"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define refines
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name refines-type-prescription)
  :parents (4vl)
  :short "The refinement order on @(see 4vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This relates more specific values to less specific ones:
     @('x') refines @('y') when
     @('y') @(tsee may) hold whenever @('x') may,
     and @('x') @(tsee must) hold whenever @('y') must.
     In terms of evidence,
     @('x') has all of the evidence that @('y') has.
     So @(':contradiction') refines every value,
     every value refines @(':unknown'),
     and @('nil') and @('t') are incomparable.")
   (xdoc::p
    "Under this order, @(tsee join) is the join and @(tsee meet) is the meet,
     and every operator is monotonic."))
  (mbe :logic (acl2::and (acl2::implies (may x) (may y))
                         (acl2::implies (must y) (must x)))
       :exec (acl2::or (eq x y)
                       (eq y :unknown)
                       (eq x :contradiction)))
  :inline t
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           p))))

;;;;;;;;;;;;;;;;;;;;

(defrule refines-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (refines x0 y)
                        (refines x1 y)))
  :rule-classes :congruence
  :enable refines)

(defrule refines-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (refines x y0)
                        (refines x y1)))
  :rule-classes :congruence
  :enable refines)

(defrule refines-of-arg1-and-unknown
  (refines x :unknown)
  :enable refines)

(defrule refines-of-contradiction
  (refines :contradiction y)
  :enable refines)

(defrule refines-of-unknown
  (equal (refines :unknown y)
         (equal (fix y) :unknown))
  :enable (refines
           may
           must
           fix
           p))

(defrule refines-of-arg1-and-contradiction
  (equal (refines x :contradiction)
         (equal x :contradiction))
  :enable (refines
           may
           must
           fix
           p))

(defrule refines-of-t
  (equal (refines t y)
         (may y))
  :enable refines)

(defrule refines-of-nil
  (equal (refines nil y)
         (acl2::not (must y)))
  :enable refines)

(defrule refines-of-arg1-and-t
  (equal (refines x t)
         (must x))
  :enable refines)

(defrule refines-of-arg1-and-nil
  (equal (refines x nil)
         (acl2::not (may x)))
  :enable refines)

(defrule reflexivity-of-refines
  (refines x x)
  :enable refines)

(defruled antisymmetry-of-refines-weak
  (acl2::implies (acl2::and (refines x y)
                            (refines y x))
                 (equiv x y))
  :enable (refines
           equiv-extensionality))

(defruled antisymmetry-of-refines
  (equal (acl2::and (refines x y)
                    (refines y x))
         (equiv x y))
  :enable (refines
           equiv-extensionality))

(defrule antisymmetry-of-refines-forward-chaining
  (acl2::implies (acl2::and (refines x y)
                            (refines y x))
                 (equiv x y))
  :rule-classes :forward-chaining
  :by antisymmetry-of-refines-weak)

(defrule transitivity-of-refines
  (acl2::implies (acl2::and (refines x y)
                            (refines y z))
                 (refines x z))
  :enable refines)

(defruled monotonicity-of-may
  (acl2::implies (acl2::and (refines x y)
                            (may x))
                 (may y))
  :enable refines)

(defruled antimonotonicity-of-must
  (acl2::implies (acl2::and (refines x y)
                            (must y))
                 (must x))
  :enable refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define strictly-refines
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name strictly-refines-type-prescription)
  :parents (4vl)
  :short "The strict refinement order on @(see 4vl) values."
  :long
  (xdoc::topstring-p
   "This holds when @('x') @(tsee refines) @('y')
    and the two are not @(tsee equiv).")
  (mbe :logic (acl2::and (refines x y)
                         (acl2::not (equiv x y)))
       :exec (acl2::and (acl2::not (eq x y))
                        (acl2::or (eq y :unknown)
                                  (eq x :contradiction))))
  :inline t
  :guard-hints (("Goal" :in-theory (enable refines
                                           equiv
                                           may
                                           must
                                           p))))

;;;;;;;;;;;;;;;;;;;;

(defrule strictly-refines-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (strictly-refines x0 y)
                        (strictly-refines x1 y)))
  :rule-classes :congruence
  :enable strictly-refines)

(defrule strictly-refines-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (strictly-refines x y0)
                        (strictly-refines x y1)))
  :rule-classes :congruence
  :enable strictly-refines)

(defrule strictly-refines-of-unknown
  (acl2::not (strictly-refines :unknown y))
  :enable (strictly-refines
           refines-of-unknown
           equiv))

(defrule strictly-refines-of-arg1-and-contradiction
  (acl2::not (strictly-refines x :contradiction))
  :enable (strictly-refines
           equiv))

(defrule strictly-refines-of-contradiction
  (equal (strictly-refines :contradiction y)
         (acl2::not (equal y :contradiction)))
  :enable (strictly-refines
           equiv
           fix))

(defrule strictly-refines-of-arg1-and-unknown
  (equal (strictly-refines x :unknown)
         (acl2::not (equal (fix x) :unknown)))
  :enable (strictly-refines
           equiv))

(defrule irreflexivity-of-strictly-refines
  (acl2::not (strictly-refines x x))
  :enable strictly-refines)

(defruled asymmetry-of-strictly-refines
  (acl2::implies (strictly-refines x y)
                 (acl2::not (strictly-refines y x)))
  :enable (strictly-refines
           antisymmetry-of-refines-weak))

(defrule asymmetry-of-strictly-refines-forward-chaining
  (acl2::implies (strictly-refines x y)
                 (acl2::not (strictly-refines y x)))
  :rule-classes :forward-chaining
  :by asymmetry-of-strictly-refines)

(defrule transitivity-of-strictly-refines
  (acl2::implies (acl2::and (strictly-refines x y)
                            (strictly-refines y z))
                 (strictly-refines x z))
  :enable (strictly-refines
           antisymmetry-of-refines-weak))

(defrule refines-when-strictly-refines
  (acl2::implies (strictly-refines x y)
                 (refines x y))
  :enable strictly-refines)

(defruled strictly-refines-when-not-refines
  (acl2::implies (acl2::not (refines x y))
                 (acl2::not (strictly-refines x y))))

(defrule strictly-refines-when-not-refines-forward-chaining
  (acl2::implies (acl2::not (refines x y))
                 (acl2::not (strictly-refines x y)))
  :rule-classes :forward-chaining
  :by strictly-refines-when-not-refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Every operator is monotonic under refinement.

(defrule monotonicity-of-not
  (equal (refines (not x0) (not x1))
         (refines x0 x1))
  :enable refines)

(defrule monotonicity-of-and
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (and x0 y0) (and x1 y1)))
  :enable refines)

(defrule monotonicity-of-or
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (or x0 y0) (or x1 y1)))
  :enable refines)

(defrule monotonicity-of-xor
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (xor x0 y0) (xor x1 y1)))
  :enable refines)

(defrule monotonicity-of-implies
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (implies x0 y0) (implies x1 y1)))
  :enable refines)

(defrule monotonicity-of-iff
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (iff x0 y0) (iff x1 y1)))
  :enable refines)
