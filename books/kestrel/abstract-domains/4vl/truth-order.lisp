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

(include-book "kestrel/booleans/bool-fix" :dir :system)

(include-book "value-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "or"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define truth<=
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name truth<=-type-prescription)
  :parents (4vl)
  :short "The truth order on @(see 4vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This relates falser values to truer ones:
     @('x') is below @('y') when
     @('y') @(tsee may) hold whenever @('x') may,
     and @('y') @(tsee must) hold whenever @('x') must.
     So @('nil') is the least value and @('t') the greatest,
     while @(':unknown') and @(':contradiction') lie between them
     and are incomparable.")
   (xdoc::p
    "Under this order, @(tsee and) is the meet and @(tsee or) is the join."))
  (mbe :logic (acl2::and (acl2::implies (may x) (may y))
                         (acl2::implies (must x) (must y)))
       :exec (acl2::or (eq x y)
                       (eq x nil)
                       (eq y t)))
  :inline t
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           p))))

;;;;;;;;;;;;;;;;;;;;

(defrule truth<=-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (truth<= x0 y)
                        (truth<= x1 y)))
  :rule-classes :congruence
  :enable truth<=)

(defrule truth<=-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (truth<= x y0)
                        (truth<= x y1)))
  :rule-classes :congruence
  :enable truth<=)

(defrule truth<=-of-nil
  (truth<= nil y)
  :enable truth<=)

(defrule truth<=-of-t
  (equal (truth<= t y)
         (equal y t))
  :enable (truth<=
           may
           must
           fix
           p))

(defrule truth<=-of-arg1-and-nil
  (equal (truth<= x nil)
         (acl2::not (double-rewrite x)))
  :enable (truth<=
           may
           must
           fix
           p))

(defrule truth<=-of-arg1-and-t
  (truth<= x t)
  :enable truth<=)

(defrule truth<=-of-unknown
  (equal (truth<= :unknown y)
         (may y))
  :enable truth<=)

(defrule truth<=-of-arg1-and-unknown
  (equal (truth<= x :unknown)
         (acl2::not (must x)))
  :enable truth<=)

(defrule truth<=-of-contradiction
  (equal (truth<= :contradiction y)
         (must y))
  :enable truth<=)

(defrule truth<=-of-arg1-and-contradiction
  (equal (truth<= x :contradiction)
         (acl2::not (may x)))
  :enable truth<=)

(defruled truth<=-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (truth<= x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :enable truth<=)

(defrule reflexivity-of-truth<=
  (truth<= x x)
  :enable truth<=)

(defruled antisymmetry-of-truth<=-weak
  (acl2::implies (acl2::and (truth<= x y)
                            (truth<= y x))
                 (equiv x y))
  :enable (truth<=
           equiv-extensionality))

(defruled antisymmetry-of-truth<=
  (equal (acl2::and (truth<= x y)
                    (truth<= y x))
         (equiv x y))
  :enable (truth<=
           equiv-extensionality))

(defrule antisymmetry-of-truth<=-forward-chaining
  (acl2::implies (acl2::and (truth<= x y)
                            (truth<= y x))
                 (equiv x y))
  :rule-classes :forward-chaining
  :by antisymmetry-of-truth<=-weak)

(defrule transitivity-of-truth<=
  (acl2::implies (acl2::and (truth<= x y)
                            (truth<= y z))
                 (truth<= x z))
  :enable truth<=)

;; The same rule with the hypotheses in the other order,
;; so that the free variable is bound from a known upper bound.
(defruled transitivity-of-truth<=-swapped
  (acl2::implies (acl2::and (truth<= y z)
                            (truth<= x y))
                 (truth<= x z))
  :enable truth<=)

(defrule may-when-truth<=
  (acl2::implies (acl2::and (truth<= x y)
                            (may x))
                 (may y))
  :enable truth<=)

(defrule must-when-truth<=
  (acl2::implies (acl2::and (truth<= x y)
                            (must x))
                 (must y))
  :enable truth<=)

(defrule truth<=-of-not
  (equal (truth<= (not x) (not y))
         (truth<= y x))
  :enable truth<=)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define truth<
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name truth<-type-prescription)
  :parents (4vl)
  :short "The strict truth order on @(see 4vl) values."
  :long
  (xdoc::topstring-p
   "This holds when @('x') is @(tsee truth<=) @('y')
    and the two are not @(tsee equiv).")
  (mbe :logic (acl2::and (truth<= x y)
                         (acl2::not (equiv x y)))
       :exec (acl2::and (acl2::not (eq x y))
                        (acl2::or (eq x nil)
                                  (eq y t))))
  :inline t
  :guard-hints (("Goal" :in-theory (enable truth<=
                                           equiv
                                           may
                                           must
                                           p))))

;;;;;;;;;;;;;;;;;;;;

(defrule truth<-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (truth< x0 y)
                        (truth< x1 y)))
  :rule-classes :congruence
  :enable truth<)

(defrule truth<-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (truth< x y0)
                        (truth< x y1)))
  :rule-classes :congruence
  :enable truth<)

(defrule truth<-of-nil
  (equal (truth< nil y)
         (acl2::bool-fix (double-rewrite y)))
  :enable (truth<
           equiv
           fix
           acl2::bool-fix))

(defrule truth<-of-t
  (acl2::not (truth< t y))
  :enable truth<)

(defrule truth<-of-arg1-and-nil
  (acl2::not (truth< x nil))
  :enable (truth<
           equiv
           fix))

(defrule truth<-of-arg1-and-t
  (equal (truth< x t)
         (acl2::not (equal x t)))
  :enable (truth<
           equiv
           fix))

(defrule irreflexivity-of-truth<
  (acl2::not (truth< x x))
  :enable truth<)

(defruled asymmetry-of-truth<
  (acl2::implies (truth< x y)
                 (acl2::not (truth< y x)))
  :enable (truth<
           antisymmetry-of-truth<=-weak))

(defrule asymmetry-of-truth<-forward-chaining
  (acl2::implies (truth< x y)
                 (acl2::not (truth< y x)))
  :rule-classes :forward-chaining
  :by asymmetry-of-truth<)

(defrule transitivity-of-truth<
  (acl2::implies (acl2::and (truth< x y)
                            (truth< y z))
                 (truth< x z))
  :enable (truth<
           antisymmetry-of-truth<=-weak))

(defrule truth<=-when-truth<
  (acl2::implies (truth< x y)
                 (truth<= x y))
  :enable truth<)

(defruled truth<-when-not-truth<=
  (acl2::implies (acl2::not (truth<= x y))
                 (acl2::not (truth< x y))))

(defrule truth<-when-not-truth<=-forward-chaining
  (acl2::implies (acl2::not (truth<= x y))
                 (acl2::not (truth< x y)))
  :rule-classes :forward-chaining
  :by truth<-when-not-truth<=)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The lattice structure.

(defruled truth<=-becomes-equiv-of-and
  (equal (truth<= x y)
         (equiv (and x y) x))
  :enable (truth<=
           equiv-extensionality))

(defruled truth<=-becomes-equiv-of-or
  (equal (truth<= x y)
         (equiv (or x y) y))
  :enable (truth<=
           equiv-extensionality))

(defrule truth<=-of-arg1-and-and
  (equal (truth<= x (and y z))
         (acl2::and (truth<= x y)
                    (truth<= x z)))
  :enable truth<=)

(defrule truth<=-of-or
  (equal (truth<= (or x y) z)
         (acl2::and (truth<= x z)
                    (truth<= y z)))
  :enable truth<=)

(defrule truth<=-of-and-when-truth<=-of-conjunct1
  (acl2::implies (truth<= x z)
                 (truth<= (and x y) z))
  :enable truth<=)

(defrule truth<=-of-and-when-truth<=-of-conjunct2
  (acl2::implies (truth<= y z)
                 (truth<= (and x y) z))
  :enable truth<=)

(defrule truth<=-of-arg1-and-or-when-truth<=-of-disjunct1
  (acl2::implies (truth<= x y)
                 (truth<= x (or y z)))
  :enable truth<=)

(defrule truth<=-of-arg1-and-or-when-truth<=-of-disjunct2
  (acl2::implies (truth<= x z)
                 (truth<= x (or y z)))
  :enable truth<=)

(defrule truth-monotonicity-of-and
  (acl2::implies (acl2::and (truth<= x0 x1)
                            (truth<= y0 y1))
                 (truth<= (and x0 y0) (and x1 y1)))
  :enable truth<=)

(defrule truth-monotonicity-of-or
  (acl2::implies (acl2::and (truth<= x0 x1)
                            (truth<= y0 y1))
                 (truth<= (or x0 y0) (or x1 y1)))
  :enable truth<=)
