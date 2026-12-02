; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "3VL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "kestrel/abstract-domains/4vl/truth-order-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")
(include-book "implies-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "or"))
(local (include-book "implies"))
(local (include-book "kestrel/abstract-domains/4vl/truth-order" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/may-must" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/not" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/and" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/or" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/implies" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define truth<=
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name truth<=-type-prescription)
  :parents (3vl)
  :short "The truth order on @(see 3vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::truth<=) on the @(tsee fix)ed arguments:
     @('nil') is below @(':unknown'), which is below @('t').
     Unlike in @(see acl2::4vl), this order is total.")
   (xdoc::p
    "Under this order, @(tsee and) is the meet and @(tsee or) is the join,
     and both are monotonic.
     It is characterized by the two boolean projections:
     @('x') is below @('y') exactly when
     @(tsee may) and @(tsee must) of @('x')
     each imply the same of @('y')."))
  (4vl::truth<= (fix x) (fix y))
  :inline t)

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
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defrule truth<=-of-t
  (equal (truth<= t y)
         (equal (fix y) t))
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defrule truth<=-of-arg1-and-nil
  (equal (truth<= x nil)
         (acl2::not (fix x)))
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defrule truth<=-of-arg1-and-t
  (truth<= x t)
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defruled truth<=-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (truth<= x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defrule reflexivity-of-truth<=
  (truth<= x x)
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defruled antisymmetry-of-truth<=-weak
  (acl2::implies (acl2::and (truth<= x y)
                            (truth<= y x))
                 (equiv x y))
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defruled antisymmetry-of-truth<=
  (equal (acl2::and (truth<= x y)
                    (truth<= y x))
         (equiv x y))
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defrule antisymmetry-of-truth<=-forward-chaining
  (acl2::implies (acl2::and (truth<= x y)
                            (truth<= y x))
                 (equiv x y))
  :rule-classes :forward-chaining
  :by antisymmetry-of-truth<=-weak)

(defruled totality-of-truth<=
  (acl2::implies (acl2::not (truth<= x y))
                 (truth<= y x))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule totality-of-truth<=-forward-chaining
  (acl2::implies (acl2::not (truth<= x y))
                 (truth<= y x))
  :rule-classes :forward-chaining
  :by totality-of-truth<=)

(defrule transitivity-of-truth<=
  (acl2::implies (acl2::and (truth<= x y)
                            (truth<= y z))
                 (truth<= x z))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

;; The same rule with the hypotheses in the other order,
;; so that the free variable is bound from a known upper bound.
(defruled transitivity-of-truth<=-swapped
  (acl2::implies (acl2::and (truth<= y z)
                            (truth<= x y))
                 (truth<= x z))
  :by transitivity-of-truth<=)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define truth<
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name truth<-type-prescription)
  :parents (3vl)
  :short "The strict truth order on @(see 3vl) values."
  :long
  (xdoc::topstring-p
   "This is @(tsee 4vl::truth<) on the @(tsee fix)ed arguments:
    it holds when @('x') is @(tsee truth<=) @('y')
    and the two are not @(tsee equiv).")
  (4vl::truth< (fix x) (fix y))
  :inline t)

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
         (acl2::and (fix y) t))
  :enable (truth<
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<-of-t
  (acl2::not (truth< t y))
  :enable (truth<
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<-of-arg1-and-nil
  (acl2::not (truth< x nil))
  :enable (truth<
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<-of-arg1-and-t
  (equal (truth< x t)
         (acl2::not (equal (fix x) t)))
  :enable (truth<
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule irreflexivity-of-truth<
  (acl2::not (truth< x x))
  :enable (truth<
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled asymmetry-of-truth<
  (acl2::implies (truth< x y)
                 (acl2::not (truth< y x)))
  :enable (truth<
           to-4vl
           fix
           p)
  :disable (from-4vl))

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
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<=-when-truth<
  (acl2::implies (truth< x y)
                 (truth<= x y))
  :enable (truth<=
           to-4vl
           fix
           p
           truth<)
  :disable (from-4vl))

(defruled truth<-when-not-truth<=
  (acl2::implies (acl2::not (truth<= x y))
                 (acl2::not (truth< x y)))
  :enable (truth<=
           to-4vl
           fix
           p
           truth<)
  :disable (from-4vl))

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
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defruled truth<=-becomes-equiv-of-or
  (equal (truth<= x y)
         (equiv (or x y) y))
  :enable (truth<=
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

;; Since the truth order is total, and is a minimum and or a maximum.
;; These rules must precede the meet and join laws below,
;; so that those laws, being newer, are tried first:
;; e.g. splitting the left side of (truth<= (and x y) (and x y)) first
;; would give (or (truth<= x y) (truth<= y x)), which needs totality.

(defrule truth<=-of-and
  (equal (truth<= (and x y) z)
         (acl2::or (truth<= x z)
                   (truth<= y z)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<=-of-arg1-and-or
  (equal (truth<= x (or y z))
         (acl2::or (truth<= x y)
                   (truth<= x z)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<=-of-arg1-and-and
  (equal (truth<= x (and y z))
         (acl2::and (truth<= x y)
                    (truth<= x z)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<=-of-or
  (equal (truth<= (or x y) z)
         (acl2::and (truth<= x z)
                    (truth<= y z)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth-monotonicity-of-and
  (acl2::implies (acl2::and (truth<= x0 x1)
                            (truth<= y0 y1))
                 (truth<= (and x0 y0) (and x1 y1)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth-monotonicity-of-or
  (acl2::implies (acl2::and (truth<= x0 x1)
                            (truth<= y0 y1))
                 (truth<= (or x0 y0) (or x1 y1)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<=-of-not
  (equal (truth<= (not x) (not y))
         (truth<= y x))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The boolean projections.

(defrule truth<=-of-unknown
  (equal (truth<= :unknown y)
         (may y))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<=-of-arg1-and-unknown
  (equal (truth<= x :unknown)
         (acl2::not (must x)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled truth<=-becomes-may-and-must
  (equal (truth<= x y)
         (acl2::and (acl2::implies (may x) (may y))
                    (acl2::implies (must x) (must y))))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule may-when-truth<=
  (acl2::implies (acl2::and (truth<= x y)
                            (may x))
                 (may y))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule must-when-truth<=
  (acl2::implies (acl2::and (truth<= x y)
                            (must x))
                 (must y))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

;; The relation to implication: the truth order sits strictly between the two
;; projections of implies.

(defruled truth<=-when-must-of-implies
  (acl2::implies (must (implies x y))
                 (truth<= x y))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule truth<=-when-must-of-implies-forward-chaining
  (acl2::implies (must (implies x y))
                 (truth<= x y))
  :rule-classes :forward-chaining
  :by truth<=-when-must-of-implies)

(defruled may-of-implies-when-truth<=
  (acl2::implies (truth<= x y)
                 (may (implies x y)))
  :enable (truth<=
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-truth<=-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::truth<= x y)
                        (truth<= (double-rewrite x)
                              (double-rewrite y))))
  :enable truth<=)

(theory-invariant (incompatible! (:definition truth<=$inline)
                                 (:rewrite 4vl-truth<=-when-p)))

(defrule 4vl-truth<-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::truth< x y)
                        (truth< (double-rewrite x)
                              (double-rewrite y))))
  :enable truth<)

(theory-invariant (incompatible! (:definition truth<$inline)
                                 (:rewrite 4vl-truth<-when-p)))

(add-to-ruleset to-4vl '((:definition truth<=$inline)
                         (:definition truth<$inline)))

(add-to-ruleset from-4vl '(4vl-truth<=-when-p
                           4vl-truth<-when-p))
