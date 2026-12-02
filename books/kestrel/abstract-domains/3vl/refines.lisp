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

(include-book "kestrel/abstract-domains/4vl/refines-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")
(include-book "xor-defs")
(include-book "implies-defs")
(include-book "iff-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "or"))
(local (include-book "xor"))
(local (include-book "implies"))
(local (include-book "iff"))
(local (include-book "kestrel/abstract-domains/4vl/refines" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/may-must" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/not" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/and" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/or" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/xor" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/implies" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/iff" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define strictly-refines
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name strictly-refines-type-prescription)
  :parents (3vl)
  :short "The strict refinement order on @(see 3vl) values."
  :long
  (xdoc::topstring-p
   "This is @(tsee 4vl::strictly-refines) on the @(tsee fix)ed arguments:
    it holds just of @('nil') and of @('t') against @(':unknown').")
  (4vl::strictly-refines (fix x) (fix y))
  :inline t)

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

(defruled strictly-refines-when-booleanp-of-arg1
  (acl2::implies (booleanp x)
                 (equal (strictly-refines x y)
                        (acl2::not (booleanp y))))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule strictly-refines-when-booleanp-of-arg1-cheap
  (acl2::implies (booleanp x)
                 (equal (strictly-refines x y)
                        (acl2::not (booleanp y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by strictly-refines-when-booleanp-of-arg1)

(defruled strictly-refines-when-booleanp-of-arg2
  (acl2::implies (booleanp y)
                 (acl2::not (strictly-refines x y)))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule strictly-refines-when-booleanp-of-arg2-cheap
  (acl2::implies (booleanp y)
                 (acl2::not (strictly-refines x y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by strictly-refines-when-booleanp-of-arg2)

(defruled strictly-refines-when-not-booleanp-of-arg1
  (acl2::implies (acl2::not (booleanp x))
                 (acl2::not (strictly-refines x y)))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule strictly-refines-when-not-booleanp-of-arg1-cheap
  (acl2::implies (acl2::not (booleanp x))
                 (acl2::not (strictly-refines x y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by strictly-refines-when-not-booleanp-of-arg1)

(defruled strictly-refines-when-not-booleanp-of-arg2
  (acl2::implies (acl2::not (booleanp y))
                 (equal (strictly-refines x y)
                        (booleanp x)))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule strictly-refines-when-not-booleanp-of-arg2-cheap
  (acl2::implies (acl2::not (booleanp y))
                 (equal (strictly-refines x y)
                        (booleanp x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by strictly-refines-when-not-booleanp-of-arg2)

(defrule irreflexivity-of-strictly-refines
  (acl2::not (strictly-refines x x))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defruled asymmetry-of-strictly-refines
  (acl2::implies (strictly-refines x y)
                 (acl2::not (strictly-refines y x)))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule asymmetry-of-strictly-refines-forward-chaining
  (acl2::implies (strictly-refines x y)
                 (acl2::not (strictly-refines y x)))
  :rule-classes :forward-chaining
  :by asymmetry-of-strictly-refines)

(defruled fix-when-strictly-refines
  (acl2::implies (strictly-refines x y)
                 (equal (fix y)
                        :unknown))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule arg2-under-equiv-when-strictly-refines-forward-chaining
  (acl2::implies (strictly-refines x y)
                 (equiv y :unknown))
  :rule-classes :forward-chaining
  :enable (strictly-refines
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

;; Strict refinement is technically transitive, but it isn't a useful rule,
;; since it is trivialized by
;; arg2-under-equiv-when-strictly-refines-forward-chaining.
(defruled transitivity-of-strictly-refines
  (acl2::implies (acl2::and (strictly-refines x y)
                            (strictly-refines y z))
                 (strictly-refines x z))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defruled booleanp-when-strictly-refines
  (acl2::implies (acl2::and (equiv x$ (double-rewrite x))
                            (strictly-refines x y))
                 (booleanp x))
  :enable (strictly-refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule booleanp-when-strictly-refines-forward-chaining
  (acl2::implies (strictly-refines x y)
                 (booleanp x))
  :rule-classes :forward-chaining
  :use booleanp-when-strictly-refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define refines
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name refines-type-prescription)
  :parents (3vl)
  :short "The refinement order on @(see 3vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::refines) on the @(tsee fix)ed arguments:
     @('nil') and @('t') each refine @(':unknown'),
     and every value refines itself.")
   (xdoc::p
    "Under this order, the values form a join-semilattice
     with join @(tsee join),
     and every operator is monotonic.
     There is no meet, since @('nil') and @('t') have no common refinement;
     in @(see acl2::4vl), it is @(':contradiction')."))
  (4vl::refines (fix x) (fix y))
  :inline t)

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

(defruled refines-when-booleanp-of-arg2
  (acl2::implies (booleanp y)
                 (equal (refines x y)
                        (equal x y)))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule refines-when-booleanp-of-arg2-cheap
  (acl2::implies (booleanp y)
                 (equal (refines x y)
                        (equal x y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by refines-when-booleanp-of-arg2)

(defruled refines-when-not-booleanp-of-arg1
  (acl2::implies (acl2::not (booleanp x))
                 (equal (refines x y)
                        (acl2::not (booleanp y))))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule refines-when-not-booleanp-of-arg1-cheap
  (acl2::implies (acl2::not (booleanp x))
                 (equal (refines x y)
                        (acl2::not (booleanp y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by refines-when-not-booleanp-of-arg1)

(defruled refines-when-not-booleanp-of-arg2
  (acl2::implies (acl2::not (booleanp y))
                 (refines x y))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule refines-when-not-booleanp-of-arg2-cheap
  (acl2::implies (acl2::not (booleanp y))
                 (refines x y))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by refines-when-not-booleanp-of-arg2)

(defruled refines-of-nil
  (equal (refines nil y)
         (acl2::not (equal y t)))
  :enable (refines
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defruled refines-of-t
  (equal (refines t y)
         (acl2::and (double-rewrite y) t))
  :enable (refines
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defrule reflexivity-of-refines
  (refines x x)
  :enable (refines
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defruled antisymmetry-of-refines-weak
  (acl2::implies (acl2::and (refines x y)
                            (refines y x))
                 (equiv x y))
  :enable (refines
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

(defruled antisymmetry-of-refines
  (equal (acl2::and (refines x y)
                    (refines y x))
         (equiv x y))
  :enable (refines
           to-4vl
           fix
           p
           equiv)
  :disable (from-4vl))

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
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule refines-when-strictly-refines
  (acl2::implies (strictly-refines x y)
                 (refines x y))
  :enable (refines
           to-4vl
           fix
           p
           strictly-refines)
  :disable (from-4vl))

(defruled strictly-refines-when-not-refines
  (acl2::implies (acl2::not (refines x y))
                 (acl2::not (strictly-refines x y)))
  :enable (refines
           to-4vl
           fix
           p
           strictly-refines)
  :disable (from-4vl))

(defrule strictly-refines-when-not-refines-forward-chaining
  (acl2::implies (acl2::not (refines x y))
                 (acl2::not (strictly-refines x y)))
  :rule-classes :forward-chaining
  :by strictly-refines-when-not-refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Every operator is monotonic under refinement.

(defruled monotonicity-of-may
  (acl2::implies (acl2::and (refines x0 x1)
                            (may x0))
                 (may x1))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defruled antimonotonicity-of-must
  (acl2::implies (acl2::and (refines x0 x1)
                            (must x1))
                 (must x0))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defruled monotonicity-of-not-weak
  (acl2::implies (refines x0 x1)
                 (refines (not x0) (not x1)))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule monotonicity-of-not
  (equal (refines (not x0) (not x1))
         (refines x0 x1))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule monotonicity-of-and
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (and x0 y0) (and x1 y1)))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule monotonicity-of-or
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (or x0 y0) (or x1 y1)))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule monotonicity-of-xor
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (xor x0 y0) (xor x1 y1)))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule monotonicity-of-implies
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (implies x0 y0) (implies x1 y1)))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule monotonicity-of-iff
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (iff x0 y0) (iff x1 y1)))
  :enable (refines
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-refines-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::refines x y)
                        (refines (double-rewrite x)
                              (double-rewrite y))))
  :enable refines)

(theory-invariant (incompatible! (:definition refines$inline)
                                 (:rewrite 4vl-refines-when-p)))

(defrule 4vl-strictly-refines-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::strictly-refines x y)
                        (strictly-refines (double-rewrite x)
                              (double-rewrite y))))
  :enable strictly-refines)

(theory-invariant (incompatible! (:definition strictly-refines$inline)
                                 (:rewrite 4vl-strictly-refines-when-p)))

(add-to-ruleset to-4vl '((:definition refines$inline)
                         (:definition strictly-refines$inline)))

(add-to-ruleset from-4vl '(4vl-refines-when-p
                           4vl-strictly-refines-when-p))
