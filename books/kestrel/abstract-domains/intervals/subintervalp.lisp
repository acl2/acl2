; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/define-sk" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "kestrel/utilities/polarity" :dir :system)

(include-book "bounds/type-defs")
(include-book "bounds/order-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "inp-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/type"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/inp"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/complement"))
(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "inp"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define subintervalp
  ((x intervalp)
   (y intervalp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  :parents (intervals)
  :short "Check that one interval is contained in another."
  :long
  (xdoc::topstring
   (xdoc::p
    "An interval is a subinterval of another
     when every rational it contains is contained in the other.
     The empty interval is a subinterval of every interval.")
   (xdoc::p
    "This is a partial order on intervals.
     With @(tsee intersect) (the meet) and @(tsee hull) (the join),
     it forms a bounded lattice,
     whose least element is @('(empty)')
     and whose greatest element is @('(full)').
     The lattice is neither distributive nor modular.")
   (xdoc::p
    "To prove that one interval is a subinterval of another
     by considering an arbitrary rational in the first,
     enable the theory @('pick-a-point').
     It rewrites @('(subintervalp x y)') to @(tsee subintervalp-sk),
     and opens that to an implication about an arbitrary rational.
     The theory @('pick-a-point-polar') does so
     only for a term that is a conclusion of the goal."))
  (or (emptyp x)
      (and (not (emptyp y))
           (lower<= (lower y) (lower x))
           (upper<= (upper x) (upper y)))))

;;;;;;;;;;;;;;;;;;;;

(defrule subintervalp-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (subintervalp x0 y)
                  (subintervalp x1 y)))
  :rule-classes :congruence
  :enable subintervalp)

(defrule subintervalp-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (subintervalp x y0)
                  (subintervalp x y1)))
  :rule-classes :congruence
  :enable subintervalp)

(defrule subintervalp-of-empty
  (subintervalp (empty) y)
  :enable subintervalp)

(defrule subintervalp-of-arg1-and-empty
  (equal (subintervalp x (empty))
         (equal x (empty)))
  :enable subintervalp)

(defrule subintervalp-of-interval-nil-nil
  (equal (subintervalp (interval nil nil) y)
         (and (not (equal y (empty)))
              (not (bound-finitep (lower y)))
              (not (bound-finitep (upper y)))))
  :enable subintervalp)

(defrule subintervalp-of-arg1-and-interval-nil-nil
  (subintervalp x (interval nil nil))
  :enable subintervalp)

(defrule subintervalp-of-exact
  (equal (subintervalp (exact r) interval)
         (inp r interval))
  :enable (subintervalp
           inp
           lower-inp-becomes-lower<=
           upper-inp-becomes-upper<=))

;;;;;;;;;;;;;;;;;;;;

(defrule reflexivity-of-subintervalp
  (subintervalp x x)
  :enable subintervalp)

(defruled antisymmetry-of-subintervalp-weak
  (implies (and (subintervalp x y)
                (subintervalp y x))
           (equiv x y))
  :enable (subintervalp
           equiv-of-intervals
           bound-equiv)
  :use ((:instance antisymmetry-of-lower<=-weak
                   (x (lower x))
                   (y (lower y)))
        (:instance antisymmetry-of-upper<=-weak
                   (x (upper x))
                   (y (upper y)))))

(defrule antisymmetry-of-subintervalp-forward-chaining
  (implies (and (subintervalp x y)
                (subintervalp y x))
           (equiv x y))
  :rule-classes :forward-chaining
  :by antisymmetry-of-subintervalp-weak)

(defruled antisymmetry-of-subintervalp-no-backchain-limit
  (implies (and (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (subintervalp x$ y$)
                       (subintervalp y$ x$))))
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (and (intervalp x)
                   (intervalp y))
              (equal (equal x y)
                     (and (subintervalp x y)
                          (subintervalp y x))))
     :rule-classes nil
     :enable equiv
     :use antisymmetry-of-subintervalp-weak)))

(defruled antisymmetry-of-subintervalp
  (implies (and (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (subintervalp x$ y$)
                       (subintervalp y$ x$))))
  :rule-classes ((:rewrite :backchain-limit-lst (1 1 nil nil)))
  :by antisymmetry-of-subintervalp-no-backchain-limit)

(defrule transitivity-of-subintervalp
  (implies (and (subintervalp x y)
                (subintervalp y z))
           (subintervalp x z))
  :enable subintervalp)

;;;;;;;;;;;;;;;;;;;;

(defrule inp-when-subintervalp
  (implies (and (subintervalp x y)
                (inp r x))
           (inp r y))
  :enable (subintervalp
           inp))

(defrule inp-of-arbitrary-when-subintervalp
  (implies (and (subintervalp x y)
                (not (equal x (empty))))
           (inp (arbitrary x) y)))

(defrule lower<=-of-lower-and-lower-when-subintervalp
  (implies (and (subintervalp x y)
                (not (equal x (empty))))
           (lower<= (lower y) (lower x)))
  :enable subintervalp)

(defrule upper<=-of-upper-and-upper-when-subintervalp
  (implies (and (subintervalp x y)
                (not (equal x (empty))))
           (upper<= (upper x) (upper y)))
  :enable subintervalp)

(defruled bound-finitep-of-lower-when-subintervalp
  (implies (and (subintervalp x y)
                (not (equal x (empty)))
                (bound-finitep (lower y)))
           (bound-finitep (lower x)))
  :enable subintervalp)

(defruled bound-finitep-of-upper-when-subintervalp
  (implies (and (subintervalp x y)
                (not (equal x (empty)))
                (bound-finitep (upper y)))
           (bound-finitep (upper x)))
  :enable subintervalp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk subintervalp-sk (x y)
  :parents (subintervalp)
  :short "Check that every rational in one interval is in another."
  :long
  (xdoc::topstring-p
   "This is equal to @(tsee subintervalp),
    stated with a quantifier over the rationals.
    See @(tsee subintervalp) for its use in proofs.")
  (forall (r)
    (non-exec
      (implies (inp r x)
               (inp r y)))))

;;;;;;;;;;;;;;;;;;;;

(defruled subintervalp-becomes-subintervalp-sk
  (equal (subintervalp x y)
         (subintervalp-sk x y))
  :use (subintervalp-becomes-subintervalp-sk-lemma0
        subintervalp-becomes-subintervalp-sk-lemma1)

  :prep-lemmas
  ((defrule subintervalp-becomes-subintervalp-sk-lemma0
     (implies (subintervalp x y)
              (subintervalp-sk x y))
     :rule-classes nil
     :enable subintervalp-sk)

   (defrule subintervalp-becomes-subintervalp-sk-lemma1
     (implies (subintervalp-sk x y)
              (subintervalp x y))
     :rule-classes nil
     :enable subintervalp
     :use ((:instance subintervalp-sk-necc
                      (r (consistentp-witness
                           (lower x)
                           (upper-min (upper x)
                                      (bound-complement (lower y))))))
           (:instance subintervalp-sk-necc
                      (r (consistentp-witness
                           (lower-max (lower x)
                                      (bound-complement (upper y)))
                           (upper x))))))))

(defrule subintervalp-sk-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (subintervalp-sk x0 y)
                  (subintervalp-sk x1 y)))
  :rule-classes :congruence
  :use ((:instance subintervalp-becomes-subintervalp-sk
                   (x x0))
        (:instance subintervalp-becomes-subintervalp-sk
                   (x x1))))

(defrule subintervalp-sk-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (subintervalp-sk x y0)
                  (subintervalp-sk x y1)))
  :rule-classes :congruence
  :use ((:instance subintervalp-becomes-subintervalp-sk
                   (y y0))
        (:instance subintervalp-becomes-subintervalp-sk
                   (y y1))))

(defruled subintervalp-sk-becomes-subintervalp
  (equal (subintervalp-sk x y)
         (subintervalp x y))
  :by subintervalp-becomes-subintervalp-sk)

(theory-invariant
  (incompatible! (:rewrite subintervalp-becomes-subintervalp-sk)
                 (:rewrite subintervalp-sk-becomes-subintervalp)))

(defthy pick-a-point
  '(subintervalp-becomes-subintervalp-sk
    subintervalp-sk))

(defruled subintervalp-becomes-subintervalp-sk-polar
  (implies (syntaxp (acl2::want-to-weaken (subintervalp x y)))
           (equal (subintervalp x y)
                  (subintervalp-sk x y)))
  :by subintervalp-becomes-subintervalp-sk)

(defthy pick-a-point-polar
  '(subintervalp-becomes-subintervalp-sk-polar
    subintervalp-sk))
