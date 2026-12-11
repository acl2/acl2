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

(include-book "bounds/bound-defs")
(include-book "bounds/order-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "in-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/bound"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/in"))
(local (include-book "bounds/consistent"))
(local (include-book "bounds/complement"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "in"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define subinterval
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
     enable @(tsee pick-a-point)."))
  (or (emptyp x)
      (and (not (emptyp y))
           (lower<= (lower y) (lower x))
           (upper<= (upper x) (upper y)))))

;;;;;;;;;;;;;;;;;;;;

(defrule subinterval-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (subinterval x0 y)
                  (subinterval x1 y)))
  :rule-classes :congruence
  :enable subinterval)

(defrule subinterval-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (subinterval x y0)
                  (subinterval x y1)))
  :rule-classes :congruence
  :enable subinterval)

(defrule subinterval-of-empty
  (subinterval (empty) y)
  :enable subinterval)

(defrule subinterval-of-arg1-and-empty
  (equal (subinterval x (empty))
         (equal x (empty)))
  :enable subinterval)

(defrule subinterval-of-interval-nil-nil
  (equal (subinterval (interval nil nil) y)
         (and (not (equal y (empty)))
              (not (bound-finitep (lower y)))
              (not (bound-finitep (upper y)))))
  :enable subinterval)

(defrule subinterval-of-arg1-and-interval-nil-nil
  (subinterval x (interval nil nil))
  :enable subinterval)

(defrule subinterval-of-exact
  (equal (subinterval (exact r) interval)
         (in r interval))
  :enable (subinterval
           in
           lower-in-becomes-lower<=
           upper-in-becomes-upper<=))

;;;;;;;;;;;;;;;;;;;;

(defrule reflexivity-of-subinterval
  (subinterval x x)
  :enable subinterval)

(defruled antisymmetry-of-subinterval-weak
  (implies (and (subinterval x y)
                (subinterval y x))
           (equiv x y))
  :enable (subinterval
           equiv-of-intervals
           bound-equiv)
  :use ((:instance antisymmetry-of-lower<=-weak
                   (x (lower x))
                   (y (lower y)))
        (:instance antisymmetry-of-upper<=-weak
                   (x (upper x))
                   (y (upper y)))))

(defrule antisymmetry-of-subinterval-forward-chaining
  (implies (and (subinterval x y)
                (subinterval y x))
           (equiv x y))
  :rule-classes :forward-chaining
  :by antisymmetry-of-subinterval-weak)

(defruled antisymmetry-of-subinterval-no-backchain-limit
  (implies (and (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (subinterval x$ y$)
                       (subinterval y$ x$))))
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (and (intervalp x)
                   (intervalp y))
              (equal (equal x y)
                     (and (subinterval x y)
                          (subinterval y x))))
     :rule-classes nil
     :enable equiv
     :use antisymmetry-of-subinterval-weak)))

(defruled antisymmetry-of-subinterval
  (implies (and (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (and (subinterval x$ y$)
                       (subinterval y$ x$))))
  :rule-classes ((:rewrite :backchain-limit-lst (1 1 nil nil)))
  :by antisymmetry-of-subinterval-no-backchain-limit)

(defrule transitivity-of-subinterval
  (implies (and (subinterval x y)
                (subinterval y z))
           (subinterval x z))
  :enable subinterval)

;;;;;;;;;;;;;;;;;;;;

(defrule in-when-subinterval
  (implies (and (subinterval x y)
                (in r x))
           (in r y))
  :enable (subinterval
           in))

(defrule in-of-arbitrary-when-subinterval
  (implies (and (subinterval x y)
                (not (equal x (empty))))
           (in (arbitrary x) y)))

(defrule lower<=-of-lower-and-lower-when-subinterval
  (implies (and (subinterval x y)
                (not (equal x (empty))))
           (lower<= (lower y) (lower x)))
  :enable subinterval)

(defrule upper<=-of-upper-and-upper-when-subinterval
  (implies (and (subinterval x y)
                (not (equal x (empty))))
           (upper<= (upper x) (upper y)))
  :enable subinterval)

(defruled bound-finitep-of-lower-when-subinterval
  (implies (and (subinterval x y)
                (not (equal x (empty)))
                (bound-finitep (lower y)))
           (bound-finitep (lower x)))
  :enable subinterval)

(defruled bound-finitep-of-upper-when-subinterval
  (implies (and (subinterval x y)
                (not (equal x (empty)))
                (bound-finitep (upper y)))
           (bound-finitep (upper x)))
  :enable subinterval)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk subinterval-sk (x y)
  :parents (subinterval)
  :short "Check that every rational in one interval is in another."
  :long
  (xdoc::topstring-p
   "This is equal to @(tsee subinterval),
    stated with a quantifier over the rationals.
    It supports the @(tsee pick-a-point) rule.")
  (forall (r)
    (non-exec
      (implies (in r x)
               (in r y)))))

;;;;;;;;;;;;;;;;;;;;

(defruled subinterval-becomes-subinterval-sk
  (equal (subinterval x y)
         (subinterval-sk x y))
  :use (subinterval-becomes-subinterval-sk-lemma0
        subinterval-becomes-subinterval-sk-lemma1)

  :prep-lemmas
  ((defrule subinterval-becomes-subinterval-sk-lemma0
     (implies (subinterval x y)
              (subinterval-sk x y))
     :rule-classes nil
     :enable subinterval-sk)

   (defrule subinterval-becomes-subinterval-sk-lemma1
     (implies (subinterval-sk x y)
              (subinterval x y))
     :rule-classes nil
     :enable subinterval
     :use ((:instance subinterval-sk-necc
                      (r (consistentp-witness
                           (lower x)
                           (upper-min (upper x)
                                      (bound-complement (lower y))))))
           (:instance subinterval-sk-necc
                      (r (consistentp-witness
                           (lower-max (lower x)
                                      (bound-complement (upper y)))
                           (upper x))))))))

(defrule subinterval-sk-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (subinterval-sk x0 y)
                  (subinterval-sk x1 y)))
  :rule-classes :congruence
  :use ((:instance subinterval-becomes-subinterval-sk
                   (x x0))
        (:instance subinterval-becomes-subinterval-sk
                   (x x1))))

(defrule subinterval-sk-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (subinterval-sk x y0)
                  (subinterval-sk x y1)))
  :rule-classes :congruence
  :use ((:instance subinterval-becomes-subinterval-sk
                   (y y0))
        (:instance subinterval-becomes-subinterval-sk
                   (y y1))))

(defruled subinterval-sk-becomes-subinterval
  (equal (subinterval-sk x y)
         (subinterval x y))
  :by subinterval-becomes-subinterval-sk)

(theory-invariant
  (incompatible! (:rewrite subinterval-becomes-subinterval-sk)
                 (:rewrite subinterval-sk-becomes-subinterval)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled pick-a-point
  (equal (subinterval x y)
         (let ((arbitrary-r (subinterval-sk-witness x y)))
           (implies (in arbitrary-r x)
                    (in arbitrary-r y))))
  :parents (subinterval)
  :short "Pick-a-point reasoning for @(tsee subinterval)."
  :long
  (xdoc::topstring-p
   "One interval is a subinterval of another
    exactly when every rational in the first is in the second.
    Enable this rule to prove a subinterval relation that way.
    The rule @('pick-a-point-polar') does so
    only for a term that is a conclusion of the goal.")
  :enable (subinterval-becomes-subinterval-sk
           subinterval-sk))

(defruled pick-a-point-polar
  (implies (syntaxp (acl2::want-to-weaken (subinterval x y)))
           (equal (subinterval x y)
                  (let ((arbitrary-r (subinterval-sk-witness x y)))
                    (implies (in arbitrary-r x)
                             (in arbitrary-r y)))))
  :by pick-a-point)
