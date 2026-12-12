; Copyright (C) 2025-2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)
;
; Some rules in this book are "ported" from std/osets/top.lisp

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "TSET")

(include-book "std/util/define" :dir :system)
(include-book "std/util/define-sk" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "std/osets/defs" :dir :system)
(include-book "kestrel/utilities/polarity" :dir :system)

(include-book "internal/subset-defs")
(include-book "set-defs")
(include-book "to-oset-defs")
(include-book "in-defs")
(include-book "cardinality-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "std/osets/top" :dir :system))

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(local (include-book "internal/tree"))
(local (include-book "internal/subset"))
(local (include-book "internal/antisymmetry"))
(local (include-book "set"))
(local (include-book "to-oset"))
(local (include-book "in"))
(local (include-book "cardinality"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc subset
  :parents (tset)
  :short "Check if one set is a subset of the other."
  :long
  (xdoc::topstring
    (xdoc::p
      "Time complexity: @($O(m\\log(n/m))$) (where @($m < n$)).")
    (xdoc::section
      "General form"
      (xdoc::codeblock
        "(subset x y :test test)")
      (xdoc::desc
        "@(':test') &mdash; optional"
        (xdoc::p
          "One of: @('equal'), @('='), @('eq'), or @('eql'). If no value is
           provided, the default is @('equal'). Specifying an alternative test
           allows for a more performant implementation, at the cost of a
           stronger guard. The guard asserts that the set consists of elements
           suitable for comparison with the specified equality variant.")))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro subset (x y &key (test 'equal))
  (declare (xargs :guard (member-eq test '(equal = eq eql))))
  (case test
    (equal `(subset$inline ,x ,y))
    (=     `(subset-=      ,x ,y))
    (eq    `(subset-eq     ,x ,y))
    (eql   `(subset-eql    ,x ,y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define subset$inline
  ((x setp)
   (y setp))
  :returns (yes/no booleanp :rule-classes :type-prescription)
  (mbe :logic (tree-subset-p (fix x) (fix y))
       :exec (fast-tree-subset-p x y))
  :guard-hints (("Goal" :in-theory (enable* break-abstraction)))

  ///
  (add-macro-fn subset subset$inline))

;;;;;;;;;;;;;;;;;;;;

(defrule subset-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (subset x0 y)
                  (subset x1 y)))
  :rule-classes :congruence
  :enable subset)

(defrule subset-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (subset x y0)
                  (subset x y1)))
  :rule-classes :congruence
  :enable subset)

(defrule subset-when-emptyp-of-arg1
  (implies (emptyp x)
           (subset x y))
  :enable (subset
           emptyp
           empty))

(defrule subset-when-emptyp-of-arg2
  (implies (emptyp y)
           (equal (subset x y)
                  (emptyp x)))
  :enable (subset
           emptyp))

;; TODO: disable by default?
(defrule in-when-in-and-subset
  (implies (and (in a x)
                (subset x y))
           (in a y))
  :enable (subset
           in))

;; TODO: disable by default?
(defrule in-when-subset-and-in
  (implies (and (subset x y)
                (in a x))
           (in a y))
  :by in-when-in-and-subset)

;;;;;;;;;;;;;;;;;;;;

(defrule subset-reflexivity
  (subset x x)
  :enable subset)

(defruled subset-antisymmetry
  (implies (and (subset x y)
                (subset y x))
           (equal (fix x) (fix y)))
  :use (:instance tree-subset-p-antisymmetry
                  (x (fix x))
                  (y (fix y)))
  :enable (subset
           fix
           setp
           empty))

(defruled subset-antisymmetry-equiv
  (implies (and (subset x y)
                (subset y x))
           (equiv x y))
  :use subset-antisymmetry
  :enable equiv)

(defrule subset-antisymmetry-equiv-forward-chaining
  (implies (and (subset x y)
                (subset y x))
           (equiv x y))
  :rule-classes ((:forward-chaining :trigger-terms ((and (subset x y)
                                                         (subset y x)))))
  :by subset-antisymmetry-equiv)

(defrule subset-transitivity
  (implies (and (subset x y)
                (subset y z))
           (subset x z))
  :enable subset)

;;;;;;;;;;;;;;;;;;;;

;; TODO: version for min and max? Can be after pick-a-point
(defruled subset-when-not-in-of-head
  (implies (and (not (emptyp x))
                (not (in (head x) y)))
           (not (subset x y)))
  :enable (subset
           in
           head
           emptyp))

(defrule subset-when-not-in-of-head-cheap
  (implies (and (not (in (head x) y))
                (not (emptyp x)))
           (not (subset x y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 nil)))
  :by subset-when-not-in-of-head)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection double-containment
  :parents (tset)
  :short "Prove set equalities via @(see subset) antisymmetry."
  :long
  (xdoc::topstring
    (xdoc::p
      "This mirrors the @(see set::std/osets) rule, @(see
       set::double-containment). Here, we disable it by default."))

  (defruled equal-becomes-subset-when-setp
    (implies (and (setp x)
                  (setp y))
             (equal (equal x y)
                    (and (subset x y)
                         (subset y x))))
    :use subset-antisymmetry)

  (defruled double-containment
    (implies (and (setp x)
                  (setp y))
             (equal (equal x y)
                    (and (subset x y)
                         (subset y x))))
    :rule-classes ((:rewrite :backchain-limit-lst (1 1)))
    :by equal-becomes-subset-when-setp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk subset-sk (x y)
  :parents (subset)
  (forall (elem)
    (non-exec
      (implies (in elem x)
               (in elem y)))))

;;;;;;;;;;;;;;;;;;;;

(defruled subset-sk-becomes-tree-subset-p-sk
  (equal (subset-sk x y)
         (tree-subset-p-sk (fix x) (fix y)))
  :use (subset-sk-becomes-tree-subset-p-sk-lemma0
        subset-sk-becomes-tree-subset-p-sk-lemma1)

  :prep-lemmas
  ((defruled subset-sk-becomes-tree-subset-p-sk-lemma0
     (implies (subset-sk x y)
              (tree-subset-p-sk (fix x) (fix y)))
     :use (:instance subset-sk-necc
                     (elem (tree-subset-p-sk-witness (fix x) (fix y))))
     :enable (tree-subset-p-sk
              in))

   (defruled subset-sk-becomes-tree-subset-p-sk-lemma1
     (implies (tree-subset-p-sk (fix x) (fix y))
              (subset-sk x y))
     :enable (subset-sk
              tree-subset-p-sk-becomes-tree-subset-p
              in))))

(defruled subset-becomes-subset-sk
  (equal (subset x y)
         (subset-sk x y))
  :enable (subset
           subset-sk-becomes-tree-subset-p-sk
           tree-subset-p-sk-becomes-tree-subset-p))

(defruled subset-sk-becomes-subset
  (equal (subset-sk x y)
         (subset x y))
  :by subset-becomes-subset-sk)

(defrule subset-sk-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (subset-sk x0 y)
                  (subset-sk x1 y)))
  :rule-classes :congruence
  :enable subset-sk-becomes-subset)

(defrule subset-sk-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (subset-sk x y0)
                  (subset-sk x y1)))
  :rule-classes :congruence
  :enable subset-sk-becomes-subset)

(defruled pick-a-point
  (equal (subset x y)
         (let ((arbitrary-elem (subset-sk-witness x y)))
           (implies (in arbitrary-elem x)
                    (in arbitrary-elem y))))
  :parents (subset)
  :short "Pick-a-point reasoning for @(tsee subset)."
  :long
  (xdoc::topstring-p
   "One set is a subset of another
    exactly when every element of the first is in the second.
    Enable this rule to prove a subset relation that way.
    The rule @('pick-a-point-polar') does so
    only for a term that is a conclusion of the goal.")
  :enable (subset-becomes-subset-sk
           subset-sk))

(defruled pick-a-point-polar
  (implies (syntaxp (acl2::want-to-weaken (subset x y)))
           (equal (subset x y)
                  (let ((arbitrary-elem (subset-sk-witness x y)))
                    (implies (in arbitrary-elem x)
                             (in arbitrary-elem y)))))
  :by pick-a-point)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule oset-subset-of-to-oset
  (equal (set::subset (to-oset x) (to-oset y))
         (subset x y))
  :use (lemma0 lemma1)

  :prep-lemmas
  ((defruled lemma0
     (implies (subset x y)
              (set::subset (to-oset x) (to-oset y)))
     :enable set::pick-a-point-subset-strategy)

   (defruled lemma1
     (implies (set::subset (to-oset x) (to-oset y))
              (subset x y))
     :enable (pick-a-point
              to-oset-theory
              set::subset-in)
     :disable from-oset-theory)))

(add-to-ruleset from-oset-theory '(oset-subset-of-to-oset))

(defruled subset-becomes-oset-subset
  (equal (subset x y)
         (set::subset (to-oset x) (to-oset y))))

(add-to-ruleset to-oset-theory '(subset-becomes-oset-subset))

;;;;;;;;;;;;;;;;;;;;

(defrule cardinality-when-subset-linear
  (implies (subset x y)
           (<= (cardinality x) (cardinality y)))
  :rule-classes :linear
  :enable to-oset-theory
  :disable from-oset-theory)

(defrule cardinality-when-proper-subset-linear
  (implies (and (subset x y)
                (not (subset y x)))
           (< (cardinality x) (cardinality y)))
  :rule-classes :linear
  :enable to-oset-theory
  :disable from-oset-theory)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define subset-=
  ((x acl2-number-setp)
   (y acl2-number-setp))
  (mbe :logic (subset x y)
       :exec (acl2-number-fast-tree-subset-p x y))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            set-all-acl2-numberp
                                            subset))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define subset-eq
  ((x symbol-setp)
   (y symbol-setp))
  (mbe :logic (subset x y)
       :exec (symbol-fast-tree-subset-p x y))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            set-all-symbolp
                                            subset))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define subset-eql
  ((x eqlable-setp)
   (y eqlable-setp))
  (mbe :logic (subset x y)
       :exec (eqlable-fast-tree-subset-p x y))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            set-all-eqlablep
                                            subset))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defthy subset-extra-rules
  '(subset-when-not-in-of-head))
