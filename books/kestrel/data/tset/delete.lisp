; Copyright (C) 2025 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)
;
; Some rules in this book are "ported" from std/osets/top.lisp

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "TSET")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "kestrel/utilities/arith-fix-and-equiv-defs" :dir :system)

(include-book "internal/join-defs")
(include-book "internal/delete-defs")
(include-book "set-defs")
(include-book "cardinality-defs")
(include-book "in-defs")
(include-book "subset-defs")
(include-book "insert-defs")
(include-book "to-oset-defs")
(include-book "min-max-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "std/osets/top" :dir :system))
(local (include-book "kestrel/data/utilities/oset" :dir :system))

(local (include-book "kestrel/alists-light/assoc-equal" :dir :system))
(local (include-book "kestrel/alists-light/symbol-alistp" :dir :system))

(local (include-book "kestrel/lists-light/remove-equal" :dir :system))

(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/utilities/equal-of-booleans" :dir :system))

(local (include-book "std/system/partition-rest-and-keyword-args" :dir :system))

(local (include-book "internal/tree"))
(local (include-book "internal/join"))
(local (include-book "internal/delete"))
(local (include-book "internal/count"))
(local (include-book "internal/in"))
(local (include-book "internal/in-order"))
(local (include-book "set"))
(local (include-book "to-oset"))
(local (include-book "cardinality"))
(local (include-book "in"))
(local (include-book "subset"))
(local (include-book "extensionality"))
(local (include-book "insert"))
(local (include-book "min-max"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (disable acl2::equal-of-booleans-cheap)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc delete
  :parents (tset)
  :short "Remove a value (or multiple values) from a @(see tset)."
  :long
  (xdoc::topstring
    (xdoc::p
      "Time complexity: @($O(\\log(n))$) (for a single delete).")
    (xdoc::section
      "General form"
      (xdoc::codeblock
        "(delete x-0 x-1 ... x-n set :test test)")
      (xdoc::desc
        "@(':test') &mdash; optional"
        (xdoc::p
          "One of: @('equal'), @('='), @('eq'), or @('eql'). If no value is
           provided, the default is @('equal'). Specifying an alternative test
           allows for a more performant implementation, at the cost of a
           stronger guard. The guard asserts that the set consists of elements
           suitable for comparison with the specified equality variant.")))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define delete-macro-loop
  (delete
   (list true-listp))
  :guard (and (consp list)
              (consp (rest list))
              (member-eq delete
                         '(delete$inline delete-= delete-eq delete-eql)))
  (if (acl2::endp (rest (rest list)))
      (list delete
            (first list)
            (second list))
    (list delete
          (first list)
          (delete-macro-loop delete (rest list))))
  :hints (("Goal" :in-theory (enable acl2-count))))

(define delete-macro-fn
  ((list true-listp))
  (mv-let (erp rest alist)
          (partition-rest-and-keyword-args list '(:test))
    (cond (erp
           (er hard? 'delete "Arguments are ill-formed: ~x0" list))
          ((or (not (consp rest))
               (not (consp (rest rest))))
           (er hard? 'delete "Too few arguments: ~x0" list))
          (t (let ((test? (assoc-eq :test alist)))
               (if test?
                   (let ((test (cdr test?)))
                     (case test
                       (equal (delete-macro-loop 'delete$inline rest))
                       (= (delete-macro-loop 'delete-= rest))
                       (eq (delete-macro-loop 'delete-eq rest))
                       (eql (delete-macro-loop 'delete-eql rest))
                       (otherwise
                        (er hard? 'delete
                            "Keyword argument :test should have one of the ~
                             following values: equal, =, eq, or eql.~%~
                             Instead, it has value: ~x0" test))))
                 (delete-macro-loop 'delete$inline rest))))))
  :guard-hints (("Goal" :in-theory (enable acl2::alistp-when-symbol-alistp))))

(defmacro delete (&rest forms)
  (declare (xargs :guard t))
  (delete-macro-fn forms))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define delete$inline
  (x
   (set setp))
  :returns (set$ setp
                 :hints (("Goal" :in-theory (enable setp
                                                    fix
                                                    empty))))
  (tree-delete x (fix set))
  :guard-hints (("Goal" :in-theory (enable* break-abstraction)))

  ///
  (add-macro-fn delete delete$inline t))

;;;;;;;;;;;;;;;;;;;;

(defruled delete-type-prescription
  (or (consp (delete x set))
      (equal (delete x set) nil))
  :rule-classes :type-prescription
  :enable delete)

(add-to-ruleset break-abstraction '(delete-type-prescription))

(defrule delete-when-equiv-congruence
  (implies (equiv set0 set1)
           (equal (delete x set0)
                  (delete x set1)))
  :rule-classes :congruence
  :enable delete)

(defrule in-of-delete
  (equal (in x (delete y set))
         (and (not (equal x y))
              (in x set)))
  :enable (in
           delete
           fix
           setp
           empty))

(defrule delete-commutative
  (equal (delete y x set)
         (delete x y set))
  :enable extensionality)

(defrule delete-contraction
  (equal (delete x x set)
         (delete x set))
  :enable extensionality)

(defruled delete-when-not-in
  (implies (not (in x set))
           (equal (delete x set)
                  (fix set)))
  :enable extensionality
  :disable fix-when-setp)

(defrule delete-when-not-in-cheap
  (implies (not (in x set))
           (equal (delete x set)
                  (fix set)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by delete-when-not-in)

(defruled delete-when-emptyp
  (implies (emptyp set)
           (equal (delete x set)
                  (empty)))
  :enable delete-when-not-in)

(defrule delete-when-emptyp-cheap
  (implies (emptyp set)
           (equal (delete x set)
                  (empty)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by delete-when-emptyp)

(defrule delete-of-arg1-and-empty
  (equal (delete x (empty))
         (empty))
  :enable delete-when-emptyp)

(defrule equal-of-delete-and-arg2
  (equal (equal (delete x set) set)
         (and (setp set)
              (not (in x set)))))

;; TODO: add to expensive-rules
(defruled delete-of-insert
  (equal (delete x (insert y set))
         (if (equal x y)
             (delete x set)
           (insert y (delete x set))))
  :enable extensionality)

(defrule delete-of-insert-same
  (equal (delete x (insert x set))
         (delete x set))
  :enable delete-of-insert)

(defruled delete-of-insert-when-not-equal
  (implies (not (equal x y))
           (equal (delete x (insert y set))
                  (insert y (delete x set))))
  :by delete-of-insert)

(defrule delete-of-insert-when-not-equal-cheap
  (implies (not (equal x y))
           (equal (delete x (insert y set))
                  (insert y (delete x set))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by delete-of-insert-when-not-equal)

(defrule insert-of-delete-same
  (equal (insert x (delete x set))
         (insert x set))
  :enable extensionality)

;;;;;;;;;;;;;;;;;;;;

(defruled cardinality-of-delete
  (equal (cardinality (delete x set))
         (if (in x set)
             (- (cardinality set) 1)
           (cardinality set)))
  :enable (cardinality
           delete
           in
           fix
           setp
           empty))

(defrule cardinality-of-delete-when-in
  (implies (in x set)
           (equal (cardinality (delete x set))
                  (- (cardinality set) 1)))
  :use cardinality-of-delete)

(defrule cardinality-of-delete-when-in-linear
  (implies (in x set)
           (< (cardinality (delete x set))
              (cardinality set)))
  :rule-classes :linear)

(defrule cardinality-of-delete-when-not-in
  (implies (not (in x set))
           (equal (cardinality (delete x set))
                  (cardinality set)))
  :use cardinality-of-delete)

(defrule cardinality-of-delete-lower-bound-linear
  (<= (cardinality set)
      (+ 1 (cardinality (delete x set))))
  :rule-classes :linear
  :use cardinality-of-delete)

(defrule cardinality-of-delete-upper-bound-linear
  (<= (cardinality (delete x set))
      (cardinality set))
  :rule-classes :linear
  :use cardinality-of-delete)

;;;;;;;;;;;;;;;;;;;;

(defrule subset-of-delete
  (implies (subset set y)
           (subset (delete x set) y))
  :enable pick-a-point-polar)

(defrule subset-of-arg1-and-delete
  (equal (subset set (delete x set))
         (not (in x set)))
  :disable (in-when-subset-and-in
            in-when-in-and-subset)
  :use (:instance in-when-subset-and-in
                  (a x)
                  (x set)
                  (y (delete x set))))

(defrule monotonicity-of-delete
  (implies (subset set0 set1)
           (subset (delete x set0)
                   (delete x set1)))
  :enable pick-a-point)

;;;;;;;;;;;;;;;;;;;;

(defrule to-oset-of-delete
  (equal (to-oset (delete x set))
         (set::delete x (to-oset set)))
  :enable (to-oset
           delete
           fix
           setp
           empty))

(add-to-ruleset to-oset-theory '(to-oset-of-delete))

(defrule tail-of-to-oset
  (equal (set::tail (to-oset set))
         (set::delete (min set) (to-oset set)))
  :enable data::delete-when-equal-of-head)

(add-to-ruleset from-oset-theory '(tail-of-to-oset))

(defrule from-oset-of-oset-delete
  (equal (from-oset (set::delete x oset))
         (delete x (from-oset oset)))
  :enable extensionality)

(add-to-ruleset from-oset-theory '(from-oset-of-oset-delete))

(defruled delete-becomes-oset-delete
  (equal (delete x set)
         (from-oset (set::delete x (to-oset set)))))

(add-to-ruleset to-oset-theory '(delete-becomes-oset-delete))

(defruled oset-delete-becomes-delete
  (equal (set::delete x oset)
         (to-oset (delete x (from-oset oset))))
  :enable set::expensive-rules)

(add-to-ruleset from-oset-theory '(oset-delete-becomes-delete))

;;;;;;;;;;;;;;;;;;;;

(defruled oset-emptyp-of-oset-delete
  (equal (set::emptyp (set::delete x oset))
         (or (set::emptyp oset)
             (equal oset (set::insert x nil))))
  :use oset-emptyp-of-oset-delete-lemma1
  :prep-lemmas
  ((defrule oset-emptyp-of-oset-delete-lemma1
     (implies (and (not (set::emptyp oset))
                   (set::emptyp (set::delete x oset)))
              (equal oset (set::insert x nil)))
     :rule-classes nil
     :enable set::expensive-rules
     :prep-lemmas
     ((defrule oset-emptyp-of-oset-delete-lemma0
        (implies (and (set::emptyp (set::delete x oset))
                      (not (equal x y)))
                 (not (set::in y oset)))
        :use ((:instance set::delete-in
                         (acl2::a y)
                         (acl2::b x)
                         (acl2::x oset)))
        :enable set::expensive-rules
        :disable set::delete-in)))))

;; TODO: is this fine to enable by default?
(defrule emptyp-of-delete
  (equal (emptyp (delete x set))
         (or (emptyp set)
             (equal set (insert x (empty)))))
  :enable (to-oset-theory
           oset-emptyp-of-oset-delete)
  :disable from-oset-theory)

;;;;;;;;;;;;;;;;;;;;

(defrule from-list-of-remove-equal
  (equal (from-list (remove-equal x list))
         (delete x (from-list list)))
  :enable extensionality)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define delete-=
  ((x acl2-numberp)
   (set acl2-number-setp))
  (mbe :logic (delete x set)
       :exec (acl2-number-tree-delete x set))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            delete
                                            set-all-acl2-numberp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define delete-eq
  ((x symbolp)
   (set symbol-setp))
  (mbe :logic (delete x set)
       :exec (symbol-tree-delete x set))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            delete
                                            set-all-symbolp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define delete-eql
  ((x eqlablep)
   (set eqlable-setp))
  (mbe :logic (delete x set)
       :exec (eqlable-tree-delete x set))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            delete
                                            set-all-eqlablep))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define tail
  ((set setp))
  :parents (delete)
  :short "Remove the @(see head) from a nonempty @(see tset)."
  :long
  (xdoc::topstring
   (xdoc::p
     "This is slightly faster than calling @(tsee delete) on the head.")
   (xdoc::p
     "Note: it is <emph>not</emph> recommended to iterate over a @(see tset)
      using @(tsee tail) (unless you need to maintain a set of the remaining
      elements)."))
  :guard (not (emptyp set))
  (mbe :logic (delete (head set) set)
       :exec (tree-join (tree->left set)
                        (tree->right set)))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            delete
                                            head
                                            tree-delete
                                            tree-join-at))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defthy delete-extra-rules
  '(delete-when-not-in
    delete-when-emptyp
    delete-of-insert-when-not-equal
    ))
