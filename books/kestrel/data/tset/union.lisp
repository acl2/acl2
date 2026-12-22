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
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "std/osets/defs" :dir :system)
(include-book "kestrel/data/utilities/total-order/min-defs" :dir :system)
(include-book "kestrel/data/utilities/total-order/max-defs" :dir :system)

(include-book "internal/tree-defs")
(include-book "internal/union-defs")
(include-book "set-defs")
(include-book "to-oset-defs")
(include-book "in-defs")
(include-book "min-max-defs")
(include-book "subset-defs")
(include-book "insert-defs")
(include-book "delete-defs")
(include-book "generic-typed-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "std/osets/top" :dir :system))

(local (include-book "kestrel/alists-light/assoc-equal" :dir :system))
(local (include-book "kestrel/alists-light/symbol-alistp" :dir :system))

(local (include-book "kestrel/data/utilities/total-order/total-order" :dir :system))
(local (include-book "kestrel/data/utilities/total-order/min" :dir :system))
(local (include-book "kestrel/data/utilities/total-order/max" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/utilities/equal-of-booleans" :dir :system))

(local (include-book "std/system/partition-rest-and-keyword-args" :dir :system))

(local (include-book "internal/tree"))
(local (include-book "internal/union"))
(local (include-book "internal/in-order"))
(local (include-book "set"))
(local (include-book "to-oset"))
(local (include-book "cardinality"))
(local (include-book "in"))
(local (include-book "min-max"))
(local (include-book "insert"))
(local (include-book "delete"))
(local (include-book "subset"))
(local (include-book "extensionality"))
(local (include-book "generic-typed"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (disable acl2::equal-of-booleans-cheap)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc union
  :parents (tset)
  :short "An @($n$)-ary set union on @(see tset)s."
  :long
  (xdoc::topstring
    (xdoc::p
      "Time complexity: @($O(m\\log(n/m))$) (for binary union, where
       @($m < n$)).")
    (xdoc::section
      "General form"
      (xdoc::codeblock
        "(union set-0 set-1 ... set-n :test test)")
      (xdoc::desc
        "@(':test') &mdash; optional"
        (xdoc::p
          "One of: @('equal'), @('='), @('eq'), or @('eql'). If no value is
           provided, the default is @('equal'). Specifying an alternative test
           allows for a more performant implementation, at the cost of a
           stronger guard. The guard asserts that the set consists of elements
           suitable for comparison with the specified equality variant.")))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define union-macro-loop
  (union
   (list true-listp))
  :guard (and (consp list)
              (consp (rest list))
              (member-eq union
                         '(union$inline union-= union-eq union-eql)))
  (if (acl2::endp (rest (rest list)))
      (list union
            (first list)
            (second list))
    (list union
          (first list)
          (union-macro-loop union (rest list))))
  :hints (("Goal" :in-theory (enable acl2-count))))

(define union-macro-fn
  ((list true-listp))
  (mv-let (erp rest alist)
          (partition-rest-and-keyword-args list '(:test))
    (cond (erp
           (er hard? 'union "Arguments are ill-formed: ~x0" list))
          ((or (not (consp rest))
               (not (consp (rest rest))))
           (er hard? 'union "Too few arguments: ~x0" list))
          (t (let ((test? (assoc-eq :test alist)))
               (if test?
                   (let ((test (cdr test?)))
                     (case test
                       (equal (union-macro-loop 'union$inline rest))
                       (=     (union-macro-loop 'union-=      rest))
                       (eq    (union-macro-loop 'union-eq     rest))
                       (eql   (union-macro-loop 'union-eql    rest))
                       (otherwise
                        (er hard? 'union
                            "Keyword argument :test should have one of the ~
                             following values: equal, =, eq, or eql.~%~
                             Instead, it has value: ~x0" test))))
                 (union-macro-loop 'union$inline rest))))))
  :guard-hints (("Goal" :in-theory (enable acl2::alistp-when-symbol-alistp))))

(defmacro union (&rest forms)
  (declare (xargs :guard t))
  (union-macro-fn forms))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define union$inline
  ((x setp)
   (y setp))
  :returns (set setp
                :hints (("Goal" :in-theory (enable setp
                                                   fix
                                                   empty))))
  (tree-union (fix x) (fix y))
  :guard-hints (("Goal" :in-theory (enable setp))))

(add-macro-fn union union$inline t)

;;;;;;;;;;;;;;;;;;;;

(defruled union-type-prescription
  (or (consp (union x y))
      (equal (union x y) nil))
  :rule-classes :type-prescription
  :enable union)

(add-to-ruleset break-abstraction '(union-type-prescription))

(defrule union-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (union x0 y)
                  (union x1 y)))
  :rule-classes :congruence
  :enable union)

(defrule union-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (union x y0)
                  (union x y1)))
  :rule-classes :congruence
  :enable union)

;;;;;;;;;;;;;;;;;;;;

(defrule emptyp-of-union
  (equal (emptyp (union x y))
         (and (emptyp x)
              (emptyp y)))
  :enable (union
           emptyp
           fix
           setp
           empty))

(defrule in-of-union
  (equal (in a (union x y))
         (or (in a x)
             (in a y)))
  :enable (union
           in
           fix
           setp
           empty))

;;;;;;;;;;;;;;;;;;;;

(defrule subset-of-arg1-and-union0
  (implies (subset z x)
           (subset z (union x y)))
  :enable pick-a-point-polar)

(defrule subset-of-arg1-and-union1
  (implies (subset z x)
           (subset z (union y x)))
  :enable pick-a-point-polar)

(defrule subset-of-union
  (equal (subset (union x y) z)
         (and (subset x z)
              (subset y z)))
  :enable (acl2::equal-of-booleans-cheap
           pick-a-point-polar))

(defrule monotonicity-of-union
  (implies (and (subset x0 x1)
                (subset y0 y1))
           (subset (union x0 y0)
                   (union x1 y1)))
  :enable pick-a-point)

;;;;;;;;;;;;;;;;;;;;

(defrule associativity-of-union
  (equal (union (union x y) z)
         (union x y z))
  :enable extensionality)

(defrule commutativity-of-union
  (equal (union y x)
         (union x y))
  :enable extensionality)

(defrule commutativity-2-of-union
  (equal (union y x z)
         (union x y z))
  :enable extensionality)

(defrule idempotence-of-union
  (equal (union x x)
         (fix x))
  :enable extensionality)

(defrule union-contraction
  (equal (union x x y)
         (union x y))
  :enable extensionality)

;;;;;;;;;;;;;;;;;;;;

(defruled union-when-emptyp-of-arg1
  (implies (emptyp x)
           (equal (union x y)
                  (fix y)))
  :enable extensionality)

(defrule union-when-emptyp-of-arg1-cheap
  (implies (emptyp x)
           (equal (union x y)
                  (fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-when-emptyp-of-arg1)

(defrule union-of-empty
  (equal (union (empty) y)
         (fix y))
  :enable union-when-emptyp-of-arg1)

(defruled union-when-emptyp-of-arg2
  (implies (emptyp y)
           (equal (union x y)
                  (fix x)))
  :enable extensionality)

(defrule union-when-emptyp-of-arg2-cheap
  (implies (emptyp y)
           (equal (union x y)
                  (fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-when-emptyp-of-arg2)

(defrule union-of-arg1-and-empty
  (equal (union x (empty))
         (fix x))
  :enable union-when-emptyp-of-arg2)

(defrule union-of-insert
  (equal (union (insert a x) y)
         (insert a (union x y)))
  :enable extensionality)

(defrule union-of-arg1-and-insert
  (equal (union x (insert a y))
         (insert a (union x y)))
  :enable extensionality)

(defruled union-of-delete
  (equal (union (delete a x) y)
         (if (in a y)
             (union x y)
           (delete a (union x y))))
  :enable extensionality)

(defruled union-of-delete-when-in-arg2
  (implies (in a y)
           (equal (union (delete a x) y)
                  (union x y)))
  :by union-of-delete)

(defrule union-of-delete-when-in-arg2-cheap
  (implies (in a y)
           (equal (union (delete a x) y)
                  (union x y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-of-delete-when-in-arg2)

(defruled union-of-delete-when-not-in-arg2
  (implies (not (in a y))
           (equal (union (delete a x) y)
                  (delete a (union x y))))
  :by union-of-delete)

(defrule union-of-delete-when-not-in-arg2-cheap
  (implies (not (in a y))
           (equal (union (delete a x) y)
                  (delete a (union x y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-of-delete-when-not-in-arg2)

(defruled union-of-arg1-and-delete
  (equal (union x (delete a y))
         (if (in a x)
             (union x y)
           (delete a (union x y))))
  :enable extensionality)

(defruled union-of-arg1-and-delete-when-in-arg1
  (implies (in a x)
           (equal (union x (delete a y))
                  (union x y)))
  :by union-of-arg1-and-delete)

(defruled union-of-arg1-and-delete-when-in-arg1-cheap
  (implies (in a x)
           (equal (union x (delete a y))
                  (union x y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-of-arg1-and-delete-when-in-arg1)

(defruled union-of-arg1-and-delete-when-not-in-arg1
  (implies (not (in a x))
           (equal (union x (delete a y))
                  (delete a (union x y))))
  :by union-of-arg1-and-delete)

(defrule union-of-arg1-and-delete-when-not-in-arg1-cheap
  (implies (not (in a x))
           (equal (union x (delete a y))
                  (delete a (union x y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-of-arg1-and-delete-when-not-in-arg1)

(defruled union-when-subset-arg1-arg2
  (implies (subset x y)
           (equal (union x y)
                  (fix y)))
  :enable extensionality)

(defrule union-when-subset-arg1-arg2-cheap
  (implies (subset x y)
           (equal (union x y)
                  (fix y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-when-subset-arg1-arg2)

(defruled union-when-subset-arg2-arg1
  (implies (subset y x)
           (equal (union x y)
                  (fix x)))
  :enable extensionality)

(defrule union-when-subset-arg2-arg1-cheap
  (implies (subset y x)
           (equal (union x y)
                  (fix x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by union-when-subset-arg2-arg1)

;;;;;;;;;;;;;;;;;;;;

(defrule min-of-union
  (equal (min (union x y))
         (cond ((emptyp x) (min y))
               ((emptyp y) (min x))
               (t (min-<< (min x) (min y)))))
  ;; TODO: improve proof
  :use ((:instance <<-of-arg1-and-min-when-in
                   (x (not-<<-all-l-sk-witness (union x y) (min x)))
                   (set x))
        (:instance <<-of-arg1-and-min-when-in
                   (x (not-<<-all-l-sk-witness (union x y) (min x)))
                   (set y))
        (:instance <<-of-arg1-and-min-when-in
                   (x (not-<<-all-l-sk-witness (union x y) (min y)))
                   (set x))
        (:instance <<-of-arg1-and-min-when-in
                   (x (not-<<-all-l-sk-witness (union x y) (min y)))
                   (set y)))
  :enable (equal-of-min-becomes-sk
           not-<<-all-l-sk
           min-<<
           data::<<-rules)
  :disable <<-of-arg1-and-min-when-in)

(defrule max-of-union
  (equal (max (union x y))
         (cond ((emptyp x) (max y))
               ((emptyp y) (max x))
               (t (max-<< (max x) (max y)))))
  ;; TODO: improve proof
  :use ((:instance <<-of-max-when-in
                   (x (not-<<-all-r-sk-witness (max x) (union x y)))
                   (set x))
        (:instance <<-of-max-when-in
                   (x (not-<<-all-r-sk-witness (max x) (union x y)))
                   (set y))
        (:instance <<-of-max-when-in
                   (x (not-<<-all-r-sk-witness (max y) (union x y)))
                   (set x))
        (:instance <<-of-max-when-in
                   (x (not-<<-all-r-sk-witness (max y) (union x y)))
                   (set y)))
  :enable (equal-of-max-becomes-sk
           not-<<-all-r-sk
           max-<<
           data::<<-rules)
  :disable (<<-of-max-when-in
            <<-of-arg1-and-max-when-in))

;;;;;;;;;;;;;;;;;;;;

(defrule set-all-genericp-of-union
  (equal (set-all-genericp (union x y))
         (and (set-all-genericp x)
              (set-all-genericp y)))
  :enable (acl2::equal-of-booleans-cheap
           set-all-genericp-pick-a-point-polar))

(defrule set-all-acl2-numberp-of-union
  (equal (set-all-acl2-numberp (union x y))
         (and (set-all-acl2-numberp x)
              (set-all-acl2-numberp y)))
  :use (:functional-instance set-all-genericp-of-union
                             (genericp acl2-numberp)
                             (set-all-genericp set-all-acl2-numberp))
  :enable set-all-acl2-numberp-alt-definition)

(defrule set-all-symbolp-of-union
  (equal (set-all-symbolp (union x y))
         (and (set-all-symbolp x)
              (set-all-symbolp y)))
  :use (:functional-instance set-all-genericp-of-union
                             (genericp symbolp)
                             (set-all-genericp set-all-symbolp))
  :enable set-all-symbolp-alt-definition)

(defrule set-all-eqlablep-of-union
  (equal (set-all-eqlablep (union x y))
         (and (set-all-eqlablep x)
              (set-all-eqlablep y)))
  :use (:functional-instance set-all-genericp-of-union
                             (genericp eqlablep)
                             (set-all-genericp set-all-eqlablep))
  :enable set-all-eqlablep-alt-definition)

;;;;;;;;;;;;;;;;;;;;

(defrule to-oset-of-union
  (equal (to-oset (union x y))
         (set::union (to-oset x)
                     (to-oset y)))
  :enable (to-oset
           union
           fix
           setp
           empty))

(add-to-ruleset to-oset-theory '(to-oset-of-union))

(defrule from-oset-of-oset-union
  (equal (from-oset (set::union x y))
         (union (from-oset x)
                (from-oset y)))
  :enable extensionality)

(add-to-ruleset from-oset-theory '(from-oset-of-oset-union))

(defruled union-becomes-oset-union
  (equal (union x y)
         (from-oset (set::union (to-oset x)
                                (to-oset y)))))

(add-to-ruleset to-oset-theory '(union-becomes-oset-union))

(defruled oset-union-becomes-union
  (equal (set::union x y)
         (to-oset (union (from-oset x)
                         (from-oset y))))
  :enable set::expensive-rules)

(add-to-ruleset from-oset-theory '(oset-union-becomes-union))

(defrule insert-all-of-to-oset
  (equal (insert-all (to-oset x) y)
         (union x y))
  :enable extensionality
  :prep-lemmas
  ((defrule lemma
     (iff (member-equal a (to-oset x))
          (in a x))
     :use (:instance oset-in-of-to-oset
                     (x a)
                     (set x))
     :enable set::in-to-member
     :disable oset-in-of-to-oset)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define union-=
  ((x acl2-number-setp)
   (y acl2-number-setp))
  (mbe :logic (union x y)
       :exec (acl2-number-tree-union x y))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            set-all-acl2-numberp
                                            union))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define union-eq
  ((x symbol-setp)
   (y symbol-setp))
  (mbe :logic (union x y)
       :exec (symbol-tree-union x y))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            set-all-symbolp
                                            union))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define union-eql
  ((x eqlable-setp)
   (y eqlable-setp))
  (mbe :logic (union x y)
       :exec (eqlable-tree-union x y))
  :enabled t
  :inline t
  :guard-hints (("Goal" :in-theory (enable* break-abstraction
                                            set-all-eqlablep
                                            union))))
