; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "ranges")
(include-book "versions")

(include-book "centaur/fty/basetypes" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ range-trees
  :parents (tables)
  :short "Search trees of ranges of code points, for fast lookups."
  :long
  (xdoc::topstring
   (xdoc::p
    "A list of @(see ranges), or a table of @(see runs),
     is looked up by going through it until a range contains the code point:
     the time is linear in the length of the list.
     Some generated tables have thousands of entries,
     such as the runs of @('General_Category').")
   (xdoc::p
    "Here we introduce a binary search tree of entries,
     each of which is a range with a value,
     and a lookup in it that takes logarithmic time.
     A tree is built from a list of entries
     by putting the middle entry at the root
     and building the two subtrees from the two halves.
     If the entries of the list are in increasing order,
     with no entry empty and no two overlapping,
     the lookup in the tree finds the entry that the lookup in the list finds.
     That is the main theorem of this topic.
     It follows from two theorems:
     the entries of the tree of a list, from left to right, are the list;
     and in a tree whose entries are in order,
     the lookup finds the entry
     that the lookup in the list of the entries finds.")
   (xdoc::p
    "The macro @(tsee def-range-tree) introduces the trees of a table,
     one for each supported version, as constants.
     The functions of the properties keep their definitions,
     which go through the lists,
     and look up the trees in execution, with @(tsee mbe).
     The theorem that the two lookups agree proves the guards,
     and nothing else about the properties changes."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod range-entry
  :short "Fixtype of entries of search trees of ranges."
  :long
  (xdoc::topstring
   (xdoc::p
    "An entry consists of a minimum and a maximum code point,
     like a @(see range), and a value of any type.
     It says that the code points
     from the minimum to the maximum, both included,
     have that value."))
  ((min code-point)
   (max code-point)
   (value acl2::any))
  :pred range-entry-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist range-entry-list
  :short "Fixtype of lists of entries of search trees of ranges."
  :elt-type range-entry
  :true-listp t
  :elementp-of-nil nil
  :pred range-entry-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum range-tree
  :short "Fixtype of search trees of ranges."
  :long
  (xdoc::topstring
   (xdoc::p
    "A tree is empty, or it is a node with an entry and two subtrees.
     In the trees that @(tsee range-tree-from-entries) builds,
     the entries of the left subtree come before the entry of the node,
     and those of the right subtree after it."))
  (:empty ())
  (:node ((entry range-entry)
          (left range-tree)
          (right range-tree)))
  :pred range-treep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The types above come before the controlled configuration,
;; whose theory the proofs of the recursive type of the trees do not expect.

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-in-range-entry-p ((cp code-point-p) (entry range-entry-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is in the range of an entry."
  (b* ((cp (code-point-fix cp))
       ((range-entry entry) entry))
    (and (<= entry.min cp)
         (<= cp entry.max)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define range-entries-find ((cp code-point-p) (entries range-entry-listp))
  :returns (entry? (implies entry? (range-entry-p entry?)))
  :short "The first entry of a list whose range contains a code point,
          or @('nil') if there is none."
  (cond ((endp entries) nil)
        ((code-point-in-range-entry-p cp (car entries))
         (range-entry-fix (car entries)))
        (t (range-entries-find cp (cdr entries))))
  :hooks (:fix)
  ///

  (defrule range-entries-find-when-not-consp
    (implies (not (consp entries))
             (not (range-entries-find cp entries)))))


;;;;;;;;;;;;;;;;;;;;

(define range-entries-ordered-after-p ((bound integerp)
                                       (entries range-entry-listp))
  :returns (yes/no booleanp)
  :short "Check if the entries of a list are in increasing order
          above a bound, with no entry empty and no two overlapping."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is: the minimum of each entry is at most its maximum,
     the minimum of the first entry is above the bound,
     and the minimum of each entry after the first
     is above the maximum of the entry before it."))
  (b* (((when (endp entries)) t)
       ((range-entry entry) (car entries)))
    (and (< (ifix bound) entry.min)
         (<= entry.min entry.max)
         (range-entries-ordered-after-p entry.max (cdr entries))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define range-entries-ordered-p ((entries range-entry-listp))
  :returns (yes/no booleanp)
  :short "Check if the entries of a list are in increasing order,
          with no entry empty and no two overlapping."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is: the minimum of each entry is at most its maximum,
     and the minimum of each entry after the first
     is above the maximum of the entry before it.
     Since code points are natural numbers,
     these are the entries in increasing order above -1.
     The check takes time linear in the length of the list."))
  (range-entries-ordered-after-p -1 entries)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel floor-of-len-half-below-len
  (implies (consp entries)
           (< (floor (len entries) 2) (len entries)))
  :rule-classes :linear)

(defrulel len-of-cdr-of-nthcdr-below-len
  (implies (and (natp k)
                (< k (len x)))
           (< (len (cdr (nthcdr k x))) (len x)))
  :rule-classes :linear
  :induct (nthcdr k x)
  :enable nthcdr)

(defrulel range-entry-listp-of-take-when-not-too-long
  (implies (and (range-entry-listp entries)
                (<= (nfix n) (len entries)))
           (range-entry-listp (take n entries)))
  :induct (take n entries)
  :enable (take nfix))

(define range-tree-from-entries ((entries range-entry-listp))
  :returns (tree range-treep)
  :short "The search tree of a list of entries."
  :long
  (xdoc::topstring
   (xdoc::p
    "The entry in the middle of the list is at the root;
     the entries before it make the left subtree,
     and the entries after it the right subtree.
     So the depth of the tree is about
     the binary logarithm of the length of the list."))
  (b* ((entries (range-entry-list-fix entries))
       (n (len entries))
       ((when (zp n)) (range-tree-empty))
       (k (floor n 2))
       (rest (nthcdr k entries)))
    (range-tree-node (car rest)
                     (range-tree-from-entries (take k entries))
                     (range-tree-from-entries (cdr rest))))
  :measure (len entries)
  :hints (("Goal" :in-theory (enable nfix)))
  :verify-guards nil ; done below
  :hooks (:fix)
  ///
  (verify-guards range-tree-from-entries
    :hints (("Goal" :in-theory (enable nfix)))))

;;;;;;;;;;;;;;;;;;;;

(define range-tree-find ((cp code-point-p) (tree range-treep))
  :returns (entry? (implies entry? (range-entry-p entry?)))
  :short "The entry of a search tree whose range contains a code point,
          or @('nil') if the search does not find one."
  :long
  (xdoc::topstring
   (xdoc::p
    "Below the minimum of the entry of a node, we search the left subtree;
     above its maximum, the right subtree.
     The time is linear in the depth of the tree."))
  (range-tree-case
   tree
   :empty nil
   :node (b* ((cp (code-point-fix cp))
              ((range-entry entry) tree.entry))
           (cond ((< cp entry.min) (range-tree-find cp tree.left))
                 ((> cp entry.max) (range-tree-find cp tree.right))
                 (t entry))))
  :measure (range-tree-count tree)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define range-tree-entries ((tree range-treep))
  :returns (entries range-entry-listp)
  :short "The entries of a search tree, from left to right."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is: the entries of the left subtree,
     then the entry of the node,
     then the entries of the right subtree.
     The entries of the tree of a list are the list."))
  (range-tree-case
   tree
   :empty nil
   :node (append (range-tree-entries tree.left)
                 (cons tree.entry (range-tree-entries tree.right))))
  :measure (range-tree-count tree)
  :hooks (:fix)
  ///

  (defrulel append-of-take-and-cons-of-nth-and-cdr-of-nthcdr
    ;; a list is the elements before position k, the element at k,
    ;; and the elements after k
    (implies (and (natp k)
                  (< k (len entries)))
             (equal (append (range-entry-list-fix (take k entries))
                            (cons (range-entry-fix (nth k entries))
                                  (range-entry-list-fix
                                   (cdr (nthcdr k entries)))))
                    (range-entry-list-fix entries)))
    :induct (nth k entries)
    :enable (take nthcdr nth))

  (defrule range-tree-entries-of-range-tree-from-entries
    (equal (range-tree-entries (range-tree-from-entries entries))
           (range-entry-list-fix entries))
    :induct (range-tree-from-entries entries)
    :enable (range-tree-from-entries nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection range-tree-find-theorems
  :short "The lookup in the search tree of an ordered list
          finds the entry that the lookup in the list finds."

  ;; The maximum of the last entry of a list,
  ;; or a bound if the list is empty.

  (local
   (define last-max ((bound integerp) (entries range-entry-listp))
     :returns (max integerp)
     (if (endp entries)
         (ifix bound)
       (last-max (range-entry->max (car entries)) (cdr entries)))
     :hooks nil))

  (local
   (defrule ifix-of-range-entry->max
     (equal (ifix (range-entry->max entry))
            (range-entry->max entry))
     :enable ifix))

  (local
   (defrule ifix-of-last-max
     (equal (ifix (last-max bound entries))
            (last-max bound entries))
     :enable ifix))

  (local
   (defrule last-max-lower-bound
     (implies (range-entries-ordered-after-p bound entries)
              (<= (ifix bound) (last-max bound entries)))
     :rule-classes :linear
     :induct (last-max bound entries)
     :enable (last-max range-entries-ordered-after-p)))

  (local
   (defrule range-entries-ordered-after-p-of-append
     (equal (range-entries-ordered-after-p bound (append entries1 entries2))
            (and (range-entries-ordered-after-p bound entries1)
                 (range-entries-ordered-after-p (last-max bound entries1)
                                                entries2)))
     :induct (last-max bound entries1)
     :enable (range-entries-ordered-after-p last-max)))

  (local
   (defrule range-entries-ordered-after-p-when-above-larger-bound
     (implies (and (range-entries-ordered-after-p bound1 entries)
                   (<= (ifix bound) (ifix bound1)))
              (range-entries-ordered-after-p bound entries))
     :expand ((range-entries-ordered-after-p bound entries)
              (range-entries-ordered-after-p bound1 entries))))

  (local
   (defrule range-entries-find-of-append
     (equal (range-entries-find cp (append entries1 entries2))
            (or (range-entries-find cp entries1)
                (range-entries-find cp entries2)))
     :induct (len entries1)
     :enable (range-entries-find append (:induction len))))

  ;; No entry of a list in order above a bound
  ;; contains a code point at or below the bound,
  ;; or a code point above the maximum of the last entry.

  (local
   (defrule range-entries-find-when-at-or-below-bound
     (implies (and (range-entries-ordered-after-p bound entries)
                   (<= (code-point-fix cp) (ifix bound)))
              (not (range-entries-find cp entries)))
     :induct (range-entries-ordered-after-p bound entries)
     :enable (range-entries-ordered-after-p
              range-entries-find
              code-point-in-range-entry-p)))

  (local
   (defrule range-entries-find-when-above-last-max
     (implies (and (range-entries-ordered-after-p bound entries)
                   (< (last-max bound entries) (code-point-fix cp)))
              (not (range-entries-find cp entries)))
     :induct (last-max bound entries)
     :enable (range-entries-ordered-after-p
              range-entries-find
              code-point-in-range-entry-p
              last-max)))

  (defruled range-tree-find-when-range-entries-ordered-p
    :short "In a tree whose entries are in order,
            the lookup finds the entry
            that the lookup in the list of the entries finds."
    (implies (range-entries-ordered-p (range-tree-entries tree))
             (equal (range-tree-find cp tree)
                    (range-entries-find cp (range-tree-entries tree))))
    :induct (range-tree-find cp tree)
    :expand ((range-tree-entries tree))
    :enable (range-tree-find
             range-entries-ordered-p
             range-entries-ordered-after-p
             range-entries-find
             code-point-in-range-entry-p))

  (defrule range-tree-find-of-range-tree-from-entries
    :short "The lookup in the search tree of an ordered list
            finds the entry that the lookup in the list finds."
    (implies (range-entries-ordered-p entries)
             (equal (range-tree-find cp (range-tree-from-entries entries))
                    (range-entries-find cp entries)))
    :enable range-tree-find-when-range-entries-ordered-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ranges-to-entries ((ranges range-listp))
  :returns (entries range-entry-listp)
  :short "The entries of a list of ranges, each with the value @('t')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A search tree of these entries
     is a search tree of the ranges:
     see @(tsee code-point-in-range-tree-p)."))
  (cond ((endp ranges) nil)
        (t (b* (((range range) (car ranges)))
             (cons (make-range-entry :min range.min
                                     :max range.max
                                     :value t)
                   (ranges-to-entries (cdr ranges))))))
  :hooks (:fix)
  ///

  (defrule range-entries-find-of-ranges-to-entries-under-iff
    (iff (range-entries-find cp (ranges-to-entries ranges))
         (code-point-in-ranges-p cp ranges))
    :induct (ranges-to-entries ranges)
    :enable (range-entries-find
             code-point-in-range-entry-p
             code-point-in-ranges-p
             code-point-in-range-p)))

;;;;;;;;;;;;;;;;;;;;

(define code-point-in-range-tree-p ((cp code-point-p) (tree range-treep))
  :returns (yes/no booleanp)
  :short "Check if a code point is in the range of an entry
          that a search tree finds."
  (if (range-tree-find cp tree) t nil)
  :hooks (:fix)
  ///

  (defrule code-point-in-range-tree-p-of-range-tree-from-entries-of-ranges
    :short "The search tree of an ordered list of ranges
            has the code points of the list."
    (implies (range-entries-ordered-p (ranges-to-entries ranges))
             (equal (code-point-in-range-tree-p
                     cp
                     (range-tree-from-entries (ranges-to-entries ranges)))
                    (code-point-in-ranges-p cp ranges)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection def-range-tree
  :short "Introduce the search trees of a table,
          one for each supported version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table is a list of @(see ranges) or a list of @(see runs).
     For a list of ranges, the call")
   (xdoc::codeblock
    "(def-range-tree xid-start-tree"
    "  :ranges (xid-start-ranges ver)"
    "  :enable (xid-start-ranges)"
    "  :short \"...\")")
   (xdoc::p
    "where @(':ranges') is a term in the variable @('ver')
     whose value is a list of ranges in the version @('ver'),
     and @(':enable') lists the rules
     that turn the term into a constant for each version,
     introduces the following:")
   (xdoc::ul
    (xdoc::li
     "For each supported version,
      a constant such as @('*xid-start-tree-v17.0.0*'):
      the search tree of the ranges in that version,
      computed when the book is loaded.")
    (xdoc::li
     "The function @('xid-start-tree') of a version,
      which is logically the search tree of the ranges in the version,
      and which returns the constant of the version in execution.")
    (xdoc::li
     "The theorem @('range-entries-ordered-p-of-xid-start-tree'):
      the entries of the ranges are in increasing order,
      with no entry empty and no two overlapping,
      in every version (see @(tsee range-entries-ordered-p)).
      It is proved by evaluation.")
    (xdoc::li
     "The theorem @('code-point-in-range-tree-p-of-xid-start-tree'):
      a code point is in the tree of a version
      exactly when it is in the ranges of the version."))
   (xdoc::p
    "For a list of runs that the macro @(tsee defruns) introduced
     with the name @('general-category'), the call")
   (xdoc::codeblock
    "(def-range-tree general-category-tree"
    "  :runs (general-category-runs ver)"
    "  :runs-name general-category"
    "  :enable (general-category-runs)"
    "  :short \"...\")")
   (xdoc::p
    "introduces the same constants and function,
     the same theorem of order,
     and the theorem
     @('general-category-range-tree-lookup-of-general-category-tree'):
     the value that the tree of a version gives to a code point
     is the value that the runs of the version give to it.")
   (xdoc::p
    "A function of a property can then look up the tree in execution,
     with @(tsee mbe), and keep its definition on the lists:
     the theorem about the tree proves the guard.")
   (xdoc::p
    "Adding a version of Unicode means adding it to this macro."))

  (defconst *def-range-tree-versions*
    ;; For each supported version:
    ;; its keyword in VERSION-CASE, its constructor, and its name.
    '((:v16.0.0 (version-v16.0.0) "V16.0.0")
      (:v17.0.0 (version-v17.0.0) "V17.0.0")
      (:v18.0.0 (version-v18.0.0) "V18.0.0")))

  (defun def-range-tree-const (name version)
    (declare (xargs :mode :program))
    (acl2::packn-pos (list "*" name "-" (third version) "*") name))

  (defun def-range-tree-consts (name versions entries)
    (declare (xargs :mode :program))
    (if (endp versions)
        nil
      (cons `(defconst ,(def-range-tree-const name (car versions))
               (range-tree-from-entries
                (let ((ver ,(second (car versions))))
                  (declare (ignorable ver))
                  ,entries)))
            (def-range-tree-consts name (cdr versions) entries))))

  (defun def-range-tree-cases (name versions)
    (declare (xargs :mode :program))
    (if (endp versions)
        nil
      (list* (first (car versions))
             (def-range-tree-const name (car versions))
             (def-range-tree-cases name (cdr versions)))))

  (defun def-range-tree-fn (name ranges runs runs-name enable short)
    (declare (xargs :mode :program))
    (b* (;; the new names of a table of runs go in the package of the name,
         ;; or in the package of this macro
         ;; if the name is a Common Lisp symbol, such as BLOCK,
         ;; as in DEFRUNS:
         (pkg (if (and runs-name
                       (equal (symbol-package-name runs-name) "COMMON-LISP"))
                  'def-range-tree
                runs-name))
         (run-list-entries
          (and runs (acl2::packn-pos (list runs-name '-run-list-entries) pkg)))
         (run-list-lookup
          (and runs (acl2::packn-pos (list runs-name '-run-list-lookup) pkg)))
         (tree-lookup
          (and runs (acl2::packn-pos (list runs-name '-range-tree-lookup) pkg)))
         (entries (if runs
                      `(,run-list-entries ,runs)
                    `(ranges-to-entries ,ranges)))
         (ordered (acl2::packn-pos (list 'range-entries-ordered-p-of- name)
                                   name))
         (lookup-of-tree
          (if runs
              (acl2::packn-pos (list tree-lookup '-of- name) name)
            (acl2::packn-pos (list 'code-point-in-range-tree-p-of- name)
                             name))))
      `(progn
         ,@(def-range-tree-consts name *def-range-tree-versions* entries)
         (define ,name ((ver versionp))
           :returns (tree range-treep)
           :short ,short
           (mbe :logic (range-tree-from-entries ,entries)
                :exec (version-case
                       ver
                       ,@(def-range-tree-cases name *def-range-tree-versions*)))
           :guard-hints (("Goal" :in-theory (enable ,@enable)))
           :hooks (:fix)
           ///
           (defrule ,ordered
             (range-entries-ordered-p ,entries)
             :enable ,enable)
           (defrule ,lookup-of-tree
             ,(if runs
                  `(equal (,tree-lookup cp (,name ver))
                          (,run-list-lookup cp ,runs))
                `(equal (code-point-in-range-tree-p cp (,name ver))
                        (code-point-in-ranges-p cp ,ranges)))
             :enable ,name)))))

  (defmacro def-range-tree (name &key ranges runs runs-name enable short)
    (declare (xargs :guard (and (symbolp name)
                                (if runs
                                    (and (not ranges)
                                         runs-name
                                         (symbolp runs-name))
                                  (and ranges (not runs-name)))
                                (symbol-listp enable)
                                (stringp short))))
    (def-range-tree-fn name ranges runs runs-name enable short)))
