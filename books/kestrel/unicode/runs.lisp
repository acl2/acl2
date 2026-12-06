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
(include-book "range-trees")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ runs
  :parents (tables)
  :short "Tables of runs of code points
          that have the same value of a property."
  :long
  (xdoc::topstring
   (xdoc::p
    "Some properties of the Unicode Character Database
     give every code point one of many values,
     and have no value that most code points share
     and that a table could leave out:
     @('General_Category'), @('Script') and @('Bidi_Class') are like that.
     But code points that are next to each other often have the same value.
     So we represent such a property as a list of runs.
     A run consists of a first code point, a last code point,
     and the value that every code point from the first to the last has.")
   (xdoc::p
    "The generated tables list the runs in increasing order,
     and the runs cover every code point exactly once.
     That is a checkable property of a list of runs,
     and under it the value of a code point
     is the value of the one run that contains it.")
   (xdoc::p
    "The code points that have a given value form a list of @(see ranges),
     which is obtained from the list of runs
     by keeping the runs with that value.
     A theorem relates the two views,
     so that what is proved or computed with lists of ranges
     (see @(see range-operations))
     applies to the values of the property.
     This is how facts about all the code points are proved here:
     by evaluation on a few thousand ranges,
     not on more than a million code points.")
   (xdoc::p
    "The value of a property can also be a set of values,
     as for @('Script_Extensions').
     Then the value of a run is a list,
     and the list of ranges of interest is that of the code points
     whose list contains a given element.")
   (xdoc::p
    "The types, the functions and the theorems are the same
     for every such property, except for the type of the values.
     The macro @(tsee defruns) introduces them for a property."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection defruns
  :short "Introduce the tables of runs of a property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The call")
   (xdoc::codeblock
    "(defruns general-category"
    "  :property \"General_Category\""
    "  :value-type general-category"
    "  :value-pred general-category-p"
    "  :value-fix general-category-fix"
    "  :default (general-category-unassigned))")
   (xdoc::p
    "introduces the following,
     where @('general-category') is the name given
     and stands for the name of any property:")
   (xdoc::ul
    (xdoc::li
     "@('general-category-run'),
      the fixtype of the runs: a product of
      a minimum code point, a maximum code point
      and a value of the type @(':value-type').")
    (xdoc::li
     "@('general-category-run-list'),
      the fixtype of the lists of runs.")
    (xdoc::li
     "@('general-category-run-list-lookup'),
      which returns the value of the first run of a list
      that contains a code point,
      or the default value @(':default') if no run does.")
    (xdoc::li
     "@('general-category-run-list-ranges'),
      which returns the ranges of the runs of a list
      that have a given value.")
    (xdoc::li
     "@('general-category-run-list-entries'),
      which returns the entries of a search tree of a list of runs
      (see @(see range-trees)),
      and @('general-category-range-tree-lookup'),
      which returns the value that a search tree gives to a code point,
      with the theorem
      @('general-category-range-tree-lookup-of-range-tree-from-entries'):
      if the entries of a list of runs are in increasing order,
      the lookup in their tree gives the value that the list gives.")
    (xdoc::li
     "@('code-point-in-general-category-run-list-p'),
      which checks if a code point is in one of the runs of a list,
      @('general-category-run-list-set'),
      which gives the code points of a run its value in a list of runs,
      and @('general-category-run-list-change'),
      which does that for each run of a second list,
      with the theorems
      @('general-category-run-list-lookup-of-general-category-run-list-set')
      and
      @('general-category-run-list-lookup-of-general-category-run-list-change'),
      which give the value of a code point in the result.
      A table of a later version of Unicode
      is computed with @('general-category-run-list-change')
      from the table of the version before it
      when fewer than half of its runs differ.")
    (xdoc::li
     "@('general-category-run-list-covers-p'),
      which checks that the runs of a list cover,
      in order and exactly once,
      the code points from a minimum to a maximum.")
    (xdoc::li
     "The theorem @('code-point-in-general-category-run-list-ranges'):
      if a list of runs covers every code point,
      a code point is in the ranges of a value
      exactly when its value in the list is that value.
      There are three more theorems,
      of which this one is a consequence."))
   (xdoc::p
    "With @(':elements t') the values are lists
     and stand for sets of elements
     of the type recognized by @(':element-pred').
     Then, in place of the function for the ranges of a value,
     the macro introduces @('...-run-list-member-ranges'),
     which returns the ranges of the runs
     whose list contains a given element,
     and the theorem @('code-point-in-...-run-list-member-ranges'):
     if a list of runs covers every code point,
     a code point is in the ranges of an element
     exactly when the element is in its list.")
   (xdoc::p
    "The string @(':property') is the name of the property,
     for the documentation of what is introduced.")
   (xdoc::@def "defruns"))

  (defmacro defruns (name &key
                          property
                          value-type
                          value-pred
                          value-fix
                          default
                          elements
                          element-pred
                          element-fix)
    (declare (xargs :guard (and (symbolp name)
                                (stringp property)
                                (symbolp value-type)
                                (symbolp value-pred)
                                (symbolp value-fix)
                                (booleanp elements)
                                (symbolp element-pred)
                                (symbolp element-fix))))
    (b* (;; the new names go in the package of the given name,
         ;; or in the package of this macro
         ;; if the name is a Common Lisp symbol, such as BLOCK:
         (pkg (if (equal (symbol-package-name name) "COMMON-LISP")
                  'defruns
                name))
         (run (acl2::packn-pos (list name '-run) pkg))
         (run-p (acl2::packn-pos (list name '-run-p) pkg))
         (run-list (acl2::packn-pos (list name '-run-list) pkg))
         (run-listp (acl2::packn-pos (list name '-run-listp) pkg))
         (lookup (acl2::packn-pos (list name '-run-list-lookup) pkg))
         (entries (acl2::packn-pos (list name '-run-list-entries) pkg))
         (lookup-in-terms-of-entries
          (acl2::packn-pos
           (list name '-run-list-lookup-in-terms-of-range-entries-find)
           pkg))
         (tree-lookup (acl2::packn-pos (list name '-range-tree-lookup) pkg))
         (tree-lookup-of-tree-from-entries
          (acl2::packn-pos
           (list name '-range-tree-lookup-of-range-tree-from-entries)
           pkg))
         (ranges (acl2::packn-pos (list name '-run-list-ranges) pkg))
         (member-ranges
          (acl2::packn-pos (list name '-run-list-member-ranges) pkg))
         (covers-p (acl2::packn-pos (list name '-run-list-covers-p) pkg))
         (run-fix (acl2::packn-pos (list name '-run-fix) pkg))
         (run-list-fix (acl2::packn-pos (list name '-run-list-fix) pkg))
         (run->min (acl2::packn-pos (list name '-run->min) pkg))
         (run->max (acl2::packn-pos (list name '-run->max) pkg))
         (run->value (acl2::packn-pos (list name '-run->value) pkg))
         (run->max-upper-bound
          (acl2::packn-pos (list name '-run->max-upper-bound) pkg))
         (in-runs
          (acl2::packn-pos (list 'code-point-in- name '-run-list-p) pkg))
         (run-list-set (acl2::packn-pos (list name '-run-list-set) pkg))
         (run-list-change
          (acl2::packn-pos (list name '-run-list-change) pkg))
         (lookup-of-set
          (acl2::packn-pos (list name '-run-list-lookup-of- name
                                 '-run-list-set)
                           pkg))
         (lookup-of-change
          (acl2::packn-pos (list name '-run-list-lookup-of- name
                                 '-run-list-change)
                           pkg))
         (lookup-when-in-ranges
          (acl2::packn-pos (list name '-run-list-lookup-when-in-ranges)
                           pkg))
         (in-ranges-when-lookup
          (acl2::packn-pos (list 'in- name '-run-list-ranges-when-lookup)
                           pkg))
         (in-ranges-when-between
          (acl2::packn-pos
           (list 'code-point-in- name '-run-list-ranges-when-between)
           pkg))
         (in-ranges
          (acl2::packn-pos (list 'code-point-in- name '-run-list-ranges)
                           pkg))
         (member-of-lookup-when-in-member-ranges
          (acl2::packn-pos
           (list 'member-equal-of- name
                 '-run-list-lookup-when-in-member-ranges)
           pkg))
         (in-member-ranges-when-member-of-lookup
          (acl2::packn-pos
           (list 'in- name '-run-list-member-ranges-when-member-equal)
           pkg))
         (in-member-ranges-when-between
          (acl2::packn-pos
           (list 'code-point-in- name
                 '-run-list-member-ranges-when-between)
           pkg))
         (in-member-ranges
          (acl2::packn-pos
           (list 'code-point-in- name '-run-list-member-ranges)
           pkg))
         (of-the-property
          (concatenate 'string "of the @('" property "') property")))
      `(progn

         (fty::defprod ,run
           :short ,(concatenate
                    'string
                    "Fixtype of runs of code points that have the same value "
                    of-the-property ".")
           :long
           (xdoc::topstring
            (xdoc::p
             "A run consists of a minimum and a maximum code point,
              and a value of the property.
              It says that the code points
              from the minimum to the maximum, both included,
              have that value.
              See @(see runs)."))
           ((min code-point)
            (max code-point)
            (value ,value-type))
           :pred ,run-p)

         (fty::deflist ,run-list
           :short ,(concatenate
                    'string
                    "Fixtype of lists of runs of code points
                     that have the same value "
                    of-the-property ".")
           :elt-type ,run
           :true-listp t
           :elementp-of-nil nil
           :pred ,run-listp)

         (define ,lookup ((cp code-point-p) (runs ,run-listp))
           :returns (value ,value-pred)
           :short ,(concatenate
                    'string
                    "The value " of-the-property
                    " that a list of runs gives to a code point.")
           :long
           (xdoc::topstring
            (xdoc::p
             "This is the value of the first run of the list
              that contains the code point.
              If no run contains the code point,
              the result is the default value of the property;
              that case does not arise with the generated tables,
              whose runs cover every code point."))
           (cond ((endp runs) ,default)
                 (t (b* (((,run run) (car runs))
                         (fixed-cp (code-point-fix cp)))
                      (if (and (<= run.min fixed-cp)
                               (<= fixed-cp run.max))
                          run.value
                        (,lookup cp (cdr runs))))))
           :hooks (:fix))

         (define ,entries ((runs ,run-listp))
           :returns (entries range-entry-listp)
           :short ,(concatenate
                    'string
                    "The entries of a search tree of a list of runs "
                    of-the-property ".")
           :long
           (xdoc::topstring
            (xdoc::p
             "There is one entry for each run, in the same order,
              with the same code points and the same value.
              See @(see range-trees)."))
           (cond ((endp runs) nil)
                 (t (b* (((,run run) (car runs)))
                      (cons (make-range-entry :min run.min
                                              :max run.max
                                              :value run.value)
                            (,entries (cdr runs))))))
           :hooks (:fix)
           ///
           (defruled ,lookup-in-terms-of-entries
             (equal (,lookup cp runs)
                    (b* ((entry (range-entries-find cp (,entries runs)))
                         ((unless entry) ,default)
                         (value (range-entry->value entry)))
                      (if (,value-pred value) value ,default)))
             :induct (,entries runs)
             :enable (,lookup
                      range-entries-find
                      code-point-in-range-entry-p)))

         (define ,tree-lookup ((cp code-point-p) (tree range-treep))
           :returns (value ,value-pred)
           :short ,(concatenate
                    'string
                    "The value " of-the-property
                    " that a search tree gives to a code point.")
           :long
           (xdoc::topstring
            (xdoc::p
             "This is the value of the entry that the tree finds
              (see @(tsee range-tree-find)),
              if it is a value of the property,
              or else the default value of the property,
              which is also the result if the tree finds no entry.
              For the tree of the entries of a list of runs
              that are in increasing order,
              it is the value that the list gives to the code point."))
           (b* ((entry (range-tree-find cp tree))
                ((unless entry) ,default)
                (value (range-entry->value entry)))
             (if (,value-pred value) value ,default))
           :hooks (:fix)
           ///
           (defrule ,tree-lookup-of-tree-from-entries
             (implies (range-entries-ordered-p (,entries runs))
                      (equal (,tree-lookup
                              cp
                              (range-tree-from-entries (,entries runs)))
                             (,lookup cp runs)))
             :enable ,lookup-in-terms-of-entries))

         (define ,in-runs ((cp code-point-p) (runs ,run-listp))
           :returns (yes/no booleanp)
           :short ,(concatenate
                    'string
                    "Check if a code point is in one of the runs of a list
                     of runs " of-the-property ".")
           (b* (((when (endp runs)) nil)
                ((,run run) (car runs))
                (fixed-cp (code-point-fix cp)))
             (or (and (<= run.min fixed-cp)
                      (<= fixed-cp run.max))
                 (,in-runs cp (cdr runs))))
           :hooks (:fix))

         (defrulel ,run->max-upper-bound
           (<= (,run->max x) #x10FFFF)
           :rule-classes :linear
           :enable (,run->max
                    code-point-fix
                    code-point-p))

         (define ,run-list-set ((runs ,run-listp) (update ,run-p))
           :returns (new-runs ,run-listp)
           :short ,(concatenate
                    'string
                    "Give the code points of a run its value "
                    of-the-property ", in a list of runs.")
           :long
           (xdoc::topstring
            (xdoc::p
             "The runs of the list that end before the run starts
              are kept as they are.
              The parts of the runs of the list
              that are outside the run are kept, with their values,
              and the parts that are inside it are removed.
              The run is put before the first run of the list
              that starts after it ends,
              and the runs from that one on are not copied.
              So the value that the result gives to a code point
              is the value of the run, if the run contains it,
              and otherwise the value that the list gives to it."))
           (b* (((,run u) update)
                ((when (< u.max u.min)) (,run-list-fix runs))
                ((when (endp runs)) (list (,run-fix update)))
                ((,run r) (car runs))
                ((when (< r.max u.min))
                 (cons (,run-fix r) (,run-list-set (cdr runs) update)))
                ((when (< u.max r.min))
                 (cons (,run-fix update) (,run-list-fix runs)))
                (rest (if (< u.max r.max)
                          (list* (,run-fix update)
                                 (,run (+ 1 u.max) r.max r.value)
                                 (,run-list-fix (cdr runs)))
                        (,run-list-set (cdr runs) update))))
             (if (< r.min u.min)
                 (cons (,run r.min (- u.min 1) r.value) rest)
               rest))
           :guard-hints (("Goal" :in-theory (enable code-point-p)))
           :hooks (:fix)
           ///
           (defrule ,lookup-of-set
             (equal (,lookup cp (,run-list-set runs update))
                    (if (and (<= (,run->min update) (code-point-fix cp))
                             (<= (code-point-fix cp) (,run->max update)))
                        (,run->value update)
                      (,lookup cp runs)))
             :induct (,run-list-set runs update)
             :expand ((,lookup cp runs))
             :enable (,lookup
                      code-point-p)))

         (define ,run-list-change ((runs ,run-listp) (updates ,run-listp))
           :returns (new-runs ,run-listp)
           :short ,(concatenate
                    'string
                    "Give the code points of the runs of a list
                     their values " of-the-property ",
                     in another list of runs.")
           :long
           (xdoc::topstring
            (xdoc::p
             "This is how the tables of a version of Unicode
              can be written as changes to those of an earlier version:
              the runs of the later version
              that are not runs of the earlier one
              give their values to their code points.")
            (xdoc::p
             "The runs of the second list are applied one at a time,
              from the last one to the first one,
              so that a code point gets the value of
              the first run of the second list that contains it.
              The time that this takes is proportional to
              the number of runs of the first list
              times the number of runs of the second list,
              which is small when only a few runs change."))
           (cond ((endp updates) (,run-list-fix runs))
                 (t (,run-list-set (,run-list-change runs (cdr updates))
                                   (car updates))))
           :verify-guards :after-returns
           :hooks (:fix)
           ///
           (defrule ,lookup-of-change
             (equal (,lookup cp (,run-list-change runs updates))
                    (if (,in-runs cp updates)
                        (,lookup cp updates)
                      (,lookup cp runs)))
             :induct (,run-list-change runs updates)
             :enable (,in-runs ,lookup)))

         ,@(if elements

               `((define ,member-ranges ((element ,element-pred)
                                         (runs ,run-listp))
                   :returns (ranges range-listp)
                   :short ,(concatenate
                            'string
                            "The ranges of the runs of a list
                             whose value " of-the-property
                             " contains a given element.")
                   :long
                   (xdoc::topstring
                    (xdoc::p
                     "The result has one range for each such run,
                      in the same order."))
                   (cond ((endp runs) nil)
                         (t (b* (((,run run) (car runs))
                                 (ranges (,member-ranges element (cdr runs))))
                              (if (member-equal (,element-fix element)
                                                run.value)
                                  (cons (range run.min run.max) ranges)
                                ranges))))
                   :hooks (:fix)))

             `((define ,ranges ((value ,value-pred) (runs ,run-listp))
                 :returns (ranges range-listp)
                 :short ,(concatenate
                          'string
                          "The ranges of the runs of a list
                           that have a given value "
                          of-the-property ".")
                 :long
                 (xdoc::topstring
                  (xdoc::p
                   "The result has one range for each run with that value,
                    in the same order."))
                 (cond ((endp runs) nil)
                       (t (b* (((,run run) (car runs))
                               (ranges (,ranges value (cdr runs))))
                            (if (equal run.value (,value-fix value))
                                (cons (range run.min run.max) ranges)
                              ranges))))
                 :hooks (:fix))))

         (define ,covers-p ((min code-point-p)
                            (max code-point-p)
                            (runs ,run-listp))
           :returns (yes/no booleanp)
           :short "Check if the runs of a list cover, in order and exactly once,
                   the code points from a minimum to a maximum."
           :long
           (xdoc::topstring
            (xdoc::p
             "That is: the first run starts at the minimum,
              each run after it starts
              right after the one before it ends,
              the last run ends at the maximum,
              and no run is empty.
              In particular the list has at least one run.")
            (xdoc::p
             "Each generated table satisfies this predicate
              with the minimum 0 and the maximum @('#x10FFFF'),
              which is checked by evaluation in the book that has the table.
              Then every code point is in exactly one run,
              and the theorems below apply to every code point."))
           (b* (((when (endp runs)) nil)
                ((,run run) (car runs))
                (min (code-point-fix min))
                (max (code-point-fix max))
                ((unless (and (equal run.min min)
                              (<= run.min run.max)))
                 nil)
                ((when (endp (cdr runs))) (equal run.max max)))
             (and (< run.max max)
                  (,covers-p (+ 1 run.max) max (cdr runs))))
           :guard-hints (("Goal" :in-theory (enable code-point-p)))
           :measure (acl2-count runs)
           :hooks (:fix)

           ///

           (defrulel code-point-fix-upper-bound
             (<= (code-point-fix x) #x10FFFF)
             :rule-classes :linear
             :enable (code-point-fix code-point-p))

           ,@(if elements

                 `((defruled ,member-of-lookup-when-in-member-ranges
                     (implies (and (,covers-p min max runs)
                                   (code-point-in-ranges-p
                                    cp (,member-ranges element runs)))
                              (and (<= (code-point-fix min)
                                       (code-point-fix cp))
                                   (member-equal (,element-fix element)
                                                 (,lookup cp runs))))
                     :induct (,covers-p min max runs)
                     :enable (,lookup
                              ,member-ranges
                              code-point-in-range-p
                              code-point-p))

                   (defruled ,in-member-ranges-when-member-of-lookup
                     (implies (and (,covers-p min max runs)
                                   (<= (code-point-fix min)
                                       (code-point-fix cp))
                                   (<= (code-point-fix cp)
                                       (code-point-fix max))
                                   (member-equal (,element-fix element)
                                                 (,lookup cp runs)))
                              (code-point-in-ranges-p
                               cp (,member-ranges element runs)))
                     :induct (,covers-p min max runs)
                     :enable (,lookup
                              ,member-ranges
                              code-point-in-range-p
                              code-point-p))

                   (defruled ,in-member-ranges-when-between
                     (implies (and (,covers-p min max runs)
                                   (<= (code-point-fix min)
                                       (code-point-fix cp))
                                   (<= (code-point-fix cp)
                                       (code-point-fix max)))
                              (iff (code-point-in-ranges-p
                                    cp (,member-ranges element runs))
                                   (member-equal (,element-fix element)
                                                 (,lookup cp runs))))
                     :enable (,member-of-lookup-when-in-member-ranges
                              ,in-member-ranges-when-member-of-lookup))

                   (defruled ,in-member-ranges
                     (implies (,covers-p 0 #x10FFFF runs)
                              (iff (code-point-in-ranges-p
                                    cp (,member-ranges element runs))
                                   (member-equal (,element-fix element)
                                                 (,lookup cp runs))))
                     :enable ,in-member-ranges-when-between))

               `((defruled ,lookup-when-in-ranges
                   (implies (and (,covers-p min max runs)
                                 (code-point-in-ranges-p
                                  cp (,ranges value runs)))
                            (and (<= (code-point-fix min) (code-point-fix cp))
                                 (equal (,lookup cp runs)
                                        (,value-fix value))))
                   :induct (,covers-p min max runs)
                   :enable (,lookup
                            ,ranges
                            code-point-in-range-p
                            code-point-p))

                 (defruled ,in-ranges-when-lookup
                   (implies (and (,covers-p min max runs)
                                 (<= (code-point-fix min) (code-point-fix cp))
                                 (<= (code-point-fix cp) (code-point-fix max))
                                 (equal (,lookup cp runs)
                                        (,value-fix value)))
                            (code-point-in-ranges-p
                             cp (,ranges value runs)))
                   :induct (,covers-p min max runs)
                   :enable (,lookup
                            ,ranges
                            code-point-in-range-p
                            code-point-p))

                 (defruled ,in-ranges-when-between
                   (implies (and (,covers-p min max runs)
                                 (<= (code-point-fix min) (code-point-fix cp))
                                 (<= (code-point-fix cp) (code-point-fix max)))
                            (equal (code-point-in-ranges-p
                                    cp (,ranges value runs))
                                   (equal (,lookup cp runs)
                                          (,value-fix value))))
                   :enable (,lookup-when-in-ranges
                            ,in-ranges-when-lookup))

                 (defruled ,in-ranges
                   (implies (,covers-p 0 #x10FFFF runs)
                            (equal (code-point-in-ranges-p
                                    cp (,ranges value runs))
                                   (equal (,lookup cp runs)
                                          (,value-fix value))))
                   :enable ,in-ranges-when-between))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection run-tables
  :short "Write a list of runs compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "The generated tables have a few thousand runs each.
     So that they are short to write and easy to compare
     with the files of the Unicode Character Database,
     each run is written as a list
     of the minimum code point, the maximum code point,
     and the abbreviation of the value, as a string.
     For example, with the macro for @('General_Category'),")
   (xdoc::codeblock
    "(general-category-run-table"
    " (#x0041 #x005A \"Lu\")"
    " (#x005B #x005B \"Ps\"))")
   (xdoc::p
    "expands to a call of @('list')
     on one call of the constructor of runs for each entry,
     with the constructor of the value
     that the abbreviation stands for:")
   (xdoc::codeblock
    "(list (general-category-run #x0041 #x005A"
    "                            (general-category-uppercase-letter))"
    "      (general-category-run #x005B #x005B"
    "                            (general-category-open-punctuation)))")
   (xdoc::p
    "So the list is built by the typed constructors,
     and it is a list of runs by construction.
     An entry that is not of this form,
     or whose string is not one of the abbreviations of the property,
     is an error when the macro is expanded.")
   (xdoc::p
    "Each property has its own macro,
     which calls the function @('run-table-forms') defined here
     with the constructor of its runs
     and with the list that pairs
     each abbreviation with the constructor of a value.
     The function has three ways to read an entry:
     as one abbreviation, as above;
     as any number of abbreviations after the two code points,
     for a property whose values are sets,
     which gives a call of @('list') on the constructors;
     and as a value that is written as it is,
     for a property whose values are strings."))

  (define run-table-value-forms ((abbreviations true-listp)
                                 (constructors alistp)
                                 (macro symbolp))
    :returns (forms true-listp)
    :parents nil
    (b* (((when (endp abbreviations)) nil)
         (constructor (cdr (assoc-equal (car abbreviations) constructors)))
         ((unless constructor)
          (er hard? macro
              "~x0 is not the abbreviation of a value."
              (car abbreviations))))
      (cons (list constructor)
            (run-table-value-forms (cdr abbreviations) constructors macro)))
    :hooks nil)

  (define run-table-forms ((entries true-listp)
                           (kind symbolp)
                           (constructors alistp)
                           (run-constructor symbolp)
                           (macro symbolp))
    :returns (forms true-listp)
    :parents nil
    (b* (((when (endp entries)) nil)
         (entry (car entries))
         ((unless (and (true-listp entry)
                       (<= 3 (len entry))
                       (or (eq kind :elements)
                           (equal (len entry) 3))))
          (er hard? macro "~x0 is not an entry of a table of runs." entry))
         (value
          (case kind
            (:literal (third entry))
            (:elements (cons 'list
                             (run-table-value-forms (cddr entry)
                                                    constructors
                                                    macro)))
            (t (car (run-table-value-forms (list (third entry))
                                           constructors
                                           macro))))))
      (cons (list run-constructor (first entry) (second entry) value)
            (run-table-forms (cdr entries)
                             kind
                             constructors
                             run-constructor
                             macro)))
    :hooks nil))
