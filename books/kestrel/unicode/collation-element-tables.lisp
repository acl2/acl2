; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "code-points")

(include-book "centaur/fty/basetypes" :dir :system)
(include-book "kestrel/fty/deftmap" :dir :system)
(include-book "std/util/deflist" :dir :system)

(acl2::controlled-configuration)

(local (in-theory (enable nfix natp ifix))) ; for the fields of numbers

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ collation-element-tables
  :parents (tables)
  :short "Collation elements, and the tables that map code points
          and sequences of code points to them."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Collation Algorithm maps a string
     to a sequence of collation elements,
     each of which has a weight for each level of comparison
     (see @(see collation)).
     A collation element table maps
     a code point, or a sequence of code points, to collation elements
     [UTS #10, Section 3.4].
     The Default Unicode Collation Element Table (DUCET) is one;
     it is the file @('allkeys.txt') of each version of [UTS #10]
     (see @(see ducet)).")
   (xdoc::p
    "Here we introduce the fixtypes of the collation elements
     and of the tables,
     and the functions that build the tables of the generated books:
     from rows, which write the entries of @('allkeys.txt') compactly,
     and, for a version after 16.0.0,
     from the table of the version before it and the changes to it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod collation-element
  :short "Fixtype of the collation elements of a collation element table."
  :long
  (xdoc::topstring
   (xdoc::p
    "A collation element is a list of weights,
     one for each level of comparison [UTS #10, UTS10-D2 and UTS10-D3].
     Those of a collation element table have three levels:
     a primary, a secondary and a tertiary weight.
     The weights are natural numbers [UTS #10, UTS10-D1];
     those of the DUCET have 16 bits.
     A collation element of a table is also variable or not
     [UTS #10, UTS10-D16]:
     @('allkeys.txt') writes the weights of a collation element
     in square brackets, after an asterisk if it is variable
     and after a full stop if it is not.
     For example, in 16.0.0,
     U+0020 SPACE has the variable collation element @('[*0209.0020.0002]'),
     and U+0041 LATIN CAPITAL LETTER A has @('[.2380.0020.0008]').")
   (xdoc::p
    "The handling of variable collation elements
     can give a collation element a fourth weight
     [UTS #10, Section 4]:
     see @(tsee collation-element-weights)."))
  ((variable bool)
   (primary nat)
   (secondary nat)
   (tertiary nat))
  :layout :list
  :pred collation-element-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist collation-element-list
  :short "Fixtype of lists of collation elements."
  :elt-type collation-element
  :true-listp t
  :elementp-of-nil nil
  :pred collation-element-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod collation-element-mapping
  :short "Fixtype of the mappings of a collation element table."
  :long
  (xdoc::topstring
   (xdoc::p
    "A mapping maps one or more code points
     to one or more collation elements [UTS #10, UTS10-D17].
     A mapping from more than one code point is a contraction
     [UTS #10, UTS10-D22]."))
  ((code-points code-point-list)
   (elements collation-element-list))
  :pred collation-element-mapping-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist collation-element-mapping-list
  :short "Fixtype of lists of mappings of a collation element table."
  :elt-type collation-element-mapping
  :true-listp t
  :elementp-of-nil nil
  :pred collation-element-mapping-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftmap collation-element-table
  :short "Fixtype of collation element tables."
  :long
  (xdoc::topstring
   (xdoc::p
    "A collation element table [UTS #10, UTS10-D23]
     is a map from sequences of code points
     to sequences of collation elements,
     whose pairs are its mappings.
     A lookup in it takes logarithmic time:
     see @(tsee collation-element-mapping-list-table)."))
  :key-type code-point-list
  :val-type collation-element-list
  :pred collation-element-tablep)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-table-lookup ((cps code-point-listp)
                                        (table collation-element-tablep))
  :returns (mv (in? booleanp)
               (elements collation-element-listp))
  :short "Look up a sequence of code points in a collation element table."
  :long
  (xdoc::topstring
   (xdoc::p
    "The results are whether the table has a mapping of the code points,
     and its collation elements if it has one, or @('nil') otherwise."))
  (b* (((mv in? elements)
        (tmap::lookup? (code-point-list-fix cps)
                       (collation-element-table-fix table))))
    (if in?
        (mv t elements)
      (mv nil nil)))
  :hooks (:fix)
  ///
  (defrule true-listp-of-collation-element-table-lookup
    (collation-element-listp
     (mv-nth 1 (collation-element-table-lookup cps table)))
    :rule-classes ((:type-prescription
                    :corollary
                    (true-listp
                     (mv-nth 1 (collation-element-table-lookup cps table)))))
    :disable collation-element-table-lookup))

;;;;;;;;;;;;;;;;;;;;

(fty::defprod implicit-weights-range
  :short "Fixtype of the lines @('@implicitweights') of @('allkeys.txt')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Such a line gives a range of code points,
     from which the unassigned code points are excluded,
     and the first weight of the implicit weights of those code points,
     which [UTS #10, Section 10.1.3] calls @('AAAA')
     [UTS #10, Section 12.1].
     For example, in 16.0.0, the line")
   (xdoc::codeblock
    "@implicitweights 1B170..1B2FF; FB01 # Nushu")
   (xdoc::p
    "gives the range from U+1B170 to U+1B2FF,
     whose assigned code points have the first weight @('FB01')."))
  ((first code-point)
   (last code-point)
   (lead nat))
  :pred implicit-weights-range-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist implicit-weights-range-list
  :short "Fixtype of lists of lines @('@implicitweights')."
  :elt-type implicit-weights-range
  :true-listp t
  :elementp-of-nil nil
  :pred implicit-weights-range-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defoption implicit-weights-range-option
  implicit-weights-range
  :short "Fixtype of lines @('@implicitweights') and @('nil')."
  :pred implicit-weights-range-option-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ collation-element-rows
  :short "The rows in which the generated books write
          the mappings of @('allkeys.txt')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A row is a list of the code point of a mapping,
     or of the list of its code points if it is a contraction,
     followed by its collation elements.
     A collation element is written
     as the natural number @('p') for @('[.p.0020.0002]'),
     as @('(* p)') for @('[*p.0020.0002]'),
     as @('(p s t)') for @('[.p.s.t]')
     and as @('(* p s t)') for @('[*p.s.t]').
     For example, in 16.0.0, the line of @('allkeys.txt')")
   (xdoc::codeblock
    "00E6  ; [.2380.0020.0004][.0000.011E.0004][.23E7.0020.0004]")
   (xdoc::p
    "for U+00E6 LATIN SMALL LETTER AE is written as the row")
   (xdoc::codeblock
    "(#x00E6 (#x2380 #x0020 #x0004) (#x0000 #x011E #x0004)"
    "        (#x23E7 #x0020 #x0004))")
   (xdoc::p
    "and the line for U+0061 LATIN SMALL LETTER A,
     @('0061 ; [.2380.0020.0002]'), as the row @('(#x0061 #x2380)').
     Most collation elements have
     the secondary weight @('0020') and the tertiary weight @('0002'),
     so the rows are short."))
  :order-subtopics t)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-row-item-p (x)
  :returns (yes/no booleanp)
  :parents (collation-element-rows)
  :short "Check if a value is a collation element as a row writes it."
  (b* ((variable (and (consp x) (eq (car x) '*)))
       (weights (if variable (cdr x) x)))
    (or (and (not variable) (natp x))
        (and (nat-listp weights)
             (or (equal (len weights) 3)
                 (and variable (equal (len weights) 1))))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(std::deflist collation-element-row-item-listp (x)
  :parents (collation-element-rows)
  :short "Check if a value is a list of collation elements
          as a row writes them."
  (collation-element-row-item-p x)
  :true-listp t)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-row-p (x)
  :returns (yes/no booleanp)
  :parents (collation-element-rows)
  :short "Check if a value is a row."
  :long
  (xdoc::topstring
   (xdoc::p
    "A contraction has at least two code points,
     and a mapping has at least one collation element."))
  (and (consp x)
       (or (code-point-p (car x))
           (and (code-point-listp (car x))
                (consp (car x))
                (consp (cdr (car x)))))
       (consp (cdr x))
       (collation-element-row-item-listp (cdr x)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(std::deflist collation-element-row-listp (x)
  :parents (collation-element-rows)
  :short "Check if a value is a list of rows."
  (collation-element-row-p x)
  :true-listp t)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-from-row-item ((item collation-element-row-item-p))
  :returns (element collation-element-p)
  :parents (collation-element-rows)
  :short "The collation element that a row writes."
  (b* ((variable (and (consp item) (eq (car item) '*)))
       (weights (cond (variable (cdr item))
                      ((consp item) item)
                      (t (list item))))
       (primary (nfix (car weights))))
    (if (consp (cdr weights))
        (collation-element variable
                           primary
                           (nfix (cadr weights))
                           (nfix (caddr weights)))
      (collation-element variable primary #x20 2)))
  :guard-hints (("Goal" :in-theory (enable collation-element-row-item-p
                                           nat-listp)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-from-row-items
  ((items collation-element-row-item-listp))
  :returns (elements collation-element-listp)
  :parents (collation-element-rows)
  :short "The collation elements that a row writes."
  (if (endp items)
      nil
    (cons (collation-element-from-row-item (car items))
          (collation-elements-from-row-items (cdr items))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mappings-from-rows
  ((rows collation-element-row-listp))
  :returns (mappings collation-element-mapping-listp)
  :parents (collation-element-rows)
  :short "The mappings that a list of rows writes, in the same order."
  :long
  (xdoc::topstring
   (xdoc::p
    "The generated books call this function on quoted lists of rows,
     and its guard checks the rows."))
  (b* (((when (endp rows)) nil)
       (row (car rows))
       (key (car row))
       (code-points (if (consp key)
                        (code-point-list-fix key)
                      (list (code-point-fix key)))))
    (cons (collation-element-mapping
           code-points
           (collation-elements-from-row-items (cdr row)))
          (collation-element-mappings-from-rows (cdr rows))))
  :guard-hints (("Goal" :in-theory (enable collation-element-row-p)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ collation-element-table-changes
  :short "The changes from the DUCET of a version
          to the DUCET of a later version."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each version of the DUCET gives new weights
     to most of its collation elements,
     so that the characters that the version adds fit in:
     of the 39,407 mappings of 16.0.0,
     36,394 have other collation elements in 17.0.0
     (see @(tsee collation-element-mappings-with-other-elements)).
     But at each level, the new weights are the old ones
     moved up or down by an amount that changes at a few weights only:
     the primary weights of 17.0.0 are those of 16.0.0
     moved by a list of 27 shifts,
     and those of 18.0.0 are those of 17.0.0 moved by a list of 75.
     So the generated book of a version after 16.0.0
     writes the table of the version before it,
     with, for each level, the list of the shifts that move the weights,
     and the mappings that the shifts do not give, as rows
     (see @(see collation-element-rows))."))
  :order-subtopics t)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod collation-weight-shift
  :parents (collation-element-table-changes)
  :short "Fixtype of the shifts of the weights from a weight up."
  :long
  (xdoc::topstring
   (xdoc::p
    "A weight that is at least the first weight
     moves by the shift,
     unless a later shift of the list also applies to it:
     see @(tsee collation-weight-renumber)."))
  ((first nat)
   (shift acl2::int))
  :pred collation-weight-shift-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist collation-weight-shift-list
  :parents (collation-element-table-changes)
  :short "Fixtype of lists of shifts of weights."
  :elt-type collation-weight-shift
  :true-listp t
  :elementp-of-nil nil
  :pred collation-weight-shift-listp)

;;;;;;;;;;;;;;;;;;;;

(define collation-weight-shift-of ((weight natp)
                                   (shifts collation-weight-shift-listp)
                                   (shift integerp))
  :returns (new-shift integerp)
  :parents (collation-element-table-changes)
  :short "The shift of the last element of a list of shifts
          whose first weight is at most a weight,
          if the first weights are in increasing order."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the third argument
     if no element of the list applies.
     The elements after the first one whose first weight is above the weight
     are not looked at."))
  (b* (((when (endp shifts)) (ifix shift))
       ((collation-weight-shift s) (car shifts))
       ((when (< (nfix weight) s.first)) (ifix shift)))
    (collation-weight-shift-of weight (cdr shifts) s.shift))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-weight-renumber ((weight natp)
                                   (shifts collation-weight-shift-listp))
  :returns (new-weight natp)
  :parents (collation-element-table-changes)
  :short "Move a weight by a list of shifts."
  :long
  (xdoc::topstring
   (xdoc::p
    "The weight 0 stays 0, which is what makes a weight ignorable
     [UTS #10, UTS10-D8].
     Another weight moves by the last shift of the list
     whose first weight is at most the weight
     (see @(tsee collation-weight-shift-of)),
     or stays where it is if there is none."))
  (if (zp weight)
      0
    (nfix (+ (nfix weight) (collation-weight-shift-of weight shifts 0))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-renumber
  ((element collation-element-p)
   (primary-shifts collation-weight-shift-listp)
   (secondary-shifts collation-weight-shift-listp)
   (tertiary-shifts collation-weight-shift-listp))
  :returns (new-element collation-element-p)
  :parents (collation-element-table-changes)
  :short "Move the weights of a collation element,
          each by the shifts of its level."
  (b* (((collation-element element) element))
    (collation-element
     element.variable
     (collation-weight-renumber element.primary primary-shifts)
     (collation-weight-renumber element.secondary secondary-shifts)
     (collation-weight-renumber element.tertiary tertiary-shifts)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-list-renumber
  ((elements collation-element-listp)
   (primary-shifts collation-weight-shift-listp)
   (secondary-shifts collation-weight-shift-listp)
   (tertiary-shifts collation-weight-shift-listp))
  :returns (new-elements collation-element-listp)
  :parents (collation-element-table-changes)
  :short "Move the weights of a list of collation elements."
  (if (endp elements)
      nil
    (cons (collation-element-renumber (car elements)
                                      primary-shifts
                                      secondary-shifts
                                      tertiary-shifts)
          (collation-element-list-renumber (cdr elements)
                                           primary-shifts
                                           secondary-shifts
                                           tertiary-shifts)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mapping-list-alist
  ((mappings collation-element-mapping-listp))
  :returns (alist alistp
                  :hints (("Goal" :induct t :in-theory (enable alistp))))
  :parents (collation-element-tables)
  :short "The alist of a list of mappings,
          from the code points of each mapping to its collation elements."
  (if (endp mappings)
      nil
    (cons (cons (collation-element-mapping->code-points (car mappings))
                (collation-element-mapping->elements (car mappings)))
          (collation-element-mapping-list-alist (cdr mappings))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mapping-list-table
  ((mappings collation-element-mapping-listp))
  :returns (table tmap::mapp)
  :parents (collation-element-tables)
  :short "The collation element table of a list of mappings."
  :long
  (xdoc::topstring
   (xdoc::p
    "If two mappings of the list have the same code points,
     the table has the one that comes first.
     The books that build tables
     check that the result is a @(tsee collation-element-table)
     and that it has as many mappings as the list."))
  (tmap::update-from-alist (collation-element-mapping-list-alist mappings)
                           nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mappings-change-loop
  ((removed code-point-list-listp)
   (replaced tmap::mapp)
   (primary-shifts collation-weight-shift-listp)
   (secondary-shifts collation-weight-shift-listp)
   (tertiary-shifts collation-weight-shift-listp)
   (mappings collation-element-mapping-listp))
  :returns (new-mappings collation-element-mapping-listp)
  :parents (collation-element-mappings-change)
  :short "The mappings of a list whose code points are neither removed
          nor replaced, with their weights moved."
  (b* (((when (endp mappings)) nil)
       ((collation-element-mapping mapping) (car mappings))
       (rest (collation-element-mappings-change-loop removed
                                                     replaced
                                                     primary-shifts
                                                     secondary-shifts
                                                     tertiary-shifts
                                                     (cdr mappings)))
       ((mv replacedp &) (tmap::lookup? mapping.code-points replaced))
       ((when (or replacedp
                  (member-equal mapping.code-points removed)))
        rest))
    (cons (collation-element-mapping
           mapping.code-points
           (collation-element-list-renumber mapping.elements
                                            primary-shifts
                                            secondary-shifts
                                            tertiary-shifts))
          rest))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mappings-change
  ((removed code-point-list-listp)
   (changes collation-element-mapping-listp)
   (primary-shifts collation-weight-shift-listp)
   (secondary-shifts collation-weight-shift-listp)
   (tertiary-shifts collation-weight-shift-listp)
   (mappings collation-element-mapping-listp))
  :returns (new-mappings collation-element-mapping-listp)
  :parents (collation-element-table-changes)
  :short "Apply changes to a list of mappings."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the mappings of the list
     whose code points are neither in the list of removed code points
     nor those of a mapping of the changes,
     with their weights moved by the shifts of each level,
     followed by the mappings of the changes,
     which are the mappings that are added
     and the mappings whose collation elements change
     in other ways than by the shifts."))
  (append (collation-element-mappings-change-loop
           removed
           (collation-element-mapping-list-table changes)
           primary-shifts
           secondary-shifts
           tertiary-shifts
           mappings)
          (collation-element-mapping-list-fix changes))
  :hooks nil)
