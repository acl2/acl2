; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "collation-element-tables")
(include-book "versions")
(include-book "combining-classes")

(include-book "data/v16.0.0/allkeys")
(include-book "data/v17.0.0/allkeys")
(include-book "data/v18.0.0/allkeys")

(local (include-book "std/lists/last" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ ducet
  :parents (collation)
  :short "The Default Unicode Collation Element Table (DUCET)
          [UTS #10, Section 6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The DUCET of a version is the file @('allkeys.txt')
     of that version of [UTS #10]:
     its lines @('@implicitweights')
     (see @(tsee implicit-weights-range))
     and its mappings (see @(tsee collation-element-mapping)),
     which the generated books under @('data/') have
     (see @(see collation-element-rows)
     and @(see collation-element-table-changes)).
     The mappings of 16.0.0 are in the order of the file;
     those of a later version are in another order,
     which does not matter: what the algorithm uses
     is the table that maps the code points of each mapping
     to its collation elements (see @(tsee ducet-table)).")
   (xdoc::p
    "Here we also check, for each supported version,
     the well-formedness conditions of [UTS #10, Section 5]:
     see @(see ducet-well-formedness)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ducet-mappings ((ver versionp))
  :returns (mappings collation-element-mapping-listp)
  :short "The mappings of the DUCET, in a version of Unicode."
  (version-case ver
                :v16.0.0 *allkeys-v16.0.0*
                :v17.0.0 *allkeys-v17.0.0*
                :v18.0.0 *allkeys-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ducet-implicit-weights ((ver versionp))
  :returns (ranges implicit-weights-range-listp)
  :short "The lines @('@implicitweights') of the DUCET,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *allkeys-implicit-weights-v16.0.0*
                :v17.0.0 *allkeys-implicit-weights-v17.0.0*
                :v18.0.0 *allkeys-implicit-weights-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defconst *ducet-table-v16.0.0*
  (collation-element-mapping-list-table *allkeys-v16.0.0*))

(defconst *ducet-table-v17.0.0*
  (collation-element-mapping-list-table *allkeys-v17.0.0*))

(defconst *ducet-table-v18.0.0*
  (collation-element-mapping-list-table *allkeys-v18.0.0*))

(define ducet-table ((ver versionp))
  :returns (table collation-element-tablep
                  :hints (("Goal" :in-theory
                           (enable ducet-mappings
                                   version-fix-in-terms-of-version-case))))
  :short "The DUCET as a collation element table,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table maps the code points of each mapping
     to its collation elements.
     It has as many mappings as the list:
     no two mappings of the DUCET have the same code points
     (the theorem @('size-of-ducet-table'))."))
  (mbe :logic (collation-element-mapping-list-table (ducet-mappings ver))
       :exec (version-case ver
                           :v16.0.0 *ducet-table-v16.0.0*
                           :v17.0.0 *ducet-table-v17.0.0*
                           :v18.0.0 *ducet-table-v18.0.0*))
  :guard-hints (("Goal" :in-theory (enable ducet-mappings)))
  :hooks (:fix)
  ///
  (defrule size-of-ducet-table
    (equal (tmap::size (ducet-table ver))
           (len (ducet-mappings ver)))
    :enable (ducet-table ducet-mappings)))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mapping-list-max-length
  ((mappings collation-element-mapping-listp))
  :returns (n natp)
  :parents (ducet-max-length)
  :short "The largest number of code points of a mapping of a list."
  (if (endp mappings)
      0
    (max (len (collation-element-mapping->code-points (car mappings)))
         (collation-element-mapping-list-max-length (cdr mappings))))
  :hooks (:fix))

(local (comp t)) ; GCL needs compiled recursion for the full list.

; The second pass of certify-book evaluates a defconst again, without the
; local (comp t) above, while it keeps the expansion of a make-event.

(make-event
 `(defconst *ducet-max-length-v16.0.0*
    ,(collation-element-mapping-list-max-length *allkeys-v16.0.0*)))

(make-event
 `(defconst *ducet-max-length-v17.0.0*
    ,(collation-element-mapping-list-max-length *allkeys-v17.0.0*)))

(make-event
 `(defconst *ducet-max-length-v18.0.0*
    ,(collation-element-mapping-list-max-length *allkeys-v18.0.0*)))

(define ducet-max-length ((ver versionp))
  :returns (n natp)
  :short "The largest number of code points of a mapping of the DUCET,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is 3 in each supported version
     (the theorem @('ducet-max-length-value'))."))
  (mbe :logic (collation-element-mapping-list-max-length (ducet-mappings ver))
       :exec (version-case ver
                           :v16.0.0 *ducet-max-length-v16.0.0*
                           :v17.0.0 *ducet-max-length-v17.0.0*
                           :v18.0.0 *ducet-max-length-v18.0.0*))
  :guard-hints (("Goal" :in-theory (enable ducet-mappings)))
  :hooks (:fix)
  ///
  (defrulel ducet-max-length-at-version-fix
    (b* ((ver (version-fix ver)))
      (equal (ducet-max-length ver) 3))
    :rule-classes nil
    :enable (ducet-max-length
             ducet-mappings
             version-fix-in-terms-of-version-case))
  (defrule ducet-max-length-value
    (equal (ducet-max-length ver) 3)
    :rule-classes nil
    :use ducet-max-length-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ ducet-well-formedness
  :short "The well-formedness conditions of [UTS #10, Section 5]
          on the DUCET of each supported version."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #10, Section 5] lists five conditions,
     WF1 to WF5, that a well-formed collation element table meets.
     The DUCET of each supported version meets WF1 to WF4,
     with the exception that [UTS #10, Section 9.2] makes for WF1;
     it meets WF5 from 18.0.0 on.
     [UTS #10, Section 6.7] says that versions of the DUCET
     before UCA 18.0 do not meet WF5,
     for want of the contractions of
     U+0FB2 TIBETAN SUBJOINED LETTER RA
     and of U+0FB3 TIBETAN SUBJOINED LETTER LA
     with U+0F71 TIBETAN VOWEL SIGN AA:
     the two contractions of 16.0.0 and 17.0.0 that break WF5
     are those of these pairs with U+0F80 TIBETAN VOWEL SIGN REVERSED I.
     Each check is evaluated over all the mappings of a version."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(define implicit-lead-weight-p ((weight natp))
  :returns (yes/no booleanp)
  :short "Check if a primary weight is between FB00 and FBFF."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first weights of implicit weights, @('AAAA'),
     are in this range [UTS #10, Section 10.1.3];
     the highest is @('FBE1'), for unassigned code points.
     The trailing weights, which come after them,
     start at @('FC00') [UTS #10, Section 10.1.4]."))
  (and (<= #xFB00 (nfix weight))
       (< (nfix weight) #xFC00))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-wf1-p ((element collation-element-p))
  :returns (yes/no booleanp)
  :short "Check if a collation element meets
          the well-formedness condition WF1 [UTS #10, Section 5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it has no zero weight at a level
     and a weight other than zero at the level before."))
  (b* (((collation-element element) element))
    (and (or (not (zp element.secondary))
             (zp element.primary))
         (or (not (zp element.tertiary))
             (zp element.secondary))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-wf1-p ((elements collation-element-listp)
                                  (previous-primary natp))
  :returns (yes/no booleanp)
  :short "Check if the collation elements of a mapping
          meet the well-formedness condition WF1 [UTS #10, Section 5],
          with the exception of [UTS #10, Section 9.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #10, Section 9.2] allows a collation element
     whose secondary and tertiary weights are zero
     to come after one whose primary weight is too large
     to be held in one collation element:
     the two primary weights are the two units of one weight.
     The DUCET has such pairs for the implicit weights,
     such as @('[.FB40.0020.0004][.CE00.0000.0000]')
     for U+2F00 KANGXI RADICAL ONE,
     whose second collation element does not meet WF1.
     Here the exception is for a collation element
     whose secondary and tertiary weights are zero,
     after one whose primary weight is the first weight
     of implicit weights (see @(tsee implicit-lead-weight-p)).
     The second argument is the primary weight
     of the collation element before the list,
     which is 0 at the start of a mapping."))
  (b* (((when (endp elements)) t)
       ((collation-element element) (car elements))
       (continuation (and (zp element.secondary)
                          (zp element.tertiary)
                          (implicit-lead-weight-p previous-primary))))
    (and (or continuation
             (collation-element-wf1-p (car elements)))
         (collation-elements-wf1-p (cdr elements) element.primary)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mapping-list-wf1-p
  ((mappings collation-element-mapping-listp))
  :returns (yes/no booleanp)
  :short "Check if the mappings of a list meet
          the well-formedness condition WF1 [UTS #10, Section 5],
          with the exception of [UTS #10, Section 9.2]."
  (or (endp mappings)
      (and (collation-elements-wf1-p
            (collation-element-mapping->elements (car mappings))
            0)
           (collation-element-mapping-list-wf1-p (cdr mappings))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mapping-list-elements
  ((mappings collation-element-mapping-listp))
  :returns (elements collation-element-listp)
  :short "The collation elements of the mappings of a list."
  (if (endp mappings)
      nil
    (append (collation-element-mapping->elements (car mappings))
            (collation-element-mapping-list-elements (cdr mappings))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-level-max ((elements collation-element-listp)
                                      (kind (member-eq kind '(:primary
                                                              :secondary)))
                                      (level (member level '(2 3))))
  :returns (max natp :rule-classes :type-prescription)
  :short "The largest weight at level 2 or 3
          of the primary collation elements of a list,
          or of its primary and secondary collation elements."
  :long
  (xdoc::topstring
   (xdoc::p
    "A primary collation element has a primary weight other than zero,
     and a secondary collation element has a primary weight of zero
     and a secondary weight other than zero
     [UTS #10, UTS10-D9 and UTS10-D10].
     The kind @(':primary') takes the primary collation elements,
     and the kind @(':secondary') takes
     the primary and the secondary collation elements.
     The result is 0 if there are none."))
  (b* (((when (endp elements)) 0)
       ((collation-element element) (car elements))
       (rest (collation-elements-level-max (cdr elements) kind level))
       ((unless (or (not (zp element.primary))
                    (and (eq kind :secondary)
                         (not (zp element.secondary)))))
        rest))
    (max (if (equal level 2) element.secondary element.tertiary)
         rest))
  :verify-guards :after-returns
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-level-min ((elements collation-element-listp)
                                      (level (member level '(2 3))))
  :returns (min? (or (natp min?) (null min?))
                 :rule-classes :type-prescription)
  :short "The smallest weight at level 2 of the secondary collation elements
          of a list, or at level 3 of its tertiary collation elements."
  :long
  (xdoc::topstring
   (xdoc::p
    "A secondary collation element has a primary weight of zero
     and a secondary weight other than zero,
     and a tertiary collation element has primary and secondary weights
     of zero and a tertiary weight other than zero
     [UTS #10, UTS10-D10 and UTS10-D11].
     The result is @('nil') if there are none."))
  (b* (((when (endp elements)) nil)
       ((collation-element element) (car elements))
       (rest (collation-elements-level-min (cdr elements) level))
       (weight (if (equal level 2) element.secondary element.tertiary))
       ((unless (and (zp element.primary)
                     (if (equal level 2)
                         (not (zp element.secondary))
                       (and (zp element.secondary)
                            (not (zp element.tertiary))))))
        rest))
    (if rest (min weight rest) weight))
  :verify-guards :after-returns
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-wf2-p ((elements collation-element-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of collation elements meets
          the well-formedness condition WF2 [UTS #10, Section 5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if the secondary weights of its secondary collation elements
     are above those of all its primary collation elements,
     and the tertiary weights of its tertiary collation elements
     are above those of all its primary and secondary collation elements."))
  (b* ((min2 (collation-elements-level-min elements 2))
       (min3 (collation-elements-level-min elements 3)))
    (and (or (null min2)
             (< (collation-elements-level-max elements :primary 2) min2))
         (or (null min3)
             (< (collation-elements-level-max elements :secondary 3) min3))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-wf3-p ((elements collation-element-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of collation elements meets
          the well-formedness condition WF3 [UTS #10, Section 5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if none of its variable collation elements
     has a primary weight of zero."))
  (or (endp elements)
      (and (not (and (collation-element->variable (car elements))
                     (zp (collation-element->primary (car elements)))))
           (collation-elements-wf3-p (cdr elements))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-variable-range ((elements collation-element-listp))
  :returns (mv (low natp :rule-classes :type-prescription)
               (high natp :rule-classes :type-prescription))
  :short "The smallest and the largest primary weight
          of the variable collation elements of a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('(mv 1 0)') if there are none."))
  (b* (((when (endp elements)) (mv 1 0))
       ((collation-element element) (car elements))
       ((mv low high) (collation-elements-variable-range (cdr elements)))
       ((unless element.variable) (mv low high))
       ((when (< high low)) (mv element.primary element.primary)))
    (mv (min low element.primary) (max high element.primary)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-in-range-variable-p
  ((elements collation-element-listp) (low natp) (high natp))
  :returns (yes/no booleanp)
  :short "Check if the collation elements of a list
          whose primary weights are between two weights
          are variable."
  (or (endp elements)
      (and (b* (((collation-element element) (car elements)))
             (or element.variable
                 (< element.primary (nfix low))
                 (< (nfix high) element.primary)))
           (collation-elements-in-range-variable-p (cdr elements) low high)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-elements-wf4-p ((elements collation-element-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of collation elements meets
          the well-formedness condition WF4 [UTS #10, Section 5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if a collation element whose primary weight
     is between those of two variable collation elements
     is variable.
     So the primary weights of the variable collation elements
     are not interleaved with those of the others
     [UTS #10, Section 4.2]:
     it is the same to check that the collation elements
     whose primary weights are between
     the smallest and the largest primary weight
     of the variable collation elements are variable."))
  (b* (((mv low high) (collation-elements-variable-range elements)))
    (collation-elements-in-range-variable-p elements low high))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mapping-wf5-p
  ((mapping collation-element-mapping-p)
   (table collation-element-tablep)
   (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a mapping meets
          the well-formedness condition WF5 [UTS #10, Section 5],
          in a table and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if the mapping is a contraction
     of more than two code points whose last code point is a non-starter
     (see @(tsee starter-p)),
     the table has a mapping of the code points without the last one."))
  (b* ((cps (collation-element-mapping->code-points mapping))
       ((unless (and (< 2 (len cps))
                     (not (starter-p (car (last cps)) ver))))
        t)
       ((mv in? &) (tmap::lookup? (butlast cps 1)
                                  (collation-element-table-fix table))))
    in?)
  :guard-hints (("Goal" :in-theory (enable len)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mapping-list-wf5-failures
  ((mappings collation-element-mapping-listp)
   (table collation-element-tablep)
   (ver versionp))
  :returns (failures code-point-list-listp)
  :short "The code points of the mappings of a list
          that do not meet the well-formedness condition WF5
          [UTS #10, Section 5],
          in a table and in a version of Unicode."
  (cond ((endp mappings) nil)
        ((collation-element-mapping-wf5-p (car mappings) table ver)
         (collation-element-mapping-list-wf5-failures (cdr mappings)
                                                      table
                                                      ver))
        (t (cons (collation-element-mapping->code-points (car mappings))
                 (collation-element-mapping-list-wf5-failures (cdr mappings)
                                                              table
                                                              ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(local (comp t)) ; GCL needs compiled recursion for the full list.

(defrulel ducet-well-formed-at-version-fix
  (b* ((ver (version-fix ver))
       (mappings (ducet-mappings ver))
       (elements (collation-element-mapping-list-elements mappings)))
    (and (collation-element-mapping-list-wf1-p mappings)
         (collation-elements-wf2-p elements)
         (collation-elements-wf3-p elements)
         (collation-elements-wf4-p elements)
         (equal (collation-element-mapping-list-wf5-failures
                 mappings (ducet-table ver) ver)
                (if (version<= (version-v18.0.0) ver)
                    nil
                  '((#x0FB2 #x0F71 #x0F80)
                    (#x0FB3 #x0F71 #x0F80))))))
  :rule-classes nil
  :enable version-fix-in-terms-of-version-case)

(defrule ducet-wf1
  (collation-element-mapping-list-wf1-p (ducet-mappings ver))
  :use ducet-well-formed-at-version-fix)

(defrule ducet-wf2
  (collation-elements-wf2-p
   (collation-element-mapping-list-elements (ducet-mappings ver)))
  :use ducet-well-formed-at-version-fix)

(defrule ducet-wf3
  (collation-elements-wf3-p
   (collation-element-mapping-list-elements (ducet-mappings ver)))
  :use ducet-well-formed-at-version-fix)

(defrule ducet-wf4
  (collation-elements-wf4-p
   (collation-element-mapping-list-elements (ducet-mappings ver)))
  :use ducet-well-formed-at-version-fix)

(defrule ducet-wf5
  (equal (collation-element-mapping-list-wf5-failures
          (ducet-mappings ver) (ducet-table ver) ver)
         (if (version<= (version-v18.0.0) ver)
             nil
           '((#x0FB2 #x0F71 #x0F80)
             (#x0FB3 #x0F71 #x0F80))))
  :use ducet-well-formed-at-version-fix)
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define collation-element-mappings-with-other-elements
  ((mappings collation-element-mapping-listp)
   (table collation-element-tablep))
  :returns (n natp)
  :parents (collation-element-table-changes)
  :short "The number of the mappings of a list
          whose code points a table maps to other collation elements."
  :long
  (xdoc::topstring
   (xdoc::p
    "Of the 39,407 mappings of the DUCET of 16.0.0,
     36,394 have other collation elements in the DUCET of 17.0.0
     (the theorem @('ducet-mappings-with-other-elements-in-17.0.0'))."))
  (b* (((when (endp mappings)) 0)
       ((collation-element-mapping mapping) (car mappings))
       ((mv in? elements) (collation-element-table-lookup mapping.code-points
                                                          table))
       (rest (collation-element-mappings-with-other-elements (cdr mappings)
                                                             table)))
    (if (and in? (not (equal elements mapping.elements)))
        (1+ rest)
      rest))
  :hooks (:fix))

(local (comp t)) ; GCL needs compiled recursion for the full list.

(defrule ducet-mappings-with-other-elements-in-17.0.0
  (equal (collation-element-mappings-with-other-elements
          (ducet-mappings (version-v16.0.0))
          (ducet-table (version-v17.0.0)))
         36394)
  :rule-classes nil)
