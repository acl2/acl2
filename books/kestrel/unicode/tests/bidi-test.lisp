; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conformance test of the Unicode Bidirectional Algorithm
; on bidirectional classes, BidiTest.txt:
; every line of the file, in every paragraph direction that it asks for.
; The book reads the file of each supported version
; from ../data/tests/bidi-test.tar.xz (see the book test-archives).
; The files of the three versions have the same lines, which the test checks,
; and they have no code points, so the lines are tested once.


(in-package "UNICODE")

(include-book "bidi-test-types")
(include-book "test-archives")
(include-book "../bidi-reordering")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "std/typed-lists/string-listp" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable nfix natp)))

; (depends-on "../data/tests/bidi-test.tar.xz")


; Reading the file.

; The clauses of a COND that gives the class whose short name is NAME, or
; nil, made from the short names in *bidi-class-constructors*.

(defun bidi-test-class-clauses (name pairs)
  (declare (xargs :mode :program))
  (if (endp pairs)
      '((t nil))
    (cons `((equal ,name ,(car (car pairs))) (,(cdr (car pairs))))
          (bidi-test-class-clauses name (cdr pairs)))))

(defmacro bidi-test-class-cond (name)
  (cons 'cond (bidi-test-class-clauses name *bidi-class-constructors*)))

; The class whose short name, such as AL, a word of the file is, or nil.

(define bidi-test-class ((name stringp))
  :returns (class? (implies class? (bidi-class-p class?)))
  (bidi-test-class-cond name)
  :hooks nil)

; The classes that words of the file are.  The first result is t if a word
; is not the short name of a class.

(define bidi-test-classes ((words string-listp))
  :returns (mv (erp booleanp)
               (classes bidi-class-listp :hints (("Goal" :induct t))))
  (b* (((when (endp words)) (mv nil nil))
       (class (bidi-test-class (acl2::str-fix (car words))))
       ((unless class) (mv t nil))
       ((mv erp classes) (bidi-test-classes (cdr words))))
    (mv erp (cons class classes)))
  :hooks nil)

; Add a group to a list of groups, in reverse order, if it has inputs, with
; its inputs, which are in reverse order, put in order.

(define bidi-test-close-group ((group bidi-test-group-p)
                               (groups bidi-test-group-listp))
  :returns (new-groups bidi-test-group-listp)
  (b* (((bidi-test-group group))
       (groups (bidi-test-group-list-fix groups)))
    (if (consp group.inputs)
        (cons (change-bidi-test-group group :inputs (rev group.inputs))
              groups)
      groups))
  :hooks nil)

; The groups of lines of the test that LINES, lines with data of the file,
; make, when GROUPS are the groups before, in reverse order, GROUP the
; current group, whose inputs are in reverse order, and LEVELS and ORDER the
; values of the last lines @Levels: and @Reorder:.  The first result is the
; first line that is not a line of the test; nil if there is none.

(define bidi-test-parse-lines ((lines string-listp)
                               (levels bidi-level-option-listp)
                               (order nat-listp)
                               (group bidi-test-group-p)
                               (groups bidi-test-group-listp))
  :returns (mv (bad-line (or (null bad-line) (stringp bad-line))
                         :rule-classes :type-prescription)
               (all-groups bidi-test-group-listp))
  (b* (((when (endp lines))
        (mv nil (rev (bidi-test-close-group group groups))))
       (line (acl2::str-fix (car lines)))
       (words (test-file-words line))
       (head (and (consp words) (car words)))
       ((when (equal head "@Levels:"))
        (b* (((mv erp new-levels) (bidi-test-levels (cdr words)))
             ((when erp) (mv line nil)))
          (bidi-test-parse-lines (cdr lines) new-levels order group groups)))
       ((when (equal head "@Reorder:"))
        (b* (((mv erp new-order) (test-file-naturals (cdr words)))
             ((when erp) (mv line nil)))
          (bidi-test-parse-lines (cdr lines) levels new-order group groups)))
       (fields (test-file-fields line))
       ((unless (and (consp fields)
                     (consp (cdr fields))
                     (atom (cddr fields))))
        (mv line nil))
       ((mv erp classes) (bidi-test-classes (test-file-words (first fields))))
       ((mv erp2 numbers)
        (test-file-naturals (test-file-words (second fields))))
       (directions (and (consp numbers)
                        (atom (cdr numbers))
                        (first numbers)))
       ((unless (and (not erp)
                     (not erp2)
                     (consp classes)
                     (equal (len classes) (len levels))
                     (natp directions)
                     (<= 1 directions)
                     (<= directions 7)))
        (mv line nil))
       ((bidi-test-group group))
       ((when (and (consp group.inputs)
                   (equal group.levels (bidi-level-option-list-fix levels))
                   (equal group.order (acl2::nat-list-fix order))
                   (equal group.directions directions)))
        (bidi-test-parse-lines (cdr lines)
                               levels
                               order
                               (change-bidi-test-group
                                group
                                :inputs (cons classes group.inputs))
                               groups)))
    (bidi-test-parse-lines (cdr lines)
                           levels
                           order
                           (bidi-test-group levels order directions
                                            (list classes))
                           (bidi-test-close-group group groups)))
  :hooks nil)

; The groups of lines of the test that the text of the file has, in order.
; The first result is nil, or the first line of the text that is not a line
; of the test.

(define bidi-test-parse ((text stringp))
  :returns (mv (bad-line (or (null bad-line) (stringp bad-line))
                         :rule-classes :type-prescription)
               (groups bidi-test-group-listp))
  (bidi-test-parse-lines (test-file-data-lines text)
                         nil
                         nil
                         (bidi-test-group nil nil 0 nil)
                         nil)
  :hooks nil)


; Running the test.

; Check one input in one paragraph direction.

(define bidi-test-passes-p ((classes bidi-class-listp)
                            (paragraph-level natp)
                            (levels bidi-level-option-listp)
                            (order nat-listp))
  :returns (yes/no booleanp)
  (b* ((got (bidi-paragraph-levels (bidi-classes-to-chars classes)
                                   paragraph-level)))
    (and (equal got levels)
         (equal (bidi-order-of-levels got) order)))
  :hooks nil)

; The number of the paragraph directions of a group
; in which an input fails.  The directions are given as in the file:
; 1 for the direction that rules P2 and P3 find,
; 2 for left to right, 4 for right to left, added up.

(define bidi-test-input-failures ((classes bidi-class-listp)
                                  (group bidi-test-group-p))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  (b* (((bidi-test-group group)))
    (+ (if (and (logbitp 0 group.directions)
                (not (bidi-test-passes-p
                      classes
                      (bidi-first-strong-level classes nil)
                      group.levels
                      group.order)))
           1
         0)
       (if (and (logbitp 1 group.directions)
                (not (bidi-test-passes-p classes 0 group.levels group.order)))
           1
         0)
       (if (and (logbitp 2 group.directions)
                (not (bidi-test-passes-p classes 1 group.levels group.order)))
           1
         0)))
  :hooks nil)

; The number of failures of inputs of a group, added to FAILURES.

(define bidi-test-inputs-failures ((inputs bidi-class-list-listp)
                                   (group bidi-test-group-p)
                                   (failures natp))
  :returns (new-failures natp :rule-classes (:rewrite :type-prescription)
                         :hints (("Goal" :induct t)))
  (if (endp inputs)
      (lnfix failures)
    (bidi-test-inputs-failures
     (cdr inputs)
     group
     (+ (lnfix failures)
        (bidi-test-input-failures (bidi-class-list-fix (car inputs))
                                  group))))
  :hooks nil)

; The number of failures of a list of groups, added to FAILURES.

(define bidi-test-failures ((groups bidi-test-group-listp)
                            (failures natp))
  :returns (new-failures natp :rule-classes (:rewrite :type-prescription)
                         :hints (("Goal" :induct t)))
  (b* (((when (endp groups)) (lnfix failures))
       (group (car groups)))
    (bidi-test-failures
     (cdr groups)
     (bidi-test-inputs-failures (bidi-test-group->inputs group)
                                group
                                failures)))
  :hooks nil)

; The number of lines of the file in a list of groups, added to LINES,
; and the number of tests, counting each direction of each line,
; added to TESTS.

(define bidi-test-counts ((groups bidi-test-group-listp)
                          (lines natp)
                          (tests natp))
  :returns (mv (new-lines natp :rule-classes (:rewrite :type-prescription)
                          :hints (("Goal" :induct t)))
               (new-tests natp :rule-classes (:rewrite :type-prescription)
                          :hints (("Goal" :induct t))))
  (b* (((when (endp groups)) (mv (lnfix lines) (lnfix tests)))
       (group (car groups))
       (count (len (bidi-test-group->inputs group))))
    (bidi-test-counts
     (cdr groups)
     (+ (lnfix lines) count)
     (+ (lnfix tests)
        (* count (logcount (bidi-test-group->directions group))))))
  :hooks nil)

; The groups of lines of the file of a version, given as a string, read from
; the archive.  The first result is nil, or a message.

(defun bidi-test-read (version state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((name (concatenate 'string version "/BidiTest.txt"))
       ((mv erp texts state)
        (test-archive-files "bidi-test.tar.xz" (list name) state))
       ((when erp) (mv erp nil state))
       ((mv bad-line groups) (bidi-test-parse (car texts)))
       ((when bad-line)
        (mv (msg "~s0 has a line that is not a line of the test: ~x1."
                 name bad-line)
            nil
            state)))
    (mv nil groups state)))

; The number of lines and the number of tests of the file of 16.0.0, whether
; the files of 17.0.0 and 18.0.0 have the same lines, and the number of
; tests that fail.

(defun bidi-test-run (state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv erp groups state) (bidi-test-read "16.0.0" state))
       ((when erp) (mv erp nil state))
       ((mv erp groups-17 state) (bidi-test-read "17.0.0" state))
       ((when erp) (mv erp nil state))
       (same-17 (equal groups-17 groups))
       ((mv erp groups-18 state) (bidi-test-read "18.0.0" state))
       ((when erp) (mv erp nil state))
       (same-18 (equal groups-18 groups))
       ((mv lines tests) (bidi-test-counts groups 0 0)))
    (mv nil
        (list lines tests same-17 same-18 (bidi-test-failures groups 0))
        state)))


(local (comp t)) ; GCL needs compiled recursion for the full list.

(make-event
 (b* (((mv erp results state) (bidi-test-run state))
      ((when erp) (er soft 'bidi-test "~@0" erp)))
   (value `(defconst *bidi-test-results* ',results))))

; The file has 490,846 lines, which are 770,241 tests, counting each
; paragraph direction of each line; the files of 17.0.0 and 18.0.0 have the
; same lines as the file of 16.0.0; no test fails.

(assert-event (equal *bidi-test-results* '(490846 770241 t t 0)))
