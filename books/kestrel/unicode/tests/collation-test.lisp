; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conformance test of the Unicode Collation Algorithm [UTS #10, Section
; 12.2], for each supported version of Unicode: every line of the files
; CollationTest_NON_IGNORABLE_SHORT.txt and CollationTest_SHIFTED_SHORT.txt
; must sort at or above the line before it, with the strength :identical and
; the option :non-ignorable or :shifted (collation-test-options).  The lines
; of each file are counted, and the lines that sort below the line before them
; are listed, which must be none.  Two variants of the comparison are run too,
; and the lines that sort below the line before them are counted
; (collation-test-key): with the weight that U+FFFE has before 18.0.0 at the
; identical level, and without the level separator before the identical
; level, which [UTS #10, Section 7.3] does not say to append (S3.10).
;
; The book reads the two files of each version from
; ../data/tests/collation-test.tar.xz (see the book test-archives).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../collation")
(include-book "test-archives")

(local (include-book "std/typed-lists/string-listp" :dir :system))

(acl2::controlled-configuration)

; (depends-on "../data/tests/collation-test.tar.xz")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The options of the comparisons of the test.

(define collation-test-options ((shifted booleanp))
  :returns (options collation-options-p)
  (make-collation-options
   :variable-weighting (if shifted
                           (collation-variable-weighting-shifted)
                         (collation-variable-weighting-non-ignorable))
   :strength (collation-strength-identical)
   :backward-secondary nil)
  :hooks nil)

; The lists of code points of LINES, lines with data of a file, after those
; of CPSS, which are in reverse order.  The first result is the first line
; that is not a list of code points; nil if there is none.

(define collation-test-lines ((lines string-listp)
                              (cpss code-point-list-listp))
  :returns (mv (bad-line (or (null bad-line) (stringp bad-line))
                         :rule-classes :type-prescription)
               (all-cpss code-point-list-listp :hyp :guard))
  (b* (((when (endp lines)) (mv nil (rev cpss)))
       (line (acl2::str-fix (car lines)))
       ((mv erp cps) (test-file-code-points (test-file-words line)))
       ((when (or erp (atom cps))) (mv line nil)))
    (collation-test-lines (cdr lines) (cons cps cpss)))
  :hooks nil)

; The sort key of a list of code points with the options of the test, if
; VARIANT is :standard.  If it is :fffe, the same key but for the weights of
; the identical level, which are those of 17.0.0, where U+FFFE has no weight of
; its own; if it is :no-separator, the same key without the level separator
; before the identical level.

(define collation-test-key ((cps code-point-listp)
                            (ver versionp)
                            (shifted booleanp)
                            (variant (member-eq variant '(:standard
                                                         :fffe
                                                         :no-separator))))
  :returns (key nat-listp)
  (b* ((options (collation-test-options shifted))
       ((when (eq variant :standard)) (collation-sort-key cps ver options))
       (levels (collation-sort-key cps
                                   ver
                                   (change-collation-options
                                    options
                                    :strength
                                    (collation-strength-quaternary)))))
    (if (eq variant :fffe)
        (append levels
                (list 0)
                (collation-identical-weights (nfd cps ver)
                                             (version-v17.0.0)))
      (append levels
              (collation-identical-weights (nfd cps ver) ver))))
  :hooks nil)

; The lines of a list that sort below the line before them, after the line
; PREVIOUS, whose key is KEY, if there is one; in order.

(define collation-test-out-of-order ((cpss code-point-list-listp)
                                     (previous code-point-listp)
                                     (key nat-listp)
                                     (ver versionp)
                                     (shifted booleanp)
                                     (variant (member-eq variant
                                                         '(:standard
                                                           :fffe
                                                           :no-separator)))
                                     (failures code-point-list-listp))
  :returns (new-failures code-point-list-listp)
  (b* (((when (endp cpss)) (rev (code-point-list-list-fix failures)))
       (cps (code-point-list-fix (car cpss)))
       (new-key (collation-test-key cps ver shifted variant))
       (failures (if (and (consp previous)
                          (equal (sort-key-compare key new-key) :greater))
                     (cons cps (code-point-list-list-fix failures))
                   (code-point-list-list-fix failures))))
    (collation-test-out-of-order (cdr cpss) cps new-key ver shifted variant
                                 failures))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The number of lines of a file of the test, given as its name and its text,
; the lines that sort below the line before them, and the numbers of those
; that do so in the two variants of the comparison.  The first result is nil,
; or a message.

(defun collation-test-file (name text ver shifted)
  (declare (xargs :mode :program))
  (b* (((mv bad-line cpss)
        (collation-test-lines (test-file-data-lines text) nil))
       ((when bad-line)
        (mv (msg "~s0 has a line that is not a list of code points: ~x1."
                 name bad-line)
            nil)))
    (mv nil
        (list (len cpss)
              (collation-test-out-of-order cpss nil nil ver shifted
                                           :standard nil)
              (len (collation-test-out-of-order cpss nil nil ver shifted
                                                :fffe nil))
              (len (collation-test-out-of-order cpss nil nil ver shifted
                                                :no-separator nil))))))

; For each version, given as its string and its value, read the two files
; from the archive and test them.

(defun collation-test-run (versions state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((when (endp versions)) (mv nil nil state))
       ((cons string ver) (car versions))
       (names (list (concatenate 'string string
                                 "/CollationTest_NON_IGNORABLE_SHORT.txt")
                    (concatenate 'string string
                                 "/CollationTest_SHIFTED_SHORT.txt")))
       ((mv erp texts state)
        (test-archive-files "collation-test.tar.xz" names state))
       ((when erp) (mv erp nil state))
       ((mv erp non-ignorable)
        (collation-test-file (first names) (first texts) ver nil))
       ((when erp) (mv erp nil state))
       ((mv erp shifted)
        (collation-test-file (second names) (second texts) ver t))
       ((when erp) (mv erp nil state))
       ((mv erp rest state) (collation-test-run (cdr versions) state)))
    (mv erp
        (list* (list* string :non-ignorable non-ignorable)
               (list* string :shifted shifted)
               rest)
        state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (comp t)) ; GCL needs compiled recursion for the full list.

(make-event
 (b* (((mv erp results state)
       (collation-test-run (list (cons "16.0.0" (version-v16.0.0))
                                 (cons "17.0.0" (version-v17.0.0))
                                 (cons "18.0.0" (version-v18.0.0)))
                           state))
      ((when erp) (er soft 'collation-test "~@0" erp)))
   (value `(defconst *collation-test-results* ',results))))

; For each version and option: the number of lines, the lines that sort below
; the line before them, and the numbers of the lines that do so when U+FFFE has
; no weight of its own at the identical level and when there is no level
; separator before the identical level.

(assert-event
 (equal *collation-test-results*
        '(("16.0.0" :non-ignorable 206316 nil 0 0)
          ("16.0.0" :shifted 227831 nil 0 4737)
          ("17.0.0" :non-ignorable 208070 nil 0 0)
          ("17.0.0" :shifted 229860 nil 0 4814)
          ("18.0.0" :non-ignorable 212066 nil 4 0)
          ("18.0.0" :shifted 212066 nil 4 58))))
