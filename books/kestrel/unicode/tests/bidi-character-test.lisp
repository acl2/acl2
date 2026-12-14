; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conformance test of the Unicode Bidirectional Algorithm
; on characters, BidiCharacterTest.txt: every line of the file
; of each supported version, with the properties of its code points
; in that version.  The book reads the files
; from ../data/tests/bidi-character-test.tar.xz (see the book test-archives).


(in-package "UNICODE")

(include-book "bidi-test-types")
(include-book "test-archives")
(include-book "../bidi-reordering")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "std/typed-lists/string-listp" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable nfix natp)))

; (depends-on "../data/tests/bidi-character-test.tar.xz")


; Reading the file.

; The line of the test that a line of the file is, or nil if it is not one:
; the code points, the direction of the paragraph, the paragraph embedding
; level, the levels and the order of display, separated by semicolons.

(define bidi-character-test-parse-line ((line stringp))
  :returns (test-line? (implies test-line?
                                (bidi-character-test-line-p test-line?)))
  (b* ((fields (test-file-fields line))
       ((unless (equal (len fields) 5)) nil)
       ((mv erp1 cps) (test-file-code-points (test-file-words (nth 0 fields))))
       ((mv erp2 directions)
        (test-file-naturals (test-file-words (nth 1 fields))))
       ((mv erp3 paragraph-levels)
        (test-file-naturals (test-file-words (nth 2 fields))))
       ((mv erp4 levels) (bidi-test-levels (test-file-words (nth 3 fields))))
       ((mv erp5 order) (test-file-naturals (test-file-words (nth 4 fields))))
       (direction (and (consp directions)
                       (atom (cdr directions))
                       (first directions)))
       (paragraph-level (and (consp paragraph-levels)
                             (atom (cdr paragraph-levels))
                             (first paragraph-levels)))
       ((unless (and (not erp1) (not erp2) (not erp3) (not erp4) (not erp5)
                     (consp cps)
                     (natp direction)
                     (<= direction 2)
                     (natp paragraph-level)
                     (equal (len levels) (len cps))))
        nil))
    (bidi-character-test-line cps direction paragraph-level levels order))
  :hooks nil)

; The lines of the test that LINES, lines with data of the file, are, after
; those of TEST-LINES, which are in reverse order.  The first result is the
; first line that is not a line of the test; nil if there is none.

(define bidi-character-test-parse-lines
  ((lines string-listp)
   (test-lines bidi-character-test-line-listp))
  :returns (mv (bad-line (or (null bad-line) (stringp bad-line))
                         :rule-classes :type-prescription)
               (all-test-lines bidi-character-test-line-listp
                               :hyp :guard))
  (b* (((when (endp lines)) (mv nil (rev test-lines)))
       (line (acl2::str-fix (car lines)))
       (test-line (bidi-character-test-parse-line line))
       ((unless test-line) (mv line nil)))
    (bidi-character-test-parse-lines (cdr lines) (cons test-line test-lines)))
  :hooks nil)

; The lines of the test that the text of the file has, in order.  The first
; result is nil, or the first line of the text that is not a line of the
; test.

(define bidi-character-test-parse ((text stringp))
  :returns (mv (bad-line (or (null bad-line) (stringp bad-line))
                         :rule-classes :type-prescription)
               (test-lines bidi-character-test-line-listp))
  (bidi-character-test-parse-lines (test-file-data-lines text) nil)
  :hooks nil)


; Running the test.

; Check one line: the paragraph embedding level,
; the levels and the order of display.
; The direction of the paragraph is given as in the file:
; 0 for left to right, 1 for right to left,
; 2 for the direction that rules P2 and P3 find.

(define bidi-character-test-passes-p ((test-line bidi-character-test-line-p)
                                      (ver versionp))
  :returns (yes/no booleanp)
  (b* (((bidi-character-test-line line) test-line)
       (direction (case line.direction
                    (0 (paragraph-direction-left-to-right))
                    (1 (paragraph-direction-right-to-left))
                    (otherwise (paragraph-direction-first-strong)))))
    (and (equal (bidi-paragraph-embedding-level
                 (code-points-to-bidi-chars line.code-points ver)
                 direction)
                line.paragraph-level)
         (equal (bidi-levels line.code-points direction ver) line.levels)
         (equal (bidi-display-order line.code-points direction ver)
                line.order)))
  :hooks nil)

; The number of the lines of a list that fail, added to FAILURES.

(define bidi-character-test-failures
  ((test-lines bidi-character-test-line-listp)
   (ver versionp)
   (failures natp))
  :returns (new-failures natp :rule-classes (:rewrite :type-prescription)
                         :hints (("Goal" :induct t)))
  (if (endp test-lines)
      (lnfix failures)
    (bidi-character-test-failures
     (cdr test-lines)
     ver
     (if (bidi-character-test-passes-p (car test-lines) ver)
         (lnfix failures)
       (+ 1 (lnfix failures)))))
  :hooks nil)

; For each version, given as its string and its value, read its file from
; the archive and run the test on it: the version, the number of lines and
; the number of lines that fail.  The first result is nil, or a message.

(defun bidi-character-test-run (versions state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((when (endp versions)) (mv nil nil state))
       ((cons version ver) (car versions))
       (name (concatenate 'string version "/BidiCharacterTest.txt"))
       ((mv erp texts state)
        (test-archive-files "bidi-character-test.tar.xz" (list name) state))
       ((when erp) (mv erp nil state))
       ((mv bad-line test-lines) (bidi-character-test-parse (car texts)))
       ((when bad-line)
        (mv (msg "~s0 has a line that is not a line of the test: ~x1."
                 name bad-line)
            nil
            state))
       ((mv erp results state)
        (bidi-character-test-run (cdr versions) state)))
    (mv erp
        (cons (list version
                    (len test-lines)
                    (bidi-character-test-failures test-lines ver 0))
              results)
        state)))


(local (comp t)) ; GCL needs compiled recursion for the full list.

(make-event
 (b* (((mv erp results state)
       (bidi-character-test-run (list (cons "16.0.0" (version-v16.0.0))
                                      (cons "17.0.0" (version-v17.0.0))
                                      (cons "18.0.0" (version-v18.0.0)))
                                state))
      ((when erp) (er soft 'bidi-character-test "~@0" erp)))
   (value `(defconst *bidi-character-test-results* ',results))))

; The file of each version has 91,707 lines, and no line fails.

(assert-event
 (equal *bidi-character-test-results*
        '(("16.0.0" 91707 0)
          ("17.0.0" 91707 0)
          ("18.0.0" 91707 0))))
