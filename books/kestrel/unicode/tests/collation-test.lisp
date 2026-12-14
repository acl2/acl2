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
; The two files of a version are in ../data/v<version>/collation-test.tar.xz,
; which this book unpacks with tar into the same directory when it is
; certified: that is why it has a trust tag.  The unpacked files are not part
; of the library (see ../data/.gitignore).  Certifying this book needs a tar
; that reads files compressed with xz, such as the tar of macOS, or GNU tar
; with the program xz.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../collation")

(include-book "std/strings/hex" :dir :system)
(include-book "std/strings/strtok" :dir :system)

(acl2::controlled-configuration)

(defttag :unicode-collation-test)

; (depends-on "../data/v16.0.0/collation-test.tar.xz")
; (depends-on "../data/v17.0.0/collation-test.tar.xz")
; (depends-on "../data/v18.0.0/collation-test.tar.xz")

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

; The code points of the words of a line, each of four to six hex digits;
; the first result is t if a word is not one.

(define collation-test-code-points ((words string-listp))
  :returns (mv (erp booleanp)
               (cps code-point-listp
                    :hints (("Goal" :induct t
                             :in-theory (enable code-point-p)))))
  (b* (((when (endp words)) (mv nil nil))
       (word (car words))
       (value (str::strval16 word))
       ((unless (and value
                     (<= 4 (length word))
                     (<= (length word) 6)
                     (<= value #x10FFFF)))
        (mv t nil))
       ((mv erp cps) (collation-test-code-points (cdr words))))
    (mv erp (cons value cps)))
  :guard-hints (("Goal" :in-theory (enable code-point-p string-listp)))
  :hooks nil)

; The lists of code points of the lines of a file, without the lines of
; comments, which start with #; the first result is t if a line is not a
; list of code points.

(define collation-test-lines ((lines string-listp))
  :returns (mv (erp booleanp)
               (cpss code-point-list-listp))
  (b* (((when (endp lines)) (mv nil nil))
       (line (car lines))
       ((when (and (< 0 (length line))
                   (eql (char line 0) #\#)))
        (collation-test-lines (cdr lines)))
       ((mv erp cps) (collation-test-code-points
                      (str::strtok line (list #\Space))))
       ((when (or erp (atom cps))) (mv t nil))
       ((mv erp cpss) (collation-test-lines (cdr lines))))
    (mv erp (cons cps cpss)))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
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

; Unpack the archive of the files of a version in the directory DIR, which is
; where the archive is.

(defun collation-test-unpack (dir state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((archive (concatenate 'string dir "collation-test.tar.xz"))
       ((mv erp & state)
        (sys-call+ "tar" (list "-xf" archive "-C" dir) state)))
    (mv (and erp
             (msg "Unpacking ~s0 with tar failed (exit status ~x1).  ~
                   Certifying this book needs a tar that reads files ~
                   compressed with xz, such as the tar of macOS, or GNU ~
                   tar with the program xz."
                  archive erp))
        state)))

; The number of lines of a file of the test in the directory DIR, the lines
; that sort below the line before them, and the numbers of those that do so in
; the two variants of the comparison.

(defun collation-test-file (dir name ver shifted state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((path (concatenate 'string dir name))
       (text (read-file-into-string path))
       ((unless (stringp text))
        (mv (msg "Cannot read ~s0." path) nil state))
       ((mv erp cpss)
        (collation-test-lines (str::strtok text (list #\Newline))))
       ((when erp)
        (mv (msg "~s0 has a line that is not a list of code points." path)
            nil
            state)))
    (mv nil
        (list (len cpss)
              (collation-test-out-of-order cpss nil nil ver shifted
                                           :standard nil)
              (len (collation-test-out-of-order cpss nil nil ver shifted
                                                :fffe nil))
              (len (collation-test-out-of-order cpss nil nil ver shifted
                                                :no-separator nil)))
        state)))

; For each version, given as its string and its value, unpack the archive and
; test the two files.

(defun collation-test-run (versions state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((when (endp versions)) (mv nil nil state))
       ((cons string ver) (car versions))
       (dir (concatenate 'string (cbd) "../data/v" string "/"))
       ((mv erp state) (collation-test-unpack dir state))
       ((when erp) (mv erp nil state))
       ((mv erp non-ignorable state)
        (collation-test-file dir "CollationTest_NON_IGNORABLE_SHORT.txt"
                             ver nil state))
       ((when erp) (mv erp nil state))
       ((mv erp shifted state)
        (collation-test-file dir "CollationTest_SHIFTED_SHORT.txt"
                             ver t state))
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
