; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../restriction-levels")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the restriction levels
; of this library (the function detect-restriction-level)
; with those that another implementation gives,
; on test cases that are read from a file.
; The script icu-restriction-levels.py writes such a file with ICU,
; and the program in the directory rust-restriction-levels writes one
; with the Rust crate unicode-security:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points level)
;
; where code-points is a string and level is its restriction level,
; from 1 (ASCII-Only) to 6 (Unrestricted),
; as the other implementation gives it.
; The profile is either the General Security Profile
; or no profile, which is the list of one range of all code points.
; The function counts the cases where the level of this library
; is the same, and prints how many differ for each pair of levels,
; with up to three of the strings for each pair.

(program)

(defun compare-restriction-levels-cases (cases profile ver same differences)
  (cond ((endp cases) (mv same differences))
        (t (b* ((case (car cases))
                (cps (first case))
                (here (restriction-level-number
                       (detect-restriction-level cps profile ver)))
                (there (second case)))
             (if (equal here there)
                 (compare-restriction-levels-cases (cdr cases) profile ver
                                                   (+ 1 same) differences)
               (b* ((pair (cons here there))
                    (count (nfix (cdr (assoc-equal pair differences)))))
                 (prog2$
                  (and (< count 3)
                       (cw "Different: ~x0~%  here ~x1, there ~x2~%"
                           cps here there))
                  (compare-restriction-levels-cases
                   (cdr cases) profile ver same
                   (put-assoc-equal pair (+ 1 count) differences)))))))))

; Compare the cases of a file.  PROFILE is :gsp or :all.  For example:
;   (compare-restriction-levels (version-v18.0.0) :gsp
;                               "/tmp/icu-levels-18-gsp.lsp" state)

(defun compare-restriction-levels (ver profile filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-restriction-levels
                    "Cannot read ~x0." filename)
                state))
       (ranges (if (eq profile :gsp)
                   (identifier-allowed-ranges ver)
                 (list (range 0 #x10FFFF))))
       ((mv same differences)
        (compare-restriction-levels-cases (car objects) ranges ver 0 nil)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%~
                 Differences by (here . there): ~x3~%"
                (len (car objects)) same (- (len (car objects)) same)
                differences)
            state)))
