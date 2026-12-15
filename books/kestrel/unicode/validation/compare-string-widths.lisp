; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../string-display-width")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the widths of strings
; of this library (the function string-display-width)
; with those that the Rust crate unicode-width gives,
; on test cases that are read from a file.
; The program in the directory rust-string-widths writes such a file:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points width width-east-asian)
;
; where code-points is a string, width is the number of columns
; that the crate gives it outside an East Asian context,
; and width-east-asian the number that it gives it in such a context.
; The function counts the cases where the two widths of this library
; are the same, and prints the others, up to ten of them.

(program)

(defun compare-string-widths-cases (cases ver same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (cps (first case))
                (ours (list (string-display-width cps nil ver)
                            (string-display-width cps t ver))))
             (if (equal ours (cdr case))
                 (compare-string-widths-cases (cdr cases) ver
                                              (+ 1 same) different)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1, there ~x2~%"
                         cps ours (cdr case)))
                (compare-string-widths-cases (cdr cases) ver
                                             same (+ 1 different))))))))

; Compare the cases of a file.  For example:
;   (compare-string-widths (version-v16.0.0) "/tmp/widths-16.lsp" state)

(defun compare-string-widths (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (cw "Cannot read the cases from ~s0.~%" filename)
                state))
       (cases (car objects))
       ((mv same different)
        (compare-string-widths-cases cases ver 0 0)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
                (len cases) same different)
            state)))
