; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../case-conversions")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the conversions of strings
; to lowercase and to uppercase of this library
; (the functions to-lowercase and to-uppercase)
; with those that another implementation gives,
; on test cases that are read from a file.
; The program in the directory rust-casing writes such a file
; with the standard library of Rust,
; and the script casing.py writes one with Python or with ICU:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points lowercase uppercase)
;
; where code-points is a string and lowercase and uppercase are
; its two conversions, as the other implementation gives them.
; The function counts the cases where both conversions of this library
; are the same, and prints the others, up to ten of them.

(program)

(defun compare-casing-cases (cases ver same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (cps (first case))
                (lower (to-lowercase cps ver))
                (upper (to-uppercase cps ver)))
             (if (and (equal lower (second case))
                      (equal upper (third case)))
                 (compare-casing-cases (cdr cases) ver (+ 1 same) different)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1 and ~x2,~%  there ~x3 ~
                          and ~x4~%"
                         cps lower upper (second case) (third case)))
                (compare-casing-cases (cdr cases) ver
                                      same (+ 1 different))))))))

; Compare the cases of a file.  For example:
;   (compare-casing (version-v17.0.0) "/tmp/casing-17.lsp" state)

(defun compare-casing (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-casing "Cannot read ~x0." filename)
                state))
       ((mv same different)
        (compare-casing-cases (car objects) ver 0 0)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
                (+ same different) same different)
            state)))
