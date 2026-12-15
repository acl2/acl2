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
(include-book "../tailored-case-conversions")
(include-book "../turkic-case-folding")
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
;
; The book also defines a function that compares the conversions of strings
; to titlecase of this library (the function to-titlecase)
; with those of ICU, which the script icu-titlecase.py writes,
; in a file of the same kind, whose cases have the form
;
;   (code-points titlecase).
;
; The book also defines a function that compares
; the case conversions tailored for a language of this library
; (the functions to-lowercase-for-language, to-uppercase-for-language
; and to-titlecase-for-language),
; for Lithuanian, Turkish and Azerbaijani,
; and its case foldings for Turkic languages
; (the functions to-turkic-casefold and to-turkic-simple-casefold),
; with those of ICU, which the script icu-tailored-casing.py writes,
; in a file of the same kind, whose cases have the form
;
;   (code-points
;    lt-lower lt-upper lt-title
;    tr-lower tr-upper tr-title
;    az-lower az-upper az-title
;    turkic-fold turkic-simple-fold).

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

;;;;;;;;;;;;;;;;;;;;

(defun compare-titlecase-cases (cases ver same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (cps (first case))
                (title (to-titlecase cps ver)))
             (if (equal title (second case))
                 (compare-titlecase-cases (cdr cases) ver
                                          (+ 1 same) different)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1,~%  there ~x2~%"
                         cps title (second case)))
                (compare-titlecase-cases (cdr cases) ver
                                         same (+ 1 different))))))))

; Compare the cases of a file.  For example:
;   (compare-titlecase (version-v18.0.0) "/tmp/titlecase-18.lsp" state)

(defun compare-titlecase (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-titlecase "Cannot read ~x0." filename)
                state))
       ((mv same different)
        (compare-titlecase-cases (car objects) ver 0 0)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
                (+ same different) same different)
            state)))

;;;;;;;;;;;;;;;;;;;;

(defun tailored-casing-here (cps ver)
  (b* ((lithuanian (casing-language-lithuanian))
       (turkish (casing-language-turkish))
       (azerbaijani (casing-language-azerbaijani)))
    (list (to-lowercase-for-language cps lithuanian ver)
          (to-uppercase-for-language cps lithuanian ver)
          (to-titlecase-for-language cps lithuanian ver)
          (to-lowercase-for-language cps turkish ver)
          (to-uppercase-for-language cps turkish ver)
          (to-titlecase-for-language cps turkish ver)
          (to-lowercase-for-language cps azerbaijani ver)
          (to-uppercase-for-language cps azerbaijani ver)
          (to-titlecase-for-language cps azerbaijani ver)
          (to-turkic-casefold cps ver)
          (to-turkic-simple-casefold cps ver))))

(defun compare-tailored-casing-cases (cases ver same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (cps (first case))
                (here (tailored-casing-here cps ver)))
             (if (equal here (cdr case))
                 (compare-tailored-casing-cases (cdr cases) ver
                                                (+ 1 same) different)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1,~%  there ~x2~%"
                         cps here (cdr case)))
                (compare-tailored-casing-cases (cdr cases) ver
                                               same (+ 1 different))))))))

; Compare the cases of a file.  For example:
;   (compare-tailored-casing (version-v18.0.0) "/tmp/tailored-18.lsp" state)

(defun compare-tailored-casing (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-tailored-casing
                    "Cannot read ~x0." filename)
                state))
       ((mv same different)
        (compare-tailored-casing-cases (car objects) ver 0 0)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
                (+ same different) same different)
            state)))
