; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../nfkc-case-folding")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares toNFKC_Casefold
; of this library (the function to-nfkc-casefold)
; with that of the ICU library, on test cases that are read from a file,
; for strings and for their NFD forms,
; which the identifier caseless match compares.
; The script icu-nfkc-casefold.py writes such a file:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points casefold identifier)
;
; where code-points is a string, casefold is its toNFKC_Casefold
; and identifier is the toNFKC_Casefold of its NFD,
; as ICU gives them.
; The function counts the cases where both results of this library
; are the same, and prints the others, up to ten of them.

(program)

(defun compare-nfkc-casefold-cases (cases ver same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (cps (first case))
                (folded (to-nfkc-casefold cps ver))
                (identifier (to-nfkc-casefold (nfd cps ver) ver)))
             (if (and (equal folded (second case))
                      (equal identifier (third case)))
                 (compare-nfkc-casefold-cases (cdr cases) ver
                                              (+ 1 same) different)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1 ~x2,~%  there ~x3 ~x4~%"
                         cps folded identifier (second case) (third case)))
                (compare-nfkc-casefold-cases (cdr cases) ver
                                             same (+ 1 different))))))))

; Compare the cases of a file.  For example:
;   (compare-nfkc-casefold (version-v18.0.0) "/tmp/nfkc-cf-18.lsp" state)

(defun compare-nfkc-casefold (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-nfkc-casefold "Cannot read ~x0." filename)
                state))
       ((mv same different)
        (compare-nfkc-casefold-cases (car objects) ver 0 0)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
                (+ same different) same different)
            state)))
