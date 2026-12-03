; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../grapheme-clusters")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the extended grapheme
; clusters of this library (the function grapheme-clusters)
; with those that another implementation gives,
; on test cases that are read from a file.
; The program in the directory rust-graphemes writes such a file
; with the Rust crate unicode-segmentation,
; and the script icu-graphemes.py writes one with ICU:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points lengths)
;
; where code-points is a string and lengths is the list of
; the numbers of code points of its clusters, in order,
; as the other implementation gives them.
; The function counts the cases where the lengths of the clusters
; of this library are the same, and prints the others, up to ten of them.

(program)

(defun compare-graphemes-lengths (clusters)
  (if (endp clusters)
      nil
    (cons (len (car clusters))
          (compare-graphemes-lengths (cdr clusters)))))

(defun compare-graphemes-cases (cases ver same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (cps (first case))
                (lengths (second case))
                (ours (compare-graphemes-lengths (grapheme-clusters cps ver))))
             (if (equal ours lengths)
                 (compare-graphemes-cases (cdr cases) ver (+ 1 same) different)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1, there ~x2~%"
                         cps ours lengths))
                (compare-graphemes-cases (cdr cases) ver
                                         same (+ 1 different))))))))

; Compare the cases of a file.  For example:
;   (compare-graphemes (version-v16.0.0) "/tmp/graphemes-16.lsp" state)

(defun compare-graphemes (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-graphemes "Cannot read ~x0." filename)
                state))
       ((mv same different)
        (compare-graphemes-cases (car objects) ver 0 0)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
                (+ same different) same different)
            state)))
