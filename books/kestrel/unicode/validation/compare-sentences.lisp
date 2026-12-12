; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../sentence-boundaries")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the sentences of this library
; (the function sentences) with those that another implementation gives,
; on test cases that are read from a file.
; The program in the directory rust-sentences writes such a file
; with the Rust crate unicode-segmentation,
; and the script icu-sentences.py writes one with ICU:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points lengths)
;
; where code-points is a string and lengths is the list of
; the numbers of code points of its sentences, in order,
; as the other implementation gives them.
; The function counts the cases where the lengths of the sentences
; of this library are the same, and prints the others, up to ten of them.
; It also counts, for each rule of the sentence boundaries,
; the positions inside the strings that the rule decides.

(program)

(defun compare-sentences-lengths (sentences)
  (if (endp sentences)
      nil
    (cons (len (car sentences))
          (compare-sentences-lengths (cdr sentences)))))

; Add the rules of a list to an alist from their keywords to counts.

(defun compare-sentences-count-rules (rules counts)
  (if (endp rules)
      counts
    (b* ((kind (sentence-boundary-rule-kind (car rules)))
         (count (or (cdr (assoc-eq kind counts)) 0)))
      (compare-sentences-count-rules (cdr rules)
                                 (put-assoc-eq kind (+ 1 count) counts)))))

(defun compare-sentences-cases (cases ver same different counts)
  (cond ((endp cases) (mv same different counts))
        (t (b* ((case (car cases))
                (cps (first case))
                (lengths (second case))
                (ours (compare-sentences-lengths (sentences cps ver)))
                (counts (compare-sentences-count-rules
                         (sentence-boundary-rules cps ver) counts)))
             (if (equal ours lengths)
                 (compare-sentences-cases (cdr cases) ver
                                      (+ 1 same) different counts)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1, there ~x2~%"
                         cps ours lengths))
                (compare-sentences-cases (cdr cases) ver
                                     same (+ 1 different) counts)))))))

; Compare the cases of a file.  For example:
;   (compare-sentences (version-v16.0.0) "/tmp/sentences-16.lsp" state)

(defun compare-sentences (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-sentences "Cannot read ~x0." filename)
                state))
       ((mv same different counts)
        (compare-sentences-cases (car objects) ver 0 0 nil)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%~
                 Positions decided by each rule: ~x3~%"
                (+ same different) same different counts)
            state)))
