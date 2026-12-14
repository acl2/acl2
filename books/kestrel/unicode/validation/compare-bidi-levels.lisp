; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "compare-display")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares
; the paragraph embedding level (the function bidi-paragraph-embedding-level
; of this library), the resolved levels (bidi-levels)
; and the order of display (bidi-display-order)
; with what another implementation of the Unicode Bidirectional Algorithm
; gives, on test cases that are read from a file.
; The program of rust-oracle, in this directory, writes such a file
; with the Rust crate unicode-bidi (its form `bidi-cases'):
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (direction code-points paragraph-level levels positions)
;
; where direction is :ltr, :rtl or :fs (the direction of the paragraph:
; left to right, right to left, or that of the first strong character),
; code-points is the text, a single paragraph,
; paragraph-level is its paragraph embedding level,
; levels is the list of the levels of its characters after rule L1,
; with nil for the characters that rule X9 removes,
; and positions is the order of display of the other characters:
; the positions of the characters, from left to right,
; where the position of a character is the number of characters before it.
; These are what the three functions of this library give.
;
; Each case is counted in one of four groups:
;
;   same        The three functions give what the file has.
;   paragraph   The paragraph embedding levels differ.
;   levels      They do not, and the levels differ.
;   order       The levels do not differ either, and the orders do.
;
; The cases of the last three groups are printed, up to ten of them.

(program)

(defun compare-bidi-levels-cases (cases ver same paragraph levels order)
  (b* ((different (+ paragraph levels order))
       ((when (endp cases))
        (prog2$ (cw "compare-bidi-levels: ~x0 cases: same ~x1, ~
                     paragraph ~x2, levels ~x3, order ~x4~%"
                    (+ same different)
                    same paragraph levels order)
                (equal different 0)))
       (case (car cases))
       (direction (compare-display-direction (first case)))
       (cps (second case))
       (here-paragraph (bidi-paragraph-embedding-level
                        (code-points-to-bidi-chars cps ver)
                        direction))
       (here-levels (bidi-levels cps direction ver))
       (here-order (bidi-display-order cps direction ver))
       (kind (cond ((not (equal here-paragraph (third case))) :paragraph)
                   ((not (equal here-levels (fourth case))) :levels)
                   ((not (equal here-order (fifth case))) :order)
                   (t :same)))
       (- (and (not (eq kind :same))
               (< different 10)
               (cw "compare-bidi-levels: ~x0 ~x1: ~x2 differs~%  ~
                    there ~x3 ~x4 ~x5~%  here  ~x6 ~x7 ~x8~%"
                   (first case) cps kind
                   (third case) (fourth case) (fifth case)
                   here-paragraph here-levels here-order))))
    (compare-bidi-levels-cases (cdr cases)
                               ver
                               (if (eq kind :same) (+ 1 same) same)
                               (if (eq kind :paragraph)
                                   (+ 1 paragraph)
                                 paragraph)
                               (if (eq kind :levels) (+ 1 levels) levels)
                               (if (eq kind :order) (+ 1 order) order))))

; Compare.  For example:
;   (compare-bidi-levels (version-v16.0.0) "/tmp/bidi-cases.lsp" state)
; The result is T if every case is in the group `same'.

(defun compare-bidi-levels (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-bidi-levels "Cannot read ~x0." filename)
                (mv nil state))))
    (mv (compare-bidi-levels-cases (car objects) ver 0 0 0 0)
        state)))
