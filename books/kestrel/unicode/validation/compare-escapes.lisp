; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../escaped-code-points")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the code points
; that this library says are escaped (the function escaped-code-point-ranges)
; with the scalar values that another implementation escapes,
; which are read from a file.
; The program in the directory rust-escapes writes such a file
; with the standard library of Rust:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of ranges, each of the form
;
;   (first last)
;
; where first and last are scalar values.
; The function compares the ranges with those of this library
; without the surrogate code points, which are not scalar values.
; It prints the number of scalar values in each
; and the ranges that are in one and not in the other.

(program)

(defun compare-escapes-ranges (pairs)
  (if (endp pairs)
      nil
    (cons (range (first (car pairs)) (second (car pairs)))
          (compare-escapes-ranges (cdr pairs)))))

; Compare the ranges of a file.  For example:
;   (compare-escapes (version-v17.0.0) "/tmp/escapes-rust-17.lsp" state)

(defun compare-escapes (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-escapes "Cannot read ~x0." filename)
                state))
       (theirs (ranges-normalize (compare-escapes-ranges (car objects))))
       (ours (ranges-difference (escaped-code-point-ranges ver)
                                (list (range #xD800 #xDFFF))))
       (only-ours (ranges-difference ours theirs))
       (only-theirs (ranges-difference theirs ours)))
    (prog2$ (cw "Escaped scalar values: ~x0 here, ~x1 there.~%~
                 Only here: ~x2.~%Only there: ~x3.~%"
                (range-list-size ours)
                (range-list-size theirs)
                only-ours
                only-theirs)
            state)))
