; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../age")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the code points
; that were assigned in a version of Unicode or before it
; (the function age-at-most-ranges of this library)
; with the sets that another implementation gives
; to the classes \p{Age=V} of regular expressions,
; which are read from a file.
; The program of rust-oracle, in this directory, writes such a file
; with the Rust crate regex-syntax (its form `ages'):
; see the section "Validation" of ../README.md.
;
; The file has one object, a list with an element
;
;   (name ranges)
;
; for each version of Unicode up to that of the other implementation,
; where name is the name of the version in the file DerivedAge.txt,
; such as "5.2", and ranges is a list of ranges, each of the form
; (first last), of the code points of the class.
; The function compares the ranges with those of this library
; without the surrogate code points, which are not scalar values:
; a class of that crate has only scalar values.
; It counts the versions for which the ranges are the same,
; and prints the names of the others
; with the ranges that are in one and not in the other.

(program)

(defun compare-ages-ranges (pairs)
  (if (endp pairs)
      nil
    (cons (range (first (car pairs)) (second (car pairs)))
          (compare-ages-ranges (cdr pairs)))))

; The value of the property whose name is given, or NIL.

(defun compare-ages-value (name values)
  (cond ((endp values) nil)
        ((equal (age-name (car values)) name) (car values))
        (t (compare-ages-value name (cdr values)))))

(defun compare-ages-elements (elements ver same different)
  (b* (((when (endp elements))
        (prog2$ (cw "compare-ages: ~x0 versions: same ~x1, different ~x2~%"
                    (+ same different) same different)
                (equal different 0)))
       (name (first (car elements)))
       (theirs (ranges-normalize
                (compare-ages-ranges (second (car elements)))))
       (value (compare-ages-value name (age-versions)))
       (ours (and value
                  (ranges-difference (age-at-most-ranges value ver)
                                     (list (range #xD800 #xDFFF)))))
       ((when (and value (equal ours theirs)))
        (compare-ages-elements (cdr elements) ver (+ 1 same) different)))
    (prog2$ (cw "compare-ages: ~x0 differs~%  only here ~x1~%  ~
                 only there ~x2~%"
                name
                (ranges-difference ours theirs)
                (ranges-difference theirs ours))
            (compare-ages-elements (cdr elements)
                                   ver same (+ 1 different)))))

; Compare.  For example:
;   (compare-ages (version-v16.0.0) "/tmp/ages.lsp" state)
; The result is T if the ranges are the same for every version of the file.

(defun compare-ages (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-ages "Cannot read ~x0." filename)
                (mv nil state))))
    (mv (compare-ages-elements (car objects) ver 0 0)
        state)))
