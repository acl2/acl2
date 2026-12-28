; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the patterns of syntax trees
; of the parser of the crate regex-syntax.
; Each tree is the one that the parser of regex-syntax 0.8.12 made
; of the pattern in the comment before it, with the options of Regex::new,
; as the program of the directory harness wrote it;
; it is read here with the functions of the book harness/tree-reader,
; which the differential tests use.
; The last examples are of trees that the parser does not make.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../syntax-tree-patterns")
(include-book "harness/tree-reader")
(include-book "translation") ; for the abbreviations of the patterns

(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A tree with its comments is written as the program writes it.
; These functions read it and give the tree, its pattern,
; its nesting with the nesting of its pattern,
; and the numbers of its capture groups.

(defun tree (notation)
  (declare (xargs :mode :program))
  (regex-ast-with-comments->ast (regex-harness-ast-with-comments notation)))

(defun pattern (notation)
  (declare (xargs :mode :program))
  (regex-ast-ast-to-pattern (tree notation)))

(defun nestings (notation)
  (declare (xargs :mode :program))
  (list (regex-ast-ast-nesting (tree notation))
        (regex-pattern-nesting (pattern notation))))

(defun indexes (notation)
  (declare (xargs :mode :program))
  (regex-ast-ast-capture-indexes (tree notation)))

(defun short-list-p (notation)
  (declare (xargs :mode :program))
  (not (regex-ast-ast-no-short-list-p (tree notation))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; a
(assert!
 (equal (pattern
         '((:literal (((0 1 1) (1 1 2)) (:verbatim) 97)) ()))
        (lit #\a)))

; ab
; In the documentation of the option nest_limit,
; a has the depth 0 and ab the depth 1.
(assert!
 (equal (nestings
         '((:concat
            (((0 1 1) (2 1 3))
             ((:literal (((0 1 1) (1 1 2)) (:verbatim) 97))
              (:literal (((1 1 2) (2 1 3)) (:verbatim) 98)))))
           ()))
        '(1 1)))

; a
(assert!
 (equal (nestings
         '((:literal (((0 1 1) (1 1 2)) (:verbatim) 97)) ()))
        '(0 0)))

; [K-la[b-m]]
(assert!
 (equal (pattern
         '((:class-bracketed
            (((0 1 1) (11 1 12))
             nil
             (:item
              (:union
               (((1 1 2) (10 1 11))
                ((:range
                  (((1 1 2) (4 1 5))
                   (((1 1 2) (2 1 3)) (:verbatim) 75)
                   (((3 1 4) (4 1 5)) (:verbatim) 108)))
                 (:literal (((4 1 5) (5 1 6)) (:verbatim) 97))
                 (:bracketed
                  (((5 1 6) (10 1 11))
                   nil
                   (:item
                    (:range
                     (((6 1 7) (9 1 10))
                      (((6 1 7) (7 1 8)) (:verbatim) 98)
                      (((8 1 9) (9 1 10)) (:verbatim) 109))))))))))))
           ()))
        (brackets (set-union
                   (set-range #\K #\l)
                   (set-lit #\a)
                   (regex-class-set-bracketed
                    nil
                    (set-range #\b #\m))))))

; [K-la[b-m]]: the class, the union and the class inside.
(assert!
 (equal (nestings
         '((:class-bracketed
            (((0 1 1) (11 1 12))
             nil
             (:item
              (:union
               (((1 1 2) (10 1 11))
                ((:range
                  (((1 1 2) (4 1 5))
                   (((1 1 2) (2 1 3)) (:verbatim) 75)
                   (((3 1 4) (4 1 5)) (:verbatim) 108)))
                 (:literal (((4 1 5) (5 1 6)) (:verbatim) 97))
                 (:bracketed
                  (((5 1 6) (10 1 11))
                   nil
                   (:item
                    (:range
                     (((6 1 7) (9 1 10))
                      (((6 1 7) (7 1 8)) (:verbatim) 98)
                      (((8 1 9) (9 1 10)) (:verbatim) 109))))))))))))
           ()))
        '(3 3)))

; (a)(?P<n>b)(?i-s:c.)
(assert!
 (equal (pattern
         '((:concat
            (((0 1 1) (20 1 21))
             ((:group
               (((0 1 1) (3 1 4))
                (:capture-index 1)
                (:literal (((1 1 2) (2 1 3)) (:verbatim) 97))))
              (:group
               (((3 1 4) (11 1 12))
                (:capture-name t (((7 1 8) (8 1 9)) (110) 2))
                (:literal (((9 1 10) (10 1 11)) (:verbatim) 98))))
              (:group
               (((11 1 12) (20 1 21))
                (:non-capturing
                 (((13 1 14) (16 1 17))
                  ((((13 1 14) (14 1 15)) (:flag (:case-insensitive)))
                   (((14 1 15) (15 1 16)) (:negation))
                   (((15 1 16) (16 1 17)) (:flag (:dot-matches-new-line))))))
                (:concat
                 (((17 1 18) (19 1 20))
                  ((:literal (((17 1 18) (18 1 19)) (:verbatim) 99))
                   (:dot ((18 1 19) (19 1 20)))))))))))
           ()))
        (cat (regex-pattern-capture (lit #\a))
             (regex-pattern-named-capture "n" (lit #\b))
             (group (*i*) (*s*) (cat (lit #\c) *dot*)))))

; (a)(?P<n>b)(?i-s:c.)
(assert!
 (equal (indexes
         '((:concat
            (((0 1 1) (20 1 21))
             ((:group
               (((0 1 1) (3 1 4))
                (:capture-index 1)
                (:literal (((1 1 2) (2 1 3)) (:verbatim) 97))))
              (:group
               (((3 1 4) (11 1 12))
                (:capture-name t (((7 1 8) (8 1 9)) (110) 2))
                (:literal (((9 1 10) (10 1 11)) (:verbatim) 98))))
              (:group
               (((11 1 12) (20 1 21))
                (:non-capturing
                 (((13 1 14) (16 1 17))
                  ((((13 1 14) (14 1 15)) (:flag (:case-insensitive)))
                   (((14 1 15) (15 1 16)) (:negation))
                   (((15 1 16) (16 1 17)) (:flag (:dot-matches-new-line))))))
                (:concat
                 (((17 1 18) (19 1 20))
                  ((:literal (((17 1 18) (18 1 19)) (:verbatim) 99))
                   (:dot ((18 1 19) (19 1 20)))))))))))
           ()))
        '(1 2)))

; \x61\u0062\x{64}\n\*
; Only the first one is written as \x with two digits.
(assert!
 (equal (pattern
         '((:concat
            (((0 1 1) (20 1 21))
             ((:literal (((0 1 1) (4 1 5)) (:hex-fixed (:x)) 97))
              (:literal (((4 1 5) (10 1 11)) (:hex-fixed (:unicode-short)) 98))
              (:literal (((10 1 11) (16 1 17)) (:hex-brace (:x)) 100))
              (:literal (((16 1 17) (18 1 19)) (:special (:line-feed)) 10))
              (:literal (((18 1 19) (20 1 21)) (:meta) 42)))))
           ()))
        (cat (regex-pattern-literal #x61 t)
             (lit #\b)
             (lit #\d)
             (regex-pattern-literal #x0A nil)
             (lit #\*))))

; \pL\P{Greek}\p{sc=Greek}\p{gc:Lu}\p{scx!=Latin}
(assert!
 (equal (pattern
         '((:concat
            (((0 1 1) (47 1 48))
             ((:class-unicode (((0 1 1) (3 1 4)) nil (:one-letter 76)))
              (:class-unicode
               (((3 1 4) (12 1 13)) t (:named (71 114 101 101 107))))
              (:class-unicode
               (((12 1 13) (24 1 25))
                nil
                (:named-value (:equal) (115 99) (71 114 101 101 107))))
              (:class-unicode
               (((24 1 25) (33 1 34))
                nil
                (:named-value (:colon) (103 99) (76 117))))
              (:class-unicode
               (((33 1 34) (47 1 48))
                nil
                (:named-value
                 (:not-equal)
                 (115 99 120)
                 (76 97 116 105 110)))))))
           ()))
        (cat (named "L")
             (named "Greek" :negated t)
             (valued "sc" "Greek")
             (valued "gc" "Lu")
             (valued "scx" "Latin" :not-equal t))))

; a?b*?c{2,3}
(assert!
 (equal (pattern
         '((:concat
            (((0 1 1) (11 1 12))
             ((:repetition
               (((0 1 1) (2 1 3))
                (((1 1 2) (2 1 3)) (:zero-or-one))
                t
                (:literal (((0 1 1) (1 1 2)) (:verbatim) 97))))
              (:repetition
               (((2 1 3) (5 1 6))
                (((3 1 4) (5 1 6)) (:zero-or-more))
                nil
                (:literal (((2 1 3) (3 1 4)) (:verbatim) 98))))
              (:repetition
               (((5 1 6) (11 1 12))
                (((6 1 7) (11 1 12)) (:range (:bounded 2 3)))
                t
                (:literal (((5 1 6) (6 1 7)) (:verbatim) 99)))))))
           ()))
        (cat (rep (lit #\a) (regex-repetition-operator-zero-or-one))
             (rep (lit #\b) *star* :lazy t)
             (rep (lit #\c) (regex-repetition-operator-between 2 3)))))

; \A^\b{start}\<a
(assert!
 (equal (pattern
         '((:concat
            (((0 1 1) (15 1 16))
             ((:assertion (((0 1 1) (2 1 3)) (:start-text)))
              (:assertion (((2 1 3) (3 1 4)) (:start-line)))
              (:assertion (((3 1 4) (12 1 13)) (:word-boundary-start)))
              (:assertion (((12 1 13) (14 1 15)) (:word-boundary-start-angle)))
              (:literal (((14 1 15) (15 1 16)) (:verbatim) 97)))))
           ()))
        (cat (regex-pattern-assertion (regex-assertion-start-of-haystack))
             *start*
             (regex-pattern-assertion (regex-assertion-word-start))
             (regex-pattern-assertion (regex-assertion-word-start))
             (lit #\a))))

; [a&&]: nothing on the right is the union of no item.
(assert!
 (equal (pattern
         '((:class-bracketed
            (((0 1 1) (5 1 6))
             nil
             (:binary-op
              (((1 1 2) (4 1 5))
               (:intersection)
               (:item (:literal (((1 1 2) (2 1 3)) (:verbatim) 97)))
               (:item (:empty ((4 1 5) (4 1 5))))))))
           ()))
        (brackets (regex-class-set-intersection (set-lit #\a)
                                                (set-union)))))

; [^a--b~~[:^alpha:]\d]: the operations are read from the left.
(assert!
 (equal (pattern
         '((:class-bracketed
            (((0 1 1) (21 1 22))
             t
             (:binary-op
              (((2 1 3) (20 1 21))
               (:symmetric-difference)
               (:binary-op
                (((2 1 3) (6 1 7))
                 (:difference)
                 (:item (:literal (((2 1 3) (3 1 4)) (:verbatim) 97)))
                 (:item (:literal (((5 1 6) (6 1 7)) (:verbatim) 98)))))
               (:item
                (:union
                 (((8 1 9) (20 1 21))
                  ((:ascii (((8 1 9) (18 1 19)) (:alpha) t))
                   (:perl (((18 1 19) (20 1 21)) (:digit) nil))))))))))
           ()))
        (brackets (regex-class-set-symmetric-difference
                   (regex-class-set-difference (set-lit #\a)
                                               (set-lit #\b))
                   (set-union
                    (regex-class-set-ascii (regex-ascii-class-alpha) t)
                    (regex-class-set-perl *digit* nil)))
                  :negated t)))

; (?x)a#b: the comment is beside the tree.
(assert!
 (equal (pattern
         '((:concat
            (((0 1 1) (7 1 8))
             ((:flags
               (((0 1 1) (4 1 5))
                (((2 1 3) (3 1 4))
                 ((((2 1 3) (3 1 4)) (:flag (:ignore-whitespace)))))))
              (:literal (((4 1 5) (5 1 6)) (:verbatim) 97)))))
           ((((5 1 6) (7 1 8)) (98)))))
        (cat (set-flags ((regex-flag-ignore-whitespace)))
             (lit #\a))))

; a|
(assert!
 (equal (pattern
         '((:alternation
            (((0 1 1) (2 1 3))
             ((:literal (((0 1 1) (1 1 2)) (:verbatim) 97))
              (:empty ((2 1 3) (2 1 3))))))
           ()))
        (alt (lit #\a) (regex-pattern-empty))))

; The pattern with no character.
(assert!
 (equal (pattern
         '((:empty ((0 1 1) (0 1 1))) ()))
        (regex-pattern-empty)))

; A group whose name is the letter U+03C0, which is two bytes
; in UTF-8: the name of the pattern has two characters.
(assert!
 (equal (pattern
         '((:group
            (((0 1 1) (8 1 8))
             (:capture-name nil (((3 1 4) (5 1 5)) (960) 1))
             (:literal (((6 1 6) (7 1 7)) (:verbatim) 99))))
           ()))
        (regex-pattern-named-capture
          (coerce (list (code-char #xCF) (code-char #x80)) 'string)
          (lit #\c))))

; (?i)a.
(assert!
 (equal (pattern
         '((:concat
            (((0 1 1) (6 1 7))
             ((:flags
               (((0 1 1) (4 1 5))
                (((2 1 3) (3 1 4))
                 ((((2 1 3) (3 1 4)) (:flag (:case-insensitive)))))))
              (:literal (((4 1 5) (5 1 6)) (:verbatim) 97))
              (:dot ((5 1 6) (6 1 7))))))
           ()))
        (cat (set-flags (*i*)) (lit #\a) *dot*)))

; No tree above has a list of fewer than two elements; for example:
(assert!
 (equal (short-list-p
         '((:concat
            (((0 1 1) (20 1 21))
             ((:group
               (((0 1 1) (3 1 4))
                (:capture-index 1)
                (:literal (((1 1 2) (2 1 3)) (:verbatim) 97))))
              (:group
               (((3 1 4) (11 1 12))
                (:capture-name t (((7 1 8) (8 1 9)) (110) 2))
                (:literal (((9 1 10) (10 1 11)) (:verbatim) 98))))
              (:group
               (((11 1 12) (20 1 21))
                (:non-capturing
                 (((13 1 14) (16 1 17))
                  ((((13 1 14) (14 1 15)) (:flag (:case-insensitive)))
                   (((14 1 15) (15 1 16)) (:negation))
                   (((15 1 16) (16 1 17)) (:flag (:dot-matches-new-line))))))
                (:concat
                 (((17 1 18) (19 1 20))
                  ((:literal (((17 1 18) (18 1 19)) (:verbatim) 99))
                   (:dot ((18 1 19) (19 1 20)))))))))))
           ()))
        nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Trees that the parser does not make.

; A concatenation of one element counts for one in the nesting of the tree,
; and not in the nesting of its pattern:
; the theorem about the two needs its hypothesis.

(defconst *concat-of-one*
  '((:concat
     (((0 1 1) (1 1 2))
      ((:literal (((0 1 1) (1 1 2)) (:verbatim) 97)))))
    ()))

(assert! (short-list-p *concat-of-one*))

(assert! (equal (nestings *concat-of-one*) '(1 0)))

(assert! (equal (pattern *concat-of-one*) (cat (lit #\a))))

; Flags with two hyphens, as in i-s-m if it could be written:
; every flag after the first hyphen is cleared.

(assert!
 (equal (regex-ast-flags-to-flag-change
         (regex-harness-ast-flags
          '(((0 1 1) (5 1 6))
            ((((0 1 1) (1 1 2)) (:flag (:case-insensitive)))
             (((1 1 2) (2 1 3)) (:negation))
             (((2 1 3) (3 1 4)) (:flag (:dot-matches-new-line)))
             (((3 1 4) (4 1 5)) (:negation))
             (((4 1 5) (5 1 6)) (:flag (:multi-line)))))))
        (regex-flag-change (list *i*) (list *s* *m*))))

; A literal of the kind of \x with two digits whose character
; is not below 0x100 is not a byte for the crate.

(assert!
 (not (regex-ast-literal-fixed-hex-p
       (regex-harness-ast-literal
        '(((0 1 1) (4 1 5)) (:hex-fixed (:x)) #x100)))))

(assert!
 (regex-ast-literal-fixed-hex-p
  (regex-harness-ast-literal
   '(((0 1 1) (4 1 5)) (:hex-fixed (:x)) #xFF))))

; What the reader gives for a tree with its comments
; is a value of the fixtype of the trees with their comments.

(assert!
 (regex-ast-with-commentsp
  (regex-harness-ast-with-comments
   '((:literal (((0 1 1) (1 1 2)) (:verbatim) 97)) ()))))
