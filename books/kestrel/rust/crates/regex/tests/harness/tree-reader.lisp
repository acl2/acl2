; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../syntax-trees")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Read a syntax tree of the parser of the crate regex-syntax,
; in the notation in which the program of the directory regex-driver
; writes it (its file src/tree.rs), into a value of the fixtypes
; of the book syntax-trees.
;
; In that notation a struct is the list of its fields,
; in the order of its declaration; a variant of an enum is a list
; of the keyword of the variant and its fields; a vector is a list;
; a number and a char are a number; a bool is t or nil;
; and a String is the list of its scalar values.
;
; There is one function for each type, named regex-harness-ast-
; and the name of the type in lower case with hyphens,
; which calls the constructor of the fixtype
; on what the functions of the types of the fields return.
; The function for a tree with its comments is
; regex-harness-ast-with-comments.
; A function stops with an error on what is not in that notation:
; a list of another length, a keyword that is not of the enum,
; or a field that is not a number, a boolean or a scalar value
; where the type has one.
; The functions here are not in the manual:
; they are tools for testing, not part of the library.

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What every function below uses.

(defun regex-harness-ast-fields (tree count name)
  (or (and (true-listp tree)
           (equal (len tree) count))
      (er hard? 'regex-harness-ast
          "Not a tree of the type ~s0: ~x1." name tree)))

; ARITIES has, for each keyword of an enum, the number of its fields.

(defun regex-harness-ast-kind (tree arities name)
  (b* ((pair (and (consp tree)
                  (true-listp tree)
                  (assoc-equal (car tree) arities)))
       ((unless (and pair
                     (equal (len (cdr tree)) (cdr pair))))
        (er hard? 'regex-harness-ast
            "Not a tree of the type ~s0: ~x1." name tree)))
    (car tree)))

(defun regex-harness-ast-end (trees)
  (or (null trees)
      (and (atom trees)
           (er hard? 'regex-harness-ast "Not the end of a list: ~x0." trees))))

(defun regex-harness-ast-nat (x)
  (if (natp x)
      x
    (er hard? 'regex-harness-ast "Not a number: ~x0." x)))

(defun regex-harness-ast-bool (x)
  (if (booleanp x)
      x
    (er hard? 'regex-harness-ast "Not a boolean: ~x0." x)))

(defun regex-harness-ast-char (x)
  (if (unicode::scalar-value-p x)
      x
    (er hard? 'regex-harness-ast "Not a scalar value: ~x0." x)))

(defun regex-harness-ast-string (x)
  (if (unicode::scalar-value-listp x)
      x
    (er hard? 'regex-harness-ast "Not a list of scalar values: ~x0." x)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun regex-harness-ast-position (tree)
  (and (regex-harness-ast-fields tree 3 "Position")
       (regex-ast-position
        (regex-harness-ast-nat (first tree))
        (regex-harness-ast-nat (second tree))
        (regex-harness-ast-nat (third tree)))))

(defun regex-harness-ast-span (tree)
  (and (regex-harness-ast-fields tree 2 "Span")
       (regex-ast-span
        (regex-harness-ast-position (first tree))
        (regex-harness-ast-position (second tree)))))

(defun regex-harness-ast-flag (tree)
  (case (regex-harness-ast-kind
         tree
         '((:case-insensitive . 0) (:multi-line . 0)
           (:dot-matches-new-line . 0) (:swap-greed . 0) (:unicode . 0)
           (:crlf . 0) (:ignore-whitespace . 0))
         "Flag")
    (:case-insensitive (regex-ast-flag-case-insensitive))
    (:multi-line (regex-ast-flag-multi-line))
    (:dot-matches-new-line (regex-ast-flag-dot-matches-new-line))
    (:swap-greed (regex-ast-flag-swap-greed))
    (:unicode (regex-ast-flag-unicode))
    (:crlf (regex-ast-flag-crlf))
    (:ignore-whitespace (regex-ast-flag-ignore-whitespace))))

(defun regex-harness-ast-flags-item-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:negation . 0) (:flag . 1))
         "FlagsItemKind")
    (:negation (regex-ast-flags-item-kind-negation))
    (:flag
     (regex-ast-flags-item-kind-flag
      (regex-harness-ast-flag (second tree))))))

(defun regex-harness-ast-flags-item (tree)
  (and (regex-harness-ast-fields tree 2 "FlagsItem")
       (regex-ast-flags-item
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-flags-item-kind (second tree)))))

(defun regex-harness-ast-flags-item-list (trees)
  (if (regex-harness-ast-end trees)
      nil
    (cons (regex-harness-ast-flags-item (car trees))
          (regex-harness-ast-flags-item-list (cdr trees)))))

(defun regex-harness-ast-flags (tree)
  (and (regex-harness-ast-fields tree 2 "Flags")
       (regex-ast-flags
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-flags-item-list (second tree)))))

(defun regex-harness-ast-set-flags (tree)
  (and (regex-harness-ast-fields tree 2 "SetFlags")
       (regex-ast-set-flags
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-flags (second tree)))))

(defun regex-harness-ast-hex-literal-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:x . 0) (:unicode-short . 0) (:unicode-long . 0))
         "HexLiteralKind")
    (:x (regex-ast-hex-literal-kind-x))
    (:unicode-short (regex-ast-hex-literal-kind-unicode-short))
    (:unicode-long (regex-ast-hex-literal-kind-unicode-long))))

(defun regex-harness-ast-special-literal-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:bell . 0) (:form-feed . 0) (:tab . 0) (:line-feed . 0)
           (:carriage-return . 0) (:vertical-tab . 0) (:space . 0))
         "SpecialLiteralKind")
    (:bell (regex-ast-special-literal-kind-bell))
    (:form-feed (regex-ast-special-literal-kind-form-feed))
    (:tab (regex-ast-special-literal-kind-tab))
    (:line-feed (regex-ast-special-literal-kind-line-feed))
    (:carriage-return (regex-ast-special-literal-kind-carriage-return))
    (:vertical-tab (regex-ast-special-literal-kind-vertical-tab))
    (:space (regex-ast-special-literal-kind-space))))

(defun regex-harness-ast-literal-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:verbatim . 0) (:meta . 0) (:superfluous . 0) (:octal . 0)
           (:hex-fixed . 1) (:hex-brace . 1) (:special . 1))
         "LiteralKind")
    (:verbatim (regex-ast-literal-kind-verbatim))
    (:meta (regex-ast-literal-kind-meta))
    (:superfluous (regex-ast-literal-kind-superfluous))
    (:octal (regex-ast-literal-kind-octal))
    (:hex-fixed
     (regex-ast-literal-kind-hex-fixed
      (regex-harness-ast-hex-literal-kind (second tree))))
    (:hex-brace
     (regex-ast-literal-kind-hex-brace
      (regex-harness-ast-hex-literal-kind (second tree))))
    (:special
     (regex-ast-literal-kind-special
      (regex-harness-ast-special-literal-kind (second tree))))))

(defun regex-harness-ast-literal (tree)
  (and (regex-harness-ast-fields tree 3 "Literal")
       (regex-ast-literal
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-literal-kind (second tree))
        (regex-harness-ast-char (third tree)))))

(defun regex-harness-ast-assertion-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:start-line . 0) (:end-line . 0) (:start-text . 0)
           (:end-text . 0) (:word-boundary . 0) (:not-word-boundary . 0)
           (:word-boundary-start . 0) (:word-boundary-end . 0)
           (:word-boundary-start-angle . 0) (:word-boundary-end-angle . 0)
           (:word-boundary-start-half . 0) (:word-boundary-end-half . 0))
         "AssertionKind")
    (:start-line (regex-ast-assertion-kind-start-line))
    (:end-line (regex-ast-assertion-kind-end-line))
    (:start-text (regex-ast-assertion-kind-start-text))
    (:end-text (regex-ast-assertion-kind-end-text))
    (:word-boundary (regex-ast-assertion-kind-word-boundary))
    (:not-word-boundary (regex-ast-assertion-kind-not-word-boundary))
    (:word-boundary-start (regex-ast-assertion-kind-word-boundary-start))
    (:word-boundary-end (regex-ast-assertion-kind-word-boundary-end))
    (:word-boundary-start-angle
     (regex-ast-assertion-kind-word-boundary-start-angle))
    (:word-boundary-end-angle
     (regex-ast-assertion-kind-word-boundary-end-angle))
    (:word-boundary-start-half
     (regex-ast-assertion-kind-word-boundary-start-half))
    (:word-boundary-end-half
     (regex-ast-assertion-kind-word-boundary-end-half))))

(defun regex-harness-ast-assertion (tree)
  (and (regex-harness-ast-fields tree 2 "Assertion")
       (regex-ast-assertion
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-assertion-kind (second tree)))))

(defun regex-harness-ast-class-unicode-op-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:equal . 0) (:colon . 0) (:not-equal . 0))
         "ClassUnicodeOpKind")
    (:equal (regex-ast-class-unicode-op-kind-equal))
    (:colon (regex-ast-class-unicode-op-kind-colon))
    (:not-equal (regex-ast-class-unicode-op-kind-not-equal))))

(defun regex-harness-ast-class-unicode-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:one-letter . 1) (:named . 1) (:named-value . 3))
         "ClassUnicodeKind")
    (:one-letter
     (regex-ast-class-unicode-kind-one-letter
      (regex-harness-ast-char (second tree))))
    (:named
     (regex-ast-class-unicode-kind-named
      (regex-harness-ast-string (second tree))))
    (:named-value
     (regex-ast-class-unicode-kind-named-value
      (regex-harness-ast-class-unicode-op-kind (second tree))
      (regex-harness-ast-string (third tree))
      (regex-harness-ast-string (fourth tree))))))

(defun regex-harness-ast-class-unicode (tree)
  (and (regex-harness-ast-fields tree 3 "ClassUnicode")
       (regex-ast-class-unicode
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-bool (second tree))
        (regex-harness-ast-class-unicode-kind (third tree)))))

(defun regex-harness-ast-class-perl-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:digit . 0) (:space . 0) (:word . 0))
         "ClassPerlKind")
    (:digit (regex-ast-class-perl-kind-digit))
    (:space (regex-ast-class-perl-kind-space))
    (:word (regex-ast-class-perl-kind-word))))

(defun regex-harness-ast-class-perl (tree)
  (and (regex-harness-ast-fields tree 3 "ClassPerl")
       (regex-ast-class-perl
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-class-perl-kind (second tree))
        (regex-harness-ast-bool (third tree)))))

(defun regex-harness-ast-class-set-range (tree)
  (and (regex-harness-ast-fields tree 3 "ClassSetRange")
       (regex-ast-class-set-range
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-literal (second tree))
        (regex-harness-ast-literal (third tree)))))

(defun regex-harness-ast-class-ascii-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:alnum . 0) (:alpha . 0) (:ascii . 0) (:blank . 0) (:cntrl . 0)
           (:digit . 0) (:graph . 0) (:lower . 0) (:print . 0) (:punct . 0)
           (:space . 0) (:upper . 0) (:word . 0) (:xdigit . 0))
         "ClassAsciiKind")
    (:alnum (regex-ast-class-ascii-kind-alnum))
    (:alpha (regex-ast-class-ascii-kind-alpha))
    (:ascii (regex-ast-class-ascii-kind-ascii))
    (:blank (regex-ast-class-ascii-kind-blank))
    (:cntrl (regex-ast-class-ascii-kind-cntrl))
    (:digit (regex-ast-class-ascii-kind-digit))
    (:graph (regex-ast-class-ascii-kind-graph))
    (:lower (regex-ast-class-ascii-kind-lower))
    (:print (regex-ast-class-ascii-kind-print))
    (:punct (regex-ast-class-ascii-kind-punct))
    (:space (regex-ast-class-ascii-kind-space))
    (:upper (regex-ast-class-ascii-kind-upper))
    (:word (regex-ast-class-ascii-kind-word))
    (:xdigit (regex-ast-class-ascii-kind-xdigit))))

(defun regex-harness-ast-class-ascii (tree)
  (and (regex-harness-ast-fields tree 3 "ClassAscii")
       (regex-ast-class-ascii
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-class-ascii-kind (second tree))
        (regex-harness-ast-bool (third tree)))))

(defun regex-harness-ast-class-set-binary-op-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:intersection . 0) (:difference . 0) (:symmetric-difference . 0))
         "ClassSetBinaryOpKind")
    (:intersection (regex-ast-class-set-binary-op-kind-intersection))
    (:difference (regex-ast-class-set-binary-op-kind-difference))
    (:symmetric-difference
     (regex-ast-class-set-binary-op-kind-symmetric-difference))))

(mutual-recursion

 (defun regex-harness-ast-class-bracketed (tree)
   (and (regex-harness-ast-fields tree 3 "ClassBracketed")
        (regex-ast-class-bracketed
         (regex-harness-ast-span (first tree))
         (regex-harness-ast-bool (second tree))
         (regex-harness-ast-class-set (third tree)))))

 (defun regex-harness-ast-class-set (tree)
   (case (regex-harness-ast-kind
          tree
          '((:item . 1) (:binary-op . 1))
          "ClassSet")
     (:item
      (regex-ast-class-set-of-item
       (regex-harness-ast-class-set-item (second tree))))
     (:binary-op
      (regex-ast-class-set-of-binary-op
       (regex-harness-ast-class-set-binary-op (second tree))))))

 (defun regex-harness-ast-class-set-item (tree)
   (case (regex-harness-ast-kind
          tree
          '((:empty . 1) (:literal . 1) (:range . 1) (:ascii . 1)
            (:unicode . 1) (:perl . 1) (:bracketed . 1) (:union . 1))
          "ClassSetItem")
     (:empty
      (regex-ast-class-set-item-empty
       (regex-harness-ast-span (second tree))))
     (:literal
      (regex-ast-class-set-item-literal
       (regex-harness-ast-literal (second tree))))
     (:range
      (regex-ast-class-set-item-range
       (regex-harness-ast-class-set-range (second tree))))
     (:ascii
      (regex-ast-class-set-item-ascii
       (regex-harness-ast-class-ascii (second tree))))
     (:unicode
      (regex-ast-class-set-item-unicode
       (regex-harness-ast-class-unicode (second tree))))
     (:perl
      (regex-ast-class-set-item-perl
       (regex-harness-ast-class-perl (second tree))))
     (:bracketed
      (regex-ast-class-set-item-bracketed
       (regex-harness-ast-class-bracketed (second tree))))
     (:union
      (regex-ast-class-set-item-union
       (regex-harness-ast-class-set-union (second tree))))))

 (defun regex-harness-ast-class-set-item-list (trees)
   (if (regex-harness-ast-end trees)
       nil
     (cons (regex-harness-ast-class-set-item (car trees))
           (regex-harness-ast-class-set-item-list (cdr trees)))))

 (defun regex-harness-ast-class-set-union (tree)
   (and (regex-harness-ast-fields tree 2 "ClassSetUnion")
        (regex-ast-class-set-union
         (regex-harness-ast-span (first tree))
         (regex-harness-ast-class-set-item-list (second tree)))))

 (defun regex-harness-ast-class-set-binary-op (tree)
   (and (regex-harness-ast-fields tree 4 "ClassSetBinaryOp")
        (regex-ast-class-set-binary-op
         (regex-harness-ast-span (first tree))
         (regex-harness-ast-class-set-binary-op-kind (second tree))
         (regex-harness-ast-class-set (third tree))
         (regex-harness-ast-class-set (fourth tree))))))

(defun regex-harness-ast-repetition-range (tree)
  (case (regex-harness-ast-kind
         tree
         '((:exactly . 1) (:at-least . 1) (:bounded . 2))
         "RepetitionRange")
    (:exactly
     (regex-ast-repetition-range-exactly
      (regex-harness-ast-nat (second tree))))
    (:at-least
     (regex-ast-repetition-range-at-least
      (regex-harness-ast-nat (second tree))))
    (:bounded
     (regex-ast-repetition-range-bounded
      (regex-harness-ast-nat (second tree))
      (regex-harness-ast-nat (third tree))))))

(defun regex-harness-ast-repetition-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:zero-or-one . 0) (:zero-or-more . 0) (:one-or-more . 0)
           (:range . 1))
         "RepetitionKind")
    (:zero-or-one (regex-ast-repetition-kind-zero-or-one))
    (:zero-or-more (regex-ast-repetition-kind-zero-or-more))
    (:one-or-more (regex-ast-repetition-kind-one-or-more))
    (:range
     (regex-ast-repetition-kind-range
      (regex-harness-ast-repetition-range (second tree))))))

(defun regex-harness-ast-repetition-op (tree)
  (and (regex-harness-ast-fields tree 2 "RepetitionOp")
       (regex-ast-repetition-op
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-repetition-kind (second tree)))))

(defun regex-harness-ast-capture-name (tree)
  (and (regex-harness-ast-fields tree 3 "CaptureName")
       (regex-ast-capture-name
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-string (second tree))
        (regex-harness-ast-nat (third tree)))))

(defun regex-harness-ast-group-kind (tree)
  (case (regex-harness-ast-kind
         tree
         '((:capture-index . 1) (:capture-name . 2) (:non-capturing . 1))
         "GroupKind")
    (:capture-index
     (regex-ast-group-kind-capture-index
      (regex-harness-ast-nat (second tree))))
    (:capture-name
     (regex-ast-group-kind-capture-name
      (regex-harness-ast-bool (second tree))
      (regex-harness-ast-capture-name (third tree))))
    (:non-capturing
     (regex-ast-group-kind-non-capturing
      (regex-harness-ast-flags (second tree))))))

(mutual-recursion

 (defun regex-harness-ast-ast (tree)
   (case (regex-harness-ast-kind
          tree
          '((:empty . 1) (:flags . 1) (:literal . 1) (:dot . 1)
            (:assertion . 1) (:class-unicode . 1) (:class-perl . 1)
            (:class-bracketed . 1) (:repetition . 1) (:group . 1)
            (:alternation . 1) (:concat . 1))
          "Ast")
     (:empty
      (regex-ast-ast-empty
       (regex-harness-ast-span (second tree))))
     (:flags
      (regex-ast-ast-flags
       (regex-harness-ast-set-flags (second tree))))
     (:literal
      (regex-ast-ast-literal
       (regex-harness-ast-literal (second tree))))
     (:dot
      (regex-ast-ast-dot
       (regex-harness-ast-span (second tree))))
     (:assertion
      (regex-ast-ast-assertion
       (regex-harness-ast-assertion (second tree))))
     (:class-unicode
      (regex-ast-ast-class-unicode
       (regex-harness-ast-class-unicode (second tree))))
     (:class-perl
      (regex-ast-ast-class-perl
       (regex-harness-ast-class-perl (second tree))))
     (:class-bracketed
      (regex-ast-ast-class-bracketed
       (regex-harness-ast-class-bracketed (second tree))))
     (:repetition
      (regex-ast-ast-repetition
       (regex-harness-ast-repetition (second tree))))
     (:group
      (regex-ast-ast-group
       (regex-harness-ast-group (second tree))))
     (:alternation
      (regex-ast-ast-alternation
       (regex-harness-ast-alternation (second tree))))
     (:concat
      (regex-ast-ast-concat
       (regex-harness-ast-concat (second tree))))))

 (defun regex-harness-ast-ast-list (trees)
   (if (regex-harness-ast-end trees)
       nil
     (cons (regex-harness-ast-ast (car trees))
           (regex-harness-ast-ast-list (cdr trees)))))

 (defun regex-harness-ast-alternation (tree)
   (and (regex-harness-ast-fields tree 2 "Alternation")
        (regex-ast-alternation
         (regex-harness-ast-span (first tree))
         (regex-harness-ast-ast-list (second tree)))))

 (defun regex-harness-ast-concat (tree)
   (and (regex-harness-ast-fields tree 2 "Concat")
        (regex-ast-concat
         (regex-harness-ast-span (first tree))
         (regex-harness-ast-ast-list (second tree)))))

 (defun regex-harness-ast-repetition (tree)
   (and (regex-harness-ast-fields tree 4 "Repetition")
        (regex-ast-repetition
         (regex-harness-ast-span (first tree))
         (regex-harness-ast-repetition-op (second tree))
         (regex-harness-ast-bool (third tree))
         (regex-harness-ast-ast (fourth tree)))))

 (defun regex-harness-ast-group (tree)
   (and (regex-harness-ast-fields tree 3 "Group")
        (regex-ast-group
         (regex-harness-ast-span (first tree))
         (regex-harness-ast-group-kind (second tree))
         (regex-harness-ast-ast (third tree))))))

(defun regex-harness-ast-comment (tree)
  (and (regex-harness-ast-fields tree 2 "Comment")
       (regex-ast-comment
        (regex-harness-ast-span (first tree))
        (regex-harness-ast-string (second tree)))))

(defun regex-harness-ast-comment-list (trees)
  (if (regex-harness-ast-end trees)
      nil
    (cons (regex-harness-ast-comment (car trees))
          (regex-harness-ast-comment-list (cdr trees)))))

(defun regex-harness-ast-with-comments (tree)
  (and (regex-harness-ast-fields tree 2 "WithComments")
       (regex-ast-with-comments
        (regex-harness-ast-ast (first tree))
        (regex-harness-ast-comment-list (second tree)))))
