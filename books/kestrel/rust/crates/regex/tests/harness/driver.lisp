; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../methods")
(include-book "../../syntax-tree-patterns")
(include-book "tree-reader")

(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ACL2 side of the differential tests of the translation of patterns
; and of the methods (see the xdoc topic regex-differential-testing,
; and README.md in this directory).
; The program in the directory regex-driver writes a file
; with one object for each pattern, of one of the forms
;
;   (number tree parsed :rejected)
;   (number tree parsed :too-big)
;
; if the crate rejects the pattern, with a syntax error
; or because the compiled pattern is too big,
; and otherwise of one of the forms
;
;   (number tree parsed names (text is-match find matches captures) ...)
;   (number tree parsed :set (first . last) ... (first . last))
;
; where tree is the pattern, in a notation that the functions below
; turn into a value of the fixtype regex-pattern,
; or (:text scalar ...) if the program was given the pattern as a text,
; which then is the list of its scalar values;
; and parsed is nil if the parser of the crate regex-syntax
; rejects the pattern, and otherwise the syntax tree that it makes,
; with the comments of the pattern, in the notation
; that the book tree-reader turns into a value
; of the fixtype regex-ast-with-comments.
; In the first form, names is the list of what the method capture_names
; of the crate gives, a string or nil for each group from the group 0;
; each text is a list of scalar values;
; is-match is the result of the method is_match;
; find is nil or the (start end) of the match of the method find;
; matches is the list of the (start end) of the matches
; that the method find_iter returns;
; and captures is nil if the method captures finds no match
; and otherwise a list with, for each group from the group 0,
; nil if the group did not match and (start end) if it did.
; Each start and each end is an offset in the bytes of the text.
; The second form is for a pattern that is one class:
; it has the ranges of the scalar values that the class matches.
; One more form has no pattern:
;
;   (number :case-variants scalar ...)
;
; with the scalar values that have others under simple case folding.
;
; The function regex-harness-compare takes, for each pattern,
; the value of the fixtype regex-pattern of the tree of the program,
; and the pattern of the syntax tree of the crate
; (the function regex-ast-ast-to-pattern), and checks that the two
; are the same; for a pattern that was given as a text,
; it goes on with the pattern of the syntax tree of the crate,
; and if the parser rejected the text it has nothing to compare.
; It checks three more things of each syntax tree of the crate:
; that no concatenation, alternation or union of items
; has fewer than two elements (regex-ast-ast-no-short-list-p);
; that the numbers of its capture groups are those from 1
; in the order of the opening parentheses
; (regex-ast-ast-capture-indexes);
; and that it is not nested deeper than the limit of the crate
; (regex-ast-ast-nesting).
; Then it compares, for each pattern,
; whether it has a translation
; (the function regex-pattern-regular-expression,
; with the flags that hold where a pattern starts),
; and what the functions of the book methods return
; with what the methods of the crate returned.
; The functions here are not in the manual:
; they are tools for testing, not part of the library.
;
; A class of a regular expression is evaluated many times,
; so the function that gives its ranges is memoized,
; and so are the two that say which names of a Unicode class
; the crate accepts.

; The functions of the methods translate the pattern each time,
; so the translation is memoized too; and so that it is found again,
; the flags at the start of a pattern, which are an argument of it,
; are memoized, to be the same object each time.

(memoize 'unicode::character-class-ranges)
(memoize 'regex-property-name-class)
(memoize 'regex-property-value-class)
(memoize 'regex-flags-at-start)
(memoize 'regex-pattern-regular-expression)

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The notation of the patterns.

(defun regex-harness-flag (x)
  (case x
    (:case-insensitive (regex-flag-case-insensitive))
    (:multi-line (regex-flag-multi-line))
    (:dot-matches-new-line (regex-flag-dot-matches-new-line))
    (:crlf (regex-flag-crlf))
    (:swap-greed (regex-flag-swap-greed))
    (:unicode (regex-flag-unicode))
    (:ignore-whitespace (regex-flag-ignore-whitespace))
    (t (er hard? 'regex-harness-compare "Unknown flag ~x0." x))))

(defun regex-harness-flag-list (xs)
  (if (atom xs)
      nil
    (cons (regex-harness-flag (car xs))
          (regex-harness-flag-list (cdr xs)))))

(defun regex-harness-flag-change (set clear)
  (regex-flag-change (regex-harness-flag-list set)
                     (regex-harness-flag-list clear)))

(defun regex-harness-perl-class (x)
  (case x
    (:digit (regex-perl-class-digit))
    (:space (regex-perl-class-space))
    (:word (regex-perl-class-word))
    (t (er hard? 'regex-harness-compare "Unknown Perl class ~x0." x))))

(defun regex-harness-unicode-class (tree)
  (case (car tree)
    (:property (regex-unicode-class-property (second tree)))
    (:property-value (regex-unicode-class-property-value (second tree)
                                                         (third tree)
                                                         (fourth tree)))
    (t (er hard? 'regex-harness-compare "Unknown Unicode class ~x0." tree))))

(defun regex-harness-ascii-class (x)
  (case x
    (:alnum (regex-ascii-class-alnum))
    (:alpha (regex-ascii-class-alpha))
    (:ascii (regex-ascii-class-ascii))
    (:blank (regex-ascii-class-blank))
    (:cntrl (regex-ascii-class-cntrl))
    (:digit (regex-ascii-class-digit))
    (:graph (regex-ascii-class-graph))
    (:lower (regex-ascii-class-lower))
    (:print (regex-ascii-class-print))
    (:punct (regex-ascii-class-punct))
    (:space (regex-ascii-class-space))
    (:upper (regex-ascii-class-upper))
    (:word (regex-ascii-class-word))
    (:xdigit (regex-ascii-class-xdigit))
    (t (er hard? 'regex-harness-compare "Unknown ASCII class ~x0." x))))

(defun regex-harness-assertion (x)
  (case x
    (:start (regex-assertion-start))
    (:end (regex-assertion-end))
    (:start-of-haystack (regex-assertion-start-of-haystack))
    (:end-of-haystack (regex-assertion-end-of-haystack))
    (:word-boundary (regex-assertion-word-boundary))
    (:not-word-boundary (regex-assertion-not-word-boundary))
    (:word-start (regex-assertion-word-start))
    (:word-end (regex-assertion-word-end))
    (:word-start-half (regex-assertion-word-start-half))
    (:word-end-half (regex-assertion-word-end-half))
    (t (er hard? 'regex-harness-compare "Unknown assertion ~x0." x))))

(defun regex-harness-operator (tree)
  (case (car tree)
    (:zero-or-more (regex-repetition-operator-zero-or-more))
    (:one-or-more (regex-repetition-operator-one-or-more))
    (:zero-or-one (regex-repetition-operator-zero-or-one))
    (:exactly (regex-repetition-operator-exactly (second tree)))
    (:at-least (regex-repetition-operator-at-least (second tree)))
    (:between (regex-repetition-operator-between (second tree)
                                                 (third tree)))
    (t (er hard? 'regex-harness-compare "Unknown operator ~x0." tree))))

(mutual-recursion

 (defun regex-harness-class-set (tree)
   (case (car tree)
     (:literal (regex-class-set-literal (second tree)))
     (:range (regex-class-set-range (second tree) (third tree)))
     (:ascii (regex-class-set-ascii
              (regex-harness-ascii-class (second tree))
              (third tree)))
     (:perl (regex-class-set-perl
             (regex-harness-perl-class (second tree))
             (third tree)))
     (:unicode (regex-class-set-unicode
                (regex-harness-unicode-class (second tree))
                (third tree)))
     (:bracketed (regex-class-set-bracketed
                  (second tree)
                  (regex-harness-class-set (third tree))))
     (:union (regex-class-set-union
              (regex-harness-class-set-list (cdr tree))))
     (:intersection (regex-class-set-intersection
                     (regex-harness-class-set (second tree))
                     (regex-harness-class-set (third tree))))
     (:difference (regex-class-set-difference
                   (regex-harness-class-set (second tree))
                   (regex-harness-class-set (third tree))))
     (:symmetric-difference (regex-class-set-symmetric-difference
                             (regex-harness-class-set (second tree))
                             (regex-harness-class-set (third tree))))
     (t (er hard? 'regex-harness-compare "Unknown set ~x0." tree))))

 (defun regex-harness-class-set-list (trees)
   (if (atom trees)
       nil
     (cons (regex-harness-class-set (car trees))
           (regex-harness-class-set-list (cdr trees))))))

(mutual-recursion

 (defun regex-harness-pattern (tree)
   (case (car tree)
     (:empty (regex-pattern-empty))
     (:literal (regex-pattern-literal (second tree) (third tree)))
     (:dot (regex-pattern-dot))
     (:perl-class (regex-pattern-perl-class
                   (regex-harness-perl-class (second tree))
                   (third tree)))
     (:unicode-class (regex-pattern-unicode-class
                      (regex-harness-unicode-class (second tree))
                      (third tree)))
     (:bracketed-class (regex-pattern-bracketed-class
                        (second tree)
                        (regex-harness-class-set (third tree))))
     (:assertion (regex-pattern-assertion
                  (regex-harness-assertion (second tree))))
     (:concatenation (regex-pattern-concatenation
                      (regex-harness-pattern-list (cdr tree))))
     (:alternation (regex-pattern-alternation
                    (regex-harness-pattern-list (cdr tree))))
     (:repetition (regex-pattern-repetition
                   (regex-harness-pattern (second tree))
                   (regex-harness-operator (third tree))
                   (fourth tree)))
     (:capture (regex-pattern-capture
                (regex-harness-pattern (second tree))))
     (:named-capture (regex-pattern-named-capture
                      (second tree)
                      (regex-harness-pattern (third tree))))
     (:group (regex-pattern-group
              (regex-harness-flag-change (second tree) (third tree))
              (regex-harness-pattern (fourth tree))))
     (:set-flags (regex-pattern-set-flags
                  (regex-harness-flag-change (second tree) (third tree))))
     (t (er hard? 'regex-harness-compare "Unknown pattern ~x0." tree))))

 (defun regex-harness-pattern-list (trees)
   (if (atom trees)
       nil
     (cons (regex-harness-pattern (car trees))
           (regex-harness-pattern-list (cdr trees))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What the functions of the methods return, in the form of the file.

(defun regex-harness-match (match?)
  (and match?
       (list (regex-match->start match?)
             (regex-match->end match?))))

(defun regex-harness-matches (matches)
  (if (endp matches)
      nil
    (cons (regex-harness-match (car matches))
          (regex-harness-matches (cdr matches)))))

; Check that the text of each case is a list of scalar values.

(defun regex-harness-texts-ok-p (cases)
  (or (atom cases)
      (and (unicode::scalar-value-listp (first (car cases)))
           (regex-harness-texts-ok-p (cdr cases)))))

; Compare the texts of one pattern.
; Return four numbers: the texts on which the match of find
; or the list of the matches of find_iter differs;
; those on which they are the same and the captures differ;
; those on which the result of is_match differs;
; and those on which the start of the match of find differs.

(defun regex-harness-texts (number tree pattern cases ver shown)
  (b* (((when (endp cases)) (mv 0 0 0 0))
       (case (car cases))
       (text (first case))
       (their-is (second case))
       (their-find (third case))
       (their-matches (fourth case))
       (their-captures (fifth case))
       (our-is (regex-is-match pattern text ver))
       (our-find (regex-harness-match (regex-find pattern text ver)))
       (our-matches (regex-harness-matches
                     (regex-find-iter pattern text ver)))
       (our-captures (regex-harness-matches
                      (regex-captures pattern text ver)))
       (same-is (equal our-is their-is))
       (same-start (equal (car our-find) (car their-find)))
       (same (and (equal our-find their-find)
                  (equal our-matches their-matches)))
       (same-captures (or (not same)
                          (equal our-captures their-captures)))
       (- (and (not same-is)
               (< shown 20)
               (cw "~x0: ~x1~%  on ~x2: is_match ~x3 here, ~x4 there.~%"
                   number tree text our-is their-is)))
       (- (and (not same)
               (< shown 20)
               (cw "~x0: ~x1~%  on ~x2: ~x3 and ~x4 here, ~x5 and ~x6 ~
                    there.~%"
                   number tree text
                   our-find our-matches their-find their-matches)))
       (- (and (not same-captures)
               (< shown 20)
               (cw "~x0: ~x1~%  on ~x2: captures ~x3 here, ~x4 there.~%"
                   number tree text our-captures their-captures)))
       ((mv n m is start)
        (regex-harness-texts number tree pattern (cdr cases) ver
                             (if (and same same-captures same-is)
                                 shown
                               (+ 1 shown)))))
    (mv (+ (if same 0 1) n)
        (+ (if same-captures 0 1) m)
        (+ (if same-is 0 1) is)
        (+ (if same-start 0 1) start))))

; For a pattern that is one class: check that the scalar values
; of the class of the translation are those of the ranges of the crate,
; which are pairs (first . last).

(defun regex-harness-ranges (pairs)
  (if (endp pairs)
      nil
    (cons (unicode::range (car (car pairs)) (cdr (car pairs)))
          (regex-harness-ranges (cdr pairs)))))

(defun regex-harness-same-set-p (regex pairs ver)
  (and (equal (unicode::regular-expression-kind regex) :class)
       (equal (unicode::ranges-minus-ranges
               (unicode::character-class-ranges
                (unicode::regular-expression-class->class regex)
                ver)
               (list (unicode::range #xD800 #xDFFF)))
              (unicode::ranges-normalize (regex-harness-ranges pairs)))))

; For the object with the scalar values that match others
; under the flag i: check that they are the code points
; that the Unicode library has as having case variants,
; less the surrogates, which have none.

(defun regex-harness-scalar-values (cps)
  (cond ((endp cps) nil)
        ((and (<= #xD800 (car cps)) (<= (car cps) #xDFFF))
         (regex-harness-scalar-values (cdr cps)))
        (t (cons (car cps) (regex-harness-scalar-values (cdr cps))))))

(defun regex-harness-same-variants-p (cps ver)
  (b* ((ours (regex-harness-scalar-values
              (unicode::simple-case-variants ver))))
    (and (nat-listp cps)
         (subsetp-equal cps ours)
         (subsetp-equal ours cps))))

; The syntax tree of the crate for a pattern, as a value
; of the fixtype regex-ast-ast, from the element of an object
; that has the tree with its comments.

(defun regex-harness-tree (parsed)
  (b* ((value (regex-harness-ast-with-comments parsed))
       ((unless (regex-ast-with-commentsp value))
        (er hard? 'regex-harness-compare "Malformed: ~x0." parsed)))
    (regex-ast-with-comments->ast value)))

; The numbers from FIRST, COUNT of them.

(defun regex-harness-numbers (first count)
  (if (zp count)
      nil
    (cons first (regex-harness-numbers (+ 1 first) (- count 1)))))

; COUNTS is a list of twenty-eight numbers.
; The first five are the patterns that the crate rejects
; with a syntax error and that have no translation;
; those that the crate rejects so and that have a translation;
; those that the crate accepts and that have no translation;
; those that the crate accepts, that have a translation,
; and for which the names that the crate reports for the capture groups
; are not those of the function regex-capture-names;
; and those for which they are those names
; and fewer than the capture groups of the pattern
; (the function regex-pattern-capture-count), with the group 0.
; The patterns of the first four kinds are not compared further.
; The others, those of the fifth kind among them,
; are counted apart for the patterns
; in which no repetition repeats a part that can match an empty stretch
; (the function regex-pattern-repeated-parts-nonempty-p),
; and for the others, where the order of the matches of a repetition
; depends on rules about its empty matches.
; For the first kind and then for the second, the numbers are
; the patterns, the texts, the texts on which the match of find
; or the matches of find_iter differ,
; and the texts on which the captures alone differ.
; The next two numbers are for the patterns that are one class,
; which are not among those of the two kinds:
; the classes with the same scalar values as the crate's,
; and the others.
; The next two are the patterns that the crate rejects
; because the compiled pattern is too big:
; those that have a translation, as the translation
; does not look at the size, and those that have none.
; The next two are for the objects that are not patterns
; but lists of the scalar values with case variants:
; those that are the list of the Unicode library, and the others.
; The next two are, for the patterns of the two kinds together,
; the texts on which the result of is_match differs,
; and those on which the start of the match of find differs.
; The last seven are about the syntax trees of the crate:
; the patterns that have one;
; those of them that the program also gave as a tree of its own,
; for which the pattern of the syntax tree is that tree,
; and those for which it is not;
; the syntax trees with a list of fewer than two elements;
; those whose numbers of capture groups are not those from 1;
; those that are nested deeper than the limit of the crate;
; and the patterns that were given as a text and that the parser
; of the crate rejects, which are not compared.

(defun regex-harness-count (index amount counts)
  (update-nth index (+ amount (nth index counts)) counts))

(defun regex-harness-objects (objects ver counts)
  (b* (((when (endp objects)) counts)
       (object (car objects))
       (number (first object))
       (tree (second object))
       ((when (eq tree :case-variants))
        (b* ((same (regex-harness-same-variants-p (cddr object) ver))
             (- (and (not same)
                     (cw "~x0: other scalar values have case variants.~%"
                         number))))
          (regex-harness-objects (cdr objects) ver
                                 (regex-harness-count (if same 17 18)
                                                      1
                                                      counts))))
       (parsed (third object))
       (outcome (fourth object))
       (as-text (eq (car tree) :text))
       ((when (and as-text (not parsed)))
        (regex-harness-objects (cdr objects) ver
                               (regex-harness-count 27 1 counts)))
       (ast (and parsed (regex-harness-tree parsed)))
       (ast-pattern (and parsed (regex-ast-ast-to-pattern ast)))
       (pattern (if as-text ast-pattern (regex-harness-pattern tree)))
       ((unless (regex-patternp pattern))
        (er hard? 'regex-harness-compare "Malformed: ~x0." object))
       (shown (+ (nth 1 counts) (nth 2 counts) (nth 3 counts)
                 (nth 7 counts) (nth 8 counts)
                 (nth 11 counts) (nth 12 counts) (nth 14 counts)
                 (nth 16 counts) (nth 19 counts)
                 (nth 23 counts) (nth 24 counts) (nth 25 counts)
                 (nth 26 counts)))
       (same-pattern (or as-text
                         (not parsed)
                         (equal ast-pattern pattern)))
       (- (and (not same-pattern)
               (< shown 20)
               (cw "~x0: ~x1~%  the syntax tree of the crate is ~x2.~%"
                   number tree ast-pattern)))
       (long-lists (or (not parsed)
                       (regex-ast-ast-no-short-list-p ast)))
       (- (and (not long-lists)
               (< shown 20)
               (cw "~x0: ~x1~%  a short list in the syntax tree.~%"
                   number tree)))
       (indexes (and parsed (regex-ast-ast-capture-indexes ast)))
       (numbered (equal indexes (regex-harness-numbers 1 (len indexes))))
       (- (and (not numbered)
               (< shown 20)
               (cw "~x0: ~x1~%  the capture groups have the numbers ~x2.~%"
                   number tree indexes)))
       (shallow (or (not parsed)
                    (<= (regex-ast-ast-nesting ast) (regex-nest-limit))))
       (- (and (not shallow)
               (< shown 20)
               (cw "~x0: ~x1~%  the syntax tree is nested ~x2 deep.~%"
                   number tree (regex-ast-ast-nesting ast))))
       (counts (if parsed (regex-harness-count 21 1 counts) counts))
       (counts (cond ((or as-text (not parsed)) counts)
                     (same-pattern (regex-harness-count 22 1 counts))
                     (t (regex-harness-count 23 1 counts))))
       (counts (if long-lists counts (regex-harness-count 24 1 counts)))
       (counts (if numbered counts (regex-harness-count 25 1 counts)))
       (counts (if shallow counts (regex-harness-count 26 1 counts)))
       (rejected (eq outcome :rejected))
       (too-big (eq outcome :too-big))
       ((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          ver))
       ((when (and too-big (not erp)))
        (regex-harness-objects (cdr objects) ver
                               (regex-harness-count 15 1 counts)))
       ((when too-big)
        (prog2$ (and (< shown 20)
                     (cw "~x0: ~x1~%  too big there, no translation here.~%"
                         number tree))
                (regex-harness-objects (cdr objects) ver
                                       (regex-harness-count 16 1 counts))))
       ((when (and rejected erp))
        (regex-harness-objects (cdr objects) ver
                               (regex-harness-count 0 1 counts)))
       ((when rejected)
        (prog2$ (and (< shown 20)
                     (cw "~x0: ~x1~%  rejected there, translated here.~%"
                         number tree))
                (regex-harness-objects (cdr objects) ver
                                       (regex-harness-count 1 1 counts))))
       ((when erp)
        (prog2$ (and (< shown 20)
                     (cw "~x0: ~x1~%  accepted there, no translation here.~%"
                         number tree))
                (regex-harness-objects (cdr objects) ver
                                       (regex-harness-count 2 1 counts))))
       ((when (eq outcome :set))
        (b* ((same (regex-harness-same-set-p regex (cddddr object) ver))
             (- (and (not same)
                     (< shown 20)
                     (cw "~x0: ~x1~%  another set of scalar values.~%"
                         number tree))))
          (regex-harness-objects (cdr objects) ver
                                 (regex-harness-count (if same 13 14)
                                                      1
                                                      counts))))
       (names outcome)
       (cases (cddddr object))
       ((unless (regex-harness-texts-ok-p cases))
        (er hard? 'regex-harness-compare "Malformed: ~x0." object))
       (our-names (regex-capture-names pattern))
       ((unless (equal names our-names))
        (prog2$ (and (< shown 20)
                     (cw "~x0: ~x1~%  groups ~x2 here, ~x3 there.~%"
                         number tree our-names names))
                (regex-harness-objects (cdr objects) ver
                                       (regex-harness-count 3 1 counts))))
       (counts (if (equal (len names)
                          (+ 1 (regex-pattern-capture-count pattern)))
                   counts
                 (regex-harness-count 4 1 counts)))
       ((mv n m is start)
        (regex-harness-texts number tree pattern cases ver shown))
       (base (if (regex-pattern-repeated-parts-nonempty-p pattern ver)
                 5
               9))
       (counts (regex-harness-count base 1 counts))
       (counts (regex-harness-count (+ 1 base) (len cases) counts))
       (counts (regex-harness-count (+ 2 base) n counts))
       (counts (regex-harness-count (+ 3 base) m counts))
       (counts (regex-harness-count 19 is counts))
       (counts (regex-harness-count 20 start counts)))
    (regex-harness-objects (cdr objects) ver counts)))

; Compare the patterns of a file.  For example:
;   (regex-harness-compare (unicode::version-v16.0.0)
;                          "/data/regex-cases.lsp"
;                          state)
; The version of Unicode is that of the tables of the crate.
; It prints the first twenty differences and the numbers.

(defun regex-harness-compare (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'regex-harness-compare "Cannot read ~x0." filename)
                state))
       (counts (regex-harness-objects objects ver
                                      (make-list 28 :initial-element 0)))
       (- (cw "Syntax trees of the crate: ~x0; ~
               ~x1 are the tree of the program and ~x2 are not; ~
               ~x3 have a short list, ~
               ~x4 other numbers of capture groups, ~
               and ~x5 are nested deeper than the limit.~%~
               Patterns given as a text that the parser of the crate ~
               rejects, not compared: ~x6.~%"
              (nth 21 counts) (nth 22 counts) (nth 23 counts)
              (nth 24 counts) (nth 25 counts) (nth 26 counts)
              (nth 27 counts)))
       (- (cw "Rejected by the crate with a syntax error: ~
               ~x0 patterns with no translation, ~
               ~x1 with a translation.~%~
               Rejected by the crate as too big: ~
               ~x5 patterns with a translation, ~x6 with none.~%~
               Accepted by the crate: ~x2 patterns with no translation; ~
               ~x3 with unexpected names of capture groups; ~
               ~x4 with fewer capture groups than the pattern has, ~
               as expected.~%"
              (nth 0 counts) (nth 1 counts) (nth 2 counts) (nth 3 counts)
              (nth 4 counts) (nth 15 counts) (nth 16 counts)))
       (- (cw "No repetition of a part that can match an empty stretch: ~
               ~x0 patterns, ~x1 texts; ~
               the matches differ on ~x2, ~
               and the captures alone on ~x3.~%"
              (nth 5 counts) (nth 6 counts) (nth 7 counts) (nth 8 counts)))
       (- (cw "The others: ~
               ~x0 patterns, ~x1 texts; ~
               the matches differ on ~x2, ~
               and the captures alone on ~x3.~%"
              (nth 9 counts) (nth 10 counts) (nth 11 counts)
              (nth 12 counts)))
       (- (cw "All these texts: is_match differs on ~x0, ~
               and the start of the match of find on ~x1.~%"
              (nth 19 counts) (nth 20 counts)))
       (- (cw "Patterns that are one class: ~
               ~x0 with the same scalar values, ~x1 with others.~%"
              (nth 13 counts) (nth 14 counts)))
       (- (cw "Lists of the scalar values with case variants: ~
               ~x0 the same, ~x1 not.~%"
              (nth 17 counts) (nth 18 counts))))
    state))
