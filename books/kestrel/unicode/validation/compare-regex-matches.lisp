; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../case-insensitive-matching")
(include-book "../regular-expression-line-variants")
(include-book "../regular-expression-captures")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the first match
; that this library finds for a regular expression in a text
; (the function regular-expression-search)
; with the first match that another implementation finds,
; for the regular expressions and the texts of a file.
; The program in the directory rust-regex writes such a file
; with the crate regex:
; see the section "Validation" of ../README.md.
;
; The file has one object for each regular expression, of the form
;
;   (number regex (text result groups) ... (text result groups))
;
; where each text is a list of scalar values;
; each result is nil, for no match, or (start end),
; the positions of the first match, which count scalar values;
; and groups is a list with, for each group of the regular expression
; in the order of the numbers of the groups, from 1,
; nil if the group did not match and (start end) if it did.
; The regular expression is a tree,
; which the functions below turn into a regular expression of this library.
; They say what each form of the tree is taken to mean:
; a class of an engine such as \w, a line boundary or a word boundary
; is, here, a class or a regular expression of this library.
; The comparison checks those readings as well as the matching.
;
; A class of a regular expression is evaluated many times,
; so the function that gives its ranges is memoized.

(memoize 'character-class-ranges)

(program)

(defun compare-regex-matches-ranges (pairs)
  (if (endp pairs)
      nil
    (cons (range (first (car pairs)) (second (car pairs)))
          (compare-regex-matches-ranges (cdr pairs)))))

; The compatibility property of a keyword such as :alpha or :w.

(defun compare-regex-matches-property (keyword)
  (case keyword
    (:alpha (compatibility-property-alpha))
    (:lower (compatibility-property-lower))
    (:upper (compatibility-property-upper))
    (:punct (compatibility-property-punct))
    ((:digit :d) (compatibility-property-digit))
    (:xdigit (compatibility-property-xdigit))
    (:alnum (compatibility-property-alnum))
    ((:space :s) (compatibility-property-space))
    (:blank (compatibility-property-blank))
    (:cntrl (compatibility-property-cntrl))
    (:graph (compatibility-property-graph))
    (:print (compatibility-property-print))
    ((:word :w) (compatibility-property-word))
    (t (er hard? 'compare-regex-matches "Unknown class ~x0." keyword))))

; The class of a tree:
;   (:ranges (a b) ...)     the scalar values from a to b, for each pair
;   (:prop "name")          \p{name}
;   (:propval "name" "v")   \p{name=v}
;   (:perl :w)              \w, and :d and :s for \d and \s:
;                           the compatibility properties word, digit
;                           and space, in the Standard variant
;   (:posix :alpha)         [[:alpha:]] and the like: the ASCII characters
;                           of the compatibility property,
;                           in the POSIX Compatible variant;
;                           (:posix :ascii) is U+0000 to U+007F
;   (:not c) (:or c d) (:and c d) (:diff c d) (:sym c d)
;                           [^c], [cd], [c&&d], [c--d], [c~~d]

(defun compare-regex-matches-class (tree)
  (case (car tree)
    (:ranges (character-class-range-list
              (compare-regex-matches-ranges (cdr tree))))
    (:prop (character-class-property (second tree)))
    (:propval (character-class-property-value (second tree) (third tree)))
    (:perl (character-class-compatibility
            (compare-regex-matches-property (second tree))
            (compatibility-variant-standard)))
    (:posix (character-class-range-list
             (if (eq (second tree) :ascii)
                 (list (range #x0000 #x007F))
               (compatibility-property-ascii-ranges
                (compare-regex-matches-property (second tree))
                (compatibility-variant-posix)))))
    (:not (character-class-complement
           (compare-regex-matches-class (second tree))))
    (:or (character-class-union
          (compare-regex-matches-class (second tree))
          (compare-regex-matches-class (third tree))))
    (:and (character-class-intersection
           (compare-regex-matches-class (second tree))
           (compare-regex-matches-class (third tree))))
    (:diff (character-class-difference
            (compare-regex-matches-class (second tree))
            (compare-regex-matches-class (third tree))))
    (:sym (character-class-symmetric-difference
           (compare-regex-matches-class (second tree))
           (compare-regex-matches-class (third tree))))
    (t (er hard? 'compare-regex-matches "Unknown class ~x0." tree))))

; The regular expression of a tree:
;   (:empty)          the empty regular expression
;   (:lit cp)         the scalar value cp
;   (:class c)        the class c
;   (:aperl :w)       (?-u:\w), and :d and :s: the ASCII characters
;                     of the compatibility property
;   (:dot)            any scalar value but U+000A
;   (:dots)           any scalar value
;   (:dotr)           any scalar value but U+000A and U+000D
;   (:bot) (:eot)     the start and the end of the text
;   (:bol) (:eol)     the start and the end of a line
;                     that ends with U+000A only
;   (:bolr) (:eolr)   the start and the end of a line that ends
;                     with U+000D U+000A, U+000D or U+000A
;   (:wb) (:nwb)      a boundary of the class \w, and a position
;                     that is not one
;   (:wbs) (:wbe)     the start and the end of the scalar values of \w
;   (:wbsh) (:wbeh)   not after one of \w, and not before one of \w
;   (:awb)            a boundary of the class (?-u:\w)
;   (:cat r s) (:alt r s) (:star r) (:plus r) (:opt r)
;   (:lstar r) (:lplus r) (:lopt r)
;                     the lazy r*?, r+? and r??
;   (:rep r n m g)    r{n,m}, or r{n,} if m is nil, or r{n} if m is n;
;                     lazy, with one more ?, if g is nil
;   (:group n r)      r as the group with the number n
;   (:ci r)           r without regard to case

(defun compare-regex-matches-regex (tree)
  (b* ((word (character-class-compatibility
              (compatibility-property-word)
              (compatibility-variant-standard))))
    (case (car tree)
      (:empty (regular-expression-empty))
      (:lit (regular-expression-class
             (character-class-of-code-point (second tree))))
      (:class (regular-expression-class
               (compare-regex-matches-class (second tree))))
      (:aperl (regular-expression-class
               (character-class-range-list
                (compatibility-property-ascii-ranges
                 (compare-regex-matches-property (second tree))
                 (compatibility-variant-standard)))))
      (:dot (regular-expression-class
             (character-class-complement
              (character-class-of-code-point #x000A))))
      (:dots (regular-expression-class
              (character-class-range-list (list (range #x0000 #x10FFFF)))))
      (:dotr (regular-expression-class
              (character-class-complement
               (character-class-range-list (list (range #x000A #x000A)
                                                 (range #x000D #x000D))))))
      (:bot (regular-expression-start-of-text))
      (:eot (regular-expression-end-of-text))
      (:bol (regular-expression-start-of-lf-line))
      (:eol (regular-expression-end-of-lf-line))
      (:bolr (regular-expression-start-of-crlf-line))
      (:eolr (regular-expression-end-of-crlf-line))
      (:wb (regular-expression-class-boundary word))
      (:nwb (regular-expression-not-class-boundary word))
      (:wbs (regular-expression-class-start word))
      (:wbe (regular-expression-class-end word))
      (:wbsh (regular-expression-not-preceded-by word))
      (:wbeh (regular-expression-not-followed-by word))
      (:awb (regular-expression-class-boundary
             (character-class-range-list
              (compatibility-property-ascii-ranges
               (compatibility-property-word)
               (compatibility-variant-standard)))))
      (:cat (regular-expression-concat
             (compare-regex-matches-regex (second tree))
             (compare-regex-matches-regex (third tree))))
      (:alt (regular-expression-alt
             (compare-regex-matches-regex (second tree))
             (compare-regex-matches-regex (third tree))))
      (:star (regular-expression-star
              (compare-regex-matches-regex (second tree))))
      (:plus (regular-expression-plus
              (compare-regex-matches-regex (second tree))
              t))
      (:opt (regular-expression-optional
             (compare-regex-matches-regex (second tree))))
      (:lstar (regular-expression-lazy-star
               (compare-regex-matches-regex (second tree))))
      (:lplus (regular-expression-plus
               (compare-regex-matches-regex (second tree))
               nil))
      (:lopt (regular-expression-lazy-optional
              (compare-regex-matches-regex (second tree))))
      (:rep (b* ((sub (compare-regex-matches-regex (second tree)))
                 (min (third tree))
                 (max (fourth tree))
                 (greedy (fifth tree)))
              (if max
                  (regular-expression-repeat-between sub min max greedy)
                (regular-expression-repeat-at-least sub min greedy))))
      (:group (regular-expression-group
               (second tree)
               (compare-regex-matches-regex (third tree))))
      (:ci (regular-expression-case-insensitive
            (compare-regex-matches-regex (second tree))))
      (t (er hard? 'compare-regex-matches "Unknown form ~x0." tree)))))

; The captures of the groups from 1 to N, in the form of the file.

(defun compare-regex-matches-groups (index n captures)
  (declare (xargs :measure (nfix (- (+ 1 n) index))))
  (if (or (not (natp index)) (not (natp n)) (> index n))
      nil
    (b* ((capture? (group-capture-with-index index captures)))
      (cons (and capture?
                 (list (group-capture->start capture?)
                       (group-capture->end capture?)))
            (compare-regex-matches-groups (+ 1 index) n captures)))))

; Compare the texts of one regular expression.
; Return two numbers: the texts on which the first match differs,
; and the texts on which it is the same and the captures differ.

(defun compare-regex-matches-texts (number tree regex cases ver shown)
  (b* (((when (endp cases)) (mv 0 0))
       (text (first (car cases)))
       (theirs (second (car cases)))
       (their-groups (third (car cases)))
       ((mv found start end captures)
        (regular-expression-search-captures regex text ver))
       (ours (and found (list start end)))
       (our-groups (and found
                        (compare-regex-matches-groups 1
                                                      (len their-groups)
                                                      captures)))
       (same (equal ours theirs))
       (same-groups (or (not same) (equal our-groups their-groups)))
       (- (and (not same)
               (< shown 20)
               (cw "~x0: ~x1~%  on ~x2: ~x3 here, ~x4 there.~%"
                   number tree text ours theirs)))
       (- (and (not same-groups)
               (< shown 20)
               (cw "~x0: ~x1~%  on ~x2: groups ~x3 here, ~x4 there.~%"
                   number tree text our-groups their-groups)))
       ((mv n m)
        (compare-regex-matches-texts number tree regex (cdr cases) ver
                                     (if (and same same-groups)
                                         shown
                                       (+ 1 shown)))))
    (mv (+ (if same 0 1) n)
        (+ (if same-groups 0 1) m))))

; The numbers are counted apart for the regular expressions
; in which no repetition repeats a part that can match an empty stretch
; (the function regular-expression-repetitions-nonempty-p),
; and for the others, where the order of the matches of a repetition
; depends on rules about its empty matches.
; COUNTS is a list of eight numbers: for the first kind and then for the
; second, the regular expressions, the texts, the texts on which
; the first match differs, and the texts on which the captures differ.

(defun compare-regex-matches-objects (objects ver counts)
  (b* (((when (endp objects)) counts)
       (object (car objects))
       (number (first object))
       (tree (second object))
       (cases (cddr object))
       (regex (compare-regex-matches-regex tree))
       ((unless (and (regular-expression-p regex)
                     (code-point-list-listp (strip-cars cases))))
        (er hard? 'compare-regex-matches "Malformed: ~x0." object))
       (shown (+ (third counts) (fourth counts)
                 (seventh counts) (eighth counts)))
       ((mv n m)
        (compare-regex-matches-texts number tree regex cases ver shown))
       (counts
        (if (regular-expression-repetitions-nonempty-p regex)
            (list* (+ 1 (first counts))
                   (+ (len cases) (second counts))
                   (+ n (third counts))
                   (+ m (fourth counts))
                   (cddddr counts))
          (list (first counts)
                (second counts)
                (third counts)
                (fourth counts)
                (+ 1 (fifth counts))
                (+ (len cases) (sixth counts))
                (+ n (seventh counts))
                (+ m (eighth counts))))))
    (compare-regex-matches-objects (cdr objects) ver counts)))

; Compare the regular expressions of a file.  For example:
;   (compare-regex-matches (version-v16.0.0) "/tmp/regex-matches.lsp" state)
; It prints the first twenty differences and the numbers.

(defun compare-regex-matches (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'compare-regex-matches "Cannot read ~x0." filename)
                state))
       (counts (compare-regex-matches-objects objects ver
                                              '(0 0 0 0 0 0 0 0))))
    (prog2$ (cw "No repetition of a part that can match an empty stretch: ~
                 ~x0 regular expressions, ~x1 texts; ~
                 the first match differs on ~x2, ~
                 and the captures alone on ~x3.~%~
                 The others: ~
                 ~x4 regular expressions, ~x5 texts; ~
                 the first match differs on ~x6, ~
                 and the captures alone on ~x7.~%"
                (first counts) (second counts) (third counts)
                (fourth counts) (fifth counts) (sixth counts)
                (seventh counts) (eighth counts))
            state)))
