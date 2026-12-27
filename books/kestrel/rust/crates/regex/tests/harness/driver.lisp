; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../translation")

(include-book "kestrel/unicode/regular-expression-match-iterations" :dir :system)
(include-book "kestrel/unicode/regular-expression-ordered-captures" :dir :system)
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ACL2 side of the differential tests of the translation of patterns
; (see the xdoc topic regex-differential-testing,
; and README.md in this directory).
; The program in the directory regex-driver writes a file
; with one object for each pattern, of the form
;
;   (number tree :rejected)
;
; if the crate rejects the pattern, and otherwise of one of the forms
;
;   (number tree groups (text matches captures) ... (text matches captures))
;   (number tree :set (first . last) ... (first . last))
;
; where tree is the pattern, in a notation that the functions below
; turn into a value of the fixtype regex-pattern.
; In the first form, groups is the number of capture groups
; that the crate reports; each text is a list of scalar values;
; matches is the list of the (start end) of the matches
; that the method find_iter of the crate returns;
; and captures is nil if the method captures finds no match
; and otherwise a list with, for each group in the order of their numbers,
; nil if the group did not match and (start end) if it did.
; The positions count scalar values.
; The second form is for a pattern that is one class:
; it has the ranges of the scalar values that the class matches.
;
; The function regex-harness-compare translates each pattern
; (the function regex-pattern-regular-expression,
; with the flags that hold where a pattern starts),
; and compares what the Unicode library has
; for the regular expression of the translation with what the crate found.
; This book chooses, for that, the definitions of the Unicode library
; that the comparisons of its README.md found nearest to the crate:
; the matches of a text are those of the :passing order
; with the :skipping iteration,
; and the captures are those of the first match in the :passing order.
; The functions are not in the manual:
; they are tools for testing, not part of the library.
;
; A class of a regular expression is evaluated many times,
; so the function that gives its ranges is memoized,
; and so are the two that say which names of a Unicode class
; the crate accepts.

(memoize 'unicode::character-class-ranges)
(memoize 'regex-property-name-class)
(memoize 'regex-property-value-class)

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

; The matches and the captures of the Unicode library, in the form of the file.

(defun regex-harness-stretches (matches)
  (if (endp matches)
      nil
    (cons (list (unicode::match-stretch->start (car matches))
                (unicode::match-stretch->end (car matches)))
          (regex-harness-stretches (cdr matches)))))

(defun regex-harness-captures (index n captures)
  (declare (xargs :measure (nfix (- (+ 1 n) index))))
  (if (or (not (natp index)) (not (natp n)) (> index n))
      nil
    (b* ((capture? (unicode::group-capture-with-index index captures)))
      (cons (and capture?
                 (list (unicode::group-capture->start capture?)
                       (unicode::group-capture->end capture?)))
            (regex-harness-captures (+ 1 index) n captures)))))

; Compare the texts of one pattern.
; Return two numbers: the texts on which the list of the matches differs,
; and the texts on which it is the same and the captures differ.

(defun regex-harness-texts (number tree regex groups cases ver shown)
  (b* (((when (endp cases)) (mv 0 0))
       (text (first (car cases)))
       (their-matches (second (car cases)))
       (their-captures (third (car cases)))
       (our-matches (regex-harness-stretches
                     (unicode::regular-expression-all-matches
                      (unicode::match-iteration-skipping)
                      (unicode::match-order-passing)
                      regex text ver)))
       ((mv found & & captures)
        (unicode::regular-expression-ordered-search-captures
         (unicode::match-order-passing) regex text ver))
       (our-captures (and found
                          (regex-harness-captures 1 groups captures)))
       (same (equal our-matches their-matches))
       (same-captures (or (not same)
                          (equal our-captures their-captures)))
       (- (and (not same)
               (< shown 20)
               (cw "~x0: ~x1~%  on ~x2: ~x3 here, ~x4 there.~%"
                   number tree text our-matches their-matches)))
       (- (and (not same-captures)
               (< shown 20)
               (cw "~x0: ~x1~%  on ~x2: captures ~x3 here, ~x4 there.~%"
                   number tree text our-captures their-captures)))
       ((mv n m)
        (regex-harness-texts number tree regex groups (cdr cases) ver
                             (if (and same same-captures)
                                 shown
                               (+ 1 shown)))))
    (mv (+ (if same 0 1) n)
        (+ (if same-captures 0 1) m))))

; The number of capture groups that the crate reports for a pattern,
; which is one less than the result of its method captures_len.
; It is not always the number of capture groups of the pattern:
; a repetition whose largest number of repetitions is 0 is the empty
; expression for the crate (the function Hir::repetition of the file
; src/hir/mod.rs of regex-syntax 0.8.12), so the groups inside it are gone
; (issue 1445 of rust-lang/regex), and the crate reports the largest number
; of a group that is left.
; The first function returns that number, or 0 if no group is left,
; and the number of the next group after the pattern.

(defun regex-harness-zero-operator-p (operator)
  (regex-repetition-operator-case
   operator
   :exactly (equal operator.count 0)
   :between (equal operator.max 0)
   :otherwise nil))

(mutual-recursion

 (defun regex-harness-reported-groups (pattern index)
   (regex-pattern-case
    pattern
    :concatenation (regex-harness-reported-groups-list pattern.items index)
    :alternation (regex-harness-reported-groups-list pattern.items index)
    :repetition (b* (((mv largest new-index)
                      (regex-harness-reported-groups pattern.sub index)))
                  (mv (if (regex-harness-zero-operator-p pattern.operator)
                          0
                        largest)
                      new-index))
    :capture (b* (((mv largest new-index)
                   (regex-harness-reported-groups pattern.sub (+ 1 index))))
               (mv (max index largest) new-index))
    :named-capture (b* (((mv largest new-index)
                         (regex-harness-reported-groups pattern.sub
                                                        (+ 1 index))))
                     (mv (max index largest) new-index))
    :group (regex-harness-reported-groups pattern.sub index)
    :otherwise (mv 0 index)))

 (defun regex-harness-reported-groups-list (patterns index)
   (b* (((when (endp patterns)) (mv 0 index))
        ((mv largest1 index)
         (regex-harness-reported-groups (car patterns) index))
        ((mv largest2 index)
         (regex-harness-reported-groups-list (cdr patterns) index)))
     (mv (max largest1 largest2) index))))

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

; COUNTS is a list of nineteen numbers.
; The first five are the patterns that the crate rejects
; with a syntax error and that have no translation;
; those that the crate rejects so and that have a translation;
; those that the crate accepts and that have no translation;
; those that the crate accepts, that have a translation,
; and for which the number of capture groups that the crate reports
; is not that of the function regex-harness-reported-groups;
; and those for which it is that number
; and not the number of capture groups of the pattern
; (the function regex-pattern-capture-count).
; The patterns of the first four kinds are not compared further.
; The others, those of the fifth kind among them,
; are counted apart for the regular expressions
; in which no repetition repeats a part that can match an empty stretch
; (the function unicode::regular-expression-repeated-parts-nonempty-p),
; and for the others, where the order of the matches of a repetition
; depends on rules about its empty matches.
; For the first kind and then for the second, the numbers are
; the patterns, the texts, the texts on which the matches differ,
; and the texts on which the captures alone differ.
; The next two numbers are for the patterns that are one class,
; which are not among those of the two kinds:
; the classes with the same scalar values as the crate's,
; and the others.
; The next two are the patterns that the crate rejects
; because the compiled pattern is too big:
; those that have a translation, as the translation
; does not look at the size, and those that have none.
; The last two are for the objects that are not patterns
; but lists of the scalar values with case variants:
; those that are the list of the Unicode library, and the others.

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
       (rejected (eq (third object) :rejected))
       (too-big (eq (third object) :too-big))
       (pattern (regex-harness-pattern tree))
       ((unless (regex-patternp pattern))
        (er hard? 'regex-harness-compare "Malformed: ~x0." object))
       ((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          ver))
       (shown (+ (nth 1 counts) (nth 2 counts) (nth 3 counts)
                 (nth 7 counts) (nth 8 counts)
                 (nth 11 counts) (nth 12 counts) (nth 14 counts)
                 (nth 16 counts)))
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
       ((when (eq (third object) :set))
        (b* ((same (regex-harness-same-set-p regex (cdddr object) ver))
             (- (and (not same)
                     (< shown 20)
                     (cw "~x0: ~x1~%  another set of scalar values.~%"
                         number tree))))
          (regex-harness-objects (cdr objects) ver
                                 (regex-harness-count (if same 13 14)
                                                      1
                                                      counts))))
       (groups (third object))
       (cases (cdddr object))
       ((unless (unicode::code-point-list-listp (strip-cars cases)))
        (er hard? 'regex-harness-compare "Malformed: ~x0." object))
       ((mv reported &) (regex-harness-reported-groups pattern 1))
       ((unless (equal groups reported))
        (prog2$ (and (< shown 20)
                     (cw "~x0: ~x1~%  ~x2 groups here, ~x3 there.~%"
                         number tree reported groups))
                (regex-harness-objects (cdr objects) ver
                                       (regex-harness-count 3 1 counts))))
       (counts (if (equal groups (regex-pattern-capture-count pattern))
                   counts
                 (regex-harness-count 4 1 counts)))
       ((mv n m)
        (regex-harness-texts number tree regex groups cases ver shown))
       (base (if (unicode::regular-expression-repeated-parts-nonempty-p
                  regex)
                 5
               9))
       (counts (regex-harness-count base 1 counts))
       (counts (regex-harness-count (+ 1 base) (len cases) counts))
       (counts (regex-harness-count (+ 2 base) n counts))
       (counts (regex-harness-count (+ 3 base) m counts)))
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
                                      '(0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)))
       (- (cw "Rejected by the crate with a syntax error: ~
               ~x0 patterns with no translation, ~
               ~x1 with a translation.~%~
               Rejected by the crate as too big: ~
               ~x5 patterns with a translation, ~x6 with none.~%~
               Accepted by the crate: ~x2 patterns with no translation; ~
               ~x3 with an unexpected number of capture groups; ~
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
       (- (cw "Patterns that are one class: ~
               ~x0 with the same scalar values, ~x1 with others.~%"
              (nth 13 counts) (nth 14 counts)))
       (- (cw "Lists of the scalar values with case variants: ~
               ~x0 the same, ~x1 not.~%"
              (nth 17 counts) (nth 18 counts))))
    state))
