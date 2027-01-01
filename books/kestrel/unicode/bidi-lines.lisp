; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-reordering")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable nfix natp))) ; for the types with fields of naturals

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-lines
  :parents (bidirectional-algorithm)
  :short "A paragraph that is displayed on several lines:
          rules L1 and L2 of the Unicode Bidirectional Algorithm
          on each line."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules up to I2 give each character of a paragraph a level,
     and they look at the whole paragraph.
     The paragraph is then broken into lines,
     and rules L1 and L2 act on each line by itself
     [UAX #9, Section 3.4].
     Where the lines break depends on the width of the display
     and on the widths of the glyphs, which are outside the algorithm:
     here a line is given by the positions
     at which it starts and ends in its paragraph.")
   (xdoc::p
    "Rule L1 looks at the end of the line:
     the white space and the isolate formatting characters
     at the end of each line go back to the paragraph embedding level,
     not only those at the end of the paragraph.
     So the level of such a character depends on where the lines break.
     The level of any other character does not
     (see @(see bidi-lines-theorems)).
     Rule L2 then reverses within the line.")
   (xdoc::p
    "The functions of @(see bidi-resolved-levels)
     and @(see bidi-reordering) take each paragraph to be on one line.
     Here @(tsee bidi-line-levels) and @(tsee bidi-line-order)
     are for one line of a paragraph of characters with their classes,
     and @(tsee bidi-levels-of-line) and @(tsee bidi-display-order-of-line)
     are for one line of a paragraph of code points
     in a version of Unicode.
     When the line is the whole paragraph,
     they give what the functions for one line per paragraph give
     (see @(see bidi-lines-theorems)).")
   (xdoc::p
    "The text with every character kept
     (see @(see bidi-displayed-text)),
     with rules L3 and L4, is not defined here for several lines:
     that topic takes each paragraph to be on one line."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (disable nfix natp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-paragraph-levels-before-l1 ((chars bidi-char-listp)
                                         (paragraph-level natp))
  :returns (levels bidi-level-option-listp)
  :short "The levels of the characters of a paragraph before rule L1."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the levels after rules I1 and I2,
     which do not depend on the lines.
     The steps are those of @(tsee bidi-paragraph-levels)
     without the last one, rule L1.
     The result has, for each character, its level,
     or @('nil') if rule X9 removes the character.")
   (xdoc::p
    "For rule X10, the function that is executed
     is @(tsee bidi-resolve-sequences)."))
  (b* ((originals (bidi-char-list-classes chars))
       ((mv explicit-levels classes)
        (bidi-explicit-levels originals paragraph-level))
       (lchars (bidi-remove-by-x9
                (bidi-leveled-chars chars explicit-levels classes)))
       (levels (mbe :logic (bidi-resolve-sequences-from
                            0
                            lchars
                            paragraph-level
                            (bidi-leveled-char-list-levels lchars))
                    :exec (bidi-resolve-sequences lchars paragraph-level))))
    (bidi-expand-levels originals levels))
  :hooks (:fix)

  ///

  (defret len-of-bidi-paragraph-levels-before-l1
    (equal (len levels)
           (len chars))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-reset-line-levels ((classes bidi-class-listp)
                                (levels bidi-level-option-listp)
                                (paragraph-level natp))
  :returns (mv (new-levels bidi-level-option-listp)
               (trailing booleanp))
  :short "Rule L1 on a line:
          put the separators and the white space before them
          and at the end of the line at the paragraph embedding level."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the list of the classes
     of all the characters of the line, the ones that they have by themselves,
     and the second is the list of their levels before rule L1,
     with @('nil') for a character that rule X9 removes.
     The level becomes the paragraph embedding level
     for each segment separator (@('S'))
     and paragraph separator (@('B')),
     and for each sequence of white space (@('WS'))
     and isolate formatting characters
     that comes just before one of those or at the end of the line
     [UAX #9, rule L1].
     A character that rule X9 removes is not there for the rule:
     it stays without a level,
     and it does not end such a sequence.")
   (xdoc::p
    "The second result says whether everything from the start
     of the list to the next separator, or to the end,
     is white space, isolate formatting characters
     or characters that rule X9 removes.")
   (xdoc::p
    "The function @(tsee bidi-reset-levels) is the same rule
     on the characters that rule X9 keeps,
     for a paragraph on one line
     (see @(see bidi-lines-theorems))."))
  (b* (((when (or (endp classes)
                  (endp levels)))
        (mv nil t))
       ((mv rest trailing)
        (bidi-reset-line-levels (cdr classes) (cdr levels) paragraph-level))
       (class (bidi-class-fix (car classes)))
       (level (acl2::maybe-natp-fix (car levels)))
       (paragraph-level (lnfix paragraph-level)))
    (cond ((bidi-class-removed-p class)
           (mv (cons level rest) trailing))
          ((or (equal (bidi-class-kind class) :segment-separator)
               (equal (bidi-class-kind class) :paragraph-separator))
           (mv (cons paragraph-level rest) t))
          ((or (equal (bidi-class-kind class) :white-space)
               (bidi-class-isolate-formatting-p class))
           (mv (cons (if trailing paragraph-level level) rest)
               trailing))
          (t (mv (cons level rest) nil))))
  :hooks (:fix)

  ///

  (defret len-of-bidi-reset-line-levels
    (implies (equal (len levels) (len classes))
             (equal (len new-levels)
                    (len classes)))
    :hints (("Goal" :induct t :in-theory (enable len fix)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-line-levels ((chars bidi-char-listp)
                          (paragraph-level natp)
                          (start natp)
                          (end natp))
  :guard (and (<= start end)
              (<= end (len chars)))
  :returns (levels bidi-level-option-listp)
  :short "The resolved levels of the characters of a line of a paragraph."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first two arguments are the characters of one paragraph
     and the paragraph embedding level
     (see @(tsee bidi-paragraph-embedding-level)).
     The line has the characters of the paragraph
     from the position @('start') to the position before @('end'),
     where the position of a character
     is the number of characters before it in the paragraph.
     The result has, for each character of the line, its resolved level,
     or @('nil') if rule X9 removes the character.")
   (xdoc::p
    "The levels before rule L1 are those of the paragraph
     (see @(tsee bidi-paragraph-levels-before-l1)),
     and rule L1 is applied to the line
     (see @(tsee bidi-reset-line-levels))."))
  (b* ((start (lnfix start))
       (length (nfix (- (lnfix end) start)))
       (classes (bidi-char-list-classes chars))
       (levels (bidi-paragraph-levels-before-l1 chars paragraph-level))
       ((mv levels &)
        (bidi-reset-line-levels (take length (nthcdr start classes))
                                (take length (nthcdr start levels))
                                paragraph-level)))
    levels)
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix)

  ///

  (defret len-of-bidi-line-levels
    (equal (len levels)
           (nfix (- (nfix end) (nfix start))))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-line-order ((chars bidi-char-listp)
                         (paragraph-level natp)
                         (start natp)
                         (end natp))
  :guard (and (<= start end)
              (<= end (len chars)))
  :returns (positions nat-listp)
  :short "The order of display of the characters of a line of a paragraph."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-line-levels).
     The result is the list of the positions in the paragraph
     of the characters of the line,
     in the order in which they are displayed from left to right
     [UAX #9, rule L2].
     The characters that rule X9 removes are left out
     (see @(tsee bidi-order-of-levels))."))
  (nat-list-add (bidi-order-of-levels
                 (bidi-line-levels chars paragraph-level start end))
                start)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-levels-of-line ((cps code-point-listp)
                             (direction paragraph-direction-p)
                             (start natp)
                             (end natp)
                             (ver versionp))
  :guard (and (<= start end)
              (<= end (len cps)))
  :returns (levels bidi-level-option-listp)
  :short "The resolved levels of a line of a paragraph of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the list of the code points of one paragraph.
     The second gives the direction of the paragraph,
     or says that the paragraph finds its own
     (see @(tsee bidi-paragraph-embedding-level)).
     The line has the code points of the paragraph
     from the position @('start') to the position before @('end').
     The result has an element for each code point of the line:
     its resolved level, or @('nil') if rule X9 removes it.
     See @(tsee bidi-line-levels)."))
  (b* ((chars (code-points-to-bidi-chars cps ver)))
    (bidi-line-levels chars
                      (bidi-paragraph-embedding-level chars direction)
                      start
                      end))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-display-order-of-line ((cps code-point-listp)
                                    (direction paragraph-direction-p)
                                    (start natp)
                                    (end natp)
                                    (ver versionp))
  :guard (and (<= start end)
              (<= end (len cps)))
  :returns (positions nat-listp)
  :short "The order in which a line of a paragraph of code points
          is displayed, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-levels-of-line).
     The result is the list of the positions in the paragraph
     of the code points of the line, from left to right
     as the line is displayed.
     The code points that rule X9 removes are not in the result.
     See @(tsee bidi-line-order).")
   (xdoc::p
    "For example, take the paragraph of the five code points
     U+0061, U+0020, U+05D0, U+0020 and U+05D1,
     a Latin letter, a space, a Hebrew letter,
     a space and a Hebrew letter, from left to right.
     On one line the order is 0, 1, 4, 3 and 2.
     If the line breaks after the second space,
     the first line has the order 0, 1, 2 and 3,
     with the space at the right end of the line,
     and the second line has the order 4
     (see @(see bidi-lines-theorems))."))
  (b* ((chars (code-points-to-bidi-chars cps ver)))
    (bidi-line-order chars
                     (bidi-paragraph-embedding-level chars direction)
                     start
                     end))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule L1 on the characters that rule X9 keeps
; is rule L1 on a line with all the characters.

(local
 (define kept-classes ((classes bidi-class-listp))
   :returns (kept bidi-class-listp)
   (cond ((endp classes) nil)
         ((bidi-class-removed-p (car classes))
          (kept-classes (cdr classes)))
         (t (cons (bidi-class-fix (car classes))
                  (kept-classes (cdr classes)))))
   :hooks nil))

(local
 (define lchars-originals ((lchars bidi-leveled-char-listp))
   :returns (classes bidi-class-listp)
   (if (endp lchars)
       nil
     (cons (bidi-leveled-char->original (car lchars))
           (lchars-originals (cdr lchars))))
   :hooks nil
   ///
   (defrule lchars-originals-under-iff
     (iff (lchars-originals lchars)
          (consp lchars))
     :expand ((lchars-originals lchars)))))

(defrulel lchars-originals-of-bidi-remove-by-x9-of-bidi-leveled-chars
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars)))
           (equal (lchars-originals
                   (bidi-remove-by-x9
                    (bidi-leveled-chars chars levels classes)))
                  (kept-classes (bidi-char-list-classes chars))))
  :induct (bidi-leveled-chars chars levels classes)
  :enable (bidi-leveled-chars
           bidi-remove-by-x9
           lchars-originals
           kept-classes
           bidi-char-list-classes
           len
           fix))

(local
 (defun reset-induction (originals lchars levels)
   (cond ((endp originals) (list lchars levels))
         ((bidi-class-removed-p (car originals))
          (reset-induction (cdr originals) lchars levels))
         (t (reset-induction (cdr originals) (cdr lchars) (cdr levels))))))

(defrulel bidi-reset-levels-in-terms-of-bidi-reset-line-levels
  (implies (and (equal (lchars-originals lchars)
                       (kept-classes originals))
                (equal (len levels) (len lchars)))
           (and (equal (bidi-expand-levels
                        originals
                        (mv-nth 0 (bidi-reset-levels lchars
                                                     levels
                                                     paragraph-level)))
                       (mv-nth 0 (bidi-reset-line-levels
                                  originals
                                  (bidi-expand-levels originals levels)
                                  paragraph-level)))
                (iff (mv-nth 1 (bidi-reset-line-levels
                                originals
                                (bidi-expand-levels originals levels)
                                paragraph-level))
                     (mv-nth 1 (bidi-reset-levels lchars
                                                  levels
                                                  paragraph-level)))))
  :induct (reset-induction originals lchars levels)
  :enable (bidi-reset-line-levels
           bidi-expand-levels
           bidi-reset-levels
           lchars-originals
           kept-classes
           acl2::maybe-natp-fix
           nfix
           len
           fix))

(defrulel nat-list-add-of-0
  (equal (nat-list-add list 0)
         (nat-list-fix list))
  :induct (len list)
  :enable (nat-list-add nat-list-fix len nfix fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lemmas for the theorems.

(defrulel bidi-levels-of-chars-when-not-consp
  (implies (not (consp chars))
           (equal (bidi-levels-of-chars chars direction)
                  nil))
  :expand ((bidi-levels-of-chars chars direction)))

(defrulel bidi-order-of-chars-when-not-consp
  (implies (not (consp chars))
           (equal (bidi-order-of-chars chars direction offset)
                  nil))
  :expand ((bidi-order-of-chars chars direction offset)))

(defrulel bidi-paragraph-levels-when-not-consp
  (implies (not (consp chars))
           (equal (bidi-paragraph-levels chars paragraph-level)
                  nil))
  :enable (bidi-paragraph-levels
           bidi-char-list-classes
           bidi-expand-levels
           bidi-reset-line-levels))

(defrulel bidi-order-of-levels-of-nil
  (equal (bidi-order-of-levels nil)
         nil)
  :enable ((:e bidi-order-of-levels)))

(defrulel bidi-levels-of-chars-when-one-paragraph
  (implies (equal (bidi-paragraph-length chars)
                  (len chars))
           (equal (bidi-levels-of-chars chars direction)
                  (bidi-paragraph-levels
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :expand ((bidi-levels-of-chars chars direction))
  :enable nfix)

(defrulel bidi-order-of-chars-when-one-paragraph
  (implies (equal (bidi-paragraph-length chars)
                  (len chars))
           (equal (bidi-order-of-chars chars direction 0)
                  (bidi-paragraph-order
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :expand ((bidi-order-of-chars chars direction 0))
  :enable (bidi-paragraph-order nfix))

(defrulel nth-of-bidi-char-list-classes
  (implies (< (nfix i) (len chars))
           (equal (nth i (bidi-char-list-classes chars))
                  (bidi-char->class (nth i chars))))
  :induct (nth i chars)
  :enable (nth bidi-char-list-classes len nfix))

(defrulel maybe-natp-fix-of-nth-when-bidi-level-option-listp
  (implies (bidi-level-option-listp levels)
           (equal (acl2::maybe-natp-fix (nth i levels))
                  (nth i levels)))
  :induct (nth i levels)
  :enable (nth bidi-level-option-listp))

(local
 (defun nth-of-two-induction (i x y)
   (if (or (zp i) (atom x) (atom y))
       (list i x y)
     (nth-of-two-induction (- i 1) (cdr x) (cdr y)))))

(defrulel nth-of-bidi-reset-line-levels
  (implies (and (< (nfix i) (len classes))
                (< (nfix i) (len levels))
                (b* ((class (bidi-class-fix (nth i classes))))
                  (not (or (equal (bidi-class-kind class) :segment-separator)
                           (equal (bidi-class-kind class) :paragraph-separator)
                           (equal (bidi-class-kind class) :white-space)
                           (bidi-class-isolate-formatting-p class)))))
           (equal (nth i (mv-nth 0 (bidi-reset-line-levels classes
                                                           levels
                                                           paragraph-level)))
                  (acl2::maybe-natp-fix (nth i levels))))
  :induct (nth-of-two-induction i classes levels)
  :enable (bidi-reset-line-levels nth len nfix fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-lines-theorems
  :short "A line that is the whole paragraph
          gives the levels and the order of a paragraph on one line;
          and where the lines break
          changes only the levels that rule L1 may reset."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that the levels of a paragraph on one line
     (see @(tsee bidi-paragraph-levels))
     are the levels before rule L1
     with rule L1 on the line of all the characters.
     It is disabled: it replaces that function by two others.
     The next two theorems are about the line
     that starts at the position 0 and ends at the length of the paragraph:
     its levels and its order are those of the paragraph on one line.
     The two after those say the same for code points,
     when the list of code points is one paragraph,
     which is when its first paragraph has all its code points
     (see @(tsee bidi-paragraph-length)).")
   (xdoc::p
    "The theorem @('nth-of-bidi-line-levels') is about a character
     that is not a segment separator, a paragraph separator,
     white space or an isolate formatting character:
     on any line that has it,
     its level is the level that it has when the paragraph is on one line.
     So the lines change only the levels of the characters
     of those four kinds.")
   (xdoc::p
    "The last theorem is the example
     of @(tsee bidi-display-order-of-line),
     in each version of Unicode.")
   (xdoc::p
    "The order of a line is the order that @(tsee bidi-order-of-levels)
     gives to the levels of the line, moved to the positions of the line;
     so the theorems about that function
     (see @(see bidi-rearrangement-theorems))
     are also about the lines."))

  (defruled bidi-paragraph-levels-in-terms-of-bidi-reset-line-levels
    (equal (bidi-paragraph-levels chars paragraph-level)
           (mv-nth 0 (bidi-reset-line-levels
                      (bidi-char-list-classes chars)
                      (bidi-paragraph-levels-before-l1 chars paragraph-level)
                      paragraph-level)))
    :enable (bidi-paragraph-levels-before-l1
             bidi-paragraph-levels))

  (defrule bidi-line-levels-of-whole-paragraph
    (implies (equal end (len chars))
             (equal (bidi-line-levels chars paragraph-level 0 end)
                    (bidi-paragraph-levels chars paragraph-level)))
    :enable (bidi-line-levels
             bidi-paragraph-levels-in-terms-of-bidi-reset-line-levels
             nfix
             fix))

  (defrule bidi-line-order-of-whole-paragraph
    (implies (equal end (len chars))
             (equal (bidi-line-order chars paragraph-level 0 end)
                    (bidi-paragraph-order chars paragraph-level)))
    :enable (bidi-line-order bidi-paragraph-order))

  (defrule bidi-levels-of-line-of-whole-paragraph
    (implies (and (equal (bidi-paragraph-length
                          (code-points-to-bidi-chars cps ver))
                         (len cps))
                  (equal end (len cps)))
             (equal (bidi-levels-of-line cps direction 0 end ver)
                    (bidi-levels cps direction ver)))
    :enable (bidi-levels-of-line bidi-levels))

  (defrule bidi-display-order-of-line-of-whole-paragraph
    (implies (and (equal (bidi-paragraph-length
                          (code-points-to-bidi-chars cps ver))
                         (len cps))
                  (equal end (len cps)))
             (equal (bidi-display-order-of-line cps direction 0 end ver)
                    (bidi-display-order cps direction ver)))
    :enable (bidi-display-order-of-line bidi-display-order))

  (defrule nth-of-bidi-line-levels
    (implies (and (natp start)
                  (natp end)
                  (natp i)
                  (< (+ start i) end)
                  (<= end (len chars))
                  (b* ((class (bidi-char->class (nth (+ start i) chars))))
                    (not (or (equal (bidi-class-kind class)
                                    :segment-separator)
                             (equal (bidi-class-kind class)
                                    :paragraph-separator)
                             (equal (bidi-class-kind class)
                                    :white-space)
                             (bidi-class-isolate-formatting-p class)))))
             (equal (nth i (bidi-line-levels chars paragraph-level start end))
                    (nth (+ start i)
                         (bidi-paragraph-levels chars paragraph-level))))
    :enable (bidi-line-levels
             bidi-paragraph-levels-in-terms-of-bidi-reset-line-levels
             nfix
             fix))

  (defrulel bidi-lines-example-at-version-fix
    (b* ((ver (version-fix ver))
         (cps '(#x61 #x20 #x5D0 #x20 #x5D1))
         (direction (paragraph-direction-left-to-right)))
      (and (equal (bidi-levels-of-line cps direction 0 5 ver)
                  '(0 0 1 1 1))
           (equal (bidi-display-order-of-line cps direction 0 5 ver)
                  '(0 1 4 3 2))
           (equal (bidi-levels-of-line cps direction 0 4 ver)
                  '(0 0 1 0))
           (equal (bidi-display-order-of-line cps direction 0 4 ver)
                  '(0 1 2 3))
           (equal (bidi-levels-of-line cps direction 4 5 ver)
                  '(1))
           (equal (bidi-display-order-of-line cps direction 4 5 ver)
                  '(4))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-lines-example
    (b* ((cps '(#x61 #x20 #x5D0 #x20 #x5D1))
         (direction (paragraph-direction-left-to-right)))
      (and (equal (bidi-levels-of-line cps direction 0 5 ver)
                  '(0 0 1 1 1))
           (equal (bidi-display-order-of-line cps direction 0 5 ver)
                  '(0 1 4 3 2))
           (equal (bidi-levels-of-line cps direction 0 4 ver)
                  '(0 0 1 0))
           (equal (bidi-display-order-of-line cps direction 0 4 ver)
                  '(0 1 2 3))
           (equal (bidi-levels-of-line cps direction 4 5 ver)
                  '(1))
           (equal (bidi-display-order-of-line cps direction 4 5 ver)
                  '(4))))
    :rule-classes nil
    :use bidi-lines-example-at-version-fix))
