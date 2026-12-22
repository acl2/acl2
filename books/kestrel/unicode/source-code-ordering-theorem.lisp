; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-ordering")

(local (include-book "source-code-ordering-blocks"))
(local (include-book "source-code-ordering-boundary-neutrals"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ isolate-insertion-theorem
  :parents (source-code-ordering)
  :short "Two theorems: under two conditions on a line of source code,
          the Unicode Bidirectional Algorithm,
          after the equivalent isolate insertion,
          displays the characters of the line
          in the order of the basic ordering,
          each character in the same direction."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 4.1.2.1] says that a document
     displayed in the basic ordering
     must display in the same order as the document
     with the isolates inserted, displayed by the algorithm
     with each line as a paragraph.
     There are lines for which the two orders differ
     (see @(tsee basic-ordering-with-isolates-differences)).
     The first theorem of this book says that the two orders are the same
     for every line that meets two conditions
     (see @(tsee isolate-insertion-conditions-p)):")
   (xdoc::ol
    (xdoc::li
     "No atom of the line has a character
      of the bidirectional class @('B') (Paragraph Separator),
      a character that starts or ends an embedding or an override,
      or an isolate formatting character
      (see @(tsee bidi-plain-code-points-p)).")
    (xdoc::li
     "For each atom that has a character
      to which rule L1 of the algorithm gives
      the paragraph embedding level of the line with the isolates
      (see @(tsee bidi-reset-by-rule-l1-p)):
      that level is the paragraph embedding level
      of the atom displayed alone,
      and it is the level that goes with the atom order,
      0 for the order from left to right
      and 1 for the order from right to left."))
   (xdoc::p
    "An atom may have characters
     of the class @('BN') (Boundary Neutral),
     such as U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER,
     which [UTS #55, Section 5.1.3] allows in identifiers
     (see @(tsee source-code-security-profile)).
     Rule X9 of the algorithm removes the characters of that class,
     and they do not change the levels or the order of display
     of the other characters (see @(tsee bidi-boundary-neutrals)).")
   (xdoc::p
    "Rule L1 gives the paragraph embedding level
     to the segment separators (class @('S')), such as the tab,
     to the white space before a segment separator,
     and to the white space at the end of the line.
     The isolate formatting characters do not stop such white space,
     and the characters of the class @('BN') are not there
     when the rule is applied.
     So the white space at the end of an atom gets that level
     when only white space and characters of the class @('BN')
     follow it in the next atoms
     up to a segment separator or to the end of the line.")
   (xdoc::p
    "The second theorem is about the levels of the characters.
     For every line that meets the same conditions,
     each character has in the two displays
     levels that are both even or both odd, or it has no level in both
     (see @(tsee source-levels-same-directions-p)).
     So the character is displayed in the same direction in both,
     and a character with a mirrored glyph has that glyph
     in both or in neither [UAX #9, rule L4].
     The levels themselves differ:
     in the line with the isolates a character is inside two isolates.")
   (xdoc::p
    "The theorems hold for every list of atoms,
     for both atom orders, for the three directions of the paragraph
     of the line with the isolates, and in each supported version.")
   (xdoc::p
    "The two lines of code that [UTS #55] gives as examples
     meet the conditions, and so does a line
     with U+200D ZERO WIDTH JOINER in an identifier.
     The seven lines of
     @(tsee basic-ordering-with-isolates-differences) do not
     (see @(tsee isolate-insertion-conditions-of-examples)).
     Three of the seven meet the first condition and not the second,
     and four do not meet the first.
     The conditions are enough and not needed:
     a line whose comment has two Hebrew letters in an embedding,
     which starts with U+202B RIGHT-TO-LEFT EMBEDDING
     and ends with U+202C POP DIRECTIONAL FORMATTING,
     does not meet the first one, and its two orders are the same."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-plain-code-points-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that a list of code points has no paragraph separator,
          no character that starts or ends an embedding or an override,
          and no isolate formatting character,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters that the list must not have are those
     of the bidirectional class @('B') (Paragraph Separator);
     those that rule X9 of the Unicode Bidirectional Algorithm removes
     (see @(tsee bidi-class-removed-p)),
     except those of the class @('BN') (Boundary Neutral):
     they are the characters that start or end
     an embedding or an override;
     and the isolate formatting characters
     (see @(tsee bidi-class-isolate-formatting-p)).")
   (xdoc::p
    "The list may have characters of the class @('BN'),
     which has U+200C ZERO WIDTH NON-JOINER
     and U+200D ZERO WIDTH JOINER:
     they do not change the levels or the order of display
     of the other characters (see @(tsee bidi-boundary-neutrals))."))
  (or (endp cps)
      (b* ((class (code-point-bidi-class (car cps) ver)))
        (and (not (equal (bidi-class-kind class) :paragraph-separator))
             (or (equal (bidi-class-kind class) :boundary-neutral)
                 (not (bidi-class-removed-p class)))
             (not (bidi-class-isolate-formatting-p class))
             (bidi-plain-code-points-p (cdr cps) ver))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-plain-code-points-p
    :hints (("Goal"
             :induct (bidi-plain-code-points-p cps ver)
             :expand ((bidi-plain-code-points-p (code-point-list-fix cps)
                                                ver))
             :in-theory (enable bidi-plain-code-points-p)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-white-to-separator-p ((cps code-point-listp)
                                   (after booleanp)
                                   (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that a list of code points has only white space,
          isolate formatting characters
          and characters of the class @('BN')
          before its first separator,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A separator is a character of the bidirectional class
     @('S') (Segment Separator) or @('B') (Paragraph Separator),
     white space is the class @('WS'),
     and @('BN') is the class Boundary Neutral.
     When the list has no separator,
     the result is true if every code point of the list
     is white space, an isolate formatting character
     or a character of the class @('BN'),
     and the argument @('after') is true.
     That argument says whether the same check succeeds
     on the text that follows the list on its line;
     it is true when nothing follows the list.")
   (xdoc::p
    "Rule L1 of the Unicode Bidirectional Algorithm gives
     the paragraph embedding level to the white space
     and to the isolate formatting characters that come
     before a separator or at the end of the line,
     with only such characters in between [UAX #9, rule L1].
     The rule is applied after rule X9 has removed
     the characters of the class @('BN') from the text,
     so the check passes over them.
     The rule gives that level to a character of those two kinds
     exactly when this check succeeds on the text after the character,
     in a text that has no character
     that starts or ends an embedding or an override."))
  (b* (((when (endp cps)) (and after t))
       (class (code-point-bidi-class (car cps) ver)))
    (cond ((or (equal (bidi-class-kind class) :segment-separator)
               (equal (bidi-class-kind class) :paragraph-separator))
           t)
          ((or (equal (bidi-class-kind class) :white-space)
               (equal (bidi-class-kind class) :boundary-neutral)
               (bidi-class-isolate-formatting-p class))
           (bidi-white-to-separator-p (cdr cps) after ver))
          (t nil)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-white-to-separator-p
    :hints (("Goal"
             :induct (bidi-white-to-separator-p cps after ver)
             :expand ((:free (after)
                       (bidi-white-to-separator-p (code-point-list-fix cps)
                                                  after
                                                  ver)))
             :in-theory (enable bidi-white-to-separator-p)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-reset-by-rule-l1-p ((cps code-point-listp)
                                 (after booleanp)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that rule L1 gives the paragraph embedding level
          to some character of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list is a part of a line,
     and the argument @('after') says whether the text
     that follows the list on the line has only white space,
     isolate formatting characters
     and characters of the class @('BN') (Boundary Neutral)
     before its first separator
     (see @(tsee bidi-white-to-separator-p)).
     Rule L1 of the Unicode Bidirectional Algorithm gives
     the paragraph embedding level to each separator,
     and to each character that is white space
     or an isolate formatting character
     when that check succeeds on the text after the character
     [UAX #9, rule L1].
     The result is true if the list has a character
     to which the rule gives that level,
     also when the character had that level before the rule."))
  (b* (((when (endp cps)) nil)
       (class (code-point-bidi-class (car cps) ver)))
    (cond ((or (equal (bidi-class-kind class) :segment-separator)
               (equal (bidi-class-kind class) :paragraph-separator))
           t)
          ((or (equal (bidi-class-kind class) :white-space)
               (bidi-class-isolate-formatting-p class))
           (or (bidi-white-to-separator-p (cdr cps) after ver)
               (bidi-reset-by-rule-l1-p (cdr cps) after ver)))
          (t (bidi-reset-by-rule-l1-p (cdr cps) after ver))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-reset-by-rule-l1-p
    :hints (("Goal"
             :induct (bidi-reset-by-rule-l1-p cps after ver)
             :expand ((:free (after)
                       (bidi-reset-by-rule-l1-p (code-point-list-fix cps)
                                                after
                                                ver)))
             :in-theory (enable bidi-reset-by-rule-l1-p)))))

;;;;;;;;;;;;;;;;;;;;

(define atom-order-level ((order atom-order-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  :short "The embedding level that goes with an atom order."
  :long
  (xdoc::topstring
   (xdoc::p
    "The level is 0 for the order from left to right
     and 1 for the order from right to left:
     the paragraph embedding level of a paragraph of that direction
     (see @(tsee bidi-paragraph-embedding-level))."))
  (atom-order-case order
                   :left-to-right 0
                   :right-to-left 1)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define isolate-insertion-paragraph-level ((direction paragraph-direction-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  :short "The paragraph embedding level of a line of source code
          with the equivalent isolate insertion,
          when no atom of the line has
          a character that the first condition excludes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The level is 1 when the direction of the paragraph
     is given as right-to-left and 0 when it is given as left-to-right.
     When the direction is found from the text,
     the level is 0:
     the line starts with an isolate initiator
     and its matching @('PDI') is the last character of the line,
     so rule P2 of the Unicode Bidirectional Algorithm
     finds no character, and rule P3 sets the level to 0.
     The theorem
     @('bidi-paragraph-embedding-level-of-basic-ordering-with-isolates')
     says that this is the level of every such line
     (see @(tsee isolate-insertion-conditions-theorems))."))
  (paragraph-direction-case direction
                            :right-to-left 1
                            :otherwise 0)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-atom-paragraph-level ((atom source-atom-p)
                                     (order atom-order-p)
                                     (ver versionp))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  :short "The paragraph embedding level of an atom
          displayed alone in the basic ordering,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The atom is displayed as a paragraph
     with the direction of @(tsee source-atom-direction):
     the level is 0 for a numeric atom;
     for a comment content atom it is the level
     that rules P2 and P3 of the Unicode Bidirectional Algorithm
     give to the text of the atom;
     for any other atom it is the level of the atom order
     (see @(tsee atom-order-level))."))
  (bidi-paragraph-embedding-level
   (code-points-to-bidi-chars (source-atom->code-points atom) ver)
   (source-atom-direction atom order))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define isolate-insertion-conditions-p ((atoms source-atom-listp)
                                        (order atom-order-p)
                                        (direction paragraph-direction-p)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "The two conditions on a line of source code under which
          the equivalent isolate insertion is proved to display the line
          in the basic ordering, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are the atoms of the line, the atom order,
     and the direction of the paragraph
     as which the Unicode Bidirectional Algorithm
     displays the line with the isolates.
     Each atom must meet two conditions:")
   (xdoc::ol
    (xdoc::li
     "The atom has no paragraph separator,
      no character that starts or ends an embedding or an override,
      and no isolate formatting character
      (see @(tsee bidi-plain-code-points-p)).")
    (xdoc::li
     "If rule L1 gives the paragraph embedding level of the line
      to a character of the atom
      (see @(tsee bidi-reset-by-rule-l1-p)),
      then that level
      (see @(tsee isolate-insertion-paragraph-level))
      is the paragraph embedding level of the atom displayed alone
      (see @(tsee source-atom-paragraph-level)),
      and it is the level of the atom order
      (see @(tsee atom-order-level))."))
   (xdoc::p
    "For the second condition,
     the text that follows an atom on the line with the isolates
     is the text of the next atoms:
     the inserted characters between them
     are isolate formatting characters,
     which rule L1 treats like white space."))
  (b* (((when (endp atoms)) t)
       (cps (source-atom->code-points (car atoms)))
       (after (bidi-white-to-separator-p
               (source-atom-list-code-points (cdr atoms))
               t
               ver))
       (level (isolate-insertion-paragraph-level direction)))
    (and (bidi-plain-code-points-p cps ver)
         (or (not (bidi-reset-by-rule-l1-p cps after ver))
             (and (equal (source-atom-paragraph-level (car atoms) order ver)
                         level)
                  (equal (atom-order-level order) level)))
         (isolate-insertion-conditions-p (cdr atoms) order direction ver)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv isolate-insertion-conditions-p
    :hints (("Goal"
             :induct (isolate-insertion-conditions-p atoms order direction
                                                     ver)
             :expand ((:free (order direction ver)
                       (isolate-insertion-conditions-p
                        (source-atom-list-fix atoms)
                        order direction ver))
                      (:free (order direction ver)
                       (isolate-insertion-conditions-p
                        atoms order direction ver)))
             :in-theory (enable isolate-insertion-conditions-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The proof of the theorem.
;
; The books of the proof:
;
; - bidi-trailing-classes.lisp: white space and isolate formatting characters
;   at the end of an isolating run sequence get the embedding level,
;   when eos has the direction of that level.
;
; - bidi-sequence-levels.lisp: two facts about the levels after rule X10
;   of a paragraph given with its explicit levels.
;
; - bidi-isolated-blocks.lisp: the levels that the algorithm gives
;   to a line made of an isolate initiator, blocks and a PDI,
;   where a block is an isolate initiator, characters
;   that rule X9 does not remove and that are not of the class B
;   nor isolate formatting characters, and a PDI.
;   The levels of the characters of a block are
;   those of the block as a paragraph of its own,
;   plus an even number, before rule L1.
;
; - bidi-reordering-pairs.lisp (a book with documentation):
;   rule L2 for two positions.  The first is displayed before the second
;   exactly when the lowest level from one to the other is even.
;
; - source-code-ordering-blocks.lisp: for two characters of the line,
;   the lowest level between them has the parity that the basic ordering
;   of the blocks needs, under a condition on the blocks;
;   and two lists without duplicates that have the same elements
;   and that order each pair of elements in the same way are equal.
;   Under the same condition, the level of a character in the line
;   and its level in its block as a paragraph are both even or both odd.
;
; - bidi-boundary-neutrals.lisp (a book with documentation):
;   the characters of the class BN do not change the levels
;   or the order of display of the other characters.
;
; - source-code-ordering-boundary-neutrals.lisp: each of the two orders
;   of a line is the same order of the line without its characters
;   of the class BN, with each position replaced by the position
;   of the same character in the line; and the levels of each
;   of the two displays are those of the line without those characters,
;   with no level for the characters of the class BN.
;
; This book includes locally source-code-ordering-blocks.lisp
; and source-code-ordering-boundary-neutrals.lisp,
; which include the other books.
;
; This book has two parts.  The first part is about the lines
; that have no character of the class BN.  It turns the atoms
; of such a line into blocks, and the conditions on the atoms
; into the condition on the blocks.  Its conditions are the functions
; STRICT-PLAIN-P, STRICT-WHITE-P, STRICT-RESET-P and STRICT-CONDITIONS-P,
; which do not allow the class BN in an atom, and its theorems are
; BASIC-ORDERING-WITH-ISOLATES-ORDER-WHEN-STRICT-CONDITIONS
; and BASIC-ORDERING-WITH-ISOLATES-LEVELS-WHEN-STRICT-CONDITIONS.
; The second part takes the characters of the class BN out of the atoms
; of any line: the conditions on the line are the strict conditions
; on the line without them, and the theorems of the first part
; give the theorems of the book.

;;;;;;;;;;;;;;;;;;;; the conditions for a line without the class BN

(local
 (define strict-plain-p ((cps code-point-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (b* ((class (code-point-bidi-class (car cps) ver)))
         (and (not (equal (bidi-class-kind class) :paragraph-separator))
              (not (bidi-class-removed-p class))
              (not (bidi-class-isolate-formatting-p class))
              (strict-plain-p (cdr cps) ver))))
   :hooks nil ; done below

   ///

   (fty::deffixequiv strict-plain-p
     :hints (("Goal"
              :induct (strict-plain-p cps ver)
              :expand ((strict-plain-p (code-point-list-fix cps) ver))
              :in-theory (enable strict-plain-p))))))

(local
 (define strict-white-p ((cps code-point-listp)
                         (after booleanp)
                         (ver versionp))
   :returns (yes/no booleanp)
   (b* (((when (endp cps)) (and after t))
        (class (code-point-bidi-class (car cps) ver)))
     (cond ((or (equal (bidi-class-kind class) :segment-separator)
                (equal (bidi-class-kind class) :paragraph-separator))
            t)
           ((or (equal (bidi-class-kind class) :white-space)
                (bidi-class-isolate-formatting-p class))
            (strict-white-p (cdr cps) after ver))
           (t nil)))
   :hooks nil ; done below

   ///

   (fty::deffixequiv strict-white-p
     :hints (("Goal"
              :induct (strict-white-p cps after ver)
              :expand ((:free (after)
                        (strict-white-p (code-point-list-fix cps)
                                        after
                                        ver)))
              :in-theory (enable strict-white-p))))))

(local
 (define strict-reset-p ((cps code-point-listp)
                         (after booleanp)
                         (ver versionp))
   :returns (yes/no booleanp)
   (b* (((when (endp cps)) nil)
        (class (code-point-bidi-class (car cps) ver)))
     (cond ((or (equal (bidi-class-kind class) :segment-separator)
                (equal (bidi-class-kind class) :paragraph-separator))
            t)
           ((or (equal (bidi-class-kind class) :white-space)
                (bidi-class-isolate-formatting-p class))
            (or (strict-white-p (cdr cps) after ver)
                (strict-reset-p (cdr cps) after ver)))
           (t (strict-reset-p (cdr cps) after ver))))
   :hooks nil ; done below

   ///

   (fty::deffixequiv strict-reset-p
     :hints (("Goal"
              :induct (strict-reset-p cps after ver)
              :expand ((:free (after)
                        (strict-reset-p (code-point-list-fix cps)
                                        after
                                        ver)))
              :in-theory (enable strict-reset-p))))))

(local
 (define strict-conditions-p ((atoms source-atom-listp)
                              (order atom-order-p)
                              (direction paragraph-direction-p)
                              (ver versionp))
   :returns (yes/no booleanp)
   (b* (((when (endp atoms)) t)
        (cps (source-atom->code-points (car atoms)))
        (after (strict-white-p (source-atom-list-code-points (cdr atoms))
                               t
                               ver))
        (level (isolate-insertion-paragraph-level direction)))
     (and (strict-plain-p cps ver)
          (or (not (strict-reset-p cps after ver))
              (and (equal (source-atom-paragraph-level (car atoms) order ver)
                          level)
                   (equal (atom-order-level order) level)))
          (strict-conditions-p (cdr atoms) order direction ver)))
   :hooks nil ; done below

   ///

   (fty::deffixequiv strict-conditions-p
     :hints (("Goal"
              :induct (strict-conditions-p atoms order direction ver)
              :expand ((:free (order direction ver)
                        (strict-conditions-p (source-atom-list-fix atoms)
                                             order direction ver))
                       (:free (order direction ver)
                        (strict-conditions-p atoms order direction ver)))
              :in-theory (enable strict-conditions-p))))))

;;;;;;;;;;;;;;;;;;;; from code points to classes

(defrulel bidi-plain-class-listp-of-classes-of-code-points
  (equal (bidi-plain-class-listp
          (bidi-char-list-classes (code-points-to-bidi-chars cps ver)))
         (strict-plain-p cps ver))
  :induct (len cps)
  :enable (len strict-plain-p code-points-to-bidi-chars
               bidi-char-list-classes code-point-bidi-char
               bidi-plain-class-p))

(defrulel bidi-trailing-flag-of-classes-of-code-points
  (equal (bidi-trailing-flag
          (bidi-char-list-classes (code-points-to-bidi-chars cps ver))
          after)
         (strict-white-p cps after ver))
  :induct (len cps)
  :enable (len strict-white-p code-points-to-bidi-chars
               bidi-char-list-classes code-point-bidi-char
               bidi-trailing-flag))

(defrulel bidi-reset-in-classes-p-of-classes-of-code-points
  (equal (bidi-reset-in-classes-p
          (bidi-char-list-classes (code-points-to-bidi-chars cps ver))
          after)
         (strict-reset-p cps after ver))
  :induct (len cps)
  :enable (len strict-reset-p code-points-to-bidi-chars
               bidi-char-list-classes code-point-bidi-char
               bidi-reset-in-classes-p))

(defrulel classes-of-isolates-at-version-fix
  (b* ((ver (version-fix ver)))
    (and (equal (bidi-class-kind (code-point-bidi-class #x2066 ver))
                :left-to-right-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2067 ver))
                :right-to-left-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
                :first-strong-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
                :pop-directional-isolate)))
  :rule-classes nil
  :enable version-fix-in-terms-of-version-case)

(defrulel classes-of-isolates
  (and (equal (bidi-class-kind (code-point-bidi-class #x2066 ver))
              :left-to-right-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2067 ver))
              :right-to-left-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
              :first-strong-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
              :pop-directional-isolate))
  :use classes-of-isolates-at-version-fix)

(defrulel unmatched-isolate-initiators-when-plain
  (implies (strict-plain-p cps ver)
           (equal (unmatched-isolate-initiators cps open ver)
                  (nfix open)))
  :induct (unmatched-isolate-initiators cps open ver)
  :enable (unmatched-isolate-initiators strict-plain-p
                                        bidi-class-isolate-formatting-p))

(defrulel code-points-to-bidi-chars-of-append
  (equal (code-points-to-bidi-chars (append x y) ver)
         (append (code-points-to-bidi-chars x ver)
                 (code-points-to-bidi-chars y ver)))
  :induct (len x)
  :enable (len append code-points-to-bidi-chars))

;;;;;;;;;;;;;;;;;;;; from atoms to blocks

(local
 (defun atoms-blocks (atoms order ver)
   (if (endp atoms)
       nil
     (cons (cons (code-point-bidi-char (source-atom-isolate (car atoms) order)
                                       ver)
                 (code-points-to-bidi-chars
                  (source-atom->code-points (car atoms))
                  ver))
           (atoms-blocks (cdr atoms) order ver)))))

(local
 (defun atoms-plain-p (atoms ver)
   (or (endp atoms)
       (and (strict-plain-p (source-atom->code-points (car atoms))
                            ver)
            (atoms-plain-p (cdr atoms) ver)))))

(defrulel atoms-plain-p-when-strict-conditions-p
  (implies (strict-conditions-p atoms order direction ver)
           (atoms-plain-p atoms ver))
  :induct (len atoms)
  :enable (len strict-conditions-p))

(defrulel class-of-source-atom-isolate
  (bidi-class-isolate-initiator-p
   (code-point-bidi-class (source-atom-isolate atom order) ver))
  :enable (source-atom-isolate atom-order-isolate
                               bidi-class-isolate-initiator-p))

(defrulel class-of-atom-order-isolate
  (equal (bidi-class-kind
          (code-point-bidi-class (atom-order-isolate order) ver))
         (if (equal (atom-order-kind order) :right-to-left)
             :right-to-left-isolate
           :left-to-right-isolate))
  :enable atom-order-isolate)

(defrulel bidi-char->class-of-code-point-bidi-char
  (equal (bidi-char->class (code-point-bidi-char cp ver))
         (code-point-bidi-class cp ver))
  :enable code-point-bidi-char)

(defrulel bidi-blocks-ok-p-of-atoms-blocks
  (implies (atoms-plain-p atoms ver)
           (bidi-blocks-ok-p (atoms-blocks atoms order ver)))
  :induct (len atoms)
  :enable (len bidi-blocks-ok-p))

(defrulel code-points-to-bidi-chars-of-source-atom-list-with-isolates
  (implies (atoms-plain-p atoms ver)
           (equal (code-points-to-bidi-chars
                   (source-atom-list-with-isolates atoms order ver)
                   ver)
                  (bidi-blocks-chars (atoms-blocks atoms order ver)
                                     (code-point-bidi-char #x2069 ver))))
  :induct (len atoms)
  :enable (len source-atom-list-with-isolates source-atom-with-isolates
               bidi-blocks-chars code-points-to-bidi-chars repeat))

(defrulel code-points-to-bidi-chars-of-basic-ordering-with-isolates
  (implies (atoms-plain-p atoms ver)
           (equal (code-points-to-bidi-chars
                   (basic-ordering-with-isolates atoms order ver)
                   ver)
                  (bidi-line-chars
                   (code-point-bidi-char (atom-order-isolate order) ver)
                   (atoms-blocks atoms order ver)
                   (code-point-bidi-char #x2069 ver))))
  :enable (basic-ordering-with-isolates bidi-line-chars
                                        code-points-to-bidi-chars))

(defrulel source-atom-list-with-isolates-origins-of-atoms
  (implies (atoms-plain-p atoms ver)
           (equal (source-atom-list-with-isolates-origins atoms position ver)
                  (bidi-blocks-origins (atoms-blocks atoms order ver)
                                       position)))
  :induct (source-atom-list-with-isolates-origins atoms position ver)
  :enable (source-atom-list-with-isolates-origins
           source-atom-with-isolates-origins
           bidi-blocks-origins
           repeat))

(defrulel bidi-block-paragraph-level-of-atom
  (equal (bidi-block-paragraph-level
          (cons (code-point-bidi-char (source-atom-isolate atom order) ver)
                (code-points-to-bidi-chars (source-atom->code-points atom)
                                           ver)))
         (source-atom-paragraph-level atom order ver))
  :enable (bidi-block-paragraph-level
           bidi-isolate-rtl-p
           source-atom-paragraph-level
           source-atom-isolate
           source-atom-direction
           atom-order-isolate
           atom-order-direction
           bidi-paragraph-embedding-level
           bidi-first-strong-level))

(defruledl basic-ordering-order-from-of-atoms-left-to-right
  (implies (atoms-plain-p atoms ver)
           (equal (basic-ordering-order-from atoms
                                             (atom-order-left-to-right)
                                             position
                                             ver)
                  (bidi-blocks-order (atoms-blocks atoms
                                                   (atom-order-left-to-right)
                                                   ver)
                                     nil
                                     position)))
  :induct (basic-ordering-order-from atoms
                                     (atom-order-left-to-right)
                                     position
                                     ver)
  :enable (basic-ordering-order-from
           bidi-blocks-order
           bidi-display-order
           bidi-order-of-chars-when-plain
           source-atom-paragraph-level))

(defruledl basic-ordering-order-from-of-atoms-right-to-left
  (implies (atoms-plain-p atoms ver)
           (equal (basic-ordering-order-from atoms
                                             (atom-order-right-to-left)
                                             position
                                             ver)
                  (bidi-blocks-order (atoms-blocks atoms
                                                   (atom-order-right-to-left)
                                                   ver)
                                     t
                                     position)))
  :induct (basic-ordering-order-from atoms
                                     (atom-order-right-to-left)
                                     position
                                     ver)
  :enable (basic-ordering-order-from
           bidi-blocks-order
           bidi-display-order
           bidi-order-of-chars-when-plain
           source-atom-paragraph-level))

(defrulel atom-order-p-cases
  (implies (atom-order-p order)
           (or (equal order (atom-order-left-to-right))
               (equal order (atom-order-right-to-left))))
  :rule-classes nil
  :enable (atom-order-p atom-order-kind len true-listp))

(defrulel basic-ordering-order-from-of-atoms
  (implies (and (atoms-plain-p atoms ver)
                (atom-order-p order))
           (equal (basic-ordering-order-from atoms order position ver)
                  (bidi-blocks-order (atoms-blocks atoms order ver)
                                     (equal (atom-order-kind order)
                                            :right-to-left)
                                     position)))
  :cases ((equal order (atom-order-left-to-right))
          (equal order (atom-order-right-to-left)))
  :use (basic-ordering-order-from-of-atoms-left-to-right
        basic-ordering-order-from-of-atoms-right-to-left
        atom-order-p-cases))

(defrulel strict-white-p-of-append
  (equal (strict-white-p (append x y) after ver)
         (strict-white-p
          x
          (strict-white-p y after ver)
          ver))
  :induct (len x)
  :enable (len append strict-white-p))

(defrulel bidi-blocks-trailing-flag-of-atoms-blocks
  (equal (bidi-blocks-trailing-flag (atoms-blocks atoms order ver) flag)
         (strict-white-p (source-atom-list-code-points atoms)
                         flag
                         ver))
  :induct (len atoms)
  :enable (len bidi-blocks-trailing-flag source-atom-list-code-points
               strict-white-p))

(defrulel bidi-blocks-agree-p-of-atoms-blocks
  (implies (and (strict-conditions-p atoms order direction ver)
                (equal rtl (equal (atom-order-kind order) :right-to-left)))
           (bidi-blocks-agree-p (atoms-blocks atoms order ver)
                                (bidi-line-paragraph-level direction)
                                rtl
                                t))
  :induct (len atoms)
  :enable (len strict-conditions-p bidi-blocks-agree-p
               bidi-line-paragraph-level
               isolate-insertion-paragraph-level
               atom-order-level))

(defruledl basic-ordering-with-isolates-order-lemma
  (implies (and (strict-conditions-p atoms order direction ver)
                (atom-order-p order))
           (equal (basic-ordering-with-isolates-order atoms
                                                      order
                                                      direction
                                                      ver)
                  (basic-ordering-order atoms order ver)))
  :enable (basic-ordering-with-isolates-order
           basic-ordering-order
           basic-ordering-with-isolates-origins
           bidi-display-order)
  :use (:instance bidi-blocks-order-of-line
                  (ai (code-point-bidi-char (atom-order-isolate order) ver))
                  (blocks (atoms-blocks atoms order ver))
                  (pdi (code-point-bidi-char #x2069 ver))))

;;;;;;;;;;;;;;;;;;;; the levels

(defrulel basic-ordering-levels-of-atoms
  (implies (atoms-plain-p atoms ver)
           (equal (basic-ordering-levels atoms order ver)
                  (bidi-blocks-levels (atoms-blocks atoms order ver))))
  :induct (len atoms)
  :enable (len
           basic-ordering-levels
           bidi-blocks-levels
           bidi-levels
           bidi-levels-of-chars-when-plain
           source-atom-paragraph-level))

(defruledl basic-ordering-with-isolates-levels-lemma
  (implies (and (strict-conditions-p atoms order direction ver)
                (atom-order-p order))
           (source-levels-same-directions-p
            (basic-ordering-with-isolates-levels atoms order direction ver)
            (basic-ordering-levels atoms order ver)))
  :enable (basic-ordering-with-isolates-levels
           basic-ordering-with-isolates-origins
           bidi-levels)
  :use (:instance bidi-blocks-levels-of-line
                  (ai (code-point-bidi-char (atom-order-isolate order) ver))
                  (blocks (atoms-blocks atoms order ver))
                  (pdi (code-point-bidi-char #x2069 ver))))

;;;;;;;;;;;;;;;;;;;; the first condition, for a whole line

(defrulel strict-plain-p-of-append
  (equal (strict-plain-p (append x y) ver)
         (and (strict-plain-p x ver)
              (strict-plain-p y ver)))
  :induct (len x)
  :enable (len append strict-plain-p))

(defrulel atoms-plain-p-in-terms-of-code-points
  (equal (atoms-plain-p atoms ver)
         (strict-plain-p (source-atom-list-code-points atoms)
                         ver))
  :induct (len atoms)
  :enable (len source-atom-list-code-points strict-plain-p))

;;;;;;;;;;;;;;;;;;;; the theorems for a line without the class BN

(defruledl basic-ordering-with-isolates-order-when-strict-conditions
  (implies (strict-conditions-p atoms order direction ver)
           (equal (basic-ordering-with-isolates-order atoms
                                                      order
                                                      direction
                                                      ver)
                  (basic-ordering-order atoms order ver)))
  :use (:instance basic-ordering-with-isolates-order-lemma
                  (order (atom-order-fix order))))

(defruledl basic-ordering-with-isolates-levels-when-strict-conditions
  (implies (strict-conditions-p atoms order direction ver)
           (source-levels-same-directions-p
            (basic-ordering-with-isolates-levels atoms order direction ver)
            (basic-ordering-levels atoms order ver)))
  :use (:instance basic-ordering-with-isolates-levels-lemma
                  (order (atom-order-fix order))))

(defruledl strict-plain-p-when-strict-conditions-p
  (implies (strict-conditions-p atoms order direction ver)
           (strict-plain-p (source-atom-list-code-points atoms) ver))
  :use atoms-plain-p-when-strict-conditions-p
  :disable atoms-plain-p-when-strict-conditions-p)

(defruledl bidi-paragraph-embedding-level-of-line-when-strict-plain-p
  (implies (strict-plain-p (source-atom-list-code-points atoms) ver)
           (equal (bidi-paragraph-embedding-level
                   (code-points-to-bidi-chars
                    (basic-ordering-with-isolates atoms order ver)
                    ver)
                   direction)
                  (isolate-insertion-paragraph-level direction)))
  :enable (bidi-paragraph-embedding-level-of-line
           bidi-line-paragraph-level
           isolate-insertion-paragraph-level
           bidi-class-isolate-initiator-p))

;;;;;;;;;;;;;;;;;;;; the characters of the class BN

; The conditions on a line are the strict conditions
; on the line without its characters of the class BN.

(defrulel strict-plain-p-of-bidi-remove-boundary-neutral-code-points
  (equal (strict-plain-p (bidi-remove-boundary-neutral-code-points cps ver)
                         ver)
         (bidi-plain-code-points-p cps ver))
  :induct (len cps)
  :enable (len
           strict-plain-p
           bidi-plain-code-points-p
           bidi-remove-boundary-neutral-code-points
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p))

(defrulel strict-white-p-of-bidi-remove-boundary-neutral-code-points
  (equal (strict-white-p (bidi-remove-boundary-neutral-code-points cps ver)
                         after
                         ver)
         (bidi-white-to-separator-p cps after ver))
  :induct (len cps)
  :enable (len
           strict-white-p
           bidi-white-to-separator-p
           bidi-remove-boundary-neutral-code-points
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p))

(defrulel strict-reset-p-of-bidi-remove-boundary-neutral-code-points
  (equal (strict-reset-p (bidi-remove-boundary-neutral-code-points cps ver)
                         after
                         ver)
         (bidi-reset-by-rule-l1-p cps after ver))
  :induct (len cps)
  :enable (len
           strict-reset-p
           bidi-reset-by-rule-l1-p
           bidi-remove-boundary-neutral-code-points
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p))

(defrulel source-atom-paragraph-level-of-source-atom-without-boundary-neutrals
  (equal (source-atom-paragraph-level
          (source-atom-without-boundary-neutrals atom ver)
          order
          ver)
         (source-atom-paragraph-level atom order ver))
  :enable source-atom-paragraph-level)

(defrulel strict-conditions-p-of-source-atom-list-without-boundary-neutrals
  (equal (strict-conditions-p
          (source-atom-list-without-boundary-neutrals atoms ver)
          order
          direction
          ver)
         (isolate-insertion-conditions-p atoms order direction ver))
  :induct (len atoms)
  :enable (len
           strict-conditions-p
           isolate-insertion-conditions-p
           source-atom-list-without-boundary-neutrals))

; The two orders of a line, in terms of the line
; without its characters of the class BN.

(defruledl basic-ordering-order-and-boundary-neutrals
  (implies (syntaxp (symbolp atoms))
           (equal (basic-ordering-order atoms order ver)
                  (bidi-original-positions
                   (basic-ordering-order
                    (source-atom-list-without-boundary-neutrals atoms ver)
                    order
                    ver)
                   (bidi-positions-without-boundary-neutrals
                    (code-points-to-bidi-chars
                     (source-atom-list-code-points atoms)
                     ver)
                    0))))
  :use basic-ordering-order-in-terms-of-without-boundary-neutrals)

(defruledl basic-ordering-with-isolates-order-and-boundary-neutrals
  (implies (syntaxp (symbolp atoms))
           (equal (basic-ordering-with-isolates-order atoms
                                                      order
                                                      direction
                                                      ver)
                  (bidi-original-positions
                   (basic-ordering-with-isolates-order
                    (source-atom-list-without-boundary-neutrals atoms ver)
                    order
                    direction
                    ver)
                   (bidi-positions-without-boundary-neutrals
                    (code-points-to-bidi-chars
                     (source-atom-list-code-points atoms)
                     ver)
                    0))))
  :use
  basic-ordering-with-isolates-order-in-terms-of-without-boundary-neutrals)

; The levels of the two displays of a line, in terms of the line
; without its characters of the class BN.

(defruledl basic-ordering-levels-and-boundary-neutrals
  (implies (syntaxp (symbolp atoms))
           (equal (basic-ordering-levels atoms order ver)
                  (bidi-restore-boundary-neutrals
                   (code-points-to-bidi-chars
                    (source-atom-list-code-points atoms)
                    ver)
                   (basic-ordering-levels
                    (source-atom-list-without-boundary-neutrals atoms ver)
                    order
                    ver))))
  :use basic-ordering-levels-in-terms-of-without-boundary-neutrals)

(defruledl basic-ordering-with-isolates-levels-and-boundary-neutrals
  (implies (syntaxp (symbolp atoms))
           (equal (basic-ordering-with-isolates-levels atoms
                                                       order
                                                       direction
                                                       ver)
                  (bidi-restore-boundary-neutrals
                   (code-points-to-bidi-chars
                    (source-atom-list-code-points atoms)
                    ver)
                   (basic-ordering-with-isolates-levels
                    (source-atom-list-without-boundary-neutrals atoms ver)
                    order
                    direction
                    ver))))
  :use
  basic-ordering-with-isolates-levels-in-terms-of-without-boundary-neutrals)

(local
 (defun restore-induction (chars levels1 levels2)
   (cond ((endp chars) (list levels1 levels2))
         ((equal (bidi-class-kind (bidi-char->class (car chars)))
                 :boundary-neutral)
          (restore-induction (cdr chars) levels1 levels2))
         (t (restore-induction (cdr chars) (cdr levels1) (cdr levels2))))))

(defrulel source-levels-same-directions-p-of-bidi-restore-boundary-neutrals
  (implies (source-levels-same-directions-p levels1 levels2)
           (source-levels-same-directions-p
            (bidi-restore-boundary-neutrals chars levels1)
            (bidi-restore-boundary-neutrals chars levels2)))
  :induct (restore-induction chars levels1 levels2)
  :enable (source-levels-same-directions-p
           bidi-restore-boundary-neutrals))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection isolate-insertion-conditions-theorems
  :short "The two theorems about the equivalent isolate insertion,
          and two theorems about their conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is about the order:
     for a line that meets the conditions
     (see @(tsee isolate-insertion-conditions-p)),
     the order in which the Unicode Bidirectional Algorithm
     displays the characters of the line with the isolates inserted
     (see @(tsee basic-ordering-with-isolates-order))
     is the order of the basic ordering
     (see @(tsee basic-ordering-order)).")
   (xdoc::p
    "The second theorem is about the levels:
     for a line that meets the conditions,
     the levels of the characters of the line with the isolates inserted
     (see @(tsee basic-ordering-with-isolates-levels))
     and their levels in the basic ordering
     (see @(tsee basic-ordering-levels))
     give each character the same direction
     (see @(tsee source-levels-same-directions-p)).")
   (xdoc::p
    "The third theorem says that every line that meets the conditions
     meets the first one as a whole:
     the code points of its atoms, one atom after the other,
     have none of the characters that the first condition excludes.")
   (xdoc::p
    "The fourth theorem gives the paragraph embedding level
     of the line with the isolates inserted,
     for every line that meets the first condition
     (see @(tsee isolate-insertion-paragraph-level))."))

  (defrule basic-ordering-with-isolates-order-when-conditions
    (implies (isolate-insertion-conditions-p atoms order direction ver)
             (equal (basic-ordering-with-isolates-order atoms
                                                        order
                                                        direction
                                                        ver)
                    (basic-ordering-order atoms order ver)))
    :enable (basic-ordering-order-and-boundary-neutrals
             basic-ordering-with-isolates-order-and-boundary-neutrals
             basic-ordering-with-isolates-order-when-strict-conditions))

  (defrule basic-ordering-with-isolates-levels-when-conditions
    (implies (isolate-insertion-conditions-p atoms order direction ver)
             (source-levels-same-directions-p
              (basic-ordering-with-isolates-levels atoms order direction ver)
              (basic-ordering-levels atoms order ver)))
    :enable (basic-ordering-levels-and-boundary-neutrals
             basic-ordering-with-isolates-levels-and-boundary-neutrals
             basic-ordering-with-isolates-levels-when-strict-conditions))

  (defrule bidi-plain-code-points-p-when-isolate-insertion-conditions-p
    (implies (isolate-insertion-conditions-p atoms order direction ver)
             (bidi-plain-code-points-p (source-atom-list-code-points atoms)
                                       ver))
    :use (:instance strict-plain-p-when-strict-conditions-p
                    (atoms (source-atom-list-without-boundary-neutrals atoms
                                                                       ver))))

  (defrule bidi-paragraph-embedding-level-of-basic-ordering-with-isolates
    (implies (bidi-plain-code-points-p (source-atom-list-code-points atoms)
                                       ver)
             (equal (bidi-paragraph-embedding-level
                     (code-points-to-bidi-chars
                      (basic-ordering-with-isolates atoms order ver)
                      ver)
                     direction)
                    (isolate-insertion-paragraph-level direction)))
    :use (:instance bidi-paragraph-embedding-level-of-line-when-strict-plain-p
                    (atoms (source-atom-list-without-boundary-neutrals atoms
                                                                       ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection isolate-insertion-conditions-of-examples
  :short "The conditions of the theorem
          about the equivalent isolate insertion,
          on the lines of the examples."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorem below holds in each supported version.
     The two lines of code of [UTS #55, Sections 4.1.1 and 4.1.2]
     (see @(tsee basic-ordering-first-example-atoms)
     and @(tsee basic-ordering-second-example-atoms))
     meet the conditions, with the atoms in either order
     and the direction of the paragraph found from the text.")
   (xdoc::p
    "The seven lines of
     @(tsee basic-ordering-with-isolates-differences),
     in the order of that topic, do not meet the conditions.
     The first three meet the first condition and not the second:
     a tab in a comment written from right to left;
     a space at the end of such a comment, at the end of the line;
     a tab at the start and a space at the end of a line
     whose atoms go from right to left,
     the direction of the paragraph being found from the text.
     That third line meets the conditions
     when the direction of the paragraph is given as right-to-left.
     The last four lines do not meet the first condition:
     they have a @('PDI'),
     U+001C, which has the class @('B'),
     or characters that start an embedding.")
   (xdoc::p
    "The last parts of the theorem are about two lines of one atom.
     The first line is the identifier
     @('a'), U+200D ZERO WIDTH JOINER, @('b').
     U+200D has the class @('BN') (Boundary Neutral),
     and so has U+200C ZERO WIDTH NON-JOINER;
     the line meets the conditions, with the atoms in either order.
     The second line is a comment:
     @('a'), U+202B RIGHT-TO-LEFT EMBEDDING, U+05D0, U+05D1,
     U+202C POP DIRECTIONAL FORMATTING, @('b').
     It does not meet the first condition,
     and its two orders are the same:
     the conditions are enough and not needed."))

  (defrulel isolate-insertion-conditions-of-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (first (basic-ordering-first-example-atoms))
         (second (basic-ordering-second-example-atoms))
         (ltr (atom-order-left-to-right))
         (rtl (atom-order-right-to-left))
         (first-strong (paragraph-direction-first-strong))
         (comment (source-atom-kind-comment-content))
         (white (source-atom-kind-whitespace))
         (other (source-atom-kind-other))
         (tab-in-comment
          (list (source-atom '(#x05D0 #x0009 #x05D1) comment)))
         (space-at-end
          (list (source-atom '(#x05D0 #x0020 #x05D1 #x0020) comment)))
         (tab-at-start (list (source-atom '(#x0009) white)
                             (source-atom '(#x0078) other)
                             (source-atom '(#x0020) white)
                             (source-atom '(#x0079) other)
                             (source-atom '(#x0020) white)))
         (two-pdi
          (list (source-atom '(#x0061 #x2069 #x0062 #x2069 #x05D2) comment)
                (source-atom '(#x0020) white)
                (source-atom '(#x0078) other)
                (source-atom '(#x0020) white)
                (source-atom '(#x0079) other)))
         (separator (list (source-atom '(#x05D0 #x001C #x05D1) other)
                          (source-atom '(#x0020) white)
                          (source-atom '(#x0078) other)))
         (spaces-in-embedding
          (list (source-atom '(#x0061 #x202B #x0062 #x0020 #x3000) comment)
                (source-atom '(#x002A #x002F) other)))
         (embeddings
          (list (source-atom (append (repeat 61 #x202B)
                                     '(#x202A #x0061 #x0020 #x05D0))
                             other)))
         (joiner (list (source-atom '(#x0061 #x200D #x0062) other)))
         (closed-embedding
          (list (source-atom '(#x0061 #x202B #x05D0 #x05D1 #x202C #x0062)
                             comment))))
      (and (isolate-insertion-conditions-p first ltr first-strong ver)
           (isolate-insertion-conditions-p first rtl first-strong ver)
           (isolate-insertion-conditions-p second ltr first-strong ver)
           (isolate-insertion-conditions-p second rtl first-strong ver)
           (bidi-plain-code-points-p
            (source-atom-list-code-points tab-in-comment)
            ver)
           (not (isolate-insertion-conditions-p tab-in-comment
                                                ltr first-strong ver))
           (bidi-plain-code-points-p
            (source-atom-list-code-points space-at-end)
            ver)
           (not (isolate-insertion-conditions-p space-at-end
                                                ltr first-strong ver))
           (bidi-plain-code-points-p
            (source-atom-list-code-points tab-at-start)
            ver)
           (not (isolate-insertion-conditions-p tab-at-start
                                                rtl first-strong ver))
           (isolate-insertion-conditions-p tab-at-start
                                           rtl
                                           (paragraph-direction-right-to-left)
                                           ver)
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points two-pdi)
                 ver))
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points separator)
                 ver))
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points spaces-in-embedding)
                 ver))
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points embeddings)
                 ver))
           (equal (bidi-class-kind (code-point-bidi-class #x200C ver))
                  :boundary-neutral)
           (equal (bidi-class-kind (code-point-bidi-class #x200D ver))
                  :boundary-neutral)
           (isolate-insertion-conditions-p joiner ltr first-strong ver)
           (isolate-insertion-conditions-p joiner rtl first-strong ver)
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points closed-embedding)
                 ver))
           (equal (basic-ordering-with-isolates-order closed-embedding
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order closed-embedding ltr ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule isolate-insertion-conditions-of-examples
    (b* ((first (basic-ordering-first-example-atoms))
         (second (basic-ordering-second-example-atoms))
         (ltr (atom-order-left-to-right))
         (rtl (atom-order-right-to-left))
         (first-strong (paragraph-direction-first-strong))
         (comment (source-atom-kind-comment-content))
         (white (source-atom-kind-whitespace))
         (other (source-atom-kind-other))
         (tab-in-comment
          (list (source-atom '(#x05D0 #x0009 #x05D1) comment)))
         (space-at-end
          (list (source-atom '(#x05D0 #x0020 #x05D1 #x0020) comment)))
         (tab-at-start (list (source-atom '(#x0009) white)
                             (source-atom '(#x0078) other)
                             (source-atom '(#x0020) white)
                             (source-atom '(#x0079) other)
                             (source-atom '(#x0020) white)))
         (two-pdi
          (list (source-atom '(#x0061 #x2069 #x0062 #x2069 #x05D2) comment)
                (source-atom '(#x0020) white)
                (source-atom '(#x0078) other)
                (source-atom '(#x0020) white)
                (source-atom '(#x0079) other)))
         (separator (list (source-atom '(#x05D0 #x001C #x05D1) other)
                          (source-atom '(#x0020) white)
                          (source-atom '(#x0078) other)))
         (spaces-in-embedding
          (list (source-atom '(#x0061 #x202B #x0062 #x0020 #x3000) comment)
                (source-atom '(#x002A #x002F) other)))
         (embeddings
          (list (source-atom (append (repeat 61 #x202B)
                                     '(#x202A #x0061 #x0020 #x05D0))
                             other)))
         (joiner (list (source-atom '(#x0061 #x200D #x0062) other)))
         (closed-embedding
          (list (source-atom '(#x0061 #x202B #x05D0 #x05D1 #x202C #x0062)
                             comment))))
      (and (isolate-insertion-conditions-p first ltr first-strong ver)
           (isolate-insertion-conditions-p first rtl first-strong ver)
           (isolate-insertion-conditions-p second ltr first-strong ver)
           (isolate-insertion-conditions-p second rtl first-strong ver)
           (bidi-plain-code-points-p
            (source-atom-list-code-points tab-in-comment)
            ver)
           (not (isolate-insertion-conditions-p tab-in-comment
                                                ltr first-strong ver))
           (bidi-plain-code-points-p
            (source-atom-list-code-points space-at-end)
            ver)
           (not (isolate-insertion-conditions-p space-at-end
                                                ltr first-strong ver))
           (bidi-plain-code-points-p
            (source-atom-list-code-points tab-at-start)
            ver)
           (not (isolate-insertion-conditions-p tab-at-start
                                                rtl first-strong ver))
           (isolate-insertion-conditions-p tab-at-start
                                           rtl
                                           (paragraph-direction-right-to-left)
                                           ver)
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points two-pdi)
                 ver))
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points separator)
                 ver))
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points spaces-in-embedding)
                 ver))
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points embeddings)
                 ver))
           (equal (bidi-class-kind (code-point-bidi-class #x200C ver))
                  :boundary-neutral)
           (equal (bidi-class-kind (code-point-bidi-class #x200D ver))
                  :boundary-neutral)
           (isolate-insertion-conditions-p joiner ltr first-strong ver)
           (isolate-insertion-conditions-p joiner rtl first-strong ver)
           (not (bidi-plain-code-points-p
                 (source-atom-list-code-points closed-embedding)
                 ver))
           (equal (basic-ordering-with-isolates-order closed-embedding
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order closed-embedding ltr ver))))
    :rule-classes nil
    :use isolate-insertion-conditions-of-examples-at-version-fix))
