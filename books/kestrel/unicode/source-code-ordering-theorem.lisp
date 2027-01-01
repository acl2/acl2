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
(include-book "bidi-closed-classes")

(local (include-book "source-code-ordering-closed-blocks"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ isolate-insertion-theorem
  :parents (source-code-ordering)
  :short "Two theorems: under three conditions on a line of source code,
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
     for every line whose atoms meet three conditions
     (see @(tsee isolate-insertion-conditions-p)):")
   (xdoc::ol
    (xdoc::li
     "The embeddings, the overrides and the isolates of the atom
      end in the atom;
      the atom has no character
      of the bidirectional class @('B') (Paragraph Separator);
      and no character of the atom that starts
      an embedding, an override or an isolate
      is at an embedding level above 119
      (see @(tsee bidi-closed-code-points-p)).")
    (xdoc::li
     "The white space and the isolate formatting characters
      at the end of the atom have the paragraph embedding level
      of the atom as their explicit level:
      they are in no embedding, override or isolate of the atom
      (see @(tsee bidi-white-end-at-paragraph-level-p)).")
    (xdoc::li
     "If the atom has a character
      to which rule L1 of the algorithm gives
      the paragraph embedding level of the line with the isolates
      (see @(tsee bidi-reset-by-rule-l1-p)),
      then that level is the paragraph embedding level
      of the atom displayed alone,
      and it is the level that goes with the atom order,
      0 for the order from left to right
      and 1 for the order from right to left."))
   (xdoc::p
    "The first two conditions are about the atom displayed alone,
     as a paragraph (see @(tsee bidi-closed-classes)).
     An atom may have embeddings, overrides and isolates.
     An embedding or an override may end with the atom,
     without a @('PDF');
     an isolate must have its @('PDI') in the atom,
     and each @('PDI') of the atom must close an isolate of the atom.
     The bound on the embedding level leaves room
     for the isolates of the equivalent isolate insertion:
     the highest explicit level is 125 [UAX #9, BD2].")
   (xdoc::p
    "An atom may have characters
     that rule X9 of the algorithm removes
     (see @(tsee bidi-class-removed-p)):
     those that start or end an embedding or an override,
     and those of the class @('BN') (Boundary Neutral),
     such as U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER,
     which [UTS #55, Section 5.1.3] allows in identifiers
     (see @(tsee source-code-security-profile)).
     These characters have no level,
     and they are in neither of the two orders.")
   (xdoc::p
    "Rule L1 gives the paragraph embedding level
     to the segment separators (class @('S')), such as the tab,
     to the white space before a segment separator,
     and to the white space at the end of the line.
     The isolate formatting characters do not stop such white space,
     and the characters that rule X9 removes are not there
     when the rule is applied.
     So the white space at the end of an atom gets that level
     when only white space and characters that rule X9 removes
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
    "A line no atom of which has
     an explicit directional formatting character
     or a paragraph separator
     meets the first two conditions:
     for such a line only the third condition is left
     (see @(tsee isolate-insertion-unformatted-theorems)).")
   (xdoc::p
    "The two lines of code that [UTS #55] gives as examples
     meet the conditions, and so do a line
     with U+200D ZERO WIDTH JOINER in an identifier
     and two lines whose comment has two Hebrew letters
     in an embedding, from U+202B RIGHT-TO-LEFT EMBEDDING
     to U+202C POP DIRECTIONAL FORMATTING,
     or in an isolate, from U+2067 RIGHT-TO-LEFT ISOLATE
     to U+2069 POP DIRECTIONAL ISOLATE.
     The seven lines of
     @(tsee basic-ordering-with-isolates-differences) do not
     (see @(tsee isolate-insertion-conditions-of-examples)).
     Three of the seven meet the first two conditions and not the third,
     one meets the first and not the second,
     and three do not meet the first.
     The theorems do not cover every line
     whose two orders are the same:
     a line whose comment has an isolate without its @('PDI')
     does not meet the first condition, and its two orders are the same."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-closed-code-points-p ((cps code-point-listp)
                                   (level natp)
                                   (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that the embeddings, the overrides and the isolates
          of a list of code points end in the list,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list is taken as a paragraph,
     and the second argument is its paragraph embedding level.
     The check is that of @(tsee bidi-closed-classes-p)
     on the bidirectional classes of the code points.
     Rules X1 to X8 of the Unicode Bidirectional Algorithm
     must find no character
     of the class @('B') (Paragraph Separator);
     no character that starts an embedding, an override or an isolate
     at an embedding level above 119;
     for each @('PDI'), an isolate of the list that it closes;
     and no isolate that is open at the end of the list."))
  (bidi-closed-classes-p
   (bidi-char-list-classes (code-points-to-bidi-chars cps ver))
   level)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-white-end-at-paragraph-level-p ((cps code-point-listp)
                                             (level natp)
                                             (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that the white space
          and the isolate formatting characters
          at the end of a list of code points
          have the paragraph embedding level as their explicit level,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list is taken as a paragraph,
     and the second argument is its paragraph embedding level.
     Rules X1 to X8 of the Unicode Bidirectional Algorithm
     give each character its explicit embedding level
     (see @(tsee bidi-explicit-levels)).
     The check is that of @(tsee bidi-white-end-at-level-p),
     with those levels and the paragraph embedding level:
     it is on the white space and the isolate formatting characters
     after which the list has only such characters
     and characters that rule X9 removes.")
   (xdoc::p
    "The rules give a higher level to the characters
     inside an embedding, an override or an isolate
     [UAX #9, rules X2 to X5c]."))
  (b* ((classes (bidi-char-list-classes (code-points-to-bidi-chars cps ver)))
       ((mv levels &) (bidi-explicit-levels classes level)))
    (bidi-white-end-at-level-p classes levels level))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-white-to-separator-p ((cps code-point-listp)
                                   (after booleanp)
                                   (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that a list of code points has only white space,
          isolate formatting characters
          and characters that rule X9 removes
          before its first separator,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A separator is a character of the bidirectional class
     @('S') (Segment Separator) or @('B') (Paragraph Separator),
     and white space is the class @('WS').
     Rule X9 of the Unicode Bidirectional Algorithm removes
     the characters that start or end an embedding or an override
     and those of the class @('BN') (Boundary Neutral)
     (see @(tsee bidi-class-removed-p)).
     When the list has no separator,
     the result is true if every code point of the list
     is white space, an isolate formatting character
     or a character that rule X9 removes,
     and the argument @('after') is true.
     That argument says whether the same check succeeds
     on the text that follows the list on its line;
     it is true when nothing follows the list.")
   (xdoc::p
    "Rule L1 of the algorithm gives
     the paragraph embedding level to the white space
     and to the isolate formatting characters that come
     before a separator or at the end of the line,
     with only such characters in between [UAX #9, rule L1].
     The rule is applied after rule X9 has removed characters
     from the text, so the check passes over them.
     The rule gives that level to a character of those two kinds
     exactly when this check succeeds on the text after the character."))
  (b* (((when (endp cps)) (and after t))
       (class (code-point-bidi-class (car cps) ver)))
    (cond ((or (equal (bidi-class-kind class) :segment-separator)
               (equal (bidi-class-kind class) :paragraph-separator))
           t)
          ((or (equal (bidi-class-kind class) :white-space)
               (bidi-class-removed-p class)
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

(define bidi-reset-by-rule-l1-exec ((cps code-point-listp)
                                    (after booleanp)
                                    (pending booleanp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "The check of @(tsee bidi-reset-by-rule-l1-p),
          in one pass over the list."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee bidi-reset-by-rule-l1-p),
     which makes the check of @(tsee bidi-white-to-separator-p)
     on the text after each character that is white space
     or an isolate formatting character,
     in a time that grows with the square
     of the length of a sequence of such characters.")
   (xdoc::p
    "This function goes through the list once.
     Its third argument says whether a character
     that is white space or an isolate formatting character
     is in the white space, the isolate formatting characters
     and the characters that rule X9 removes
     just before the list.
     If these characters go on to a separator,
     or to the end of the list when @('after') is true,
     rule L1 gives the paragraph embedding level to that character.
     With @('nil') as the third argument,
     the result is that of @(tsee bidi-reset-by-rule-l1-p):
     this is the theorem
     @('bidi-reset-by-rule-l1-exec-is-bidi-reset-by-rule-l1-p')."))
  (b* (((when (endp cps)) (and after pending t))
       (class (code-point-bidi-class (car cps) ver)))
    (cond ((or (equal (bidi-class-kind class) :segment-separator)
               (equal (bidi-class-kind class) :paragraph-separator))
           t)
          ((or (equal (bidi-class-kind class) :white-space)
               (bidi-class-isolate-formatting-p class))
           (bidi-reset-by-rule-l1-exec (cdr cps) after t ver))
          ((bidi-class-removed-p class)
           (bidi-reset-by-rule-l1-exec (cdr cps) after pending ver))
          (t (bidi-reset-by-rule-l1-exec (cdr cps) after nil ver))))
  :hooks nil) ; done below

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
     and characters that rule X9 removes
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
  (mbe :logic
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
       :exec (bidi-reset-by-rule-l1-exec cps after nil ver))
  :verify-guards nil ; done below
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-reset-by-rule-l1-p
    :hints (("Goal"
             :induct (bidi-reset-by-rule-l1-p cps after ver)
             :expand ((:free (after)
                       (bidi-reset-by-rule-l1-p (code-point-list-fix cps)
                                                after
                                                ver)))
             :in-theory (enable bidi-reset-by-rule-l1-p))))

  (defruled bidi-reset-by-rule-l1-exec-in-terms-of-bidi-reset-by-rule-l1-p
    (equal (bidi-reset-by-rule-l1-exec cps after pending ver)
           (or (bidi-reset-by-rule-l1-p cps after ver)
               (and pending
                    (bidi-white-to-separator-p cps after ver))))
    :induct (bidi-reset-by-rule-l1-exec cps after pending ver)
    :enable (bidi-reset-by-rule-l1-exec
             bidi-class-removed-p
             bidi-class-isolate-formatting-p)
    :expand ((:free (after) (bidi-reset-by-rule-l1-p cps after ver))
             (:free (after) (bidi-white-to-separator-p cps after ver))))

  (defruled bidi-reset-by-rule-l1-exec-is-bidi-reset-by-rule-l1-p
    (equal (bidi-reset-by-rule-l1-exec cps after nil ver)
           (bidi-reset-by-rule-l1-p cps after ver))
    :enable bidi-reset-by-rule-l1-exec-in-terms-of-bidi-reset-by-rule-l1-p)

  (verify-guards bidi-reset-by-rule-l1-p
    :hints
    (("Goal"
      :in-theory
      (enable bidi-reset-by-rule-l1-exec-is-bidi-reset-by-rule-l1-p)
      :expand (bidi-reset-by-rule-l1-p cps after ver))))

  (fty::deffixequiv bidi-reset-by-rule-l1-exec
    :hints
    (("Goal"
      :in-theory
      (enable
       bidi-reset-by-rule-l1-exec-in-terms-of-bidi-reset-by-rule-l1-p)))))

;;;;;;;;;;;;;;;;;;;;

(defruledl bidi-white-to-separator-p-of-append
  (equal (bidi-white-to-separator-p (append x y) after ver)
         (bidi-white-to-separator-p
          x
          (bidi-white-to-separator-p y after ver)
          ver))
  :induct (len x)
  :enable (len append bidi-white-to-separator-p))

(define source-atoms-white-to-separator-p ((atoms source-atom-listp)
                                           (ver versionp))
  :returns (yes/no booleanp)
  :short "The check of @(tsee bidi-white-to-separator-p)
          on the code points of a list of atoms,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is followed by the end of the line:
     the second argument of @(tsee bidi-white-to-separator-p) is true.
     This function does not put the code points of the atoms in one list,
     and it does not go further than the atom that decides the check.
     It is executed for the text after each atom of a line.
     The theorem
     @('source-atoms-white-to-separator-p-is-bidi-white-to-separator-p')
     says that it makes that check."))
  (b* (((when (endp atoms)) t)
       (cps (source-atom->code-points (car atoms))))
    (if (bidi-white-to-separator-p cps nil ver)
        t
      (and (bidi-white-to-separator-p cps t ver)
           (source-atoms-white-to-separator-p (cdr atoms) ver))))
  :hooks nil ; done below

  ///

  (defrulel bidi-white-to-separator-p-of-t-when-of-nil
    (implies (bidi-white-to-separator-p cps nil ver)
             (bidi-white-to-separator-p cps t ver))
    :induct (len cps)
    :enable (bidi-white-to-separator-p
             len))

  (defruledl bidi-white-to-separator-p-of-boolean
    (implies (and (syntaxp (not (quotep after)))
                  (booleanp after))
             (equal (bidi-white-to-separator-p cps after ver)
                    (if after
                        (bidi-white-to-separator-p cps t ver)
                      (bidi-white-to-separator-p cps nil ver))))
    :enable booleanp)

  (defruled source-atoms-white-to-separator-p-is-bidi-white-to-separator-p
    (equal (source-atoms-white-to-separator-p atoms ver)
           (bidi-white-to-separator-p (source-atom-list-code-points atoms)
                                      t
                                      ver))
    :induct t
    :enable (source-atom-list-code-points
             bidi-white-to-separator-p-of-append
             bidi-white-to-separator-p-of-boolean)
    :expand (bidi-white-to-separator-p nil t ver))

  (fty::deffixequiv source-atoms-white-to-separator-p
    :hints
    (("Goal"
      :in-theory
      (enable
       source-atoms-white-to-separator-p-is-bidi-white-to-separator-p)))))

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
          when the atoms of the line meet the first two conditions."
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
     says that this is the level of every line
     whose atoms meet the first two conditions
     (see @(tsee isolate-insertion-closed-atoms-p)
     and @(tsee isolate-insertion-conditions-theorems))."))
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

(define isolate-insertion-closed-atoms-p ((atoms source-atom-listp)
                                          (order atom-order-p)
                                          (ver versionp))
  :returns (yes/no booleanp)
  :short "The first two conditions of the theorems
          about the equivalent isolate insertion,
          on each atom of a line, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each atom is taken alone, at its paragraph embedding level
     (see @(tsee source-atom-paragraph-level)).
     Its embeddings, overrides and isolates must end in it
     (see @(tsee bidi-closed-code-points-p)),
     and the white space and the isolate formatting characters at its end
     must have that level as their explicit level
     (see @(tsee bidi-white-end-at-paragraph-level-p)).
     The atom order is an argument because
     the paragraph embedding level of some atoms depends on it."))
  (b* (((when (endp atoms)) t)
       (cps (source-atom->code-points (car atoms)))
       (level (source-atom-paragraph-level (car atoms) order ver)))
    (and (bidi-closed-code-points-p cps level ver)
         (bidi-white-end-at-paragraph-level-p cps level ver)
         (isolate-insertion-closed-atoms-p (cdr atoms) order ver)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv isolate-insertion-closed-atoms-p
    :hints (("Goal"
             :induct (isolate-insertion-closed-atoms-p atoms order ver)
             :expand ((:free (order ver)
                       (isolate-insertion-closed-atoms-p
                        (source-atom-list-fix atoms)
                        order ver))
                      (:free (order ver)
                       (isolate-insertion-closed-atoms-p atoms order ver)))
             :in-theory (enable isolate-insertion-closed-atoms-p)))))

;;;;;;;;;;;;;;;;;;;;

(define isolate-insertion-conditions-p ((atoms source-atom-listp)
                                        (order atom-order-p)
                                        (direction paragraph-direction-p)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "The three conditions on a line of source code under which
          the equivalent isolate insertion is proved to display the line
          in the basic ordering, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are the atoms of the line, the atom order,
     and the direction of the paragraph
     as which the Unicode Bidirectional Algorithm
     displays the line with the isolates.
     Each atom must meet three conditions.
     The first two are about the atom displayed alone,
     at its paragraph embedding level
     (see @(tsee source-atom-paragraph-level)
     and @(tsee isolate-insertion-closed-atoms-p)):")
   (xdoc::ol
    (xdoc::li
     "The embeddings, the overrides and the isolates of the atom
      end in the atom, the atom has no paragraph separator,
      and no character of the atom that starts
      an embedding, an override or an isolate
      is at an embedding level above 119
      (see @(tsee bidi-closed-code-points-p)).")
    (xdoc::li
     "The white space and the isolate formatting characters
      at the end of the atom
      have that paragraph embedding level as their explicit level
      (see @(tsee bidi-white-end-at-paragraph-level-p)).")
    (xdoc::li
     "If rule L1 gives the paragraph embedding level of the line
      to a character of the atom
      (see @(tsee bidi-reset-by-rule-l1-p)),
      then that level
      (see @(tsee isolate-insertion-paragraph-level))
      is the paragraph embedding level of the atom displayed alone,
      and it is the level of the atom order
      (see @(tsee atom-order-level))."))
   (xdoc::p
    "For the third condition,
     the text that follows an atom on the line with the isolates
     is the text of the next atoms:
     the inserted characters between them
     are isolate formatting characters,
     which rule L1 treats like white space."))
  (b* (((when (endp atoms)) t)
       (cps (source-atom->code-points (car atoms)))
       (after (mbe :logic (bidi-white-to-separator-p
                           (source-atom-list-code-points (cdr atoms))
                           t
                           ver)
                   :exec (source-atoms-white-to-separator-p (cdr atoms) ver)))
       (level (isolate-insertion-paragraph-level direction))
       (atom-level (source-atom-paragraph-level (car atoms) order ver)))
    (and (bidi-closed-code-points-p cps atom-level ver)
         (bidi-white-end-at-paragraph-level-p cps atom-level ver)
         (or (not (bidi-reset-by-rule-l1-p cps after ver))
             (and (equal atom-level level)
                  (equal (atom-order-level order) level)))
         (isolate-insertion-conditions-p (cdr atoms) order direction ver)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable
     source-atoms-white-to-separator-p-is-bidi-white-to-separator-p)))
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

;;;;;;;;;;;;;;;;;;;;

(define isolate-insertion-reset-condition-p ((atoms source-atom-listp)
                                             (order atom-order-p)
                                             (direction paragraph-direction-p)
                                             (ver versionp))
  :returns (yes/no booleanp)
  :short "The third condition of the theorems
          about the equivalent isolate insertion,
          on each atom of a line, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the third condition of @(tsee isolate-insertion-conditions-p)
     by itself, with the same arguments:
     if rule L1 gives the paragraph embedding level of the line
     to a character of an atom
     (see @(tsee bidi-reset-by-rule-l1-p)),
     then that level
     (see @(tsee isolate-insertion-paragraph-level))
     is the paragraph embedding level of the atom displayed alone
     (see @(tsee source-atom-paragraph-level)),
     and it is the level of the atom order
     (see @(tsee atom-order-level)).
     The three conditions are this one
     and @(tsee isolate-insertion-closed-atoms-p)
     (see @(tsee isolate-insertion-unformatted-theorems))."))
  (b* (((when (endp atoms)) t)
       (cps (source-atom->code-points (car atoms)))
       (after (mbe :logic (bidi-white-to-separator-p
                           (source-atom-list-code-points (cdr atoms))
                           t
                           ver)
                   :exec (source-atoms-white-to-separator-p (cdr atoms) ver)))
       (level (isolate-insertion-paragraph-level direction))
       (atom-level (source-atom-paragraph-level (car atoms) order ver)))
    (and (or (not (bidi-reset-by-rule-l1-p cps after ver))
             (and (equal atom-level level)
                  (equal (atom-order-level order) level)))
         (isolate-insertion-reset-condition-p (cdr atoms)
                                              order
                                              direction
                                              ver)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable
     source-atoms-white-to-separator-p-is-bidi-white-to-separator-p)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv isolate-insertion-reset-condition-p
    :hints (("Goal"
             :induct (isolate-insertion-reset-condition-p atoms
                                                          order
                                                          direction
                                                          ver)
             :expand ((:free (order direction ver)
                       (isolate-insertion-reset-condition-p
                        (source-atom-list-fix atoms)
                        order direction ver))
                      (:free (order direction ver)
                       (isolate-insertion-reset-condition-p
                        atoms order direction ver)))
             :in-theory (enable isolate-insertion-reset-condition-p)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-unformatted-code-points-p ((cps code-point-listp)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that a list of code points has
          no explicit directional formatting character
          and no paragraph separator,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The explicit directional formatting characters
     are the nine that start or end
     an embedding, an override or an isolate:
     U+202A to U+202E and U+2066 to U+2069
     (see @(tsee bidi-explicit-formatting-p)).
     A paragraph separator is a character
     of the bidirectional class @('B'):
     U+000A, U+000D, U+001C to U+001E, U+0085 and U+2029,
     in each supported version
     (see @(tsee isolate-insertion-unformatted-theorems)).
     A list that passes the check may have characters
     of the class @('BN') (Boundary Neutral),
     such as U+200D ZERO WIDTH JOINER,
     and the marks U+061C, U+200E and U+200F,
     which have strong classes."))
  (or (endp cps)
      (and (not (bidi-explicit-formatting-p (car cps) ver))
           (not (equal (bidi-class-kind (code-point-bidi-class (car cps) ver))
                       :paragraph-separator))
           (bidi-unformatted-code-points-p (cdr cps) ver)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-unformatted-code-points-p
    :hints (("Goal"
             :induct (bidi-unformatted-code-points-p cps ver)
             :expand ((:free (ver)
                       (bidi-unformatted-code-points-p
                        (code-point-list-fix cps)
                        ver))
                      (:free (ver)
                       (bidi-unformatted-code-points-p cps ver)))
             :in-theory (enable bidi-unformatted-code-points-p)))))

;;;;;;;;;;;;;;;;;;;;

(define isolate-insertion-unformatted-atoms-p ((atoms source-atom-listp)
                                               (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that no atom of a line has
          an explicit directional formatting character
          or a paragraph separator,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee bidi-unformatted-code-points-p).
     The atoms of such a line meet the first two conditions
     of the theorems about the equivalent isolate insertion,
     in either atom order
     (see @(tsee isolate-insertion-unformatted-theorems)).")
   (xdoc::p
    "A line that ends at each newline character
     (see @(tsee newline-character-p))
     has no paragraph separator when it has none
     of U+001C, U+001D and U+001E."))
  (or (endp atoms)
      (and (bidi-unformatted-code-points-p
            (source-atom->code-points (car atoms))
            ver)
           (isolate-insertion-unformatted-atoms-p (cdr atoms) ver)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv isolate-insertion-unformatted-atoms-p
    :hints (("Goal"
             :induct (isolate-insertion-unformatted-atoms-p atoms ver)
             :expand ((:free (ver)
                       (isolate-insertion-unformatted-atoms-p
                        (source-atom-list-fix atoms)
                        ver))
                      (:free (ver)
                       (isolate-insertion-unformatted-atoms-p atoms ver)))
             :in-theory (enable isolate-insertion-unformatted-atoms-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The proof of the theorems.
;
; The books of the proof:
;
; - bidi-closed-classes.lisp (a book with documentation):
;   the definitions of the first two conditions, on the classes of an atom.
;
; - bidi-closed-explicit.lisp: rules X1 to X8 on a closed text
;   that is inside an isolate.  Each character has its explicit level
;   in the text alone plus an even number, and the same class.
;
; - bidi-trailing-classes.lisp: white space and isolate formatting characters
;   at the end of an isolating run sequence get the embedding level,
;   when eos has the direction of that level.
;
; - bidi-sequence-levels.lisp: four facts about the levels after rule X10
;   of a paragraph given with its explicit levels.
;
; - bidi-isolated-blocks.lisp: the definitions of the blocks, of the line
;   that they make, and of rule L1 on a part of a line.
;   A block is an isolate initiator and the characters of an isolate,
;   and the line is an isolate initiator, the blocks,
;   each followed by a PDI, and a last PDI.
;
; - bidi-closed-blocks.lisp: the levels that the algorithm gives
;   to a line of blocks whose contents are closed, and to each content
;   as a paragraph of its own, in terms of the characters
;   that rule X9 keeps.  The levels of those characters in the line
;   are their levels in the content alone, plus an even number,
;   before rule L1.
;
; - bidi-reordering-pairs.lisp (a book with documentation):
;   rule L2 for two positions.  The first is displayed before the second
;   exactly when the lowest level from one to the other is even.
;
; - source-code-ordering-segments.lisp: for the characters
;   that rule X9 keeps, the lowest level between two of them in the line
;   has the parity that the basic ordering needs, under a condition;
;   two lists without duplicates that have the same elements
;   and that order each pair of elements in the same way are equal.
;   Under the same condition, the level of a character in the line
;   and its level in its content alone are both even or both odd.
;
; - bidi-boundary-neutrals.lisp (a book with documentation):
;   it defines the function BIDI-ORIGINAL-POSITIONS, which replaces
;   each position of a list by the element of a table at that position.
;
; - source-code-ordering-closed-blocks.lisp: the order and the levels
;   of all the characters, from those of the characters
;   that rule X9 keeps.  The order of a text is the order
;   of the characters that rule X9 keeps, with each position replaced
;   by the position of the same character in the text.
;
; This book includes locally source-code-ordering-closed-blocks.lisp,
; which includes the other books.  It turns the atoms of a line
; into blocks: the first two conditions on the atoms say
; that the contents of the blocks are closed, and the third condition
; is the condition on the segments of the blocks.
; The equivalent isolate insertion puts one PDI after each atom,
; because every isolate of a closed atom has its PDI in the atom.

;;;;;;;;;;;;;;;;;;;; from code points to classes

(defrulel bidi-char->class-of-code-point-bidi-char
  (equal (bidi-char->class (code-point-bidi-char cp ver))
         (code-point-bidi-class cp ver))
  :enable code-point-bidi-char)

(defrulel bidi-trailing-flag-of-kept-classes-of-code-points
  (equal (bidi-trailing-flag
          (bidi-char-list-classes
           (bidi-kept-chars (code-points-to-bidi-chars cps ver)))
          after)
         (bidi-white-to-separator-p cps after ver))
  :induct (len cps)
  :enable (len bidi-white-to-separator-p code-points-to-bidi-chars
               bidi-kept-chars bidi-char-list-classes
               bidi-trailing-flag bidi-class-removed-p))

(defrulel bidi-reset-in-classes-p-of-kept-classes-of-code-points
  (equal (bidi-reset-in-classes-p
          (bidi-char-list-classes
           (bidi-kept-chars (code-points-to-bidi-chars cps ver)))
          after)
         (bidi-reset-by-rule-l1-p cps after ver))
  :induct (len cps)
  :enable (len bidi-reset-by-rule-l1-p code-points-to-bidi-chars
               bidi-kept-chars bidi-char-list-classes
               bidi-reset-in-classes-p bidi-class-removed-p
               bidi-class-isolate-formatting-p
               bidi-class-isolate-initiator-p))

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

; The equivalent isolate insertion puts one PDI after an atom
; whose isolates end in the atom.
(defrulel unmatched-isolate-initiators-when-matched
  (implies (and (bidi-classes-matched-p
                 (bidi-char-list-classes (code-points-to-bidi-chars cps ver))
                 open)
                (bidi-classes-without-separator-p
                 (bidi-char-list-classes (code-points-to-bidi-chars cps ver)))
                (natp open))
           (equal (unmatched-isolate-initiators cps open ver)
                  0))
  :induct (unmatched-isolate-initiators cps open ver)
  :enable (unmatched-isolate-initiators
           bidi-classes-matched-p
           bidi-classes-without-separator-p
           code-points-to-bidi-chars
           bidi-char-list-classes))

(defrulel bidi-classes-without-separator-p-when-closed
  (implies (bidi-closed-code-points-p cps level ver)
           (bidi-classes-without-separator-p
            (bidi-char-list-classes (code-points-to-bidi-chars cps ver))))
  :enable (bidi-closed-code-points-p
           bidi-classes-without-separator-p-when-bidi-closed-classes-p))

(defrulel unmatched-isolate-initiators-when-closed
  (implies (bidi-closed-code-points-p cps level ver)
           (equal (unmatched-isolate-initiators cps 0 ver)
                  0))
  :enable (bidi-closed-code-points-p
           bidi-classes-matched-p-when-bidi-closed-classes-p
           bidi-classes-without-separator-p-when-bidi-closed-classes-p))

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

(local (in-theory (enable isolate-insertion-closed-atoms-p)))

(defruledl isolate-insertion-closed-atoms-p-when-conditions-lemma
  (implies (isolate-insertion-conditions-p atoms order direction ver)
           (isolate-insertion-closed-atoms-p atoms order ver))
  :induct (len atoms)
  :enable (len isolate-insertion-conditions-p))

(local
 (in-theory (enable isolate-insertion-closed-atoms-p-when-conditions-lemma)))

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

(defrulel bidi-blocks-closed-p-of-atoms-blocks
  (implies (isolate-insertion-closed-atoms-p atoms order ver)
           (bidi-blocks-closed-p (atoms-blocks atoms order ver)))
  :induct (len atoms)
  :enable (len
           bidi-blocks-closed-p
           bidi-block-closed-p
           bidi-closed-code-points-p
           bidi-white-end-at-paragraph-level-p))

(defrulel code-points-to-bidi-chars-of-source-atom-list-with-isolates
  (implies (isolate-insertion-closed-atoms-p atoms order ver)
           (equal (code-points-to-bidi-chars
                   (source-atom-list-with-isolates atoms order ver)
                   ver)
                  (bidi-blocks-chars (atoms-blocks atoms order ver)
                                     (code-point-bidi-char #x2069 ver))))
  :induct (len atoms)
  :enable (len source-atom-list-with-isolates source-atom-with-isolates
               bidi-blocks-chars code-points-to-bidi-chars repeat))

(defrulel code-points-to-bidi-chars-of-basic-ordering-with-isolates
  (implies (isolate-insertion-closed-atoms-p atoms order ver)
           (equal (code-points-to-bidi-chars
                   (basic-ordering-with-isolates atoms order ver)
                   ver)
                  (bidi-line-chars
                   (code-point-bidi-char (atom-order-isolate order) ver)
                   (atoms-blocks atoms order ver)
                   (code-point-bidi-char #x2069 ver))))
  :enable (basic-ordering-with-isolates bidi-line-chars
                                        code-points-to-bidi-chars))

(defruledl source-atom-list-with-isolates-origins-of-atoms
  (implies (isolate-insertion-closed-atoms-p atoms order ver)
           (equal (source-atom-list-with-isolates-origins atoms position ver)
                  (bidi-blocks-origins (atoms-blocks atoms order ver)
                                       position)))
  :induct (source-atom-list-with-isolates-origins atoms position ver)
  :enable (source-atom-list-with-isolates-origins
           source-atom-with-isolates-origins
           bidi-blocks-origins
           repeat))

;;;;;;;;;;;;;;;;;;;; the basic ordering

(defruledl basic-ordering-order-from-of-atoms-left-to-right
  (implies (isolate-insertion-closed-atoms-p atoms
                                             (atom-order-left-to-right)
                                             ver)
           (equal (basic-ordering-order-from atoms
                                             (atom-order-left-to-right)
                                             position
                                             ver)
                  (bidi-closed-blocks-order
                   (atoms-blocks atoms (atom-order-left-to-right) ver)
                   nil
                   position)))
  :induct (basic-ordering-order-from atoms
                                     (atom-order-left-to-right)
                                     position
                                     ver)
  :enable (basic-ordering-order-from
           bidi-closed-blocks-order
           bidi-display-order
           bidi-order-of-chars-when-one-paragraph
           source-atom-paragraph-level))

(defruledl basic-ordering-order-from-of-atoms-right-to-left
  (implies (isolate-insertion-closed-atoms-p atoms
                                             (atom-order-right-to-left)
                                             ver)
           (equal (basic-ordering-order-from atoms
                                             (atom-order-right-to-left)
                                             position
                                             ver)
                  (bidi-closed-blocks-order
                   (atoms-blocks atoms (atom-order-right-to-left) ver)
                   t
                   position)))
  :induct (basic-ordering-order-from atoms
                                     (atom-order-right-to-left)
                                     position
                                     ver)
  :enable (basic-ordering-order-from
           bidi-closed-blocks-order
           bidi-display-order
           bidi-order-of-chars-when-one-paragraph
           source-atom-paragraph-level))

(defrulel atom-order-p-cases
  (implies (atom-order-p order)
           (or (equal order (atom-order-left-to-right))
               (equal order (atom-order-right-to-left))))
  :rule-classes nil
  :enable (atom-order-p atom-order-kind len true-listp))

(defrulel basic-ordering-order-from-of-atoms
  (implies (and (isolate-insertion-closed-atoms-p atoms order ver)
                (atom-order-p order))
           (equal (basic-ordering-order-from atoms order position ver)
                  (bidi-closed-blocks-order (atoms-blocks atoms order ver)
                                            (equal (atom-order-kind order)
                                                   :right-to-left)
                                            position)))
  :cases ((equal order (atom-order-left-to-right))
          (equal order (atom-order-right-to-left)))
  :use (basic-ordering-order-from-of-atoms-left-to-right
        basic-ordering-order-from-of-atoms-right-to-left
        atom-order-p-cases))

;;;;;;;;;;;;;;;;;;;; the third condition

(local (in-theory (enable bidi-white-to-separator-p-of-append)))

(defrulel cdr-of-bidi-block-seg-local
  (equal (cdr (bidi-block-seg block))
         (bidi-kept-chars (cdr block)))
  :enable bidi-block-seg)

(defrulel bidi-seg-paragraph-level-of-bidi-block-seg-local
  (equal (bidi-seg-paragraph-level (bidi-block-seg block))
         (bidi-block-paragraph-level block))
  :enable (bidi-seg-paragraph-level
           bidi-block-seg
           bidi-block-paragraph-level))

(defrulel bidi-segs-trailing-flag-of-atoms-blocks
  (equal (bidi-segs-trailing-flag
          (bidi-blocks-segs (atoms-blocks atoms order ver))
          flag)
         (bidi-white-to-separator-p (source-atom-list-code-points atoms)
                                    flag
                                    ver))
  :induct (len atoms)
  :enable (len bidi-segs-trailing-flag bidi-blocks-segs
               source-atom-list-code-points bidi-white-to-separator-p))

(defrulel bidi-segs-agree-p-of-atoms-blocks
  (implies (and (isolate-insertion-conditions-p atoms order direction ver)
                (equal rtl (equal (atom-order-kind order) :right-to-left)))
           (bidi-segs-agree-p
            (bidi-blocks-segs (atoms-blocks atoms order ver))
            (bidi-line-paragraph-level direction)
            rtl
            t))
  :induct (len atoms)
  :enable (len isolate-insertion-conditions-p bidi-segs-agree-p
               bidi-blocks-segs
               bidi-line-paragraph-level
               isolate-insertion-paragraph-level
               atom-order-level))

;;;;;;;;;;;;;;;;;;;; the order

(defruledl basic-ordering-with-isolates-order-lemma
  (implies (and (isolate-insertion-conditions-p atoms order direction ver)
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
  :use ((:instance bidi-closed-blocks-order-of-line
                   (ai (code-point-bidi-char (atom-order-isolate order) ver))
                   (blocks (atoms-blocks atoms order ver))
                   (pdi (code-point-bidi-char #x2069 ver)))
        (:instance source-atom-list-with-isolates-origins-of-atoms
                   (position 0))))

;;;;;;;;;;;;;;;;;;;; the levels

(defrulel basic-ordering-levels-of-atoms
  (implies (isolate-insertion-closed-atoms-p atoms order ver)
           (equal (basic-ordering-levels atoms order ver)
                  (bidi-closed-blocks-levels (atoms-blocks atoms order ver))))
  :induct (len atoms)
  :enable (len
           basic-ordering-levels
           bidi-closed-blocks-levels
           bidi-levels
           bidi-levels-of-chars-when-one-paragraph
           source-atom-paragraph-level))

(defruledl basic-ordering-with-isolates-levels-lemma
  (implies (and (isolate-insertion-conditions-p atoms order direction ver)
                (atom-order-p order))
           (source-levels-same-directions-p
            (basic-ordering-with-isolates-levels atoms order direction ver)
            (basic-ordering-levels atoms order ver)))
  :enable (basic-ordering-with-isolates-levels
           basic-ordering-with-isolates-origins
           bidi-levels)
  :use ((:instance bidi-closed-blocks-levels-of-line
                   (ai (code-point-bidi-char (atom-order-isolate order) ver))
                   (blocks (atoms-blocks atoms order ver))
                   (pdi (code-point-bidi-char #x2069 ver)))
        (:instance source-atom-list-with-isolates-origins-of-atoms
                   (position 0))))

;;;;;;;;;;;;;;;;;;;; the paragraph embedding level of the line

(defruledl bidi-paragraph-embedding-level-of-line-when-closed
  (implies (isolate-insertion-closed-atoms-p atoms order ver)
           (equal (bidi-paragraph-embedding-level
                   (code-points-to-bidi-chars
                    (basic-ordering-with-isolates atoms order ver)
                    ver)
                   direction)
                  (isolate-insertion-paragraph-level direction)))
  :enable (bidi-paragraph-embedding-level-of-closed-line
           bidi-line-paragraph-level
           isolate-insertion-paragraph-level
           bidi-class-isolate-initiator-p))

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
    "The third theorem says that the atoms of a line
     that meets the conditions meet the first two
     (see @(tsee isolate-insertion-closed-atoms-p)).")
   (xdoc::p
    "The fourth theorem gives the paragraph embedding level
     of the line with the isolates inserted,
     for every line whose atoms meet the first two conditions
     (see @(tsee isolate-insertion-paragraph-level))."))

  (defrule basic-ordering-with-isolates-order-when-conditions
    (implies (isolate-insertion-conditions-p atoms order direction ver)
             (equal (basic-ordering-with-isolates-order atoms
                                                        order
                                                        direction
                                                        ver)
                    (basic-ordering-order atoms order ver)))
    :use (:instance basic-ordering-with-isolates-order-lemma
                    (order (atom-order-fix order))))

  (defrule basic-ordering-with-isolates-levels-when-conditions
    (implies (isolate-insertion-conditions-p atoms order direction ver)
             (source-levels-same-directions-p
              (basic-ordering-with-isolates-levels atoms order direction ver)
              (basic-ordering-levels atoms order ver)))
    :use (:instance basic-ordering-with-isolates-levels-lemma
                    (order (atom-order-fix order))))

  (defrule isolate-insertion-closed-atoms-p-when-conditions
    (implies (isolate-insertion-conditions-p atoms order direction ver)
             (isolate-insertion-closed-atoms-p atoms order ver))
    :disable isolate-insertion-closed-atoms-p)

  (defrule bidi-paragraph-embedding-level-of-basic-ordering-with-isolates
    (implies (isolate-insertion-closed-atoms-p atoms order ver)
             (equal (bidi-paragraph-embedding-level
                     (code-points-to-bidi-chars
                      (basic-ordering-with-isolates atoms order ver)
                      ver)
                     direction)
                    (isolate-insertion-paragraph-level direction)))
    :use bidi-paragraph-embedding-level-of-line-when-closed))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;;;;;;;;;;;;;;;;;; a line without explicit formatting characters

; A text whose classes are not those of the explicit directional
; formatting characters and not B leaves the state of rules X2 to X8
; as it is: the text is closed, and every character has the level
; of the state, which is the paragraph embedding level.

(local
 (define unformatted-classes-p ((classes bidi-class-listp))
   :returns (yes/no booleanp)
   (or (endp classes)
       (and (not (bidi-class-explicit-formatting-p (car classes)))
            (not (equal (bidi-class-kind (car classes))
                        :paragraph-separator))
            (unformatted-classes-p (cdr classes))))
   :hooks nil))

(defrulel bidi-explicit-step-when-unformatted
  (implies (and (not (bidi-class-explicit-formatting-p class))
                (not (equal (bidi-class-kind class) :paragraph-separator)))
           (and (equal (mv-nth 0 (bidi-explicit-step class
                                                     rest
                                                     st
                                                     paragraph-level))
                       (directional-status->level (explicit-state->top st)))
                (equal (mv-nth 2 (bidi-explicit-step class
                                                     rest
                                                     st
                                                     paragraph-level))
                       (explicit-state-fix st))))
  :enable (bidi-explicit-step bidi-class-explicit-formatting-p))

(defrulel bidi-explicit-closed-p-when-unformatted
  (implies (unformatted-classes-p classes)
           (equal (bidi-explicit-closed-p classes st)
                  (equal (explicit-state->valid-isolates st) 0)))
  :induct (len classes)
  :enable (len
           bidi-explicit-closed-p
           unformatted-classes-p
           bidi-class-initiator-p
           bidi-class-explicit-formatting-p))

(defrulel bidi-white-end-at-level-p-when-unformatted
  (implies (and (unformatted-classes-p classes)
                (equal (directional-status->level (explicit-state->top st))
                       (nfix level)))
           (bidi-white-end-at-level-p
            classes
            (mv-nth 0 (bidi-explicit-levels-from classes st paragraph-level))
            level))
  :induct (len classes)
  :enable (len
           bidi-explicit-levels-from
           bidi-white-end-at-level-p
           unformatted-classes-p))

(defrulel unformatted-classes-p-when-bidi-unformatted-code-points-p
  (implies (bidi-unformatted-code-points-p cps ver)
           (unformatted-classes-p
            (bidi-char-list-classes (code-points-to-bidi-chars cps ver))))
  :induct (len cps)
  :enable (len
           bidi-unformatted-code-points-p
           unformatted-classes-p
           bidi-char-list-classes
           code-points-to-bidi-chars
           code-point-bidi-char
           bidi-explicit-formatting-p-in-terms-of-bidi-class))

(defrulel bidi-closed-code-points-p-when-unformatted
  (implies (bidi-unformatted-code-points-p cps ver)
           (bidi-closed-code-points-p cps level ver))
  :enable (bidi-closed-code-points-p bidi-closed-classes-p))

(defrulel bidi-white-end-at-paragraph-level-p-when-unformatted
  (implies (bidi-unformatted-code-points-p cps ver)
           (bidi-white-end-at-paragraph-level-p cps level ver))
  :enable (bidi-white-end-at-paragraph-level-p bidi-explicit-levels))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection isolate-insertion-unformatted-theorems
  :short "A line without explicit directional formatting characters
          and without paragraph separators
          meets the first two conditions of the theorems
          about the equivalent isolate insertion."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that the three conditions
     (see @(tsee isolate-insertion-conditions-p))
     are the first two
     (see @(tsee isolate-insertion-closed-atoms-p))
     and the third
     (see @(tsee isolate-insertion-reset-condition-p)).
     It is disabled: it replaces a function by two others.")
   (xdoc::p
    "The second theorem is about a line no atom of which has
     an explicit directional formatting character
     or a paragraph separator
     (see @(tsee isolate-insertion-unformatted-atoms-p)).
     Such a line has no embedding, override or isolate,
     so every character of an atom displayed alone
     has the paragraph embedding level as its explicit level:
     the atoms meet the first two conditions, in either atom order.")
   (xdoc::p
    "The third and fourth theorems are the two theorems
     of @(see isolate-insertion-conditions-theorems) for such a line.
     Only the third condition is left:
     the line with the isolates is displayed in the basic ordering,
     each character in the same direction,
     if the line meets the condition on rule L1.")
   (xdoc::p
    "The fifth theorem says which code points have
     the bidirectional class @('B') (Paragraph Separator),
     in each supported version:
     U+000A, U+000D, U+001C to U+001E, U+0085 and U+2029.
     It is disabled: its left side has no function of this book.
     The sixth says that a code point that is not a newline character
     (see @(tsee newline-character-p))
     and not one of U+001C, U+001D and U+001E
     does not have that class.")
   (xdoc::p
    "The last theorem says that the two lines of code
     that [UTS #55, Sections 4.1.1 and 4.1.2] gives as examples
     (see @(tsee basic-ordering-first-example-atoms)
     and @(tsee basic-ordering-second-example-atoms))
     have no such character, in each supported version,
     and that a comment with U+202B RIGHT-TO-LEFT EMBEDDING has one."))

  (defruled isolate-insertion-conditions-p-in-terms-of-reset-condition
    (equal (isolate-insertion-conditions-p atoms order direction ver)
           (and (isolate-insertion-closed-atoms-p atoms order ver)
                (isolate-insertion-reset-condition-p atoms
                                                     order
                                                     direction
                                                     ver)))
    :induct (len atoms)
    :enable (len
             isolate-insertion-conditions-p
             isolate-insertion-reset-condition-p))

  (defrule isolate-insertion-closed-atoms-p-when-unformatted
    (implies (isolate-insertion-unformatted-atoms-p atoms ver)
             (isolate-insertion-closed-atoms-p atoms order ver))
    :induct (len atoms)
    :enable (len isolate-insertion-unformatted-atoms-p))

  (defrule basic-ordering-with-isolates-order-when-unformatted
    (implies (and (isolate-insertion-unformatted-atoms-p atoms ver)
                  (isolate-insertion-reset-condition-p atoms
                                                       order
                                                       direction
                                                       ver))
             (equal (basic-ordering-with-isolates-order atoms
                                                        order
                                                        direction
                                                        ver)
                    (basic-ordering-order atoms order ver)))
    :enable isolate-insertion-conditions-p-in-terms-of-reset-condition
    :disable isolate-insertion-closed-atoms-p)

  (defrule basic-ordering-with-isolates-levels-when-unformatted
    (implies (and (isolate-insertion-unformatted-atoms-p atoms ver)
                  (isolate-insertion-reset-condition-p atoms
                                                       order
                                                       direction
                                                       ver))
             (source-levels-same-directions-p
              (basic-ordering-with-isolates-levels atoms order direction ver)
              (basic-ordering-levels atoms order ver)))
    :enable isolate-insertion-conditions-p-in-terms-of-reset-condition
    :disable (isolate-insertion-closed-atoms-p
              basic-ordering-levels-of-atoms))

  (defrulel bidi-class-ranges-of-paragraph-separator-at-version-fix
    (b* ((ver (version-fix ver)))
      (equal (bidi-class-ranges (bidi-class-paragraph-separator) ver)
             (list (range #x000A #x000A)
                   (range #x000D #x000D)
                   (range #x001C #x001E)
                   (range #x0085 #x0085)
                   (range #x2029 #x2029))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel bidi-class-ranges-of-paragraph-separator
    (equal (bidi-class-ranges (bidi-class-paragraph-separator) ver)
           (list (range #x000A #x000A)
                 (range #x000D #x000D)
                 (range #x001C #x001E)
                 (range #x0085 #x0085)
                 (range #x2029 #x2029)))
    :use bidi-class-ranges-of-paragraph-separator-at-version-fix)

  (defrulel bidi-class-kind-is-paragraph-separator
    (implies (bidi-class-p class)
             (equal (equal (bidi-class-kind class) :paragraph-separator)
                    (equal class (bidi-class-paragraph-separator))))
    :enable equal-of-bidi-class-paragraph-separator
    :disable ((:e bidi-class-paragraph-separator)))

  (defruled bidi-class-is-paragraph-separator
    (equal (equal (bidi-class-kind (code-point-bidi-class cp ver))
                  :paragraph-separator)
           (b* ((cp (code-point-fix cp)))
             (or (equal cp #x000A)
                 (equal cp #x000D)
                 (and (<= #x001C cp)
                      (<= cp #x001E))
                 (equal cp #x0085)
                 (equal cp #x2029))))
    :enable (equal-of-code-point-bidi-class
             code-point-in-ranges-p
             code-point-in-range-p)
    :disable ((:e bidi-class-paragraph-separator)))

  (defrule not-paragraph-separator-when-not-newline-character-p
    (implies (and (not (newline-character-p cp))
                  (not (and (<= #x001C (code-point-fix cp))
                            (<= (code-point-fix cp) #x001E))))
             (not (equal (bidi-class-kind (code-point-bidi-class cp ver))
                         :paragraph-separator)))
    :enable (bidi-class-is-paragraph-separator
             newline-character-p))

  (defrulel isolate-insertion-unformatted-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (isolate-insertion-unformatted-atoms-p
            (basic-ordering-first-example-atoms)
            ver)
           (isolate-insertion-unformatted-atoms-p
            (basic-ordering-second-example-atoms)
            ver)
           (not (isolate-insertion-unformatted-atoms-p
                 (list (source-atom
                        '(#x0061 #x202B #x05D0 #x05D1 #x202C #x0062)
                        (source-atom-kind-comment-content)))
                 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule isolate-insertion-unformatted-examples
    (and (isolate-insertion-unformatted-atoms-p
          (basic-ordering-first-example-atoms)
          ver)
         (isolate-insertion-unformatted-atoms-p
          (basic-ordering-second-example-atoms)
          ver)
         (not (isolate-insertion-unformatted-atoms-p
               (list (source-atom
                      '(#x0061 #x202B #x05D0 #x05D1 #x202C #x0062)
                      (source-atom-kind-comment-content)))
               ver)))
    :rule-classes nil
    :use isolate-insertion-unformatted-examples-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection isolate-insertion-conditions-of-examples
  :short "The conditions of the theorems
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
     The atoms of the first three meet the first two conditions
     (see @(tsee isolate-insertion-closed-atoms-p)),
     and the lines do not meet the third:
     a tab in a comment written from right to left;
     a space at the end of such a comment, at the end of the line;
     a tab at the start and a space at the end of a line
     whose atoms go from right to left,
     the direction of the paragraph being found from the text.
     That third line meets the conditions
     when the direction of the paragraph is given as right-to-left.
     The first atom of each of the last four lines
     does not meet the first condition or the second.
     The comment with two @('PDI') is not closed:
     no isolate starts before them.
     The atom with U+001C, which has the class @('B'), is not closed.
     The comment that ends with two spaces in an embedding is closed,
     and the spaces do not have the paragraph embedding level.
     The atom with 61 nested embeddings and one more is not closed:
     the character that starts the last embedding is at the level 121.")
   (xdoc::p
    "The last parts of the theorem are about four lines of one atom.
     The first line is the identifier
     @('a'), U+200D ZERO WIDTH JOINER, @('b').
     U+200D has the class @('BN') (Boundary Neutral),
     and so has U+200C ZERO WIDTH NON-JOINER;
     the line meets the conditions, with the atoms in either order.
     The second line is a comment:
     @('a'), U+202B RIGHT-TO-LEFT EMBEDDING, U+05D0, U+05D1,
     U+202C POP DIRECTIONAL FORMATTING, @('b').
     The third line is the same comment with an isolate
     in the place of the embedding:
     U+2067 RIGHT-TO-LEFT ISOLATE and U+2069 POP DIRECTIONAL ISOLATE.
     Both meet the conditions, with the atoms in either order.
     The fourth line is the comment
     @('a'), U+2067, U+05D0, U+05D1, whose isolate has no @('PDI').
     It does not meet the first condition,
     and its two orders are the same:
     the theorems do not cover every line
     whose two orders are the same."))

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
         (two-pdi '(#x0061 #x2069 #x0062 #x2069 #x05D2))
         (separator '(#x05D0 #x001C #x05D1))
         (spaces-in-embedding '(#x0061 #x202B #x0062 #x0020 #x3000))
         (embeddings (append (repeat 61 #x202B)
                             '(#x202A #x0061 #x0020 #x05D0)))
         (joiner (list (source-atom '(#x0061 #x200D #x0062) other)))
         (closed-embedding
          (list (source-atom '(#x0061 #x202B #x05D0 #x05D1 #x202C #x0062)
                             comment)))
         (closed-isolate
          (list (source-atom '(#x0061 #x2067 #x05D0 #x05D1 #x2069 #x0062)
                             comment)))
         (open-isolate
          (list (source-atom '(#x0061 #x2067 #x05D0 #x05D1) comment))))
      (and (isolate-insertion-conditions-p first ltr first-strong ver)
           (isolate-insertion-conditions-p first rtl first-strong ver)
           (isolate-insertion-conditions-p second ltr first-strong ver)
           (isolate-insertion-conditions-p second rtl first-strong ver)
           (isolate-insertion-closed-atoms-p tab-in-comment ltr ver)
           (not (isolate-insertion-conditions-p tab-in-comment
                                                ltr first-strong ver))
           (isolate-insertion-closed-atoms-p space-at-end ltr ver)
           (not (isolate-insertion-conditions-p space-at-end
                                                ltr first-strong ver))
           (isolate-insertion-closed-atoms-p tab-at-start rtl ver)
           (not (isolate-insertion-conditions-p tab-at-start
                                                rtl first-strong ver))
           (isolate-insertion-conditions-p tab-at-start
                                           rtl
                                           (paragraph-direction-right-to-left)
                                           ver)
           (not (bidi-closed-code-points-p two-pdi 0 ver))
           (not (bidi-closed-code-points-p separator 0 ver))
           (not (bidi-closed-code-points-p separator 1 ver))
           (bidi-closed-code-points-p spaces-in-embedding 0 ver)
           (not (bidi-white-end-at-paragraph-level-p spaces-in-embedding
                                                     0
                                                     ver))
           (not (bidi-closed-code-points-p embeddings 0 ver))
           (not (bidi-closed-code-points-p embeddings 1 ver))
           (equal (bidi-class-kind (code-point-bidi-class #x200C ver))
                  :boundary-neutral)
           (equal (bidi-class-kind (code-point-bidi-class #x200D ver))
                  :boundary-neutral)
           (isolate-insertion-conditions-p joiner ltr first-strong ver)
           (isolate-insertion-conditions-p joiner rtl first-strong ver)
           (isolate-insertion-conditions-p closed-embedding
                                           ltr first-strong ver)
           (isolate-insertion-conditions-p closed-embedding
                                           rtl first-strong ver)
           (isolate-insertion-conditions-p closed-isolate
                                           ltr first-strong ver)
           (isolate-insertion-conditions-p closed-isolate
                                           rtl first-strong ver)
           (not (bidi-closed-code-points-p '(#x0061 #x2067 #x05D0 #x05D1)
                                           0
                                           ver))
           (equal (basic-ordering-with-isolates-order open-isolate
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order open-isolate ltr ver))))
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
         (two-pdi '(#x0061 #x2069 #x0062 #x2069 #x05D2))
         (separator '(#x05D0 #x001C #x05D1))
         (spaces-in-embedding '(#x0061 #x202B #x0062 #x0020 #x3000))
         (embeddings (append (repeat 61 #x202B)
                             '(#x202A #x0061 #x0020 #x05D0)))
         (joiner (list (source-atom '(#x0061 #x200D #x0062) other)))
         (closed-embedding
          (list (source-atom '(#x0061 #x202B #x05D0 #x05D1 #x202C #x0062)
                             comment)))
         (closed-isolate
          (list (source-atom '(#x0061 #x2067 #x05D0 #x05D1 #x2069 #x0062)
                             comment)))
         (open-isolate
          (list (source-atom '(#x0061 #x2067 #x05D0 #x05D1) comment))))
      (and (isolate-insertion-conditions-p first ltr first-strong ver)
           (isolate-insertion-conditions-p first rtl first-strong ver)
           (isolate-insertion-conditions-p second ltr first-strong ver)
           (isolate-insertion-conditions-p second rtl first-strong ver)
           (isolate-insertion-closed-atoms-p tab-in-comment ltr ver)
           (not (isolate-insertion-conditions-p tab-in-comment
                                                ltr first-strong ver))
           (isolate-insertion-closed-atoms-p space-at-end ltr ver)
           (not (isolate-insertion-conditions-p space-at-end
                                                ltr first-strong ver))
           (isolate-insertion-closed-atoms-p tab-at-start rtl ver)
           (not (isolate-insertion-conditions-p tab-at-start
                                                rtl first-strong ver))
           (isolate-insertion-conditions-p tab-at-start
                                           rtl
                                           (paragraph-direction-right-to-left)
                                           ver)
           (not (bidi-closed-code-points-p two-pdi 0 ver))
           (not (bidi-closed-code-points-p separator 0 ver))
           (not (bidi-closed-code-points-p separator 1 ver))
           (bidi-closed-code-points-p spaces-in-embedding 0 ver)
           (not (bidi-white-end-at-paragraph-level-p spaces-in-embedding
                                                     0
                                                     ver))
           (not (bidi-closed-code-points-p embeddings 0 ver))
           (not (bidi-closed-code-points-p embeddings 1 ver))
           (equal (bidi-class-kind (code-point-bidi-class #x200C ver))
                  :boundary-neutral)
           (equal (bidi-class-kind (code-point-bidi-class #x200D ver))
                  :boundary-neutral)
           (isolate-insertion-conditions-p joiner ltr first-strong ver)
           (isolate-insertion-conditions-p joiner rtl first-strong ver)
           (isolate-insertion-conditions-p closed-embedding
                                           ltr first-strong ver)
           (isolate-insertion-conditions-p closed-embedding
                                           rtl first-strong ver)
           (isolate-insertion-conditions-p closed-isolate
                                           ltr first-strong ver)
           (isolate-insertion-conditions-p closed-isolate
                                           rtl first-strong ver)
           (not (bidi-closed-code-points-p '(#x0061 #x2067 #x05D0 #x05D1)
                                           0
                                           ver))
           (equal (basic-ordering-with-isolates-order open-isolate
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order open-isolate ltr ver))))
    :rule-classes nil
    :use isolate-insertion-conditions-of-examples-at-version-fix))
