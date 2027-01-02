; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-resolved-levels")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable nfix natp))) ; for the types with fields of naturals

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-bracket-pair-directions
  :parents (bidirectional-algorithm)
  :short "The bracket pairs of a paragraph,
          each with the direction that rule N0
          of the Unicode Bidirectional Algorithm gives it."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rule N0 [UAX #9] finds the bracket pairs
     of each isolating run sequence of a paragraph,
     and gives the two brackets of a pair the direction @('L') or @('R'),
     or leaves them for rules N1 and N2
     (see @(see bidi-neutral-types)).
     The functions of that topic return the classes of the characters
     after the rule.
     The functions of this book return the pairs themselves,
     by the positions of their two brackets in the paragraph,
     each with the direction that the rule gives it, if any:
     see @(tsee bidi-paragraph-directed-pairs).
     When the search for the pairs of a sequence gives up,
     the sequence has no pair:
     see @(tsee bidi-paragraph-bracket-overflow-p).")
   (xdoc::p
    "[UAX #9] does not define these functions.
     They are this library's own,
     and they follow the functions of the algorithm step by step:
     @(tsee bidi-n0-pair-direction) is the choice
     that @(tsee bidi-n0-pair) makes,
     which a theorem states,
     and each of the other functions goes through the pairs,
     the sequences or the paragraph
     as the function of the algorithm that its documentation names.
     The tests of the library compare the directions
     with the levels that the algorithm gives the brackets,
     on small paragraphs.")
   (xdoc::p
    "[UTS #55, Section 5.2.1] uses the pairs that the rule sets to @('R')
     for a check of source code that is displayed as plain text
     (see @(see plain-text-bracket-check)).
     Another check of this library uses all the pairs
     (see @(tsee plain-text-bracket-error-p))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod directed-bracket-pair
  :short "Fixtype of bracket pairs with the direction
          that rule N0 gives them."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two positions are those of the opening bracket
     and of the closing bracket.
     The direction is the class @('L') or @('R')
     that rule N0 gives the two brackets,
     or @('nil') if the rule gives them none [UAX #9, rule N0].
     This type is this library's own."))
  ((open nat)
   (close nat)
   (direction bidi-class-option))
  :pred directed-bracket-pair-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist directed-bracket-pair-list
  :short "Fixtype of lists of bracket pairs with their directions."
  :elt-type directed-bracket-pair
  :true-listp t
  :elementp-of-nil nil
  :pred directed-bracket-pair-listp)

;;;;;;;;;;;;;;;;;;;;

(define directed-bracket-pair-list-pairs ((dpairs
                                           directed-bracket-pair-listp))
  :returns (pairs bracket-pair-listp)
  :short "The bracket pairs of a list of bracket pairs with directions,
          without the directions."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is this library's own."))
  (b* (((when (endp dpairs)) nil)
       ((directed-bracket-pair dpair) (car dpairs)))
    (cons (make-bracket-pair :open dpair.open :close dpair.close)
          (directed-bracket-pair-list-pairs (cdr dpairs))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (disable nfix natp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-n0-pair-direction ((classes bidi-class-listp)
                                (pair bracket-pair-p)
                                (sos bidi-class-p)
                                (embedding bidi-class-p))
  :returns (direction? bidi-class-option-p)
  :short "The direction that rule N0 gives to the brackets
          of a bracket pair, if it gives them one."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-n0-pair),
     without the classes that the characters had before rule W1.
     The result is the embedding direction,
     the opposite direction,
     or @('nil') if no character inside the pair has a direction
     [UAX #9, rule N0].")
   (xdoc::p
    "This function is this library's own.
     The theorem @('bidi-n0-pair-in-terms-of-direction')
     says that @(tsee bidi-n0-pair) gives that direction to the pair,
     or changes nothing."))
  (b* ((embedding (bidi-class-fix embedding))
       (opposite (if (equal (bidi-class-kind embedding) :left-to-right)
                     (bidi-class-right-to-left)
                   (bidi-class-left-to-right)))
       ((when (bidi-n0-strong-inside-p classes 0 pair embedding))
        embedding)
       ((unless (bidi-n0-strong-inside-p classes 0 pair opposite))
        nil)
       (context (bidi-n0-context classes (bracket-pair->open pair) sos)))
    (if (equal context opposite)
        opposite
      embedding))
  :hooks (:fix)

  ///

  (defruled bidi-n0-pair-in-terms-of-direction
    (equal (bidi-n0-pair classes originals pair sos embedding)
           (b* ((direction?
                 (bidi-n0-pair-direction classes pair sos embedding)))
             (if direction?
                 (bidi-n0-set-pair classes originals 0 pair direction? nil)
               (bidi-class-list-fix classes))))
    :enable bidi-n0-pair))

;;;;;;;;;;;;;;;;;;;;

(define bidi-n0-directed-pairs ((classes bidi-class-listp)
                                (originals bidi-class-listp)
                                (pairs bracket-pair-listp)
                                (sos bidi-class-p)
                                (embedding bidi-class-p))
  :returns (dpairs directed-bracket-pair-listp)
  :short "The bracket pairs of a list,
          each with the direction that rule N0 gives it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-n0-pairs).
     The pairs are treated one after the other, as in that function:
     the direction of a pair (see @(tsee bidi-n0-pair-direction))
     is found with the classes as they are
     after the pairs before it.")
   (xdoc::p
    "This function is this library's own."))
  (b* (((when (endp pairs)) nil)
       ((bracket-pair pair) (car pairs)))
    (cons (make-directed-bracket-pair
           :open pair.open
           :close pair.close
           :direction (bidi-n0-pair-direction classes pair sos embedding))
          (bidi-n0-directed-pairs
           (bidi-n0-pair classes originals pair sos embedding)
           originals
           (cdr pairs)
           sos
           embedding)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-sequence-directed-pairs ((classes bidi-class-listp)
                                      (roles bidi-bracket-role-listp)
                                      (sos bidi-class-p)
                                      (level natp))
  :returns (dpairs directed-bracket-pair-listp)
  :short "The bracket pairs of one isolating run sequence,
          each with the direction that rule N0 gives it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-resolve-sequence),
     without @('eos'), which rule N0 does not use.
     Rules W1 to W7 are applied,
     and the bracket pairs are those of the sequence after them
     (see @(tsee bidi-bracket-pairs)), as in @(tsee bidi-n0).
     The positions of the pairs are positions in the sequence.")
   (xdoc::p
    "This function is this library's own."))
  (b* ((embedding (bidi-level-direction level))
       (weak (bidi-resolve-weak-types classes sos)))
    (bidi-n0-directed-pairs weak
                            classes
                            (bidi-bracket-pairs weak roles)
                            sos
                            embedding))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-position-at ((index natp) (positions nat-listp))
  :returns (position natp)
  :short "The position at an index of a list of positions."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is 0 if the list has no such index.
     This function is this library's own."))
  (b* ((index (lnfix index))
       ((when (endp positions)) 0)
       ((when (equal index 0)) (lnfix (car positions))))
    (bidi-position-at (- index 1) (cdr positions)))
  :measure (acl2-count positions)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define directed-bracket-pairs-at ((dpairs directed-bracket-pair-listp)
                                  (positions nat-listp))
  :returns (new-dpairs directed-bracket-pair-listp)
  :short "Bracket pairs with the positions that a list of positions
          has at the positions of their brackets."
  :long
  (xdoc::topstring
   (xdoc::p
    "A bracket pair that is given by positions
     in an isolating run sequence
     becomes the pair of the same two brackets
     given by positions in the paragraph,
     when the second argument is the list of the positions
     of the characters of the sequence in the paragraph.
     The directions are kept.
     This function is this library's own."))
  (b* (((when (endp dpairs)) nil)
       ((directed-bracket-pair dpair) (car dpairs)))
    (cons (change-directed-bracket-pair
           dpair
           :open (bidi-position-at dpair.open positions)
           :close (bidi-position-at dpair.close positions))
          (directed-bracket-pairs-at (cdr dpairs) positions)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-sequence-directed-pairs-at ((positions nat-listp)
                                         (lchars bidi-leveled-char-listp)
                                         (paragraph-level natp))
  :returns (dpairs directed-bracket-pair-listp)
  :short "The bracket pairs of the isolating run sequence
          at a list of positions,
          each with the direction that rule N0 gives it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-resolve-sequence-at),
     and @('sos') is found as in that function.
     The positions of the pairs are positions
     in the paragraph after rule X9.")
   (xdoc::p
    "This function is this library's own."))
  (b* (((when (endp positions)) nil)
       (first (lnfix (car positions)))
       (sequence (bidi-leveled-chars-at positions lchars))
       ((bidi-leveled-char first-char) (bidi-leveled-char-at first lchars))
       (before (if (equal first 0)
                   (lnfix paragraph-level)
                 (bidi-level-at (- first 1) lchars paragraph-level))))
    (directed-bracket-pairs-at
     (bidi-sequence-directed-pairs
      (bidi-leveled-char-list-classes sequence)
      (bidi-leveled-char-list-brackets sequence)
      (bidi-level-direction (max first-char.level before))
      first-char.level)
     positions))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-directed-pairs-from ((position natp)
                                  (lchars bidi-leveled-char-listp)
                                  (paragraph-level natp))
  :returns (dpairs directed-bracket-pair-listp)
  :short "The bracket pairs of the isolating run sequences
          that start at a position or after it,
          each with the direction that rule N0 gives it."
  :long
  (xdoc::topstring
   (xdoc::p
    "This goes through the sequences
     as @(tsee bidi-resolve-sequences-from) does.
     Rule N0 treats each sequence by itself,
     so that the pairs of a sequence do not depend
     on what the rule does in the others.")
   (xdoc::p
    "This function is this library's own."))
  (b* ((position (lnfix position))
       ((unless (< position (len lchars))) nil)
       (rest (bidi-directed-pairs-from (+ 1 position)
                                       lchars
                                       paragraph-level))
       ((unless (bidi-sequence-start-p position lchars)) rest))
    (append (bidi-sequence-directed-pairs-at
             (bidi-sequence-from position lchars)
             lchars
             paragraph-level)
            rest))
  :measure (nfix (- (len lchars) (nfix position)))
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-kept-positions ((originals bidi-class-listp) (position natp))
  :returns (positions nat-listp)
  :short "The positions of the characters of a paragraph
          that rule X9 does not remove."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are the classes of the characters
     from a position of the paragraph on, and that position: 0 at first.
     See @(tsee bidi-class-removed-p) for the classes that are removed.
     This function is this library's own."))
  (b* (((when (endp originals)) nil)
       (position (lnfix position))
       (rest (bidi-kept-positions (cdr originals) (+ 1 position))))
    (if (bidi-class-removed-p (car originals))
        rest
      (cons position rest)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Characters that are all at one level are one isolating run sequence:
; see BIDI-RESOLVE-SEQUENCES-FROM-WHEN-ONE-LEVEL.
; Its bracket pairs are found without a search for the sequences.

(local
 (define up-to-induction (position n)
   (if (< (nfix position) (nfix n))
       (up-to-induction (+ 1 (nfix position)) n)
     nil)
   :measure (nfix (- (nfix n) (nfix position)))
   :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
   :verify-guards nil
   :hooks nil))

(defrulel position-range-of-0-and-len-under-iff
  (iff (position-range 0 (len x))
       (consp x))
  :expand ((len x)
           (position-range 0 0)
           (position-range 0 (+ 1 (len (cdr x)))))
  :enable nfix)

(defrulel bidi-directed-pairs-from-when-one-level-and-not-first
  (implies (and (bidi-leveled-chars-one-level-p lchars)
                (equal n (len lchars))
                (natp position)
                (< 0 position))
           (equal (bidi-directed-pairs-from position lchars paragraph-level)
                  nil))
  :induct (up-to-induction position n)
  :enable (up-to-induction
           bidi-sequence-start-p-when-one-level
           nfix
           natp)
  :expand (bidi-directed-pairs-from position lchars paragraph-level))

(defruled bidi-directed-pairs-from-when-one-level
  (implies (and (bidi-leveled-chars-one-level-p lchars)
                (consp lchars))
           (equal (bidi-directed-pairs-from 0 lchars paragraph-level)
                  (b* ((level (bidi-leveled-char->level (car lchars)))
                       (sos (bidi-level-direction
                             (max level (nfix paragraph-level)))))
                    (directed-bracket-pairs-at
                     (bidi-sequence-directed-pairs
                      (bidi-leveled-char-list-classes lchars)
                      (bidi-leveled-char-list-brackets lchars)
                      sos
                      level)
                     (position-range 0 (len lchars))))))
  :expand (bidi-directed-pairs-from 0 lchars paragraph-level)
  :enable (bidi-sequence-directed-pairs-at
           bidi-sequence-start-p-when-one-level
           bidi-sequence-from-when-one-level
           bidi-leveled-chars-at-of-position-range-of-all
           level-of-bidi-leveled-char-at-when-one-level
           consp-of-position-range-of-0
           car-of-position-range-of-0
           max
           len))

(define bidi-directed-pairs ((lchars bidi-leveled-char-listp)
                             (paragraph-level natp))
  :returns (dpairs directed-bracket-pair-listp)
  :short "The bracket pairs of the isolating run sequences of a paragraph,
          each with the direction that rule N0 gives it,
          without a search for the sequences
          when the characters are all at one level."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee bidi-directed-pairs-from),
     which finds the sequences by positions in the list,
     in a time that grows with the square of the length of the paragraph.
     The two give the same pairs:
     this is the theorem
     @('bidi-directed-pairs-is-bidi-directed-pairs-from').")
   (xdoc::p
    "When the characters that are left after rule X9
     all have the same explicit level,
     they are one isolating run sequence
     (see @(see bidi-resolve-sequences-from-when-one-level)),
     and the pairs are those of that sequence
     (theorem @('bidi-directed-pairs-from-when-one-level')).
     When the characters have more than one level,
     this function calls @(tsee bidi-directed-pairs-from).")
   (xdoc::p
    "This function is this library's own."))
  (b* (((unless (and (consp lchars)
                     (bidi-leveled-chars-one-level-p lchars)))
        (bidi-directed-pairs-from 0 lchars paragraph-level))
       (level (bidi-leveled-char->level (car lchars)))
       (sos (bidi-level-direction (max level (lnfix paragraph-level)))))
    (directed-bracket-pairs-at
     (bidi-sequence-directed-pairs (bidi-leveled-char-list-classes lchars)
                                   (bidi-leveled-char-list-brackets lchars)
                                   sos
                                   level)
     (position-range 0 (len lchars))))
  :hooks (:fix)

  ///

  (defrule bidi-directed-pairs-is-bidi-directed-pairs-from
    (equal (bidi-directed-pairs lchars paragraph-level)
           (bidi-directed-pairs-from 0 lchars paragraph-level))
    :enable bidi-directed-pairs-from-when-one-level))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-paragraph-directed-pairs ((chars bidi-char-listp)
                                       (paragraph-level natp))
  :returns (dpairs directed-bracket-pair-listp)
  :short "The bracket pairs of a paragraph,
          each with the direction that rule N0 gives it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-paragraph-levels),
     and the steps are those of that function up to rule N0:
     the explicit levels (rules X1 to X8),
     the removal of some characters (rule X9),
     and, in each isolating run sequence,
     rules W1 to W7 and rule N0.
     Each pair is given by the positions of its two brackets
     in the paragraph, the removed characters counted.
     The pairs of a sequence are in the order
     of their opening brackets,
     and the sequences in the order of their first characters.")
   (xdoc::p
    "This function is this library's own."))
  (b* ((originals (bidi-char-list-classes chars))
       ((mv explicit-levels classes)
        (bidi-explicit-levels originals paragraph-level))
       (lchars (bidi-remove-by-x9
                (bidi-leveled-chars chars explicit-levels classes))))
    (directed-bracket-pairs-at
     (mbe :logic (bidi-directed-pairs-from 0 lchars paragraph-level)
          :exec (bidi-directed-pairs lchars paragraph-level))
     (bidi-kept-positions originals 0)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-sequence-bracket-overflow-at-p ((positions nat-listp)
                                             (lchars bidi-leveled-char-listp)
                                             (paragraph-level natp))
  :returns (yes/no booleanp)
  :short "Check if the search for the bracket pairs
          of the isolating run sequence at a list of positions gives up."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of
     @(tsee bidi-sequence-directed-pairs-at),
     and the classes are those of the sequence after rules W1 to W7,
     as in that function.
     See @(tsee bidi-bracket-pairs-overflow-p):
     when the search gives up, the sequence has no bracket pair
     [UAX #9, BD16].")
   (xdoc::p
    "This function is this library's own."))
  (b* (((when (endp positions)) nil)
       (first (lnfix (car positions)))
       (sequence (bidi-leveled-chars-at positions lchars))
       ((bidi-leveled-char first-char) (bidi-leveled-char-at first lchars))
       (before (if (equal first 0)
                   (lnfix paragraph-level)
                 (bidi-level-at (- first 1) lchars paragraph-level)))
       (sos (bidi-level-direction (max first-char.level before))))
    (bidi-bracket-pairs-overflow-p
     (bidi-resolve-weak-types (bidi-leveled-char-list-classes sequence) sos)
     (bidi-leveled-char-list-brackets sequence)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-bracket-overflow-from-p ((position natp)
                                      (lchars bidi-leveled-char-listp)
                                      (paragraph-level natp))
  :returns (yes/no booleanp)
  :short "Check if the search for the bracket pairs gives up
          in an isolating run sequence
          that starts at a position or after it."
  :long
  (xdoc::topstring
   (xdoc::p
    "This goes through the sequences
     as @(tsee bidi-directed-pairs-from) does.
     This function is this library's own."))
  (b* ((position (lnfix position))
       ((unless (< position (len lchars))) nil))
    (or (and (bidi-sequence-start-p position lchars)
             (bidi-sequence-bracket-overflow-at-p
              (bidi-sequence-from position lchars)
              lchars
              paragraph-level))
        (bidi-bracket-overflow-from-p (+ 1 position)
                                      lchars
                                      paragraph-level)))
  :measure (nfix (- (len lchars) (nfix position)))
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel bidi-bracket-overflow-from-p-when-one-level-and-not-first
  (implies (and (bidi-leveled-chars-one-level-p lchars)
                (equal n (len lchars))
                (natp position)
                (< 0 position))
           (not (bidi-bracket-overflow-from-p position
                                              lchars
                                              paragraph-level)))
  :induct (up-to-induction position n)
  :enable (up-to-induction
           bidi-sequence-start-p-when-one-level
           nfix
           natp)
  :expand (bidi-bracket-overflow-from-p position lchars paragraph-level))

(defruled bidi-bracket-overflow-from-p-when-one-level
  (implies (and (bidi-leveled-chars-one-level-p lchars)
                (consp lchars))
           (equal (bidi-bracket-overflow-from-p 0 lchars paragraph-level)
                  (b* ((level (bidi-leveled-char->level (car lchars)))
                       (sos (bidi-level-direction
                             (max level (nfix paragraph-level)))))
                    (bidi-bracket-pairs-overflow-p
                     (bidi-resolve-weak-types
                      (bidi-leveled-char-list-classes lchars)
                      sos)
                     (bidi-leveled-char-list-brackets lchars)))))
  :expand (bidi-bracket-overflow-from-p 0 lchars paragraph-level)
  :enable (bidi-sequence-bracket-overflow-at-p
           bidi-sequence-start-p-when-one-level
           bidi-sequence-from-when-one-level
           bidi-leveled-chars-at-of-position-range-of-all
           level-of-bidi-leveled-char-at-when-one-level
           consp-of-position-range-of-0
           car-of-position-range-of-0
           max
           len))

(define bidi-bracket-overflow-p ((lchars bidi-leveled-char-listp)
                                 (paragraph-level natp))
  :returns (yes/no booleanp)
  :short "Check if the search for the bracket pairs gives up
          in an isolating run sequence of a paragraph,
          without a search for the sequences
          when the characters are all at one level."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee bidi-bracket-overflow-from-p),
     as @(tsee bidi-directed-pairs) is
     in place of @(tsee bidi-directed-pairs-from).
     The two give the same result:
     this is the theorem
     @('bidi-bracket-overflow-p-is-bidi-bracket-overflow-from-p').
     This function is this library's own."))
  (b* (((unless (and (consp lchars)
                     (bidi-leveled-chars-one-level-p lchars)))
        (bidi-bracket-overflow-from-p 0 lchars paragraph-level))
       (level (bidi-leveled-char->level (car lchars)))
       (sos (bidi-level-direction (max level (lnfix paragraph-level)))))
    (bidi-bracket-pairs-overflow-p
     (bidi-resolve-weak-types (bidi-leveled-char-list-classes lchars) sos)
     (bidi-leveled-char-list-brackets lchars)))
  :hooks (:fix)

  ///

  (defrule bidi-bracket-overflow-p-is-bidi-bracket-overflow-from-p
    (equal (bidi-bracket-overflow-p lchars paragraph-level)
           (bidi-bracket-overflow-from-p 0 lchars paragraph-level))
    :enable bidi-bracket-overflow-from-p-when-one-level))

;;;;;;;;;;;;;;;;;;;;

(define bidi-paragraph-bracket-overflow-p ((chars bidi-char-listp)
                                           (paragraph-level natp))
  :returns (yes/no booleanp)
  :short "Check if the search for the bracket pairs gives up
          in an isolating run sequence of a paragraph."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments and the steps are those of
     @(tsee bidi-paragraph-directed-pairs).
     In a sequence in which the search gives up,
     that function finds no pair, as the algorithm does:
     this function tells that case from that of a sequence
     that has no pair.
     It gives up at an opening bracket
     that comes while 63 opening brackets of the sequence
     wait for their closing brackets [UAX #9, BD16].")
   (xdoc::p
    "This function is this library's own."))
  (b* ((originals (bidi-char-list-classes chars))
       ((mv explicit-levels classes)
        (bidi-explicit-levels originals paragraph-level))
       (lchars (bidi-remove-by-x9
                (bidi-leveled-chars chars explicit-levels classes))))
    (mbe :logic (bidi-bracket-overflow-from-p 0 lchars paragraph-level)
         :exec (bidi-bracket-overflow-p lchars paragraph-level)))
  :hooks (:fix))
