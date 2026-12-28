; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-plain-text")
(include-book "bidi-bracket-pair-directions")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ plain-text-bracket-check
  :parents (source-code-plain-text)
  :short "The check of the bracket pairs of a line of source code
          that is displayed as plain text,
          of Unicode Source Code Handling."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conversion of source code to plain text
     (see @(see source-code-plain-text))
     puts marks between the atoms of a line.
     [UTS #55, Section 5.2.1] is about a case that the marks do not cover.
     Rule N0 of the Unicode Bidirectional Algorithm [UAX #9]
     pairs an opening bracket with the closing bracket that matches it,
     and gives the two the same direction.
     When a string literal has an opening bracket without its closing one
     in text from right to left,
     and the delimiter that ends the literal has a closing bracket,
     the rule pairs the two brackets,
     and the closing bracket of the delimiter is displayed
     among the text of the literal.
     If the computer language does not let a mark be put
     before the delimiter, the conversion emits no error for the line.")
   (xdoc::p
    "The section says that an implementation may signal an error
     for such a line, and how:
     apply the algorithm to each line after the conversion,
     and check that the two brackets of every bracket pair
     that rule N0 sets to @('R') are in the same atom.
     @(tsee plain-text-bracket-warning-p) is that check for one line.
     The bracket pairs and their directions are those of
     @(tsee bidi-paragraph-directed-pairs),
     for the line as a paragraph from left to right.")
   (xdoc::p
    "Nothing is proved here about the check.
     The tests of the library have the example of the section,
     for which the check fails.
     They also have a line that the conversion leaves displayed
     in another order because of a bracket pair,
     and for which the check passes:
     a call whose argument is a string literal
     with a closing parenthesis between two letters
     written from right to left.
     Rule N0 pairs that parenthesis with the one that opens
     the arguments, and sets the two to @('L').
     The book @('tools/plain-text-conversion-check')
     has a check, run by hand, that counts such lines
     among the lines of two small atoms with brackets:
     the @('README.md') file of the library has its results.
     A check that reports all of them, and other lines with them,
     is @(tsee plain-text-bracket-error-p),
     of the conversion with the changes of this library
     (see @(see corrected-plain-text-conversion))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define positions-in-one-atom-p ((first natp)
                                 (second natp)
                                 (atoms conversion-atom-listp))
  :returns (yes/no booleanp)
  :short "Check if two positions of a line are in the same atom."
  :long
  (xdoc::topstring
   (xdoc::p
    "A position is the number of the code points of the line before it.
     The result is @('nil') if one of the two positions
     is not in the line.
     This function is this library's own."))
  (b* (((when (endp atoms)) nil)
       (first (lnfix first))
       (second (lnfix second))
       (n (len (source-atom->code-points
                (conversion-atom->atom (car atoms)))))
       ((when (< first n)) (< second n))
       ((when (< second n)) nil))
    (positions-in-one-atom-p (- first n) (- second n) (cdr atoms)))
  :measure (acl2-count atoms)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define directed-pairs-across-atoms ((dpairs directed-bracket-pair-listp)
                                    (atoms conversion-atom-listp))
  :returns (across directed-bracket-pair-listp)
  :short "The bracket pairs of a list
          that do not have their two brackets in the same atom of a line."
  :long
  (xdoc::topstring
   (xdoc::p
    "The pairs are given by the positions of their brackets in the line
     (see @(tsee positions-in-one-atom-p)).
     This function is this library's own."))
  (b* (((when (endp dpairs)) nil)
       ((directed-bracket-pair dpair) (car dpairs))
       (rest (directed-pairs-across-atoms (cdr dpairs) atoms)))
    (if (positions-in-one-atom-p dpair.open dpair.close atoms)
        rest
      (cons (directed-bracket-pair-fix dpair) rest)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define directed-pairs-with-direction-p ((dpairs
                                          directed-bracket-pair-listp)
                                         (direction bidi-class-p))
  :returns (yes/no booleanp)
  :short "Check if a bracket pair of a list has a given direction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is this library's own."))
  (b* (((when (endp dpairs)) nil)
       ((directed-bracket-pair dpair) (car dpairs)))
    (or (equal dpair.direction (bidi-class-fix direction))
        (directed-pairs-with-direction-p (cdr dpairs) direction)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define plain-text-directed-bracket-pairs ((atoms conversion-atom-listp)
                                           (ver versionp))
  :returns (dpairs directed-bracket-pair-listp)
  :short "The bracket pairs of a line of source code
          displayed as plain text,
          each with the direction that rule N0 gives it,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The line is the text of its atoms
     (see @(tsee conversion-atom-list-code-points)),
     as one paragraph from left to right
     [UTS #55, Section 5.2].
     Each pair is given by the positions of its two brackets in the line
     (see @(tsee bidi-paragraph-directed-pairs)).
     This function is this library's own."))
  (b* ((chars (code-points-to-bidi-chars
               (conversion-atom-list-code-points atoms)
               ver))
       (paragraph-level (bidi-paragraph-embedding-level
                         chars
                         (paragraph-direction-left-to-right))))
    (bidi-paragraph-directed-pairs chars paragraph-level))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define plain-text-bracket-warning-p ((atoms conversion-atom-listp)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a bracket pair that rule N0 sets to @('R'),
          in a line of source code displayed as plain text,
          has its two brackets in two atoms,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the check of [UTS #55, Section 5.2.1],
     which is for a line after its conversion to plain text
     (see @(tsee plain-text-conversion-of-atoms)).
     The function takes any line.
     The specification gives the check in words
     and names no function for it."))
  (directed-pairs-with-direction-p
   (directed-pairs-across-atoms
    (plain-text-directed-bracket-pairs atoms ver)
    atoms)
   (bidi-class-right-to-left))
  :hooks (:fix))
