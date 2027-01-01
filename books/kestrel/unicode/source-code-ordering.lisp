; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-display")
(include-book "line-boundaries")
(include-book "right-to-left-free")

(local (include-book "bidi-left-to-right"))
(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ source-code-ordering
  :parents (unicode)
  :short "The order in which source code is displayed,
          of Unicode Source Code Handling:
          atoms, the basic ordering,
          and its equivalent insertion of isolates."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Bidirectional Algorithm [UAX #9]
     (see @(see bidirectional-algorithm))
     orders a line of text for display
     without knowing what the text is.
     On a line of source code that has characters
     written from right to left,
     it can display the parts of the line in an order
     that is not the order of the program:
     a string literal cut in two, two arguments exchanged.
     [UTS #55, Section 4.1] says how an editor should order
     a line of source code instead.
     This book has the definitions of that section
     for one line of code.")
   (xdoc::p
    "A line is cut into <i>atoms</i> [UTS #55, Section 4.1.1],
     the pieces whose order is fixed
     by the syntax of the computer language of the code:
     an identifier, a number, an operator, a run of white space,
     the delimiters of a comment or of a string literal,
     the text of a comment or of a string literal
     between its delimiters.
     How a text is cut into atoms depends on the computer language,
     and the library does not do it:
     here a line is a list of atoms (see @(tsee source-atom)),
     each with its code points and its kind
     (see @(tsee source-atom-kind)).")
   (xdoc::p
    "In the <i>basic ordering</i> [UTS #55, Section 4.1.2],
     the atoms of a line are displayed one after the other,
     all from left to right or all from right to left
     (see @(tsee atom-order)),
     and each atom is displayed by the Unicode Bidirectional Algorithm
     as a paragraph of its own,
     whose direction depends on the kind of the atom
     (see @(tsee source-atom-direction)).
     @(tsee basic-ordering-display) is the line as it is displayed,
     and @(tsee basic-ordering-order) is the order of its characters.
     The basic ordering is for the computer languages
     that are not markup or patterns,
     and it takes each atom as plain text.
     The nested languages [UTS #55, Section 4.1.3]
     and the literal text with interspersed syntax
     [UTS #55, Section 4.1.4] are in the book
     @('source-code-nested-ordering')
     (see @(see source-code-nested-ordering)).")
   (xdoc::p
    "[UTS #55, Section 4.1.2.1] gives a second description
     of the basic ordering,
     the <i>equivalent isolate insertion</i>:
     an isolate initiator is put before each atom
     and the characters that end the isolate after it,
     the whole line is put in one more isolate,
     and the Unicode Bidirectional Algorithm displays the result,
     the line being one paragraph.
     @(tsee basic-ordering-with-isolates) is the line
     with the isolates inserted,
     and @(tsee basic-ordering-with-isolates-order)
     is the order in which the algorithm displays
     the characters of the line then.
     The specification says that the two descriptions
     give the same order.
     They do for its examples
     (see @(see basic-ordering-examples)),
     and they do not for every line
     (see @(see basic-ordering-with-isolates-differences)).
     They do for every line that meets the three conditions of a theorem
     of the book @('source-code-ordering-theorem')
     (see @(see isolate-insertion-theorem)).")
   (xdoc::p
    "The isolate initiators are
     U+2066 LEFT-TO-RIGHT ISOLATE (@('LRI')),
     U+2067 RIGHT-TO-LEFT ISOLATE (@('RLI'))
     and U+2068 FIRST STRONG ISOLATE (@('FSI')),
     and U+2069 POP DIRECTIONAL ISOLATE (@('PDI')) ends an isolate
     [UAX #9, Section 2]."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum source-atom-kind
  :short "Fixtype of the kinds of atoms of source code
          [UTS #55, Section 4.1.1]."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li "A whitespace atom: a run of white space between tokens,
               with the ignorable format controls next to it,
               or ignorable format controls alone.")
    (xdoc::li "A comment content atom: a part of a comment
               that is not one of its delimiters.")
    (xdoc::li "A numeric atom: a numeric literal written with
               the digits 0 to 9 and letters of the Basic Latin block,
               as a whole.")
    (xdoc::li "Any other atom: an identifier, a keyword, an operator,
               a delimiter, the text of a string literal on one line."))
   (xdoc::p
    "The specification names the first three kinds,
     which it treats in ways of their own.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     such as @('(source-atom-kind-numeric)').
     The recognizer of the type is @('source-atom-kind-p'),
     its fixer is @('source-atom-kind-fix'),
     and its equivalence is @('source-atom-kind-equiv').
     The function @('source-atom-kind-kind')
     returns the keyword of a value, such as @(':numeric'),
     and the macro @('source-atom-kind-case')
     distinguishes the values by their keywords."))
  (:whitespace ())
  (:comment-content ())
  (:numeric ())
  (:other ())
  :pred source-atom-kind-p)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod source-atom
  :short "Fixtype of atoms of source code:
          the code points of an atom, and its kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "An atom is a piece of a line of source code
     that is not split on display [UTS #55, Section 4.1.1].
     The boundaries of the tokens of the computer language
     and the ends of the lines are boundaries of atoms,
     and a token can be several atoms:
     a comment or a string literal has an atom for each delimiter
     and one for its text on each line.
     See @(tsee source-atom-kind) for the kinds."))
  ((code-points code-point-list)
   (kind source-atom-kind))
  :pred source-atom-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist source-atom-list
  :short "Fixtype of lists of atoms of source code."
  :long
  (xdoc::topstring
   (xdoc::p
    "The atoms of one line of source code, in the order of the text,
     are such a list."))
  :elt-type source-atom
  :true-listp t
  :elementp-of-nil nil
  :pred source-atom-listp)

;;;;;;;;;;;;;;;;;;;;

(define source-atom-list-code-points ((atoms source-atom-listp))
  :returns (cps code-point-listp)
  :short "The code points of a list of atoms:
          the text of the line that the atoms make."
  (if (endp atoms)
      nil
    (append (source-atom->code-points (car atoms))
            (source-atom-list-code-points (cdr atoms))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum atom-order
  :short "Fixtype of the orders in which
          the atoms of a line are displayed."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the basic ordering, the atoms of every line of a document
     are displayed from left to right, or from right to left
     [UTS #55, Section 4.1.2].
     The specification calls this the atom order,
     and also the atom direction;
     it leaves to the editor how the order is chosen."))
  (:left-to-right ())
  (:right-to-left ())
  :pred atom-order-p)

;;;;;;;;;;;;;;;;;;;;

(define atom-order-direction ((order atom-order-p))
  :returns (direction paragraph-direction-p)
  :short "The direction of a paragraph that goes with an atom order."
  (atom-order-case order
                   :left-to-right (paragraph-direction-left-to-right)
                   :right-to-left (paragraph-direction-right-to-left))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-atom-direction ((atom source-atom-p) (order atom-order-p))
  :returns (direction paragraph-direction-p)
  :short "The direction of the paragraph as which an atom is displayed
          in the basic ordering."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each atom is displayed by the Unicode Bidirectional Algorithm,
     with the direction of its paragraph given
     [UTS #55, Section 4.1.2]:")
   (xdoc::ul
    (xdoc::li "a numeric atom is a paragraph from left to right,
               whatever the atom order;")
    (xdoc::li "a comment content atom takes the direction
               of its first character with a strong direction
               [UAX #9, rules P2 and P3];")
    (xdoc::li "any other atom takes the direction of the atom order."))
   (xdoc::p
    "The specification allows an editor to let its users
     choose the direction of the text of string literals;
     here that text has the direction of the atom order."))
  (b* ((kind (source-atom->kind atom)))
    (source-atom-kind-case
     kind
     :numeric (paragraph-direction-left-to-right)
     :comment-content (paragraph-direction-first-strong)
     :otherwise (atom-order-direction order)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define source-atom-display ((atom source-atom-p)
                             (order atom-order-p)
                             (ver versionp))
  :returns (displayed code-point-listp)
  :short "An atom as it is displayed in the basic ordering,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee bidi-display) of the code points of the atom,
     with the direction of @(tsee source-atom-direction):
     the code points from left to right,
     with every character kept.")
   (xdoc::p
    "The atom is taken as a paragraph and as a line of its own:
     rule L1 of the algorithm,
     which puts at the level of the paragraph
     the white space at the end of a line,
     applies at the end of the atom.
     [UTS #55, Section 4.1.2] gives the direction
     of the paragraph of each atom,
     and does not say where rule L1 applies.")
   (xdoc::p
    "The function that is executed does not run the algorithm
     on an atom that has no right-to-left character
     (see @(tsee right-to-left-free-p))
     when the direction is not from right to left:
     it returns the code points of the atom as they are,
     after one pass over them.
     The theorem @('bidi-display-when-right-to-left-free-p')
     says that this is the display of the atom.
     A long run of spaces is such an atom."))
  (mbe :logic (bidi-display (source-atom->code-points atom)
                            (source-atom-direction atom order)
                            ver)
       :exec (b* ((cps (source-atom->code-points atom))
                  (direction (source-atom-direction atom order)))
               (if (and (not (equal (paragraph-direction-kind direction)
                                    :right-to-left))
                        (right-to-left-free-p cps ver))
                   cps
                 (bidi-display cps direction ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-display ((atoms source-atom-listp)
                                (order atom-order-p)
                                (ver versionp))
  :returns (displayed code-point-listp)
  :short "A line of source code as it is displayed in the basic ordering,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the list of the atoms of the line.
     The result is the list of the code points of the line
     from left to right:
     each atom as it is displayed (see @(tsee source-atom-display)),
     the atoms one after the other from left to right
     or from right to left, as the atom order says
     [UTS #55, Section 4.1.2]."))
  (b* (((when (endp atoms)) nil)
       (order (atom-order-fix order))
       (first (source-atom-display (car atoms) order ver))
       (rest (basic-ordering-display (cdr atoms) order ver)))
    (atom-order-case order
                     :left-to-right (append first rest)
                     :right-to-left (append rest first)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-levels ((atoms source-atom-listp)
                               (order atom-order-p)
                               (ver versionp))
  :returns (levels bidi-level-option-listp)
  :short "The levels of the characters of a line of source code
          in the basic ordering, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has, for each code point of the line,
     the level that the Unicode Bidirectional Algorithm gives it
     in its atom (see @(tsee bidi-levels)),
     or @('nil') if rule X9 removes it.
     A character at an odd level is displayed from right to left,
     and as its mirror image if it has one [UAX #9, rule L4]."))
  (if (endp atoms)
      nil
    (append (bidi-levels (source-atom->code-points (car atoms))
                         (source-atom-direction (car atoms) order)
                         ver)
            (basic-ordering-levels (cdr atoms) order ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-order-from ((atoms source-atom-listp)
                                   (order atom-order-p)
                                   (position natp)
                                   (ver versionp))
  :returns (positions nat-listp)
  :short "The order of display of the characters
          of the atoms of a line from some atom on, in the basic ordering."
  :long
  (xdoc::topstring
   (xdoc::p
    "The third argument is the number of characters of the line
     before the first atom of the list.
     See @(tsee basic-ordering-order)."))
  (b* (((when (endp atoms)) nil)
       (order (atom-order-fix order))
       (cps (source-atom->code-points (car atoms)))
       (position (lnfix position))
       (first (nat-list-add
               (bidi-display-order cps
                                   (source-atom-direction (car atoms) order)
                                   ver)
               position))
       (rest (basic-ordering-order-from (cdr atoms)
                                        order
                                        (+ position (len cps))
                                        ver)))
    (atom-order-case order
                     :left-to-right (append first rest)
                     :right-to-left (append rest first)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-order ((atoms source-atom-listp)
                              (order atom-order-p)
                              (ver versionp))
  :returns (positions nat-listp)
  :short "The order in which the characters of a line of source code
          are displayed in the basic ordering, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is a list of positions in the text of the line
     (see @(tsee source-atom-list-code-points)),
     where the position of a character is
     the number of characters before it:
     the characters from left to right.
     The characters of each atom are in the order
     that the Unicode Bidirectional Algorithm gives them in the atom
     (see @(tsee bidi-display-order)),
     and the atoms follow the atom order.
     The characters that rule X9 of the algorithm removes
     are not in the result:
     the algorithm does not say where they are displayed."))
  (basic-ordering-order-from atoms order 0 ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define unmatched-isolate-initiators ((cps code-point-listp)
                                      (open natp)
                                      (ver versionp))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  :short "The number of isolate initiators of a list of code points
          that have no matching @('PDI') in the list,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the number of isolate initiators
     found so far that can still be matched: 0 at first.
     It goes up at each isolate initiator,
     that is, at each character whose bidirectional class is
     @('LRI'), @('RLI') or @('FSI'),
     and down at each @('PDI') if it is not zero:
     a @('PDI') met when it is zero matches no isolate initiator
     [UAX #9, BD9].")
   (xdoc::p
    "The matching @('PDI') of an isolate initiator
     is looked for up to the end of the paragraph [UAX #9, BD9].
     So at a paragraph separator, a character of the class @('B'),
     the isolate initiators that are not matched yet
     stay without a matching @('PDI'),
     and the count starts again at zero for what follows."))
  (b* (((when (endp cps)) (lnfix open))
       (open (lnfix open))
       (class (code-point-bidi-class (car cps) ver)))
    (cond ((bidi-class-isolate-initiator-p class)
           (unmatched-isolate-initiators (cdr cps) (+ 1 open) ver))
          ((equal (bidi-class-kind class) :pop-directional-isolate)
           (unmatched-isolate-initiators (cdr cps)
                                         (if (> open 0) (- open 1) 0)
                                         ver))
          ((equal (bidi-class-kind class) :paragraph-separator)
           (+ open (unmatched-isolate-initiators (cdr cps) 0 ver)))
          (t (unmatched-isolate-initiators (cdr cps) open ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define atom-order-isolate ((order atom-order-p))
  :returns (cp code-point-p)
  :short "The isolate initiator that goes with an atom order."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is U+2066 LEFT-TO-RIGHT ISOLATE
     for the order from left to right,
     and U+2067 RIGHT-TO-LEFT ISOLATE
     for the order from right to left.
     [UTS #55, Section 4.1.2.1] calls it @('Atom_Isolate')."))
  (atom-order-case order
                   :left-to-right #x2066
                   :right-to-left #x2067)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-atom-isolate ((atom source-atom-p) (order atom-order-p))
  :returns (cp code-point-p)
  :short "The isolate initiator that the equivalent isolate insertion
          puts before an atom."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is U+2068 FIRST STRONG ISOLATE for a comment content atom,
     U+2066 LEFT-TO-RIGHT ISOLATE for a numeric atom,
     and the isolate initiator of the atom order for any other atom
     (see @(tsee atom-order-isolate))
     [UTS #55, Section 4.1.2.1].
     So the isolate has the direction that the atom has
     in the basic ordering (see @(tsee source-atom-direction))."))
  (b* ((kind (source-atom->kind atom)))
    (source-atom-kind-case
     kind
     :comment-content #x2068
     :numeric #x2066
     :otherwise (atom-order-isolate order)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-atom-with-isolates ((atom source-atom-p)
                                   (order atom-order-p)
                                   (ver versionp))
  :returns (cps code-point-listp)
  :short "An atom with the characters that the equivalent isolate insertion
          puts around it, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "An isolate initiator is put before the atom
     (see @(tsee source-atom-isolate)).
     After the atom come as many U+2069 POP DIRECTIONAL ISOLATE
     as the atom has isolate initiators without a matching @('PDI')
     (see @(tsee unmatched-isolate-initiators)),
     which end the isolates that the atom leaves open,
     and one more, which ends the isolate of the atom
     [UTS #55, Section 4.1.2.1].
     The version of Unicode is that of the bidirectional classes
     by which the isolate initiators are counted."))
  (b* ((cps (source-atom->code-points atom)))
    (cons (source-atom-isolate atom order)
          (append cps
                  (repeat (+ 1 (unmatched-isolate-initiators cps 0 ver))
                          #x2069))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-atom-list-with-isolates ((atoms source-atom-listp)
                                        (order atom-order-p)
                                        (ver versionp))
  :returns (cps code-point-listp)
  :short "The atoms of a list, one after the other, each with the characters
          that the equivalent isolate insertion puts around it,
          in a version of Unicode."
  (if (endp atoms)
      nil
    (append (source-atom-with-isolates (car atoms) order ver)
            (source-atom-list-with-isolates (cdr atoms) order ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-with-isolates ((atoms source-atom-listp)
                                      (order atom-order-p)
                                      (ver versionp))
  :returns (cps code-point-listp)
  :short "A line of source code after the equivalent isolate insertion
          for the basic ordering, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the procedure of [UTS #55, Section 4.1.2.1] for one line,
     without its step for the atoms in a nested computer language
     (see @(tsee nested-text-with-isolates) for that step).
     Each atom gets an isolate initiator before it
     and the characters that end its isolates after it
     (see @(tsee source-atom-with-isolates)).
     Then the isolate initiator of the atom order
     (see @(tsee atom-order-isolate))
     is put at the start of the line,
     and a U+2069 POP DIRECTIONAL ISOLATE at its end.")
   (xdoc::p
    "The specification gives this as a description of the basic ordering,
     not as something to do to a document:
     the line that results, displayed as one paragraph
     by the Unicode Bidirectional Algorithm,
     is to show the characters of the line in the basic ordering.
     See @(tsee basic-ordering-with-isolates-order)."))
  (cons (atom-order-isolate order)
        (append (source-atom-list-with-isolates atoms order ver)
                (list #x2069)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist source-origin-list
  :short "Fixtype of lists that say, for each character of a line
          into which characters have been inserted,
          where it was in the line before."
  :long
  (xdoc::topstring
   (xdoc::p
    "An element is the position that the character had in the line,
     or @('nil') if the character has been inserted."))
  :elt-type acl2::maybe-nat
  :true-listp t
  :elementp-of-nil t
  :pred source-origin-listp)

;;;;;;;;;;;;;;;;;;;;

(define source-origins-from ((count natp) (position natp))
  :returns (origins source-origin-listp)
  :short "The origins of a number of characters that were one after the other
          in the line, from a position on."
  (b* ((count (lnfix count))
       (position (lnfix position))
       ((when (equal count 0)) nil))
    (cons position
          (source-origins-from (- count 1) (+ 1 position))))
  :measure (nfix count)
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix)

  ///

  (defret len-of-source-origins-from
    (equal (len origins)
           (nfix count))
    :hints (("Goal" :induct t :in-theory (enable len nfix fix)))))

;;;;;;;;;;;;;;;;;;;;

(define source-atom-with-isolates-origins ((atom source-atom-p)
                                           (position natp)
                                           (ver versionp))
  :returns (origins source-origin-listp)
  :short "The origins of the characters of
          @(tsee source-atom-with-isolates), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the number of characters of the line
     before the atom.
     The isolate initiator before the atom
     and the characters after it are inserted characters."))
  (b* ((cps (source-atom->code-points atom)))
    (cons nil
          (append (source-origins-from (len cps) position)
                  (repeat (+ 1 (unmatched-isolate-initiators cps 0 ver))
                          nil))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-atom-list-with-isolates-origins ((atoms source-atom-listp)
                                                (position natp)
                                                (ver versionp))
  :returns (origins source-origin-listp)
  :short "The origins of the characters of
          @(tsee source-atom-list-with-isolates), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the number of characters of the line
     before the first atom of the list."))
  (b* (((when (endp atoms)) nil)
       (position (lnfix position)))
    (append (source-atom-with-isolates-origins (car atoms) position ver)
            (source-atom-list-with-isolates-origins
             (cdr atoms)
             (+ position
                (len (source-atom->code-points (car atoms))))
             ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-with-isolates-origins ((atoms source-atom-listp)
                                              (ver versionp))
  :returns (origins source-origin-listp)
  :short "The origins of the characters of
          @(tsee basic-ordering-with-isolates), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has an element for each character of the line
     with the isolates inserted:
     the position of the character in the line (the list of atoms)
     if it is a character of the line,
     and @('nil') if it is one of the inserted characters."))
  (cons nil
        (append (source-atom-list-with-isolates-origins atoms 0 ver)
                (list nil)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel natp-of-maybe-natp-fix
  (implies x
           (natp (acl2::maybe-natp-fix x)))
  :enable (acl2::maybe-natp-fix natp nfix))

(define source-origins-of-positions ((positions nat-listp)
                                     (origins source-origin-listp))
  :returns (original-positions nat-listp)
  :short "The origins of the characters at a list of positions,
          in the order of the list, without the inserted characters."
  (b* (((when (endp positions)) nil)
       (origin? (acl2::maybe-natp-fix
                 (nth (lnfix (car positions))
                      (source-origin-list-fix origins))))
       (rest (source-origins-of-positions (cdr positions) origins)))
    (if origin?
        (cons origin? rest)
      rest))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-levels-of-originals ((levels bidi-level-option-listp)
                                    (origins source-origin-listp))
  :returns (original-levels bidi-level-option-listp)
  :short "The levels of the characters that were in the line,
          in the order of the line,
          from the levels of the characters of the line
          with the inserted characters."
  (b* (((when (or (endp levels)
                  (endp origins)))
        nil)
       (rest (source-levels-of-originals (cdr levels) (cdr origins))))
    (if (acl2::maybe-natp-fix (car origins))
        (cons (acl2::maybe-natp-fix (car levels)) rest)
      rest))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-with-isolates-order ((atoms source-atom-listp)
                                            (order atom-order-p)
                                            (direction paragraph-direction-p)
                                            (ver versionp))
  :returns (positions nat-listp)
  :short "The order in which the characters of a line of source code
          are displayed when the Unicode Bidirectional Algorithm displays
          the line with the isolates inserted, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The line with the isolates inserted
     (see @(tsee basic-ordering-with-isolates))
     is displayed by the algorithm (see @(tsee bidi-display-order)),
     for which it is one paragraph
     if no atom has a paragraph separator.
     The result is the list of the positions, in the line without them,
     of the characters of the line from left to right:
     the inserted characters are left out,
     and so are the characters that rule X9 of the algorithm removes.
     It is to be compared with @(tsee basic-ordering-order).")
   (xdoc::p
    "The third argument says how the direction of the paragraph is found.
     [UTS #55, Section 4.1.2.1] has the line displayed
     by the algorithm as it is,
     which finds the direction from the first strong character
     that is not inside an isolate [UAX #9, rules P2 and P3].
     When each inserted isolate ends where the procedure ends it,
     there is no such character,
     and the paragraph is from left to right."))
  (source-origins-of-positions
   (bidi-display-order (basic-ordering-with-isolates atoms order ver)
                       direction
                       ver)
   (basic-ordering-with-isolates-origins atoms ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-with-isolates-levels ((atoms source-atom-listp)
                                             (order atom-order-p)
                                             (direction paragraph-direction-p)
                                             (ver versionp))
  :returns (levels bidi-level-option-listp)
  :short "The levels of the characters of a line of source code
          when the Unicode Bidirectional Algorithm displays
          the line with the isolates inserted, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has an element for each character of the line
     without the inserted characters.
     It is to be compared with @(tsee basic-ordering-levels):
     a level is higher here, since the character is inside two isolates,
     and it matters whether it is even or odd."))
  (source-levels-of-originals
   (bidi-levels (basic-ordering-with-isolates atoms order ver)
                direction
                ver)
   (basic-ordering-with-isolates-origins atoms ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define source-levels-same-directions-p ((levels1 bidi-level-option-listp)
                                         (levels2 bidi-level-option-listp))
  :returns (yes/no booleanp)
  :short "Check that two lists of levels have the same length
          and give the same direction to each character."
  :long
  (xdoc::topstring
   (xdoc::p
    "An even level is a left-to-right level
     and an odd level is a right-to-left level [UAX #9, BD2 and BD3].
     A character with a mirrored glyph is displayed with that glyph
     when its level is odd [UAX #9, rule L4].
     The levels at each position of the two lists must be
     both even or both odd, or both absent:
     a character that rule X9 removes has no level.
     This is how the levels of @(tsee basic-ordering-levels)
     and those of @(tsee basic-ordering-with-isolates-levels)
     are compared."))
  (cond ((endp levels1) (endp levels2))
        ((endp levels2) nil)
        (t (b* ((level1 (acl2::maybe-natp-fix (car levels1)))
                (level2 (acl2::maybe-natp-fix (car levels2))))
             (and (if level1
                      (and level2
                           (equal (evenp level1) (evenp level2)))
                    (not level2))
                  (source-levels-same-directions-p (cdr levels1)
                                                   (cdr levels2))))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv source-levels-same-directions-p
    :hints (("Goal"
             :induct (source-levels-same-directions-p levels1 levels2)
             :expand ((:free (levels2)
                       (source-levels-same-directions-p
                        (bidi-level-option-list-fix levels1)
                        levels2))
                      (:free (levels1)
                       (source-levels-same-directions-p
                        levels1
                        (bidi-level-option-list-fix levels2))))
             :in-theory (enable source-levels-same-directions-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-first-example-atoms ()
  :returns (atoms source-atom-listp)
  :short "The thirteen atoms of the line of code
          that [UTS #55, Section 4.1.1] gives as an example."
  :long
  (xdoc::topstring
   (xdoc::p
    "The line is @('if x + N == 1 {'),
     where @('N') stands for an identifier of two Hebrew letters,
     U+05EA and U+05D5,
     and where a U+200E LEFT-TO-RIGHT MARK comes right after the identifier.
     The mark is an ignorable format control:
     it is in one whitespace atom with the space after it.
     The digit is a numeric atom."))
  (b* ((other (source-atom-kind-other))
       (white (source-atom-kind-whitespace))
       (numeric (source-atom-kind-numeric)))
    (list (source-atom '(#x0069 #x0066) other) ; if
          (source-atom '(#x0020) white)
          (source-atom '(#x0078) other) ; x
          (source-atom '(#x0020) white)
          (source-atom '(#x002B) other) ; +
          (source-atom '(#x0020) white)
          (source-atom '(#x05EA #x05D5) other)
          (source-atom '(#x200E #x0020) white)
          (source-atom '(#x003D #x003D) other) ; ==
          (source-atom '(#x0020) white)
          (source-atom '(#x0031) numeric) ; 1
          (source-atom '(#x0020) white)
          (source-atom '(#x007B) other)))) ; {

;;;;;;;;;;;;;;;;;;;;

(define basic-ordering-second-example-atoms ()
  :returns (atoms source-atom-listp)
  :short "The atoms of the line of code
          that [UTS #55, Section 4.1.2] displays in the basic ordering."
  :long
  (xdoc::topstring
   (xdoc::p
    "The line is @('return F(lambda A: A ** 2, B=0, C=1)'),
     where @('F') stands for an identifier of seven Hebrew letters
     and @('A'), @('B') and @('C') for identifiers of one Hebrew letter each:
     U+05D0, U+05DE and U+05DC.
     It has twenty-five atoms, the ones that the specification
     marks in its display of the line;
     the three digits are numeric atoms."))
  (b* ((other (source-atom-kind-other))
       (white (source-atom-kind-whitespace))
       (numeric (source-atom-kind-numeric)))
    (list (source-atom '(#x0072 #x0065 #x0074 #x0075 #x0072 #x006E)
                       other) ; return
          (source-atom '(#x0020) white)
          (source-atom '(#x05D0 #x05D9 #x05E0 #x05D8 #x05D2 #x05E8 #x05DC)
                       other)
          (source-atom '(#x0028) other) ; (
          (source-atom '(#x006C #x0061 #x006D #x0062 #x0064 #x0061)
                       other) ; lambda
          (source-atom '(#x0020) white)
          (source-atom '(#x05D0) other)
          (source-atom '(#x003A) other) ; :
          (source-atom '(#x0020) white)
          (source-atom '(#x05D0) other)
          (source-atom '(#x0020) white)
          (source-atom '(#x002A #x002A) other) ; **
          (source-atom '(#x0020) white)
          (source-atom '(#x0032) numeric) ; 2
          (source-atom '(#x002C) other) ; ,
          (source-atom '(#x0020) white)
          (source-atom '(#x05DE) other)
          (source-atom '(#x003D) other) ; =
          (source-atom '(#x0030) numeric) ; 0
          (source-atom '(#x002C) other) ; ,
          (source-atom '(#x0020) white)
          (source-atom '(#x05DC) other)
          (source-atom '(#x003D) other) ; =
          (source-atom '(#x0031) numeric) ; 1
          (source-atom '(#x0029) other)))) ; )

;;;;;;;;;;;;;;;;;;;;

(defsection basic-ordering-examples
  :short "The two lines of code of [UTS #55, Sections 4.1.1 and 4.1.2]
          in the basic ordering."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is about the line of thirteen atoms
     (see @(tsee basic-ordering-first-example-atoms)).
     With the atoms from left to right,
     the line is displayed as it is stored,
     but for the two Hebrew letters of the identifier.
     With the atoms from right to left,
     the atoms are in the opposite order,
     the brace is displayed as its mirror image,
     and each atom of Latin letters still reads from left to right.")
   (xdoc::p
    "The second theorem is about the line of twenty-five atoms
     (see @(tsee basic-ordering-second-example-atoms)).
     The Unicode Bidirectional Algorithm alone,
     in a paragraph from left to right,
     displays everything from the first one-letter identifier
     to the last digit from right to left:
     the three arguments are in the opposite order,
     and the digit 1 comes right after the word @('lambda').
     In the basic ordering with the atoms from left to right,
     each atom is where it is in the text.")
   (xdoc::p
    "For both lines and both atom orders,
     the Unicode Bidirectional Algorithm displays
     the line with the isolates inserted
     in the basic ordering,
     as [UTS #55, Section 4.1.2.1] says."))

  (defrulel basic-ordering-of-first-example-at-version-fix
    (b* ((ver (version-fix ver))
         (atoms (basic-ordering-first-example-atoms))
         (ltr (atom-order-left-to-right))
         (rtl (atom-order-right-to-left))
         (first-strong (paragraph-direction-first-strong)))
      (and (equal (basic-ordering-display atoms ltr ver)
                  '(#x0069 #x0066 #x0020 #x0078 #x0020 #x002B #x0020 #x05D5
                    #x05EA #x200E #x0020 #x003D #x003D #x0020 #x0031 #x0020
                    #x007B))
           (equal (basic-ordering-display atoms rtl ver)
                  '(#x007D #x0020 #x0031 #x0020 #x003D #x003D #x0020 #x200E
                    #x05D5 #x05EA #x0020 #x002B #x0020 #x0078 #x0020 #x0069
                    #x0066))
           (equal (basic-ordering-with-isolates-order atoms
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms ltr ver))
           (equal (basic-ordering-with-isolates-order atoms
                                                      rtl
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms rtl ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule basic-ordering-of-first-example
    (b* ((atoms (basic-ordering-first-example-atoms))
         (ltr (atom-order-left-to-right))
         (rtl (atom-order-right-to-left))
         (first-strong (paragraph-direction-first-strong)))
      (and (equal (basic-ordering-display atoms ltr ver)
                  '(#x0069 #x0066 #x0020 #x0078 #x0020 #x002B #x0020 #x05D5
                    #x05EA #x200E #x0020 #x003D #x003D #x0020 #x0031 #x0020
                    #x007B))
           (equal (basic-ordering-display atoms rtl ver)
                  '(#x007D #x0020 #x0031 #x0020 #x003D #x003D #x0020 #x200E
                    #x05D5 #x05EA #x0020 #x002B #x0020 #x0078 #x0020 #x0069
                    #x0066))
           (equal (basic-ordering-with-isolates-order atoms
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms ltr ver))
           (equal (basic-ordering-with-isolates-order atoms
                                                      rtl
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms rtl ver))))
    :rule-classes nil
    :use basic-ordering-of-first-example-at-version-fix)

  (defrulel basic-ordering-of-second-example-at-version-fix
    (b* ((ver (version-fix ver))
         (atoms (basic-ordering-second-example-atoms))
         (ltr (atom-order-left-to-right))
         (rtl (atom-order-right-to-left))
         (first-strong (paragraph-direction-first-strong)))
      (and (equal (bidi-display (source-atom-list-code-points atoms)
                                (paragraph-direction-left-to-right)
                                ver)
                  '(#x0072 #x0065 #x0074 #x0075 #x0072 #x006E #x0020 #x05DC
                    #x05E8 #x05D2 #x05D8 #x05E0 #x05D9 #x05D0 #x0028 #x006C
                    #x0061 #x006D #x0062 #x0064 #x0061 #x0020 #x0031 #x003D
                    #x05DC #x0020 #x002C #x0030 #x003D #x05DE #x0020 #x002C
                    #x0032 #x0020 #x002A #x002A #x0020 #x05D0 #x0020 #x003A
                    #x05D0 #x0029))
           (equal (basic-ordering-display atoms ltr ver)
                  '(#x0072 #x0065 #x0074 #x0075 #x0072 #x006E #x0020 #x05DC
                    #x05E8 #x05D2 #x05D8 #x05E0 #x05D9 #x05D0 #x0028 #x006C
                    #x0061 #x006D #x0062 #x0064 #x0061 #x0020 #x05D0 #x003A
                    #x0020 #x05D0 #x0020 #x002A #x002A #x0020 #x0032 #x002C
                    #x0020 #x05DE #x003D #x0030 #x002C #x0020 #x05DC #x003D
                    #x0031 #x0029))
           (equal (basic-ordering-display atoms rtl ver)
                  '(#x0028 #x0031 #x003D #x05DC #x0020 #x002C #x0030 #x003D
                    #x05DE #x0020 #x002C #x0032 #x0020 #x002A #x002A #x0020
                    #x05D0 #x0020 #x003A #x05D0 #x0020 #x006C #x0061 #x006D
                    #x0062 #x0064 #x0061 #x0029 #x05DC #x05E8 #x05D2 #x05D8
                    #x05E0 #x05D9 #x05D0 #x0020 #x0072 #x0065 #x0074 #x0075
                    #x0072 #x006E))
           (equal (basic-ordering-with-isolates-order atoms
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms ltr ver))
           (equal (basic-ordering-with-isolates-order atoms
                                                      rtl
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms rtl ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule basic-ordering-of-second-example
    (b* ((atoms (basic-ordering-second-example-atoms))
         (ltr (atom-order-left-to-right))
         (rtl (atom-order-right-to-left))
         (first-strong (paragraph-direction-first-strong)))
      (and (equal (bidi-display (source-atom-list-code-points atoms)
                                (paragraph-direction-left-to-right)
                                ver)
                  '(#x0072 #x0065 #x0074 #x0075 #x0072 #x006E #x0020 #x05DC
                    #x05E8 #x05D2 #x05D8 #x05E0 #x05D9 #x05D0 #x0028 #x006C
                    #x0061 #x006D #x0062 #x0064 #x0061 #x0020 #x0031 #x003D
                    #x05DC #x0020 #x002C #x0030 #x003D #x05DE #x0020 #x002C
                    #x0032 #x0020 #x002A #x002A #x0020 #x05D0 #x0020 #x003A
                    #x05D0 #x0029))
           (equal (basic-ordering-display atoms ltr ver)
                  '(#x0072 #x0065 #x0074 #x0075 #x0072 #x006E #x0020 #x05DC
                    #x05E8 #x05D2 #x05D8 #x05E0 #x05D9 #x05D0 #x0028 #x006C
                    #x0061 #x006D #x0062 #x0064 #x0061 #x0020 #x05D0 #x003A
                    #x0020 #x05D0 #x0020 #x002A #x002A #x0020 #x0032 #x002C
                    #x0020 #x05DE #x003D #x0030 #x002C #x0020 #x05DC #x003D
                    #x0031 #x0029))
           (equal (basic-ordering-display atoms rtl ver)
                  '(#x0028 #x0031 #x003D #x05DC #x0020 #x002C #x0030 #x003D
                    #x05DE #x0020 #x002C #x0032 #x0020 #x002A #x002A #x0020
                    #x05D0 #x0020 #x003A #x05D0 #x0020 #x006C #x0061 #x006D
                    #x0062 #x0064 #x0061 #x0029 #x05DC #x05E8 #x05D2 #x05D8
                    #x05E0 #x05D9 #x05D0 #x0020 #x0072 #x0065 #x0074 #x0075
                    #x0072 #x006E))
           (equal (basic-ordering-with-isolates-order atoms
                                                      ltr
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms ltr ver))
           (equal (basic-ordering-with-isolates-order atoms
                                                      rtl
                                                      first-strong
                                                      ver)
                  (basic-ordering-order atoms rtl ver))))
    :rule-classes nil
    :use basic-ordering-of-second-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection basic-ordering-with-isolates-differences
  :short "Lines of source code that the Unicode Bidirectional Algorithm,
          after the equivalent isolate insertion,
          does not display in the basic ordering."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 4.1.2.1] says that a document
     displayed in the basic ordering
     must display in the same order as the document
     with the isolates inserted, displayed by the algorithm
     with each line as a paragraph.
     The theorem below has seven lines for which the two orders differ.
     For each line it gives the list of
     @(tsee basic-ordering-order)
     and @(tsee basic-ordering-with-isolates-order),
     in each supported version.
     The paragraph of the line with the isolates
     finds its direction from its first strong character,
     except where another direction is given below.")
   (xdoc::ol
    (xdoc::li
     "A tab in a comment written from right to left.
      The line is one comment content atom:
      U+05D0, U+0009 (tab), U+05D1.
      As a paragraph of its own the atom is from right to left,
      at level 1,
      and rule L1 of the algorithm
      puts the tab at the level of the paragraph:
      the atom is displayed in the opposite order to the stored one.
      With the isolates, the paragraph is the line, at level 0,
      and rule L1 puts the tab at level 0:
      the tab cuts the isolate in two,
      and the two letters stay in the stored order.
      The tab has the bidirectional class @('S'), Segment Separator.")
    (xdoc::li
     "A space at the end of such a comment, at the end of the line:
      U+05D0, U+0020, U+05D1, U+0020.
      In the atom alone, rule L1 puts the last space at level 1,
      and it is displayed on the left.
      With the isolates, rule L1 puts at level 0
      the last space and the two @('PDI') after it,
      and the space is displayed on the right.")
    (xdoc::li
     "A tab at the start and a space at the end of a line
      whose atoms go from right to left:
      a tab, @('x'), a space, @('y'), a space.
      Every strong character of the line with the isolates
      is inside an isolate,
      so its paragraph is from left to right:
      rule L1 puts the tab and the last space at level 0.
      The tab is displayed on the left and the last space on the right,
      where the basic ordering has
      the tab on the right and the last space on the left.
      When the paragraph of the line with the isolates
      is given the direction from right to left,
      the two orders are the same:
      this is the fourth equality of the theorem.")
    (xdoc::li
     "Two @('PDI') without isolate initiators in a comment.
      The first atom is a comment content atom:
      @('a'), @('PDI'), @('b'), @('PDI'), U+05D2;
      a space, @('x'), a space and @('y') follow.
      The first @('PDI') ends the isolate of the atom
      and the second the isolate of the line.
      The Hebrew letter is then outside every isolate:
      it is the first strong character of the paragraph,
      which is from right to left,
      and the atoms that follow are displayed from right to left.")
    (xdoc::li
     "A paragraph separator that does not end a line.
      U+001C (information separator four) has the bidirectional class
      @('B'), Paragraph Separator, and is not a hard line break [UAX #14],
      so it can be in an atom:
      here in U+05D0, U+001C, U+05D1, followed by a space and @('x').
      The algorithm ends the paragraph, and the isolates with it,
      at U+001C.
      What follows is a second paragraph,
      which starts with a Hebrew letter and is from right to left.
      The second theorem below says that three code points are so:
      U+001C, U+001D and U+001E.
      The four other code points of the class @('B')
      are hard line breaks
      (see @(tsee newline-character-p)
      and @('newline-character-p-in-terms-of-line-break')).
      The theorem also says that the code points of the class @('S'),
      Segment Separator, are the tab, U+001F,
      and U+000B, which is a hard line break.")
    (xdoc::li
     "Two spaces at the end of an atom, in an embedding.
      The first atom is a comment content atom:
      @('a'), U+202B RIGHT-TO-LEFT EMBEDDING, @('b'),
      U+0020 and U+3000 IDEOGRAPHIC SPACE;
      the delimiter @('*/') follows.
      In the atom alone, the two spaces are at the end of the paragraph,
      and rule L1 puts them at level 0, in the stored order.
      With the isolates they are not at the end of the line:
      they stay at the level of the embedding,
      and they are displayed in the opposite order, before @('b').
      This is so when each atom is taken
      as a line of its own for rule L1, as it is here.")
    (xdoc::li
     "Sixty-two embeddings in an atom:
      sixty-one U+202B RIGHT-TO-LEFT EMBEDDING,
      one U+202A LEFT-TO-RIGHT EMBEDDING,
      then @('a'), a space and U+05D0.
      In the atom alone, the last embedding is at level 122,
      from left to right.
      With the isolates the atom starts at level 4:
      the sixty-first embedding is at level 125,
      the highest that the algorithm allows [UAX #9, BD2],
      the last one has no effect,
      and the three characters are displayed from right to left.")))

  (defrulel basic-ordering-with-isolates-differences-at-version-fix
    (flet ((orders (atoms order direction ver)
             (list (basic-ordering-order atoms order ver)
                   (basic-ordering-with-isolates-order atoms
                                                       order
                                                       direction
                                                       ver))))
      (b* ((ver (version-fix ver))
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
                               other))))
        (and (equal (orders tab-in-comment ltr first-strong ver)
                    '((2 1 0) (0 1 2)))
             (equal (orders space-at-end ltr first-strong ver)
                    '((3 2 1 0) (2 1 0 3)))
             (equal (orders tab-at-start rtl first-strong ver)
                    '((4 3 2 1 0) (0 3 2 1 4)))
             (equal (orders tab-at-start
                            rtl
                            (paragraph-direction-right-to-left)
                            ver)
                    '((4 3 2 1 0) (4 3 2 1 0)))
             (equal (orders two-pdi ltr first-strong ver)
                    '((0 1 2 3 4 5 6 7 8) (8 7 6 5 4 3 0 1 2)))
             (equal (orders separator ltr first-strong ver)
                    '((0 1 2 3 4) (0 1 4 3 2)))
             (equal (orders spaces-in-embedding ltr first-strong ver)
                    '((0 2 3 4 5 6) (0 4 3 2 5 6)))
             (equal (orders embeddings ltr first-strong ver)
                    '((62 63 64) (64 63 62))))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule basic-ordering-with-isolates-differences
    (flet ((orders (atoms order direction ver)
             (list (basic-ordering-order atoms order ver)
                   (basic-ordering-with-isolates-order atoms
                                                       order
                                                       direction
                                                       ver))))
      (b* ((ltr (atom-order-left-to-right))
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
                               other))))
        (and (equal (orders tab-in-comment ltr first-strong ver)
                    '((2 1 0) (0 1 2)))
             (equal (orders space-at-end ltr first-strong ver)
                    '((3 2 1 0) (2 1 0 3)))
             (equal (orders tab-at-start rtl first-strong ver)
                    '((4 3 2 1 0) (0 3 2 1 4)))
             (equal (orders tab-at-start
                            rtl
                            (paragraph-direction-right-to-left)
                            ver)
                    '((4 3 2 1 0) (4 3 2 1 0)))
             (equal (orders two-pdi ltr first-strong ver)
                    '((0 1 2 3 4 5 6 7 8) (8 7 6 5 4 3 0 1 2)))
             (equal (orders separator ltr first-strong ver)
                    '((0 1 2 3 4) (0 1 4 3 2)))
             (equal (orders spaces-in-embedding ltr first-strong ver)
                    '((0 2 3 4 5 6) (0 4 3 2 5 6)))
             (equal (orders embeddings ltr first-strong ver)
                    '((62 63 64) (64 63 62))))))
    :rule-classes nil
    :use basic-ordering-with-isolates-differences-at-version-fix)

  (defrulel bidi-separators-and-newline-characters-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (bidi-class-ranges (bidi-class-paragraph-separator) ver)
                  (list (range #x000A #x000A)
                        (range #x000D #x000D)
                        (range #x001C #x001E)
                        (range #x0085 #x0085)
                        (range #x2029 #x2029)))
           (newline-character-p #x000A)
           (newline-character-p #x000D)
           (not (newline-character-p #x001C))
           (not (newline-character-p #x001D))
           (not (newline-character-p #x001E))
           (newline-character-p #x0085)
           (newline-character-p #x2029)
           (equal (bidi-class-ranges (bidi-class-segment-separator) ver)
                  (list (range #x0009 #x0009)
                        (range #x000B #x000B)
                        (range #x001F #x001F)))
           (not (newline-character-p #x0009))
           (newline-character-p #x000B)
           (not (newline-character-p #x001F))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-separators-and-newline-characters
    (and (equal (bidi-class-ranges (bidi-class-paragraph-separator) ver)
                (list (range #x000A #x000A)
                      (range #x000D #x000D)
                      (range #x001C #x001E)
                      (range #x0085 #x0085)
                      (range #x2029 #x2029)))
         (newline-character-p #x000A)
         (newline-character-p #x000D)
         (not (newline-character-p #x001C))
         (not (newline-character-p #x001D))
         (not (newline-character-p #x001E))
         (newline-character-p #x0085)
         (newline-character-p #x2029)
         (equal (bidi-class-ranges (bidi-class-segment-separator) ver)
                (list (range #x0009 #x0009)
                      (range #x000B #x000B)
                      (range #x001F #x001F)))
         (not (newline-character-p #x0009))
         (newline-character-p #x000B)
         (not (newline-character-p #x001F)))
    :rule-classes nil
    :use bidi-separators-and-newline-characters-at-version-fix))
