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

(include-book "std/basic/two-nats-measure" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ source-code-nested-ordering
  :parents (source-code-ordering)
  :short "The order in which a line of source code is displayed
          when an atom has text in a nested computer language,
          and the ordering for literal text with interspersed syntax,
          of Unicode Source Code Handling."
  :long
  (xdoc::topstring
   (xdoc::p
    "The basic ordering (see @(see source-code-ordering))
     takes each atom of a line as plain text.
     [UTS #55, Section 4.1.3] is about an atom whose text
     is itself written in a computer language
     that the editor knows:
     a string literal that holds a regular expression
     or a document in a data format, for example.
     Such an atom is displayed as its own language asks.
     [UTS #55, Section 4.1.4] is about the languages
     in which literal text has syntax among it:
     regular expressions, markup,
     string literals with escape sequences or with placeholders.
     There the syntactic elements are displayed at their places in the text
     without taking part in the ordering of the text.
     This book has the definitions of those two sections
     for one line of code.")
   (xdoc::p
    "A line, or the part of a line that is in one computer language,
     is a @(tsee nested-text).
     It is either a list of atoms,
     for a language that is displayed in the basic ordering,
     or a list of runs (see @(tsee nested-run)),
     each a run of literal text or a syntactic element,
     for literal text with interspersed syntax.
     An atom (see @(tsee nested-atom))
     is an atom of the basic ordering (see @(tsee source-atom)),
     or an atom whose text is a @(tsee nested-text) in turn.
     A syntactic element is a list of atoms:
     [UTS #55, Section 4.1.4.1] applies the basic ordering to it.
     How a text is cut into atoms, runs and syntactic elements
     depends on the computer languages, and the library does not do it.")
   (xdoc::p
    "[UTS #55] describes the two orderings formally
     by an equivalent isolate insertion.
     The procedure of [UTS #55, Section 4.1.2.1]
     has a step for an atom in a nested language,
     which the book @('source-code-ordering') leaves out,
     and [UTS #55, Section 4.1.4.1] has the procedure
     for literal text with interspersed syntax.
     @(tsee nested-text-with-isolates) is a line
     after the two procedures,
     and @(tsee nested-ordering-with-isolates-order) is the order
     in which the Unicode Bidirectional Algorithm [UAX #9]
     then displays the characters of the line.
     For a line whose atoms are all atoms of the basic ordering,
     these are the functions of the book @('source-code-ordering')
     (see @(see nested-ordering-of-plain-atoms)).")
   (xdoc::p
    "Two things in the procedures can be read in two ways,
     and are read here as follows.")
   (xdoc::ul
    (xdoc::li
     "Each procedure counts the isolate initiators without a matching
      @('PDI') in the text of an atom, or of a line,
      after a step that inserts characters into that text.
      Here the count is taken in the text
      with the characters already inserted.
      Taken in the text as it was, it would count again
      the isolate initiators that the step has closed,
      and the @('PDI') put for them would end the isolates around.")
    (xdoc::li
     "The step of [UTS #55, Section 4.1.2.1] for an atom
      in a nested language gathers the consecutive atoms
      in that language, with the line breaks between them,
      and applies a procedure to their text.
      Here a line is taken alone,
      and the atom has the part of the nested text that is on the line."))
   (xdoc::p
    "@(tsee nested-ordering-order) is the order of display
     described without isolates where [UTS #55] does so:
     the atoms of a text in the basic ordering one after the other,
     an atom of the basic ordering displayed alone,
     and an atom with a nested text displayed as that text.
     Literal text with interspersed syntax has no such description
     in [UTS #55]; there the function uses the isolate insertion
     of that text.
     Nothing is proved here about when the two functions give
     the same order.
     The tests of the library have the examples
     of [UTS #55, Sections 4.1.3 and 4.1.4],
     for which they do, and for which the order is also
     the one in which the HTML of the specification displays them."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defoption paragraph-direction-option
  paragraph-direction
  :short "Fixtype of optional directions of a paragraph."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('nil') or a @(tsee paragraph-direction).
     The recognizer of the type is @('paragraph-direction-option-p')
     and its fixer is @('paragraph-direction-option-fix')."))
  :pred paragraph-direction-option-p)

;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the types need induction,
  ;; and their measures are natural numbers.
  (local (set-induction-depth-limit 1))
  (local (in-theory (enable nfix)))

  (fty::deftypes nested-texts
    :short "Fixtypes of the text of a line of source code
            with nested computer languages."

    (fty::deftagsum nested-atom
      :short "Fixtype of atoms of source code
              whose text can be in a nested computer language."
      :long
      (xdoc::topstring
       (xdoc::p
        "An atom is either an atom of the basic ordering
         (@(':plain'); see @(tsee source-atom)),
         or an atom whose text is written in a computer language
         that the editor knows (@(':nested'))
         [UTS #55, Section 4.1.3].
         The second has the kind of the atom
         (see @(tsee source-atom-kind))
         and its text as a @(tsee nested-text).
         The text of a string literal that holds a regular expression
         is an atom of the second form, of the kind @(':other').")
       (xdoc::p
        "The type is introduced with @(tsee fty::deftypes),
         together with @(tsee nested-atom-list), @(tsee nested-text),
         @(tsee nested-run) and @(tsee nested-run-list).
         Its recognizer is @('nested-atom-p'),
         its fixer is @('nested-atom-fix'),
         and the macro @('nested-atom-case')
         distinguishes the two forms by their keywords."))
      (:plain ((atom source-atom)))
      (:nested ((kind source-atom-kind)
                (text nested-text)))
      :pred nested-atom-p
      :measure (acl2::two-nats-measure (acl2-count x) 0))

    (fty::deflist nested-atom-list
      :short "Fixtype of lists of atoms of source code
              whose text can be in a nested computer language."
      :elt-type nested-atom
      :true-listp t
      :elementp-of-nil nil
      :pred nested-atom-listp
      :measure (acl2::two-nats-measure (acl2-count x) 0))

    (fty::deftagsum nested-text
      :short "Fixtype of the text of a line of source code,
              or of a part of a line, in one computer language."
      :long
      (xdoc::topstring
       (xdoc::p
        "The text is either a list of atoms (@(':basic')),
         for a computer language that is displayed in the basic ordering
         [UTS #55, Section 4.1.2],
         or literal text with interspersed syntax (@(':interspersed'))
         [UTS #55, Section 4.1.4]:
         a list of runs (see @(tsee nested-run)),
         with the direction of the text
         if the language gives one, and @('nil') if it does not.
         A markup language can give the direction of the text
         of an element, as the attribute @('dir') of HTML does;
         a regular expression gives none.
         [UTS #55, Section 4.1.4.1] calls that direction
         @('Paragraph_Direction'),
         and takes the atom order where the language gives none."))
      (:basic ((atoms nested-atom-list)))
      (:interspersed ((direction paragraph-direction-option)
                      (runs nested-run-list)))
      :pred nested-text-p
      :base-case-override :basic
      :measure (acl2::two-nats-measure (acl2-count x) 1))

    (fty::deftagsum nested-run
      :short "Fixtype of the runs of literal text with interspersed syntax."
      :long
      (xdoc::topstring
       (xdoc::p
        "A run is either a run of literal text (@(':literal')),
         given by its code points,
         or a syntactic element (@(':syntax')),
         given by its atoms
         [UTS #55, Section 4.1.4.1].
         In the regular expression @('ab[cd]e'),
         @('ab') and @('e') are literal text
         and @('[cd]') is a syntactic element of four atoms.
         An atom of a syntactic element can have a nested text in turn,
         as each alternative of a group of a regular expression does."))
      (:literal ((code-points code-point-list)))
      (:syntax ((atoms nested-atom-list)))
      :pred nested-run-p
      :measure (acl2::two-nats-measure (acl2-count x) 0))

    (fty::deflist nested-run-list
      :short "Fixtype of lists of runs
              of literal text with interspersed syntax."
      :elt-type nested-run
      :true-listp t
      :elementp-of-nil nil
      :pred nested-run-listp
      :measure (acl2::two-nats-measure (acl2-count x) 0))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines nested-text-code-points
  :short "The code points of a text with nested computer languages."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points of the line, in the order of the text:
     those of the atoms, of the runs of literal text
     and of the syntactic elements, one after the other."))

  (define nested-atom-code-points ((atom nested-atom-p))
    :returns (cps code-point-listp)
    :parents (nested-text-code-points)
    :short "The code points of an atom."
    (nested-atom-case
     atom
     :plain (source-atom->code-points atom.atom)
     :nested (nested-text-code-points atom.text))
    :measure (nested-atom-count atom))

  (define nested-atom-list-code-points ((atoms nested-atom-listp))
    :returns (cps code-point-listp)
    :parents (nested-text-code-points)
    :short "The code points of a list of atoms."
    (if (endp atoms)
        nil
      (append (nested-atom-code-points (car atoms))
              (nested-atom-list-code-points (cdr atoms))))
    :measure (nested-atom-list-count atoms))

  (define nested-text-code-points ((text nested-text-p))
    :returns (cps code-point-listp)
    (nested-text-case
     text
     :basic (nested-atom-list-code-points text.atoms)
     :interspersed (nested-run-list-code-points text.runs))
    :measure (nested-text-count text))

  (define nested-run-code-points ((run nested-run-p))
    :returns (cps code-point-listp)
    :parents (nested-text-code-points)
    :short "The code points of a run."
    (nested-run-case
     run
     :literal run.code-points
     :syntax (nested-atom-list-code-points run.atoms))
    :measure (nested-run-count run))

  (define nested-run-list-code-points ((runs nested-run-listp))
    :returns (cps code-point-listp)
    :parents (nested-text-code-points)
    :short "The code points of a list of runs."
    (if (endp runs)
        nil
      (append (nested-run-code-points (car runs))
              (nested-run-list-code-points (cdr runs))))
    :measure (nested-run-list-count runs))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards nested-text-code-points)

  (fty::deffixequiv-mutual nested-text-code-points))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define text-isolate ((direction paragraph-direction-option-p)
                      (order atom-order-p))
  :returns (cp code-point-p)
  :short "The isolate initiator that the equivalent isolate insertion
          puts at the start of literal text with interspersed syntax."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is U+2066 LEFT-TO-RIGHT ISOLATE,
     U+2067 RIGHT-TO-LEFT ISOLATE
     or U+2068 FIRST STRONG ISOLATE,
     as the direction that the language gives to the text is
     from left to right, from right to left,
     or that of the first strong character;
     if the language gives none,
     it is the isolate initiator of the atom order
     (see @(tsee atom-order-isolate)).
     [UTS #55, Section 4.1.4.1] calls it @('Text_Isolate')."))
  (b* ((direction (paragraph-direction-option-fix direction))
       ((unless direction) (atom-order-isolate order)))
    (paragraph-direction-case direction
                              :left-to-right #x2066
                              :right-to-left #x2067
                              :first-strong #x2068))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defines nested-text-with-isolates
  :short "A line of source code with nested computer languages
          after the equivalent isolate insertion, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the procedure of [UTS #55, Section 4.1.2.1] for one line,
     with its step for the atoms in a nested computer language,
     and that of [UTS #55, Section 4.1.4.1].")
   (xdoc::p
    "For a text in the basic ordering,
     each atom gets an isolate initiator before it
     and the characters that end its isolates after it
     (see @(tsee nested-atom-with-isolates));
     then the isolate initiator of the atom order
     (see @(tsee atom-order-isolate))
     is put at the start of the text,
     and a U+2069 POP DIRECTIONAL ISOLATE at its end.")
   (xdoc::p
    "For literal text with interspersed syntax,
     the procedure for the basic ordering
     is applied to each syntactic element
     (see @(tsee nested-run-with-isolates)),
     and the runs of literal text stay as they are.
     Then an isolate initiator (see @(tsee text-isolate))
     is put at the start of the text,
     and after the text come as many U+2069
     as the text, with the characters inserted so far,
     has isolate initiators without a matching @('PDI')
     (see @(tsee unmatched-isolate-initiators)), and one more.")
   (xdoc::p
    "The specification gives this as a description of the orderings,
     not as something to do to a document:
     the line that results, displayed as one paragraph
     by the Unicode Bidirectional Algorithm,
     is to show the characters of the line in the right order.
     See @(tsee nested-ordering-with-isolates-order)."))

  (define nested-atom-with-isolates ((atom nested-atom-p)
                                     (order atom-order-p)
                                     (ver versionp))
    :returns (cps code-point-listp)
    :parents (nested-text-with-isolates)
    :short "An atom with the characters
            that the equivalent isolate insertion puts in it and around it,
            in a version of Unicode."
    :long
    (xdoc::topstring
     (xdoc::p
      "An atom of the basic ordering is treated as that ordering does
       (see @(tsee source-atom-with-isolates)).
       For an atom with a nested text,
       the procedure of the nested language
       is first applied to that text
       (see @(tsee nested-text-with-isolates)).
       The result is then treated as the text of an atom
       of the same kind:
       the isolate initiator of the kind before it,
       and after it a U+2069 POP DIRECTIONAL ISOLATE
       for each isolate initiator of the result
       without a matching @('PDI'), and one more
       [UTS #55, Section 4.1.2.1]."))
    (nested-atom-case
     atom
     :plain (source-atom-with-isolates atom.atom order ver)
     :nested (source-atom-with-isolates
              (make-source-atom
               :code-points (nested-text-with-isolates atom.text order ver)
               :kind atom.kind)
              order
              ver))
    :measure (nested-atom-count atom))

  (define nested-atom-list-with-isolates ((atoms nested-atom-listp)
                                          (order atom-order-p)
                                          (ver versionp))
    :returns (cps code-point-listp)
    :parents (nested-text-with-isolates)
    :short "The atoms of a list, one after the other,
            each as @(tsee nested-atom-with-isolates) gives it."
    (if (endp atoms)
        nil
      (append (nested-atom-with-isolates (car atoms) order ver)
              (nested-atom-list-with-isolates (cdr atoms) order ver)))
    :measure (nested-atom-list-count atoms))

  (define nested-text-with-isolates ((text nested-text-p)
                                     (order atom-order-p)
                                     (ver versionp))
    :returns (cps code-point-listp)
    (nested-text-case
     text
     :basic (cons (atom-order-isolate order)
                  (append (nested-atom-list-with-isolates text.atoms
                                                          order
                                                          ver)
                          (list #x2069)))
     :interspersed (b* ((cps (nested-run-list-with-isolates text.runs
                                                            order
                                                            ver)))
                     (cons (text-isolate text.direction order)
                           (append
                            cps
                            (repeat (+ 1 (unmatched-isolate-initiators
                                          cps 0 ver))
                                    #x2069)))))
    :measure (nested-text-count text))

  (define nested-run-with-isolates ((run nested-run-p)
                                    (order atom-order-p)
                                    (ver versionp))
    :returns (cps code-point-listp)
    :parents (nested-text-with-isolates)
    :short "A run of literal text with interspersed syntax
            after the equivalent isolate insertion, in a version of Unicode."
    :long
    (xdoc::topstring
     (xdoc::p
      "A run of literal text is not changed.
       A syntactic element is treated as a text in the basic ordering:
       its atoms as @(tsee nested-atom-with-isolates) gives them,
       the isolate initiator of the atom order before them
       and a U+2069 POP DIRECTIONAL ISOLATE after them
       [UTS #55, Section 4.1.4.1]."))
    (nested-run-case
     run
     :literal run.code-points
     :syntax (cons (atom-order-isolate order)
                   (append (nested-atom-list-with-isolates run.atoms
                                                           order
                                                           ver)
                           (list #x2069))))
    :measure (nested-run-count run))

  (define nested-run-list-with-isolates ((runs nested-run-listp)
                                         (order atom-order-p)
                                         (ver versionp))
    :returns (cps code-point-listp)
    :parents (nested-text-with-isolates)
    :short "The runs of a list, one after the other,
            each as @(tsee nested-run-with-isolates) gives it."
    (if (endp runs)
        nil
      (append (nested-run-with-isolates (car runs) order ver)
              (nested-run-list-with-isolates (cdr runs) order ver)))
    :measure (nested-run-list-count runs))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards nested-text-with-isolates)

  (fty::deffixequiv-mutual nested-text-with-isolates))

;;;;;;;;;;;;;;;;;;;;

(defines nested-text-with-isolates-origins
  :short "The origins of the characters of
          @(tsee nested-text-with-isolates), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the number of characters of the line
     before the text.
     The result has an element for each character of the text
     with the isolates inserted:
     the position of the character in the line
     if it is a character of the line,
     and @('nil') if it is one of the inserted characters.
     These functions are this library's own."))

  (define nested-atom-with-isolates-origins ((atom nested-atom-p)
                                             (position natp)
                                             (order atom-order-p)
                                             (ver versionp))
    :returns (origins source-origin-listp)
    :parents (nested-text-with-isolates-origins)
    :short "The origins of the characters of
            @(tsee nested-atom-with-isolates)."
    (nested-atom-case
     atom
     :plain (source-atom-with-isolates-origins atom.atom position ver)
     :nested (cons nil
                   (append
                    (nested-text-with-isolates-origins atom.text
                                                       position
                                                       order
                                                       ver)
                    (repeat (+ 1 (unmatched-isolate-initiators
                                  (nested-text-with-isolates atom.text
                                                             order
                                                             ver)
                                  0
                                  ver))
                            nil))))
    :measure (nested-atom-count atom))

  (define nested-atom-list-with-isolates-origins ((atoms nested-atom-listp)
                                                  (position natp)
                                                  (order atom-order-p)
                                                  (ver versionp))
    :returns (origins source-origin-listp)
    :parents (nested-text-with-isolates-origins)
    :short "The origins of the characters of
            @(tsee nested-atom-list-with-isolates)."
    (b* (((when (endp atoms)) nil)
         (position (lnfix position)))
      (append (nested-atom-with-isolates-origins (car atoms)
                                                 position
                                                 order
                                                 ver)
              (nested-atom-list-with-isolates-origins
               (cdr atoms)
               (+ position (len (nested-atom-code-points (car atoms))))
               order
               ver)))
    :measure (nested-atom-list-count atoms))

  (define nested-text-with-isolates-origins ((text nested-text-p)
                                             (position natp)
                                             (order atom-order-p)
                                             (ver versionp))
    :returns (origins source-origin-listp)
    (nested-text-case
     text
     :basic (cons nil
                  (append (nested-atom-list-with-isolates-origins text.atoms
                                                                  position
                                                                  order
                                                                  ver)
                          (list nil)))
     :interspersed (cons nil
                         (append
                          (nested-run-list-with-isolates-origins text.runs
                                                                 position
                                                                 order
                                                                 ver)
                          (repeat (+ 1 (unmatched-isolate-initiators
                                        (nested-run-list-with-isolates
                                         text.runs order ver)
                                        0
                                        ver))
                                  nil))))
    :measure (nested-text-count text))

  (define nested-run-with-isolates-origins ((run nested-run-p)
                                            (position natp)
                                            (order atom-order-p)
                                            (ver versionp))
    :returns (origins source-origin-listp)
    :parents (nested-text-with-isolates-origins)
    :short "The origins of the characters of
            @(tsee nested-run-with-isolates)."
    (nested-run-case
     run
     :literal (source-origins-from (len run.code-points) position)
     :syntax (cons nil
                   (append (nested-atom-list-with-isolates-origins run.atoms
                                                                   position
                                                                   order
                                                                   ver)
                           (list nil))))
    :measure (nested-run-count run))

  (define nested-run-list-with-isolates-origins ((runs nested-run-listp)
                                                 (position natp)
                                                 (order atom-order-p)
                                                 (ver versionp))
    :returns (origins source-origin-listp)
    :parents (nested-text-with-isolates-origins)
    :short "The origins of the characters of
            @(tsee nested-run-list-with-isolates)."
    (b* (((when (endp runs)) nil)
         (position (lnfix position)))
      (append (nested-run-with-isolates-origins (car runs)
                                                position
                                                order
                                                ver)
              (nested-run-list-with-isolates-origins
               (cdr runs)
               (+ position (len (nested-run-code-points (car runs))))
               order
               ver)))
    :measure (nested-run-list-count runs))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards nested-text-with-isolates-origins)

  (fty::deffixequiv-mutual nested-text-with-isolates-origins))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nested-ordering-with-isolates-order ((text nested-text-p)
                                             (order atom-order-p)
                                             (direction paragraph-direction-p)
                                             (ver versionp))
  :returns (positions nat-listp)
  :short "The order in which the characters of a line of source code
          with nested computer languages are displayed
          when the Unicode Bidirectional Algorithm displays
          the line with the isolates inserted, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The line with the isolates inserted
     (see @(tsee nested-text-with-isolates))
     is displayed by the algorithm (see @(tsee bidi-display-order)).
     The result is the list of the positions, in the line without them,
     of the characters of the line from left to right:
     the inserted characters are left out,
     and so are the characters that rule X9 of the algorithm removes.
     The third argument says how the direction of the paragraph is found,
     as for @(tsee basic-ordering-with-isolates-order)."))
  (source-origins-of-positions
   (bidi-display-order (nested-text-with-isolates text order ver)
                       direction
                       ver)
   (nested-text-with-isolates-origins text 0 order ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define nested-ordering-with-isolates-levels ((text nested-text-p)
                                              (order atom-order-p)
                                              (direction paragraph-direction-p)
                                              (ver versionp))
  :returns (levels bidi-level-option-listp)
  :short "The levels of the characters of a line of source code
          with nested computer languages
          when the Unicode Bidirectional Algorithm displays
          the line with the isolates inserted, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has an element for each character of the line
     without the inserted characters:
     the level of the character, or @('nil') if rule X9 removes it.
     A character at an odd level is displayed from right to left,
     and as its mirror image if it has one [UAX #9, rule L4]."))
  (source-levels-of-originals
   (bidi-levels (nested-text-with-isolates text order ver)
                direction
                ver)
   (nested-text-with-isolates-origins text 0 order ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines nested-ordering-order-from
  :short "The order in which the characters of a text
          with nested computer languages are displayed,
          described without isolates where [UTS #55] does so."
  :long
  (xdoc::topstring
   (xdoc::p
    "The third argument is the number of characters of the line
     before the text, and the fourth is the direction of the paragraph
     as which the text is displayed.
     See @(tsee nested-ordering-order)."))

  (define nested-atom-order-from ((atom nested-atom-p)
                                  (order atom-order-p)
                                  (position natp)
                                  (ver versionp))
    :returns (positions nat-listp)
    :parents (nested-ordering-order-from)
    :short "The order of display of the characters of an atom."
    :long
    (xdoc::topstring
     (xdoc::p
      "An atom of the basic ordering is displayed alone,
       by the Unicode Bidirectional Algorithm,
       as a paragraph whose direction depends on its kind
       (see @(tsee source-atom-direction)).
       An atom with a nested text is displayed as that text
       [UTS #55, Section 4.1.3],
       taken as a paragraph of the direction
       that an atom of its kind has."))
    (nested-atom-case
     atom
     :plain (nat-list-add
             (bidi-display-order (source-atom->code-points atom.atom)
                                 (source-atom-direction atom.atom order)
                                 ver)
             (lnfix position))
     :nested (nested-text-order-from
              atom.text
              order
              position
              (source-atom-direction
               (make-source-atom :code-points nil :kind atom.kind)
               order)
              ver))
    :measure (nested-atom-count atom))

  (define nested-atom-list-order-from ((atoms nested-atom-listp)
                                       (order atom-order-p)
                                       (position natp)
                                       (ver versionp))
    :returns (positions nat-listp)
    :parents (nested-ordering-order-from)
    :short "The order of display of the characters of a list of atoms:
            the atoms one after the other from left to right
            or from right to left, as the atom order says."
    (b* (((when (endp atoms)) nil)
         (order (atom-order-fix order))
         (position (lnfix position))
         (first (nested-atom-order-from (car atoms) order position ver))
         (rest (nested-atom-list-order-from
                (cdr atoms)
                order
                (+ position (len (nested-atom-code-points (car atoms))))
                ver)))
      (atom-order-case order
                       :left-to-right (append first rest)
                       :right-to-left (append rest first)))
    :measure (nested-atom-list-count atoms))

  (define nested-text-order-from ((text nested-text-p)
                                  (order atom-order-p)
                                  (position natp)
                                  (direction paragraph-direction-p)
                                  (ver versionp))
    :returns (positions nat-listp)
    :parents (nested-ordering-order-from)
    :short "The order of display of the characters of a text."
    :long
    (xdoc::topstring
     (xdoc::p
      "A text in the basic ordering is displayed as its atoms
       (see @(tsee nested-atom-list-order-from)).
       Literal text with interspersed syntax is displayed
       as the Unicode Bidirectional Algorithm displays it
       after the equivalent isolate insertion
       of [UTS #55, Section 4.1.4.1],
       as a paragraph of the given direction
       (see @(tsee nested-ordering-with-isolates-order))."))
    (nested-text-case
     text
     :basic (nested-atom-list-order-from text.atoms order position ver)
     :interspersed (nat-list-add
                    (nested-ordering-with-isolates-order text
                                                         order
                                                         direction
                                                         ver)
                    (lnfix position)))
    :measure (nested-text-count text))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards nested-text-order-from)

  (fty::deffixequiv-mutual nested-ordering-order-from))

;;;;;;;;;;;;;;;;;;;;

(define nested-ordering-order ((text nested-text-p)
                               (order atom-order-p)
                               (direction paragraph-direction-p)
                               (ver versionp))
  :returns (positions nat-listp)
  :short "The order in which the characters of a line of source code
          with nested computer languages are displayed,
          described without isolates where [UTS #55] does so,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is a list of positions in the text of the line
     (see @(tsee nested-text-code-points)):
     the characters from left to right,
     without those that rule X9
     of the Unicode Bidirectional Algorithm removes.
     The atoms of a text in the basic ordering
     follow the atom order [UTS #55, Section 4.1.2],
     and an atom with a nested text
     is displayed as that text [UTS #55, Section 4.1.3].
     For a line whose atoms are all atoms of the basic ordering,
     this is @(tsee basic-ordering-order).")
   (xdoc::p
    "The third argument is the direction of the paragraph
     for a line that is literal text with interspersed syntax;
     it is not used for a line in the basic ordering.")
   (xdoc::p
    "[UTS #55, Section 4.1.3] says that the display inside
     an atom in a nested language follows the ordering of that language.
     That the nested text is taken as a paragraph
     of the direction of its atom is this library's choice:
     the direction matters to rule L1 of the algorithm,
     for white space at the end of literal text."))
  (nested-text-order-from text order 0 direction ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nested-atoms-of-atoms ((atoms source-atom-listp))
  :returns (nested-atoms nested-atom-listp)
  :short "A list of atoms of the basic ordering as a list of atoms
          of a text with nested computer languages."
  (if (endp atoms)
      nil
    (cons (nested-atom-plain (car atoms))
          (nested-atoms-of-atoms (cdr atoms))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection nested-ordering-of-plain-atoms
  :short "Theorems: for a line whose atoms are all atoms
          of the basic ordering, the functions of this book
          are those of the basic ordering."
  :long
  (xdoc::topstring
   (xdoc::p
    "The line is a text in the basic ordering
     whose atoms are @(tsee nested-atoms-of-atoms) of a list of atoms.
     Its text is that of the list;
     the equivalent isolate insertion gives
     @(tsee basic-ordering-with-isolates) of the list,
     so that the order and the levels with the isolates
     are @(tsee basic-ordering-with-isolates-order)
     and @(tsee basic-ordering-with-isolates-levels);
     and the order described without isolates
     is @(tsee basic-ordering-order).
     So the definitions of this book add to those of the book
     @('source-code-ordering') and change nothing in them."))

  (defrule nested-atom-list-code-points-of-nested-atoms-of-atoms
    (equal (nested-atom-list-code-points (nested-atoms-of-atoms atoms))
           (source-atom-list-code-points atoms))
    :induct (nested-atoms-of-atoms atoms)
    :enable (nested-atoms-of-atoms
             nested-atom-list-code-points
             nested-atom-code-points
             source-atom-list-code-points))

  (defrule nested-atom-list-with-isolates-of-nested-atoms-of-atoms
    (equal (nested-atom-list-with-isolates (nested-atoms-of-atoms atoms)
                                           order
                                           ver)
           (source-atom-list-with-isolates atoms order ver))
    :induct (nested-atoms-of-atoms atoms)
    :enable (nested-atoms-of-atoms
             nested-atom-list-with-isolates
             nested-atom-with-isolates
             source-atom-list-with-isolates))

  (defrule nested-atom-list-with-isolates-origins-of-nested-atoms-of-atoms
    (equal (nested-atom-list-with-isolates-origins
            (nested-atoms-of-atoms atoms) position order ver)
           (source-atom-list-with-isolates-origins atoms position ver))
    :induct (source-atom-list-with-isolates-origins atoms position ver)
    :enable (nested-atoms-of-atoms
             nested-atom-list-with-isolates-origins
             nested-atom-with-isolates-origins
             nested-atom-code-points
             source-atom-list-with-isolates-origins))

  (defrule nested-text-with-isolates-of-plain-atoms
    (equal (nested-text-with-isolates
            (nested-text-basic (nested-atoms-of-atoms atoms)) order ver)
           (basic-ordering-with-isolates atoms order ver))
    :enable (nested-text-with-isolates
             basic-ordering-with-isolates))

  (defrule nested-text-with-isolates-origins-of-plain-atoms
    (equal (nested-text-with-isolates-origins
            (nested-text-basic (nested-atoms-of-atoms atoms)) 0 order ver)
           (basic-ordering-with-isolates-origins atoms ver))
    :enable (nested-text-with-isolates-origins
             basic-ordering-with-isolates-origins))

  (defrule nested-ordering-with-isolates-order-of-plain-atoms
    (equal (nested-ordering-with-isolates-order
            (nested-text-basic (nested-atoms-of-atoms atoms))
            order direction ver)
           (basic-ordering-with-isolates-order atoms order direction ver))
    :enable (nested-ordering-with-isolates-order
             basic-ordering-with-isolates-order))

  (defrule nested-ordering-with-isolates-levels-of-plain-atoms
    (equal (nested-ordering-with-isolates-levels
            (nested-text-basic (nested-atoms-of-atoms atoms))
            order direction ver)
           (basic-ordering-with-isolates-levels atoms order direction ver))
    :enable (nested-ordering-with-isolates-levels
             basic-ordering-with-isolates-levels))

  (defrule nested-atom-list-order-from-of-nested-atoms-of-atoms
    (equal (nested-atom-list-order-from (nested-atoms-of-atoms atoms)
                                        order
                                        position
                                        ver)
           (basic-ordering-order-from atoms order position ver))
    :induct (basic-ordering-order-from atoms order position ver)
    :enable (nested-atoms-of-atoms
             nested-atom-list-order-from
             nested-atom-order-from
             nested-atom-code-points
             basic-ordering-order-from)
    :disable (atom-order-fix-when-left-to-right
              atom-order-fix-when-right-to-left))

  (defrule nested-ordering-order-of-plain-atoms
    (equal (nested-ordering-order
            (nested-text-basic (nested-atoms-of-atoms atoms))
            order direction ver)
           (basic-ordering-order atoms order ver))
    :enable (nested-ordering-order
             nested-text-order-from
             basic-ordering-order)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define source-originals ((cps code-point-listp)
                          (origins source-origin-listp))
  :returns (originals code-point-listp)
  :short "The characters of a line into which characters have been inserted
          that were in the line before, in the order of the line."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument has an element for each character:
     its position in the line before the insertion,
     or @('nil') for an inserted character
     (see @(tsee source-origin-list)).
     This function is this library's own."))
  (cond ((or (endp cps) (endp origins)) nil)
        ((acl2::maybe-natp-fix (car origins))
         (cons (code-point-fix (car cps))
               (source-originals (cdr cps) (cdr origins))))
        (t (source-originals (cdr cps) (cdr origins))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection nested-text-with-isolates-originals
  :short "Theorems: the equivalent isolate insertion
          for a text with nested computer languages
          inserts characters and changes nothing else."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee nested-text-with-isolates-origins) has an element
     for each character of @(tsee nested-text-with-isolates),
     and the characters that it does not give as inserted
     are the characters of the text, in their order
     (see @(tsee source-originals) and
     @(tsee nested-text-code-points)).
     This holds for every text, for both atom orders,
     and in each supported version."))

  ;; Lengths.

  (defrulel nfix-of-len
    (equal (nfix (len x))
           (len x))
    :enable nfix)

  (defrulel len-of-source-atom-with-isolates-and-origins
    (equal (len (source-atom-with-isolates-origins atom position ver))
           (len (source-atom-with-isolates atom order ver)))
    :enable (source-atom-with-isolates-origins
             source-atom-with-isolates
             len
             nfix
             fix))

  (defthm-nested-text-with-isolates-origins-flag
    (defthm len-of-nested-atom-with-isolates-origins
      (equal (len (nested-atom-with-isolates-origins atom position order ver))
             (len (nested-atom-with-isolates atom order ver)))
      :flag nested-atom-with-isolates-origins)
    (defthm len-of-nested-atom-list-with-isolates-origins
      (equal (len (nested-atom-list-with-isolates-origins atoms position
                                                          order ver))
             (len (nested-atom-list-with-isolates atoms order ver)))
      :flag nested-atom-list-with-isolates-origins)
    (defthm len-of-nested-text-with-isolates-origins
      (equal (len (nested-text-with-isolates-origins text position order ver))
             (len (nested-text-with-isolates text order ver)))
      :flag nested-text-with-isolates-origins)
    (defthm len-of-nested-run-with-isolates-origins
      (equal (len (nested-run-with-isolates-origins run position order ver))
             (len (nested-run-with-isolates run order ver)))
      :flag nested-run-with-isolates-origins)
    (defthm len-of-nested-run-list-with-isolates-origins
      (equal (len (nested-run-list-with-isolates-origins runs position
                                                         order ver))
             (len (nested-run-list-with-isolates runs order ver)))
      :flag nested-run-list-with-isolates-origins)
    :hints (("Goal"
             :in-theory (enable source-atom-with-isolates len)
             :expand ((nested-atom-with-isolates-origins atom position
                                                         order ver)
                      (nested-atom-with-isolates atom order ver)
                      (nested-atom-list-with-isolates-origins atoms position
                                                              order ver)
                      (nested-atom-list-with-isolates atoms order ver)
                      (nested-text-with-isolates-origins text position
                                                         order ver)
                      (nested-text-with-isolates text order ver)
                      (nested-run-with-isolates-origins run position
                                                        order ver)
                      (nested-run-with-isolates run order ver)
                      (nested-run-list-with-isolates-origins runs position
                                                             order ver)
                      (nested-run-list-with-isolates runs order ver)))))

  ;; The characters that are not inserted.

  (defrulel source-originals-of-append
    (implies (equal (len cps1) (len origins1))
             (equal (source-originals (append cps1 cps2)
                                      (append origins1 origins2))
                    (append (source-originals cps1 origins1)
                            (source-originals cps2 origins2))))
    :induct (source-originals cps1 origins1)
    :enable (source-originals len fix))

  (defrulel source-originals-of-source-origins-from
    (equal (source-originals cps
                             (source-origins-from (len cps) position))
           (code-point-list-fix cps))
    :induct (source-origins-from-induction cps position)
    :enable (source-originals
             source-origins-from
             acl2::maybe-natp-fix
             len
             nfix
             fix)
    :prep-lemmas
    ((defun source-origins-from-induction (cps position)
       (if (endp cps)
           position
         (source-origins-from-induction (cdr cps)
                                        (+ 1 (nfix position)))))))

  (defrulel source-originals-of-repeat-nil
    (equal (source-originals cps (repeat count nil))
           nil)
    :induct (source-originals-of-repeat-nil-induction cps count)
    :enable (source-originals repeat acl2::maybe-natp-fix)
    :prep-lemmas
    ((defun source-originals-of-repeat-nil-induction (cps count)
       (if (or (endp cps) (zp count))
           nil
         (source-originals-of-repeat-nil-induction (cdr cps)
                                                   (- count 1))))))

  (defthm-nested-text-with-isolates-origins-flag
    (defthm source-originals-of-nested-atom-with-isolates
      (equal (source-originals
              (nested-atom-with-isolates atom order ver)
              (nested-atom-with-isolates-origins atom position order ver))
             (nested-atom-code-points atom))
      :flag nested-atom-with-isolates-origins)
    (defthm source-originals-of-nested-atom-list-with-isolates
      (equal (source-originals
              (nested-atom-list-with-isolates atoms order ver)
              (nested-atom-list-with-isolates-origins atoms position
                                                      order ver))
             (nested-atom-list-code-points atoms))
      :flag nested-atom-list-with-isolates-origins)
    (defthm source-originals-of-nested-text-with-isolates
      (equal (source-originals
              (nested-text-with-isolates text order ver)
              (nested-text-with-isolates-origins text position order ver))
             (nested-text-code-points text))
      :flag nested-text-with-isolates-origins)
    (defthm source-originals-of-nested-run-with-isolates
      (equal (source-originals
              (nested-run-with-isolates run order ver)
              (nested-run-with-isolates-origins run position order ver))
             (nested-run-code-points run))
      :flag nested-run-with-isolates-origins)
    (defthm source-originals-of-nested-run-list-with-isolates
      (equal (source-originals
              (nested-run-list-with-isolates runs order ver)
              (nested-run-list-with-isolates-origins runs position
                                                     order ver))
             (nested-run-list-code-points runs))
      :flag nested-run-list-with-isolates-origins)
    :hints (("Goal"
             :in-theory (enable source-atom-with-isolates
                                source-atom-with-isolates-origins
                                source-originals
                                acl2::maybe-natp-fix)
             :expand ((nested-atom-with-isolates-origins atom position
                                                         order ver)
                      (nested-atom-with-isolates atom order ver)
                      (nested-atom-code-points atom)
                      (nested-atom-list-with-isolates-origins atoms position
                                                              order ver)
                      (nested-atom-list-with-isolates atoms order ver)
                      (nested-atom-list-code-points atoms)
                      (nested-text-with-isolates-origins text position
                                                         order ver)
                      (nested-text-with-isolates text order ver)
                      (nested-text-code-points text)
                      (nested-run-with-isolates-origins run position
                                                        order ver)
                      (nested-run-with-isolates run order ver)
                      (nested-run-code-points run)
                      (nested-run-list-with-isolates-origins runs position
                                                             order ver)
                      (nested-run-list-with-isolates runs order ver)
                      (nested-run-list-code-points runs))))))
