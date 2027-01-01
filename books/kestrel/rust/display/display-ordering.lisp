; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "display-lines")
(include-book "../syntax/text-direction-check")

(include-book "kestrel/unicode/source-code-ordering-theorem" :dir :system)

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ display-ordering
  :parents (display)
  :short "The order in which the lines of a source unit are displayed,
          and the findings of the display."
  :long
  (xdoc::topstring
   (xdoc::p
    "UTS #55, Section 4.1.2, gives the <i>basic ordering</i>
     of a line of source code:
     the atoms of the line are displayed one after the other,
     and each atom is displayed
     by the Unicode Bidirectional Algorithm as a paragraph of its own.
     The Unicode library has it for a line that is given as its atoms
     (see @(see unicode::source-code-ordering)).
     This book applies it to the lines of a source unit
     (see @(see display-lines)):
     @(tsee source-unit-basic-ordering-displays) gives each line
     as it is displayed.
     The version of Unicode is an argument.
     It is the version of the display,
     which need not be the version that the compiler has
     for the characters of identifiers.")
   (xdoc::p
    "UTS #55, Section 4.1.2.1, describes the basic ordering a second way,
     the <i>equivalent isolate insertion</i>:
     isolates are put around each atom and around the line,
     and the algorithm displays the result as one paragraph
     (see @(tsee source-unit-lines-with-isolates)).
     The two descriptions do not agree on every line.
     The Unicode library proves that they agree on each line
     that meets three conditions
     (see @(see unicode::isolate-insertion-theorem)),
     and that the first two conditions hold for a line no atom of which has
     an explicit directional formatting character
     or a paragraph separator
     (see @(tsee display-line-unformatted-p)).")
   (xdoc::p
    "The theorem of this book is that
     every line of a well-formed source unit is such a line
     when the source unit has no finding of three kinds
     (@(tsee display-line-list-unformatted-p-of-source-unit-display-lines)):")
   (xdoc::ul
    (xdoc::li
     "A finding of the two lints of rustc
      for the explicit directional formatting characters
      in comments and in literals
      (see @(tsee source-unit-text-direction-findings)).")
    (xdoc::li
     "A lexeme that the two lints do not look at
      and that has such a character.
      A shebang can be one: rustc does not report it.")
    (xdoc::li
     "A lexeme that has one of U+001C, U+001D and U+001E.
      The algorithm ends a paragraph at each of them,
      and they do not end a line."))
   (xdoc::p
    "So each line of such a source unit meets the first two conditions
     (@(tsee display-line-list-closed-p-of-source-unit-display-lines)),
     and a line of it that meets the third
     is displayed in the basic ordering after the isolate insertion
     (@(tsee display-line-with-isolates-order-when-unformatted)).")
   (xdoc::p
    "The last two kinds are findings of this book
     (see @(tsee display-finding-kind)
     and @(tsee source-unit-display-findings)),
     which has one more kind, not needed for the theorem:
     a comment, a literal or a shebang that has a line break
     other than a line feed.
     The display ends a line there, and the lexeme goes on:
     what is displayed on the next line,
     where code could be, is the rest of the comment,
     of the literal, or of the shebang."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The atoms of a line, for the Unicode library.

(define display-atom-list-source-atoms ((atoms display-atom-listp))
  :returns (source-atoms unicode::source-atom-listp)
  :short "The atoms of a list, as the Unicode library orders them."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each atom is taken without its span
     and without the flag that says
     whether a mark can be put before it:
     the ordering of UTS #55 needs
     the code points of an atom and its kind
     (see @(tsee unicode::source-atom))."))
  (b* ((atoms (display-atom-list-fix atoms))
       ((when (endp atoms)) nil))
    (cons (unicode::conversion-atom->atom (display-atom->atom (car atoms)))
          (display-atom-list-source-atoms (cdr atoms))))
  :measure (len atoms))

;;;;;;;;;;;;;;;;;;;;

(define display-line-source-atoms ((line display-linep))
  :returns (source-atoms unicode::source-atom-listp)
  :short "The atoms of a line, as the Unicode library orders them."
  (display-atom-list-source-atoms (display-line->atoms line)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The basic ordering and the equivalent isolate insertion.

(define display-line-basic-ordering-display ((line display-linep)
                                             (order unicode::atom-order-p)
                                             (ver unicode::versionp))
  :returns (displayed unicode::code-point-listp)
  :short "A line as it is displayed in the basic ordering,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has the code points of the atoms of the line
     from left to right, as UTS #55, Section 4.1.2, displays them
     (see @(tsee unicode::basic-ordering-display)).
     The terminator of the line is not in it.
     The second argument says whether the atoms are displayed
     from left to right or from right to left
     (see @(tsee unicode::atom-order))."))
  (unicode::basic-ordering-display (display-line-source-atoms line)
                                   order
                                   ver))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-basic-ordering-displays
  ((lines display-line-listp)
   (order unicode::atom-order-p)
   (ver unicode::versionp))
  :returns (displays true-listp :rule-classes :type-prescription)
  :short "Each line of a list as it is displayed in the basic ordering,
          in a version of Unicode."
  (b* ((lines (display-line-list-fix lines))
       ((when (endp lines)) nil))
    (cons (display-line-basic-ordering-display (car lines) order ver)
          (display-line-list-basic-ordering-displays (cdr lines) order ver)))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-basic-ordering-displays ((unit source-unitp)
                                             (order unicode::atom-order-p)
                                             (ver unicode::versionp))
  :returns (displays true-listp :rule-classes :type-prescription)
  :short "Each line of a source unit as it is displayed
          in the basic ordering of UTS #55, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The lines are those of @(tsee source-unit-display-lines).
     The result has, for each line, its code points from left to right
     (see @(tsee display-line-basic-ordering-display))."))
  (display-line-list-basic-ordering-displays (source-unit-display-lines unit)
                                             order
                                             ver))

;;;;;;;;;;;;;;;;;;;;

(define display-line-with-isolates ((line display-linep)
                                    (order unicode::atom-order-p)
                                    (ver unicode::versionp))
  :returns (cps unicode::code-point-listp)
  :short "A line after the equivalent isolate insertion,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has the code points of the atoms of the line,
     in the order of the text,
     with the isolates of UTS #55, Section 4.1.2.1, put in
     (see @(tsee unicode::basic-ordering-with-isolates)).
     The terminator of the line is not in it."))
  (unicode::basic-ordering-with-isolates (display-line-source-atoms line)
                                         order
                                         ver))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-with-isolates ((lines display-line-listp)
                                         (order unicode::atom-order-p)
                                         (ver unicode::versionp))
  :returns (new-lines true-listp :rule-classes :type-prescription)
  :short "Each line of a list after the equivalent isolate insertion,
          in a version of Unicode."
  (b* ((lines (display-line-list-fix lines))
       ((when (endp lines)) nil))
    (cons (display-line-with-isolates (car lines) order ver)
          (display-line-list-with-isolates (cdr lines) order ver)))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-lines-with-isolates ((unit source-unitp)
                                         (order unicode::atom-order-p)
                                         (ver unicode::versionp))
  :returns (lines true-listp :rule-classes :type-prescription)
  :short "Each line of a source unit after the equivalent isolate insertion
          of UTS #55, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The lines are those of @(tsee source-unit-display-lines).
     The result has, for each line, its code points with the isolates
     (see @(tsee display-line-with-isolates)):
     what the Unicode Bidirectional Algorithm is given,
     each line as a paragraph."))
  (display-line-list-with-isolates (source-unit-display-lines unit)
                                   order
                                   ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lines without explicit directional formatting characters
; and without paragraph separators.

(define display-line-unformatted-p ((line display-linep)
                                    (ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check that no atom of a line has
          an explicit directional formatting character
          or a paragraph separator, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee unicode::isolate-insertion-unformatted-atoms-p).
     The explicit directional formatting characters are
     U+202A to U+202E and U+2066 to U+2069.
     The paragraph separators are the characters
     of the bidirectional class @('B').
     An atom of the lines of a source unit has no newline character,
     so the paragraph separators that it can have
     are U+001C, U+001D and U+001E."))
  (unicode::isolate-insertion-unformatted-atoms-p
   (display-line-source-atoms line)
   ver))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-unformatted-p ((lines display-line-listp)
                                         (ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check that no atom of the lines of a list has
          an explicit directional formatting character
          or a paragraph separator, in a version of Unicode."
  (b* ((lines (display-line-list-fix lines))
       ((when (endp lines)) t))
    (and (display-line-unformatted-p (car lines) ver)
         (display-line-list-unformatted-p (cdr lines) ver)))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-closed-p ((lines display-line-listp)
                                    (order unicode::atom-order-p)
                                    (ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check that each line of a list meets the first two conditions
          of the theorems about the equivalent isolate insertion,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee unicode::isolate-insertion-closed-atoms-p):
     the embeddings, the overrides and the isolates of each atom
     end in the atom, which has no paragraph separator,
     and the white space at the end of the atom is in none of them."))
  (b* ((lines (display-line-list-fix lines))
       ((when (endp lines)) t))
    (and (unicode::isolate-insertion-closed-atoms-p
          (display-line-source-atoms (car lines))
          order
          ver)
         (display-line-list-closed-p (cdr lines) order ver)))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The findings of the display.

(fty::deftagsum display-finding-kind
  :short "Fixtype of the kinds of findings of the display."
  :long
  (xdoc::topstring
   (xdoc::p
    "A finding is a lexeme of a source unit.
     These findings are in addition to those of the two lints of rustc
     (see @(see text-direction-check)).
     There are three kinds
     (see @(tsee lexeme-display-finding-p)):")
   (xdoc::ul
    (xdoc::li
     "@(':direction'): a lexeme that the two lints do not look at
      and that has an explicit directional formatting character.
      The lints look at comments and at character and string literals.
      A shebang can have such a character, and rustc does not report it.
      When the two lints find nothing in a source unit
      that the lexer makes,
      the text after the shebang has none of these characters
      (see @(tsee no-text-direction-code-points-when-no-findings)).")
    (xdoc::li
     "@(':separator'): a lexeme that has
      U+001C INFORMATION SEPARATOR FOUR,
      U+001D INFORMATION SEPARATOR THREE
      or U+001E INFORMATION SEPARATOR TWO.
      These have the bidirectional class @('B') (Paragraph Separator):
      the Unicode Bidirectional Algorithm ends a paragraph at each.
      They are not newline characters
      (see @(tsee unicode::newline-character-p)),
      so a line of the display goes on after them.")
    (xdoc::li
     "@(':line-break'): a comment, a doc comment,
      a character or string literal of any kind,
      or a shebang, that has a newline character other than a line feed:
      U+000B LINE TABULATION, U+000C FORM FEED, U+000D CARRIAGE RETURN,
      U+0085 NEXT LINE, U+2028 LINE SEPARATOR
      or U+2029 PARAGRAPH SEPARATOR.
      The display ends a line at each newline character
      [UTS #55, Section 4.1.1], and the lexeme does not end there.
      What follows is displayed on a line of its own,
      and it is still part of the comment, of the literal,
      or of the shebang."))
   (xdoc::p
    "What rustc does with these characters,
     we have observed by running rustc 1.97.0,
     in the editions 2021 and 2024,
     on each of the nine characters
     in a line comment, a block comment, the two forms of a doc comment,
     a string literal, a raw string literal, a character literal,
     a shebang, and between two tokens.
     It reports nothing for the three separators
     in a comment, a literal or a shebang,
     and it rejects them between two tokens.
     It reports nothing for the newline characters
     other than the carriage return, wherever they are:
     a line comment, a doc comment and a shebang go on after them,
     to the next line feed.
     It rejects a carriage return that no line feed follows
     in a doc comment and in a literal,
     and it reports nothing for one in another comment,
     in a shebang, or between two tokens."))
  (:direction ())
  (:separator ())
  (:line-break ())
  :pred display-finding-kind-p)

;;;;;;;;;;;;;;;;;;;;

(define display-separator-code-points-p ((nats nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has
          one of U+001C, U+001D and U+001E."
  (cond ((endp nats) nil)
        ((and (<= #x1c (car nats))
              (<= (car nats) #x1e))
         t)
        (t (display-separator-code-points-p (cdr nats))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define display-line-break-code-points-p ((nats nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has
          a newline character other than a line feed."
  (cond ((endp nats) nil)
        ((and (unicode::code-point-p (car nats))
              (unicode::newline-character-p (car nats))
              (not (equal (car nats) #xa)))
         t)
        (t (display-line-break-code-points-p (cdr nats))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define lexeme-display-finding-p ((lexeme lexemep)
                                  (kind display-finding-kind-p))
  :returns (yes/no booleanp)
  :short "Check if a lexeme is a finding of a kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee display-finding-kind).
     The lexemes that the two lints of rustc look at are
     those for which @(tsee lexeme-text-direction-lint)
     gives a lint:
     a comment, a doc comment, and a character or string literal
     of any kind."))
  (b* ((nats (lexeme-code-points lexeme))
       (lint (lexeme-text-direction-lint lexeme)))
    (display-finding-kind-case
     kind
     :direction (and (not lint)
                     (text-direction-code-points-p nats))
     :separator (display-separator-code-points-p nats)
     :line-break (and (or lint
                          (equal (lexeme-kind lexeme) :shebang))
                      (display-line-break-code-points-p nats)))))

;;;;;;;;;;;;;;;;;;;;

(define lexeme+span-list-display-findings ((lexemes lexeme+span-listp)
                                           (kind display-finding-kind-p))
  :returns (findings lexeme+span-listp)
  :short "The lexemes of a list, with their spans,
          that are findings of a kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "The findings are in the order of the lexemes."))
  (b* ((lexemes (lexeme+span-list-fix lexemes))
       ((when (endp lexemes)) nil)
       (findings (lexeme+span-list-display-findings (cdr lexemes) kind)))
    (if (lexeme-display-finding-p (lexeme+span->lexeme (car lexemes)) kind)
        (cons (car lexemes) findings)
      findings))
  :measure (len lexemes))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-display-findings ((unit source-unitp)
                                      (kind display-finding-kind-p))
  :returns (findings lexeme+span-listp)
  :short "The lexemes of a source unit, with their spans,
          that are findings of a kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee display-finding-kind).
     The spans are offsets into the text of the source unit."))
  (lexeme+span-list-display-findings (source-unit->lexemes unit) kind))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The theorem: without findings of three kinds,
; no atom of the lines has an explicit directional formatting character
; or a paragraph separator.

; The two checks on code points, over a concatenation.

(defrulel text-direction-code-points-p-of-append
  (equal (text-direction-code-points-p (append x y))
         (or (text-direction-code-points-p x)
             (text-direction-code-points-p y)))
  :induct (text-direction-code-points-p x)
  :enable text-direction-code-points-p
  :expand (text-direction-code-points-p (append x y)))

(defrulel display-separator-code-points-p-of-append
  (equal (display-separator-code-points-p (append x y))
         (or (display-separator-code-points-p x)
             (display-separator-code-points-p y)))
  :induct (display-separator-code-points-p x)
  :enable display-separator-code-points-p
  :expand (display-separator-code-points-p (append x y)))

;;;;;;;;;;;;;;;;;;;;

; Lexemes without findings have none of these characters,
; and so does the text that they tile.

(defruledl no-formatting-in-lexemes-when-no-findings
  (implies (and (lexeme+span-listp lexemes)
                (not (lexeme+span-list-text-direction-findings lexemes))
                (not (lexeme+span-list-display-findings
                      lexemes
                      (display-finding-kind-direction)))
                (not (lexeme+span-list-display-findings
                      lexemes
                      (display-finding-kind-separator))))
           (and (not (text-direction-code-points-p
                      (lexeme+span-list-code-points lexemes)))
                (not (display-separator-code-points-p
                      (lexeme+span-list-code-points lexemes)))))
  :induct (lexeme+span-list-code-points lexemes)
  :enable (lexeme+span-list-code-points
           lexeme+span-list-text-direction-findings
           lexeme+span-list-display-findings
           lexeme-display-finding-p))

(defruledl source-unit-text-in-terms-of-lexemes
  (implies (source-unit-wfp unit)
           (equal (source-unit-text unit)
                  (lexeme+span-list-code-points (source-unit->lexemes unit)))))

(defruledl no-formatting-in-text-when-no-findings
  (implies (and (source-unit-wfp unit)
                (not (source-unit-text-direction-findings unit))
                (not (source-unit-display-findings
                      unit
                      (display-finding-kind-direction)))
                (not (source-unit-display-findings
                      unit
                      (display-finding-kind-separator))))
           (and (not (text-direction-code-points-p (source-unit-text unit)))
                (not (display-separator-code-points-p
                      (source-unit-text unit)))))
  :enable (source-unit-text-in-terms-of-lexemes
           source-unit-text-direction-findings
           source-unit-display-findings
           no-formatting-in-lexemes-when-no-findings)
  :disable lexeme+span-list-code-points-of-source-unit->lexemes)

;;;;;;;;;;;;;;;;;;;;

; Code points without these characters and without newline characters
; have no explicit directional formatting character
; and no paragraph separator, in any version of Unicode.

(defruledl bidi-unformatted-code-points-p-when-no-formatting
  (implies (and (unicode::code-point-listp cps)
                (not (text-direction-code-points-p cps))
                (not (display-separator-code-points-p cps))
                (display-newline-free-p cps))
           (unicode::bidi-unformatted-code-points-p cps ver))
  :induct (display-separator-code-points-p cps)
  :enable (text-direction-code-points-p
           display-separator-code-points-p
           display-newline-free-p
           unicode::bidi-unformatted-code-points-p
           unicode::bidi-explicit-formatting-p-alt-def))

;;;;;;;;;;;;;;;;;;;;

; So the atoms of the lines have none, when the text has none.

(defruledl display-atom-list-code-points-when-consp
  (implies (consp x)
           (equal (display-atom-list-code-points x)
                  (append (display-atom-code-points (car x))
                          (display-atom-list-code-points (cdr x)))))
  :enable display-atom-list-code-points)

(defruledl display-line-list-code-points-when-consp
  (implies (consp x)
           (equal (display-line-list-code-points x)
                  (append (display-line-code-points (car x))
                          (display-line-list-code-points (cdr x)))))
  :enable display-line-list-code-points)

(defruledl unformatted-atoms-p-of-display-atom-list-source-atoms
  (implies (and (display-atom-listp atoms)
                (display-atom-list-wfp atoms)
                (not (text-direction-code-points-p
                      (display-atom-list-code-points atoms)))
                (not (display-separator-code-points-p
                      (display-atom-list-code-points atoms))))
           (unicode::isolate-insertion-unformatted-atoms-p
            (display-atom-list-source-atoms atoms)
            ver))
  :induct (display-atom-list-source-atoms atoms)
  :enable (display-atom-list-source-atoms
           unicode::isolate-insertion-unformatted-atoms-p
           display-atom-wfp
           display-atom-code-points
           display-atom-list-code-points-when-consp
           bidi-unformatted-code-points-p-when-no-formatting))

(defruledl display-line-list-unformatted-p-when-no-formatting
  (implies (and (display-line-listp lines)
                (display-line-list-wfp lines)
                (not (text-direction-code-points-p
                      (display-line-list-code-points lines)))
                (not (display-separator-code-points-p
                      (display-line-list-code-points lines))))
           (display-line-list-unformatted-p lines ver))
  :induct (display-line-list-unformatted-p lines ver)
  :enable (display-line-list-unformatted-p
           display-line-unformatted-p
           display-line-source-atoms
           display-line-wfp
           display-line-code-points
           display-line-list-code-points-when-consp
           display-separator-code-points-p
           unformatted-atoms-p-of-display-atom-list-source-atoms))

;;;;;;;;;;;;;;;;;;;;

(defrule display-line-list-unformatted-p-of-source-unit-display-lines
  :short "No atom of the lines of a well-formed source unit
          without findings of three kinds has
          an explicit directional formatting character
          or a paragraph separator, in any version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The three kinds are the findings of the two lints of rustc
     (see @(tsee source-unit-text-direction-findings)),
     and the findings of this book of the kinds
     @(':direction') and @(':separator')
     (see @(tsee display-finding-kind)).
     A source unit may have findings of the kind @(':line-break').")
   (xdoc::p
    "Without these findings no lexeme has
     an explicit directional formatting character
     or one of U+001C, U+001D and U+001E.
     The lexemes of a well-formed source unit give back its text,
     and so do its lines,
     so no atom has one of these characters.
     No atom has a newline character,
     and the other paragraph separators are newline characters."))
  (implies (and (source-unit-wfp unit)
                (not (source-unit-text-direction-findings unit))
                (not (source-unit-display-findings
                      unit
                      (display-finding-kind-direction)))
                (not (source-unit-display-findings
                      unit
                      (display-finding-kind-separator))))
           (display-line-list-unformatted-p (source-unit-display-lines unit)
                                            ver))
  :enable (display-line-list-unformatted-p-when-no-formatting
           no-formatting-in-text-when-no-findings))

;;;;;;;;;;;;;;;;;;;;

(defrule display-line-list-closed-p-when-unformatted
  :short "Lines without explicit directional formatting characters
          and without paragraph separators
          meet the first two conditions of the theorems
          about the equivalent isolate insertion, in either atom order."
  (implies (display-line-list-unformatted-p lines ver)
           (display-line-list-closed-p lines order ver))
  :induct (display-line-list-closed-p lines order ver)
  :enable (display-line-list-closed-p
           display-line-unformatted-p)
  :expand (display-line-list-unformatted-p lines ver))

;;;;;;;;;;;;;;;;;;;;

(defrule display-line-list-closed-p-of-source-unit-display-lines
  :short "Each line of a well-formed source unit
          without findings of three kinds
          meets the first two conditions of the theorems
          about the equivalent isolate insertion,
          in either atom order and in any version of Unicode."
  (implies (and (source-unit-wfp unit)
                (not (source-unit-text-direction-findings unit))
                (not (source-unit-display-findings
                      unit
                      (display-finding-kind-direction)))
                (not (source-unit-display-findings
                      unit
                      (display-finding-kind-separator))))
           (display-line-list-closed-p (source-unit-display-lines unit)
                                       order
                                       ver))
  :enable display-line-list-closed-p-when-unformatted
  :restrict ((display-line-list-closed-p-when-unformatted ((ver ver)))))

;;;;;;;;;;;;;;;;;;;;

(defrule display-line-unformatted-p-when-member-equal
  :short "Each line of a list of lines
          without explicit directional formatting characters
          and without paragraph separators is such a line."
  (implies (and (member-equal line lines)
                (display-line-listp lines)
                (display-line-list-unformatted-p lines ver))
           (display-line-unformatted-p line ver))
  :induct (display-line-list-unformatted-p lines ver)
  :enable (display-line-list-unformatted-p member-equal))

;;;;;;;;;;;;;;;;;;;;

(defrule display-line-with-isolates-order-when-unformatted
  :short "A line without explicit directional formatting characters
          and without paragraph separators,
          if it meets the third condition of the theorems
          about the equivalent isolate insertion,
          is displayed after that insertion in the basic ordering."
  :long
  (xdoc::topstring
   (xdoc::p
    "The third condition is about the characters of the line
     to which rule L1 of the Unicode Bidirectional Algorithm
     gives the paragraph embedding level of the line:
     the white space at the end of the line,
     a tab, and the white space before a tab
     (see @(tsee unicode::isolate-insertion-reset-condition-p)).
     The conclusion says that the algorithm,
     applied to the line with the isolates,
     displays the characters of the line in the order of the basic ordering
     (see @(tsee unicode::basic-ordering-with-isolates-order)
     and @(tsee unicode::basic-ordering-order)).
     This is a theorem of the Unicode library, on the atoms of the line."))
  (b* ((atoms (display-line-source-atoms line)))
    (implies (and (display-line-unformatted-p line ver)
                  (unicode::isolate-insertion-reset-condition-p atoms
                                                                order
                                                                direction
                                                                ver))
             (equal (unicode::basic-ordering-with-isolates-order atoms
                                                                 order
                                                                 direction
                                                                 ver)
                    (unicode::basic-ordering-order atoms order ver))))
  :enable display-line-unformatted-p)
