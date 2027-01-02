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
(include-book "../syntax/token-tree-printer")

(include-book "kestrel/unicode/source-code-plain-text-marks-only" :dir :system)

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ display-conversion
  :parents (display)
  :short "The conversion of a source unit to plain text
          that puts only marks into the text."
  :long
  (xdoc::topstring
   (xdoc::p
    "A program that displays text with the Unicode Bidirectional Algorithm
     alone, and knows nothing of the atoms of source code,
     can display a line of source code in another order
     than the order of the code.
     UTS #55, Section 5.2, has a conversion to plain text:
     it puts characters into the text so that such a program
     displays each line in the order of the code.
     The Unicode library has a form of that conversion
     that puts nothing but U+200E LEFT-TO-RIGHT MARK into the text
     and leaves each comment as it is
     (see @(see unicode::marks-only-plain-text-conversion)).
     This book applies it to the lines of a source unit
     (see @(see display-lines)):
     @(tsee source-unit-marks-only-conversion) gives the converted lines,
     and @(tsee source-unit-marks-only-text) their text.")
   (xdoc::p
    "By the definition of the conversion in the Unicode library
     (see @(tsee unicode::corrected-plain-text-conversion-of-atoms)),
     the converted text differs from the text in three ways only:")
   (xdoc::ul
    (xdoc::li
     "A whitespace atom loses its U+200E
      and its U+200F RIGHT-TO-LEFT MARK;
      if it had nothing else, one U+200E is kept.")
    (xdoc::li
     "A whitespace atom can get one U+200E at its start.")
    (xdoc::li
     "An atom that is not white space
      can get one U+200E before it,
      if a mark is allowed before the atom:
      that is so for the first atom of a lexeme,
      but for a shebang
      and for the lexeme after a period that follows a plain integer
      (see @(tsee lexeme+span-list-display-chunks))."))
   (xdoc::p
    "U+200E and U+200F are white space for the lexer,
     so these changes are made in white space
     or where two lexemes meet.
     The converted text is meant to have the tokens of the text,
     with other spans.
     @(tsee source-unit-conversion-keeps-tokens-p) checks this
     for a source unit: it lexes the converted text
     (see @(tsee source-unit-after-marks-only-conversion))
     and compares the tokens, without their spans.
     This book has no proof that the check succeeds
     on every source unit that the lexer makes;
     the tests run the check on examples.")
   (xdoc::p
    "The conversion reports two things for each line
     (see @(see unicode::marks-only-plain-text-conversion)):
     an error, when the atoms of the converted line
     may still be displayed in another order;
     and a note, when only the inside of a comment
     is displayed otherwise than in the basic ordering of UTS #55.
     @(tsee source-unit-conversion-error-spans)
     and @(tsee source-unit-conversion-note-spans)
     give the spans of those lines.")
   (xdoc::p
    "The version of Unicode is an argument:
     it is the version of the program that displays the text,
     not the version of Unicode of the compiler."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lines of a source unit, for the Unicode library.

(define display-atom-list-conversion-atoms ((atoms display-atom-listp))
  :returns (conversion-atoms unicode::conversion-atom-listp)
  :short "The atoms of a list, as the Unicode library converts them."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each atom is without its span."))
  (b* ((atoms (display-atom-list-fix atoms))
       ((when (endp atoms)) nil))
    (cons (display-atom->atom (car atoms))
          (display-atom-list-conversion-atoms (cdr atoms))))
  :measure (len atoms))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-conversion-lines ((lines display-line-listp))
  :returns (conversion-lines unicode::conversion-line-listp)
  :short "The lines of a list, as the Unicode library converts them."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each line is its atoms and its terminator, without the spans."))
  (b* ((lines (display-line-list-fix lines))
       ((when (endp lines)) nil)
       ((display-line line) (car lines)))
    (cons (unicode::make-conversion-line
           :atoms (display-atom-list-conversion-atoms line.atoms)
           :terminator line.terminator)
          (display-line-list-conversion-lines (cdr lines))))
  :measure (len lines)

  ///

  (defret len-of-display-line-list-conversion-lines
    (equal (len conversion-lines)
           (len lines))
    :hints (("Goal"
             :induct t
             :in-theory (enable fix display-line-list-conversion-lines)))))

;;;;;;;;;;;;;;;;;;;;

(define conversion-line-list-text ((lines unicode::conversion-line-listp))
  :returns (text nat-listp
                 :hints (("Goal"
                          :induct t
                          :in-theory
                          (enable
                           conversion-line-list-text
                           unicode::nat-listp-when-code-point-listp))))
  :short "The text of a list of lines of the Unicode library:
          the code points of the atoms and of the terminator of each line,
          one line after the other."
  (b* ((lines (unicode::conversion-line-list-fix lines))
       ((when (endp lines)) nil)
       ((unicode::conversion-line line) (car lines)))
    (append (unicode::conversion-atom-list-code-points line.atoms)
            (and line.terminator
                 (list (unicode::code-point-fix line.terminator)))
            (conversion-line-list-text (cdr lines))))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conversion of a source unit.

(define source-unit-marks-only-conversion ((unit source-unitp)
                                           (ver unicode::versionp))
  :returns (mv (errors boolean-listp)
               (notes boolean-listp)
               (new-lines unicode::conversion-line-listp))
  :short "The lines of a source unit
          after the conversion to plain text that puts only marks,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first two results have, for each line of the source unit,
     whether the conversion reports an error for the line
     and whether it has a note for it:
     see @(see display-conversion).
     No mark is needed before the first line."))
  (unicode::marks-only-plain-text-conversion-of-lines
   (display-line-list-conversion-lines (source-unit-display-lines unit))
   nil
   ver))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-marks-only-text ((unit source-unitp)
                                     (ver unicode::versionp))
  :returns (text nat-listp)
  :short "The text of a source unit
          after the conversion to plain text that puts only marks,
          in a version of Unicode."
  (b* (((mv & & new-lines) (source-unit-marks-only-conversion unit ver)))
    (conversion-line-list-text new-lines)))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-flagged-spans ((lines display-line-listp)
                                         (flags boolean-listp))
  :returns (spans span-listp)
  :short "The spans of the lines of a list whose flags are set,
          given a flag for each line."
  :long
  (xdoc::topstring
   (xdoc::p
    "A line without a flag, in a list of flags that is too short,
     is not among the results."))
  (b* ((lines (display-line-list-fix lines))
       (flags (acl2::boolean-list-fix flags))
       ((when (endp lines)) nil)
       ((when (endp flags)) nil)
       (spans (display-line-list-flagged-spans (cdr lines) (cdr flags))))
    (if (car flags)
        (cons (display-line->span (car lines)) spans)
      spans))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-conversion-error-spans ((unit source-unitp)
                                            (ver unicode::versionp))
  :returns (spans span-listp)
  :short "The spans of the lines of a source unit
          for which the conversion to plain text that puts only marks
          reports an error, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The atoms of such a line, after the conversion,
     may be displayed in another order than the order of the code."))
  (b* (((mv errors & &) (source-unit-marks-only-conversion unit ver)))
    (display-line-list-flagged-spans (source-unit-display-lines unit)
                                     errors)))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-conversion-note-spans ((unit source-unitp)
                                           (ver unicode::versionp))
  :returns (spans span-listp)
  :short "The spans of the lines of a source unit
          for which the conversion to plain text that puts only marks
          has a note, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Such a line has a comment
     that is displayed from right to left in the basic ordering of UTS #55,
     and from left to right after the conversion."))
  (b* (((mv & notes &) (source-unit-marks-only-conversion unit ver)))
    (display-line-list-flagged-spans (source-unit-display-lines unit)
                                     notes)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tokens of the converted text.

(define source-unit-after-marks-only-conversion ((unit source-unitp)
                                                 (ver unicode::versionp))
  :returns (new-unit source-unit-resultp)
  :short "The source unit of the text of a source unit
          after the conversion to plain text that puts only marks,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The converted text is lexed and tokenized,
     in the edition and the version of the source unit and with its label.
     The result is an error if the lexer rejects the converted text.")
   (xdoc::p
    "The source text of the result records no removed carriage return:
     where the file of the source unit had
     a carriage return before a line feed,
     the bytes of the result have the line feed alone."))
  (b* (((source-unit unit))
       (text (source-unit-marks-only-text unit ver)))
    (source-unit-from-source-text
     (change-source-text unit.source :text text :crs nil)
     unit.edition
     unit.version
     unit.label)))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-conversion-keeps-tokens-p ((unit source-unitp)
                                               (ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check that the text of a source unit
          after the conversion to plain text that puts only marks
          has the tokens of the source unit, apart from their spans,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The check fails if the lexer rejects the converted text.
     The tokens include the doc comments
     (see @(tsee source-unit-tokens)).
     This is not the same as the same meaning:
     a macro of Rust can give the text of its tokens
     and the column of a token, which the marks change."))
  (b* ((new-unit (source-unit-after-marks-only-conversion unit ver))
       ((when (reserrp new-unit)) nil))
    (equal (token+span-list->token-list (source-unit-tokens new-unit))
           (token+span-list->token-list (source-unit-tokens unit))))
  :guard-hints
  (("Goal" :in-theory (enable source-unitp-when-result-not-error))))
