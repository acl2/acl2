; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-plain-text-corrected-theorem")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ marks-only-plain-text-conversion
  :parents (source-code-plain-text)
  :short "A conversion of source code to plain text
          that puts nothing but marks into the text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conversion to plain text of [UTS #55, Section 5.2]
     makes a text that is displayed as plain text
     in the order of the source code.
     It puts U+200E LEFT-TO-RIGHT MARK between atoms,
     and it puts U+2068 FIRST STRONG ISOLATE, U+2069 POP DIRECTIONAL ISOLATE
     and U+202C POP DIRECTIONAL FORMATTING into comments.
     The second is not always possible:
     a compiler can reject those characters in a comment,
     and the text of a comment can be part of a token.
     The conversion of this book leaves each comment as it is.
     It is @(tsee corrected-plain-text-conversion-of-line)
     with its flag @('marks-only'),
     so it has the four changes of
     @(see corrected-plain-text-conversion),
     without which some lines are displayed in another order
     and no error is reported.
     It is this library's own and is not in UTS #55.")
   (xdoc::p
    "Without the isolates, a comment is displayed from left to right,
     where the basic ordering of [UTS #55, Section 4.1.2]
     displays it in the direction of its first character
     with a strong direction.
     [UTS #55, Section 4.1.2] says of two editors
     that they display comments from left to right.
     The conversion gives two results for a line
     besides the converted atoms:")
   (xdoc::ul
    (xdoc::li
     "The <i>error</i> is that of
      @(tsee corrected-plain-text-conversion-of-line):
      the atoms of the line may be displayed in another order
      than the order of the source code.")
    (xdoc::li
     "The <i>note</i> says that a comment content atom of the line
      is a paragraph from right to left when it is displayed alone
      (see @(tsee comment-atoms-left-to-right-p)).
      The basic ordering displays that comment from right to left,
      and the converted line displays it from left to right."))
   (xdoc::p
    "Two theorems say what a line that is converted without an error
     is displayed as, under the conditions of
     @(see corrected-plain-text-conversion-display):
     as the basic ordering with each comment from left to right
     (@(tsee plain-text-display-after-marks-only-conversion-of-line));
     and, if there is no note, as the basic ordering itself
     (@(tsee
     plain-text-display-after-marks-only-conversion-of-line-without-note)).
     So with a note and without an error,
     the atoms are displayed in the order of the source code,
     and only the inside of a comment differs from the basic ordering.")
   (xdoc::p
    "A whitespace atom that has only marks becomes one U+200E.
     The conversion of UTS #55 removes the marks from white space,
     which makes such an atom empty.
     [UAX #31, Section 4.1] allows a mark only
     where two lexical elements have a boundary without it,
     and there the one mark that is kept changes nothing.
     In a language in which a mark is white space
     that separates two tokens,
     an empty atom would join the two tokens."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define marks-only-plain-text-conversion-of-line ((atoms
                                                   conversion-atom-listp)
                                                  (terminator
                                                   code-point-option-p)
                                                  (needs-mark booleanp)
                                                  (ver versionp))
  :returns (mv (error booleanp)
               (note booleanp)
               (new-atoms conversion-atom-listp)
               (new-needs-mark booleanp))
  :short "The atoms of a line of source code
          after the conversion to plain text that puts only marks,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of
     @(tsee corrected-plain-text-conversion-of-line),
     and so are the results, with the note
     (see @(see marks-only-plain-text-conversion)).
     This function is this library's own."))
  (b* (((mv error new-atoms needs-mark)
        (corrected-plain-text-conversion-of-line atoms
                                                 terminator
                                                 needs-mark
                                                 t
                                                 ver)))
    (mv error
        (not (comment-atoms-left-to-right-p new-atoms ver))
        new-atoms
        needs-mark))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define conversion-line-list-comment-notes ((lines conversion-line-listp)
                                            (ver versionp))
  :returns (notes boolean-listp)
  :short "The note of each line of a list:
          whether a comment content atom of the line
          is a paragraph from right to left when it is displayed alone,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is this library's own."))
  (if (endp lines)
      nil
    (cons (not (comment-atoms-left-to-right-p
                (conversion-line->atoms (car lines))
                ver))
          (conversion-line-list-comment-notes (cdr lines) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define marks-only-plain-text-conversion-of-lines ((lines
                                                    conversion-line-listp)
                                                   (needs-mark booleanp)
                                                   (ver versionp))
  :returns (mv (errors boolean-listp)
               (notes boolean-listp)
               (new-lines conversion-line-listp))
  :short "The lines of a source code text
          after the conversion to plain text that puts only marks,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of
     @(tsee corrected-plain-text-conversion-of-lines),
     and so are the results, with the note of each line.
     This function is this library's own."))
  (b* (((mv errors new-lines)
        (corrected-plain-text-conversion-of-lines lines needs-mark t ver)))
    (mv errors
        (conversion-line-list-comment-notes new-lines ver)
        new-lines))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule plain-text-display-after-marks-only-conversion-of-line
  :short "A line without explicit directional formatting
          that the conversion with only marks converts without an error
          is displayed as plain text in the basic ordering
          with each comment from left to right, under a condition."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conditions are those of
     @(see corrected-plain-text-conversion-display),
     but for the one on the comments."))
  (b* (((mv error & new-atoms &)
        (marks-only-plain-text-conversion-of-line atoms
                                                  terminator
                                                  needs-mark
                                                  ver)))
    (implies (and (conversion-atoms-regular-p atoms ver)
                  (not error)
                  (bidi-plain-p (conversion-atom-list-code-points new-atoms)
                                ver)
                  (conversion-atoms-end-right-to-left-p new-atoms ver))
             (equal (bidi-display
                     (conversion-atom-list-code-points new-atoms)
                     (paragraph-direction-left-to-right)
                     ver)
                    (basic-ordering-display
                     (conversion-atom-list-atoms
                      (conversion-atom-list-comments-as-other new-atoms))
                     (atom-order-left-to-right)
                     ver))))
  :enable (marks-only-plain-text-conversion-of-line
           corrected-plain-text-conversion-of-line
           plain-text-bracket-error-p-when-plain
           plain-text-display-when-self-contained-atoms-as-other)
  :disable (plain-text-display-when-self-contained-atoms
            plain-text-display-after-corrected-conversion
            (:e paragraph-direction-left-to-right)
            (:e atom-order-left-to-right)))

;;;;;;;;;;;;;;;;;;;;

(defrule plain-text-display-after-marks-only-conversion-of-line-without-note
  :short "A line without explicit directional formatting
          that the conversion with only marks converts
          without an error and without a note
          is displayed as plain text in the basic ordering,
          under a condition."
  (b* (((mv error note new-atoms &)
        (marks-only-plain-text-conversion-of-line atoms
                                                  terminator
                                                  needs-mark
                                                  ver)))
    (implies (and (conversion-atoms-regular-p atoms ver)
                  (not error)
                  (not note)
                  (bidi-plain-p (conversion-atom-list-code-points new-atoms)
                                ver)
                  (conversion-atoms-end-right-to-left-p new-atoms ver))
             (equal (bidi-display
                     (conversion-atom-list-code-points new-atoms)
                     (paragraph-direction-left-to-right)
                     ver)
                    (basic-ordering-display
                     (conversion-atom-list-atoms new-atoms)
                     (atom-order-left-to-right)
                     ver))))
  :enable marks-only-plain-text-conversion-of-line
  :disable ((:e paragraph-direction-left-to-right)
            (:e atom-order-left-to-right)))
