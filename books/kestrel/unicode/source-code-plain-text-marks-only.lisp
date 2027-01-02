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

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/typed-lists/boolean-listp" :dir :system))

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
     an empty atom would join the two tokens.")
   (xdoc::p
    "The converted text is the text with three changes only,
     which the last part of this book states as a theorem:
     a whitespace atom loses its U+200E and its U+200F;
     a whitespace atom that had nothing else becomes one U+200E;
     and one U+200E is put before some atoms before which it is allowed,
     as the first code point of the atom if it is white space.
     @(tsee marks-only-conversion-marks-of-lines) says
     before which atoms the conversion puts a mark,
     @(tsee conversion-line-list-code-points-with-marks)
     makes those changes in a text,
     and the theorem
     @('code-points-of-marks-only-plain-text-conversion-of-lines')
     says that the result is the converted text.
     So the converted text and the text are the same
     apart from U+200E and U+200F, whatever the lines are:
     this is the theorem
     @('remove-implicit-marks-of-marks-only-plain-text-conversion-of-lines').
     For a computer language, this is the ground for a proof
     that the conversion changes nothing but white space."))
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The converted text, from the text and the places of the marks.

(define conversion-atom-code-points-with-mark ((atom conversion-atom-p)
                                               (mark booleanp))
  :returns (cps code-point-listp)
  :short "The code points of an atom
          after the conversion to plain text that puts only marks,
          given whether a mark is wanted before the atom."
  :long
  (xdoc::topstring
   (xdoc::p
    "A whitespace atom loses its U+200E LEFT-TO-RIGHT MARK
     and its U+200F RIGHT-TO-LEFT MARK.
     One U+200E is put before the code points
     if the mark is wanted and the atom allows a mark before it,
     and also if the atom is white space that is left
     with no code point after it had one.
     This function is this library's own."))
  (b* (((conversion-atom atom))
       ((source-atom satom) atom.atom)
       (whitespace (equal (source-atom-kind-kind satom.kind) :whitespace))
       (cps (if whitespace
                (remove-implicit-marks satom.code-points)
              satom.code-points)))
    (if (or (and mark atom.mark-allowed)
            (and whitespace
                 (endp cps)
                 (consp satom.code-points)))
        (cons #x200E cps)
      cps))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define conversion-atom-list-code-points-with-marks ((atoms
                                                      conversion-atom-listp)
                                                     (marks boolean-listp))
  :returns (cps code-point-listp)
  :short "The code points of a list of atoms
          after the conversion to plain text that puts only marks,
          given, for each atom, whether a mark is wanted before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee conversion-atom-code-points-with-mark).
     No mark is wanted before an atom
     for which the second list has no element.
     This function is this library's own."))
  (if (endp atoms)
      nil
    (append (conversion-atom-code-points-with-mark
             (car atoms)
             (and (consp marks) (car marks) t))
            (conversion-atom-list-code-points-with-marks (cdr atoms)
                                                         (cdr marks))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv conversion-atom-list-code-points-with-marks
    :hints (("Goal"
             :induct (conversion-atom-list-code-points-with-marks atoms
                                                                  marks)
             :expand ((conversion-atom-list-code-points-with-marks
                       (conversion-atom-list-fix atoms)
                       marks)
                      (conversion-atom-list-code-points-with-marks
                       atoms
                       (acl2::boolean-list-fix marks)))
             :in-theory
             (enable conversion-atom-list-code-points-with-marks
                     acl2::boolean-list-fix
                     acl2::bool-fix
                     default-cdr)))))

;;;;;;;;;;;;;;;;;;;;

(define conversion-line-list-code-points-with-marks ((lines
                                                      conversion-line-listp)
                                                     (marks boolean-listp))
  :returns (cps code-point-listp)
  :short "The code points of a list of lines
          after the conversion to plain text that puts only marks,
          given, for each atom of the lines,
          whether a mark is wanted before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second list has an element for each atom of the first line,
     then for each atom of the second line, and so on.
     The characters that end the lines are as they are.
     See @(tsee conversion-atom-code-points-with-mark).
     This function is this library's own."))
  (b* (((when (endp lines)) nil)
       ((conversion-line line) (car lines)))
    (append (conversion-atom-list-code-points-with-marks line.atoms marks)
            (and line.terminator
                 (list (code-point-fix line.terminator)))
            (conversion-line-list-code-points-with-marks
             (cdr lines)
             (nthcdr (len line.atoms) marks))))
  :hooks nil ; done below

  ///

  (defrulel nthcdr-of-boolean-list-fix
    (equal (nthcdr n (acl2::boolean-list-fix x))
           (acl2::boolean-list-fix (nthcdr n x)))
    :induct (nthcdr n x)
    :enable (nthcdr acl2::boolean-list-fix default-cdr))

  (fty::deffixequiv conversion-line-list-code-points-with-marks
    :hints (("Goal"
             :induct (conversion-line-list-code-points-with-marks lines
                                                                  marks)
             :expand ((conversion-line-list-code-points-with-marks
                       (conversion-line-list-fix lines)
                       marks)
                      (conversion-line-list-code-points-with-marks
                       lines
                       (acl2::boolean-list-fix marks)))
             :in-theory
             (enable conversion-line-list-code-points-with-marks)))))

;;;;;;;;;;;;;;;;;;;;

(define marks-only-conversion-marks-of-atoms ((atoms conversion-atom-listp)
                                              (terminator
                                               code-point-option-p)
                                              (needs-mark booleanp)
                                              (ver versionp))
  :returns (mv (marks boolean-listp)
               (new-needs-mark booleanp))
  :short "For each atom of a line of source code, or of the rest of a line,
          whether the conversion to plain text that puts only marks
          puts a mark before it, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of
     @(tsee marks-only-plain-text-conversion-of-line),
     and the second result is its last result.
     A mark is put before an atom when one is needed
     and the atom allows it;
     one is needed after an atom as
     @(tsee corrected-plain-text-conversion-of-atoms) says,
     whose tests these are.
     The theorem
     @('code-points-of-corrected-plain-text-conversion-of-atoms')
     says that the conversion puts its marks at these places."))
  (b* (((when (endp atoms)) (mv nil (and needs-mark t)))
       ((conversion-atom catom) (car atoms))
       ((source-atom atom) catom.atom)
       (whitespace (equal (source-atom-kind-kind atom.kind) :whitespace))
       (cps (if whitespace
                (remove-implicit-marks atom.code-points)
              atom.code-points))
       (insert (and needs-mark catom.mark-allowed))
       (needs-mark (and needs-mark (not catom.mark-allowed)))
       (next? (conversion-atoms-next-code-point (cdr atoms) terminator))
       (followed (and next?
                      (not (equal (bidi-class-kind
                                   (code-point-bidi-class next? ver))
                                  :paragraph-separator))))
       (needs-mark (or needs-mark
                       (and followed
                            (atom-needs-mark-after-p cps ver))))
       ((mv marks-rest needs-mark)
        (marks-only-conversion-marks-of-atoms (cdr atoms)
                                              terminator
                                              needs-mark
                                              ver)))
    (mv (cons insert marks-rest) needs-mark))
  :hooks (:fix)

  ///

  (defret true-listp-of-marks-only-conversion-marks-of-atoms
    (true-listp marks)
    :rule-classes :type-prescription
    :hints (("Goal" :induct t)))

  (defret len-of-marks-only-conversion-marks-of-atoms
    (equal (len marks)
           (len atoms))
    :hints (("Goal"
             :induct t
             :in-theory (enable len fix)))))

;;;;;;;;;;;;;;;;;;;;

(define marks-only-conversion-marks-of-lines ((lines conversion-line-listp)
                                              (needs-mark booleanp)
                                              (ver versionp))
  :returns (marks boolean-listp)
  :short "For each atom of the lines of a source code text,
          whether the conversion to plain text that puts only marks
          puts a mark before it, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of
     @(tsee marks-only-plain-text-conversion-of-lines).
     The result has an element for each atom of the first line,
     then for each atom of the second line, and so on:
     see @(tsee marks-only-conversion-marks-of-atoms)."))
  (b* (((when (endp lines)) nil)
       ((conversion-line line) (car lines))
       ((mv marks needs-mark)
        (marks-only-conversion-marks-of-atoms line.atoms
                                              line.terminator
                                              needs-mark
                                              ver))
       (needs-mark
        (and needs-mark
             (not (and line.terminator
                       (equal (bidi-class-kind
                               (code-point-bidi-class line.terminator ver))
                              :paragraph-separator))))))
    (append marks
            (marks-only-conversion-marks-of-lines (cdr lines)
                                                  needs-mark
                                                  ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrule code-points-of-corrected-plain-text-conversion-of-atoms
  :short "The atoms of a line after the conversion that puts only marks
          have the code points of the atoms with the three changes,
          and the marks are put where
          @(tsee marks-only-conversion-marks-of-atoms) says."
  (b* (((mv & new-atoms new-needs-mark)
        (corrected-plain-text-conversion-of-atoms atoms
                                                  terminator
                                                  needs-mark
                                                  t
                                                  ver))
       ((mv marks needs-mark-after)
        (marks-only-conversion-marks-of-atoms atoms
                                              terminator
                                              needs-mark
                                              ver)))
    (and (equal (conversion-atom-list-code-points new-atoms)
                (conversion-atom-list-code-points-with-marks atoms marks))
         (equal new-needs-mark
                needs-mark-after)))
  :induct (marks-only-conversion-marks-of-atoms atoms
                                                terminator
                                                needs-mark
                                                ver)
  :enable (corrected-plain-text-conversion-of-atoms
           marks-only-conversion-marks-of-atoms
           conversion-atom-list-code-points
           conversion-atom-list-code-points-with-marks
           conversion-atom-code-points-with-mark))

;;;;;;;;;;;;;;;;;;;;

(defruledl conversion-atom-list-code-points-with-marks-of-append
  (implies (equal (len marks1) (len atoms))
           (equal (conversion-atom-list-code-points-with-marks
                   atoms
                   (append marks1 marks2))
                  (conversion-atom-list-code-points-with-marks atoms
                                                               marks1)))
  :induct (conversion-atom-list-code-points-with-marks atoms marks1)
  :enable (conversion-atom-list-code-points-with-marks len append))

(defruledl nthcdr-of-len-of-append
  (equal (nthcdr (len x) (append x y))
         y)
  :induct (len x)
  :enable (nthcdr len append fix))

(defruledl nthcdr-of-len-and-append
  (implies (equal (len x) n)
           (equal (nthcdr n (append x y))
                  y))
  :enable nthcdr-of-len-of-append)

(defrule code-points-of-marks-only-plain-text-conversion-of-lines
  :short "The lines after the conversion that puts only marks
          have the code points of the lines with the three changes,
          and the marks are put where
          @(tsee marks-only-conversion-marks-of-lines) says."
  (b* (((mv & & new-lines)
        (marks-only-plain-text-conversion-of-lines lines needs-mark ver)))
    (equal (conversion-line-list-code-points new-lines)
           (conversion-line-list-code-points-with-marks
            lines
            (marks-only-conversion-marks-of-lines lines needs-mark ver))))
  :induct (marks-only-conversion-marks-of-lines lines needs-mark ver)
  :enable (marks-only-plain-text-conversion-of-lines
           corrected-plain-text-conversion-of-lines
           corrected-plain-text-conversion-of-line
           marks-only-conversion-marks-of-lines
           conversion-line-list-code-points
           conversion-line-list-code-points-with-marks
           conversion-atom-list-code-points-with-marks-of-append
           nthcdr-of-len-and-append))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The converted text and the text are the same
; apart from U+200E and U+200F.

(defrulel remove-implicit-marks-of-append
  (equal (remove-implicit-marks (append x y))
         (append (remove-implicit-marks x)
                 (remove-implicit-marks y)))
  :induct (remove-implicit-marks x)
  :enable (remove-implicit-marks append))

(defrulel remove-implicit-marks-of-remove-implicit-marks
  (equal (remove-implicit-marks (remove-implicit-marks x))
         (remove-implicit-marks x))
  :induct (remove-implicit-marks x)
  :enable remove-implicit-marks)

(defrulel remove-implicit-marks-of-cons
  (equal (remove-implicit-marks (cons cp x))
         (if (member (code-point-fix cp) '(#x200E #x200F))
             (remove-implicit-marks x)
           (cons (code-point-fix cp)
                 (remove-implicit-marks x))))
  :expand (remove-implicit-marks (cons cp x)))

(defrule remove-implicit-marks-of-conversion-atom-code-points-with-mark
  (equal (remove-implicit-marks
          (conversion-atom-code-points-with-mark atom mark))
         (remove-implicit-marks
          (source-atom->code-points (conversion-atom->atom atom))))
  :enable conversion-atom-code-points-with-mark)

(defrule remove-implicit-marks-of-conversion-atom-list-code-points-with-marks
  (equal (remove-implicit-marks
          (conversion-atom-list-code-points-with-marks atoms marks))
         (remove-implicit-marks (conversion-atom-list-code-points atoms)))
  :induct (conversion-atom-list-code-points-with-marks atoms marks)
  :enable (conversion-atom-list-code-points-with-marks
           conversion-atom-list-code-points))

(defrule remove-implicit-marks-of-conversion-line-list-code-points-with-marks
  (equal (remove-implicit-marks
          (conversion-line-list-code-points-with-marks lines marks))
         (remove-implicit-marks (conversion-line-list-code-points lines)))
  :induct (conversion-line-list-code-points-with-marks lines marks)
  :enable (conversion-line-list-code-points-with-marks
           conversion-line-list-code-points))

(defrule remove-implicit-marks-of-marks-only-plain-text-conversion-of-lines
  :short "The lines after the conversion that puts only marks
          and the lines before it have the same code points,
          apart from U+200E and U+200F."
  (b* (((mv & & new-lines)
        (marks-only-plain-text-conversion-of-lines lines needs-mark ver)))
    (equal (remove-implicit-marks
            (conversion-line-list-code-points new-lines))
           (remove-implicit-marks
            (conversion-line-list-code-points lines)))))
