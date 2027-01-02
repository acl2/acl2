; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-plain-text")
(include-book "../source-code-plain-text-corrected")
(include-book "../source-code-plain-text-marks-only")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a check that is run by hand.  It evaluates,
; on every small line of source code over a few characters,
; three statements that UTS #55, Section 5.2, makes
; of its conversion to plain text
; (function plain-text-conversion-of-atoms):
;
; 1. The algorithm is idempotent: the conversion of a converted line
;    is that line.
;
; 2. A converted line has the same appearance as the line
;    when both are displayed as UTS #55, Section 4.1, says.
;
; 3. If the algorithm emits no error for a line, the converted line
;    is displayed by the Unicode Bidirectional Algorithm,
;    as a paragraph from left to right, in the order of Section 4.1.
;
; The display of Section 4.1 is the basic ordering
; with the atoms from left to right.  The check takes it in the two ways
; of the book ../source-code-ordering: with the equivalent isolate insertion
; (function basic-ordering-with-isolates-order), and with each atom
; displayed alone (function basic-ordering-order), for which rule L1
; of the algorithm applies at the end of each atom.
; Two displays are compared as the lists of the characters from left to right,
; each with the parity of its level, without the characters
; that are not seen: those that rule X9 of the algorithm removes,
; the isolate formatting characters, and the two implicit marks
; U+200E and U+200F.
;
; Nothing is proved about the three statements.
;
; The first check is on lines of two atoms.  An atom is
; - a whitespace atom of one or two characters among the space, the tab
;   and U+200E LEFT-TO-RIGHT MARK, before which a mark can be put;
; - a numeric atom of one or two characters among the digit 1
;   and the letter a;
; - a comment content atom of one or two characters among
;   the nine of *plain-text-conversion-check-alphabet*,
;   before which no mark can be put;
; - another atom of one or two characters among eight
;   (*plain-text-conversion-check-other-alphabet*).
; Before a numeric atom or another atom a mark can be put or not:
; both are taken.  That is 258 atoms and 66,564 lines.
; Each line is taken three times: ended by U+000A (line feed),
; whose bidirectional class is B; ended by U+2028 LINE SEPARATOR,
; whose class is WS; and at the end of the text.  That is 199,692 cases.
;
; To run it for a version, which takes a few seconds:
;
;   (include-book "kestrel/unicode/tools/plain-text-conversion-check"
;                 :dir :system)
;   (unicode::plain-text-conversion-check (unicode::version-v18.0.0))
;
; The result is a list of pairs of a keyword and a number:
;
;   :cases              The cases.
;   :errors             Those for which the algorithm emits an error.
;   :not-idempotent     Those whose converted line is changed
;                       by a second conversion.
;   :stray              Those in which an atom has a PDI that matches
;                       no isolate initiator of the atom.  With the
;                       isolates inserted, such a PDI ends the isolate
;                       of its atom: the line is one of those that
;                       the two descriptions of the basic ordering
;                       display in different orders.
;   :appearance         Of the cases that are not counted under :stray,
;                       those in which the line and the converted line
;                       differ when they are displayed
;                       with the isolates inserted.
;   :appearance-other   Of those, the cases in which no comment content
;                       atom ends with white space.
;   :plain              Of the cases without an error that are not counted
;                       under :stray, those in which the converted line
;                       as plain text differs from the converted line
;                       displayed with the isolates inserted.
;   :appearance-alone   As :appearance, with each atom displayed alone.
;   :plain-alone        As :plain, with each atom displayed alone.
;   :stray-appearance   As :appearance, for the cases counted under :stray.
;   :stray-plain        As :plain, for the cases counted under :stray.
;
; and, under :examples, up to four cases of each of the kinds
; :not-idempotent, :appearance, :appearance-other and :plain,
; each as the list of its kind, its atoms and the character
; that ends the line.  An atom is shown as its kind, its code points,
; and whether a mark can be put before it.
;
; The second check is on lines of three atoms with two more characters:
; U+0661 ARABIC-INDIC DIGIT ONE, whose bidirectional class is AN,
; and the overrides U+202D and U+202E (classes LRO and RLO).
; The atoms are the 29 of *plain-text-conversion-check-digit-atoms*;
; that is 24,389 lines, each ended by U+000A.
;
;   (unicode::plain-text-conversion-check-digits nil
;                                                (unicode::version-v18.0.0))
;   (unicode::plain-text-conversion-check-digits t
;                                                (unicode::version-v18.0.0))
;
; With nil the algorithm is that of UTS #55.  With t it is the loop
; over the atoms of the conversion with the changes, which is not
; in UTS #55 (function corrected-plain-text-conversion-of-atoms
; of the book ../source-code-plain-text-corrected): the test of the end
; of an atom also stops at AN, the test of the start of an atom
; before which no mark can be put also stops at LRO and RLO,
; and such an atom is an error if it starts with a nonspacing mark
; or a European terminator.  The result has the same keys.
;
; The third check is on lines with brackets.  UTS #55, Section 5.2.1,
; says that a line with a bracket in a delimiter can be converted
; without an error and be displayed in another order as plain text,
; and that an implementation may signal an error for such a line
; by checking, after the conversion, that the two brackets of every
; bracket pair that rule N0 of the algorithm sets to R are in one atom
; (function plain-text-bracket-warning-p of the book
; ../source-code-plain-text-brackets).  The check counts the lines
; that are displayed in another order and for which that test passes.
; The lines are those of two atoms.  An atom is
; - a whitespace atom that is a space, before which a mark can be put;
; - another atom of one to three characters among the six
;   of *plain-text-conversion-check-bracket-alphabet*,
;   before which a mark can be put or not;
; - a comment content atom of one to three of those characters,
;   before which no mark can be put.
; That is 775 atoms and 600,625 lines, each ended by U+000A.
;
;   (unicode::plain-text-conversion-check-brackets
;    (unicode::version-v18.0.0))
;
; The result is a list of pairs of a keyword and a number:
;
;   :cases             The lines.
;   :errors            Those for which the algorithm emits an error.
;   :plain             Of the others, those in which the converted line
;                      as plain text differs from the converted line
;                      displayed with the isolates inserted.
;   :warnings          Of the lines without an error, those for which
;                      the test of Section 5.2.1 fails.
;   :plain-unwarned    Of the lines counted under :plain, those for which
;                      that test passes.
;   :warned-same       Of the lines counted under :warnings,
;                      those that are not counted under :plain.
;   :mismatches        Of the lines without an error, those in which
;                      a bracket pair to which rule N0 gives a direction
;                      has its two brackets in two atoms, and one of the two
;                      is at a level of the other direction when its atom
;                      is displayed alone (function basic-ordering-levels).
;   :plain-unmatched   Of the lines counted under :plain,
;                      those that are not counted under :mismatches.
;   :mismatched-same   Of the lines counted under :mismatches,
;                      those that are not counted under :plain.
;   :bracket-errors    Of the lines without an error, those for which
;                      the conversion with the changes reports an error
;                      for a bracket pair (function
;                      plain-text-bracket-error-p): a bracket of an atom
;                      with a character from right to left is paired
;                      with a bracket of another atom.
;   :plain-unreported  Of the lines counted under :plain,
;                      those that are not counted under :bracket-errors.
;   :reported-same     Of the lines counted under :bracket-errors,
;                      those that are not counted under :plain.
;
; and, under :examples, up to four lines counted under :plain-unwarned
; and up to four counted under :plain-unmatched.
; The condition of :mismatches is not in UTS #55: it is here to show
; what the lines that the test of Section 5.2.1 passes have in common.
; It holds of the lines counted under :plain and of no other on these
; lines, and not on lines with longer atoms: the same counts
; are taken on 312,400 lines whose first atom has one or two characters
; among the letter a, U+05D0 and the two opening brackets, and whose
; second atom has one to five among U+05D0 and the four brackets,
; each before which a mark can be put or not:
;
;   (unicode::plain-text-conversion-check-long-brackets
;    (unicode::version-v18.0.0))
;
; The fourth check has a character of each bidirectional class
; but B, and no bracket.  The lines are those of two atoms, each ended
; by U+000A.  An atom is a whitespace atom that is a space, a tab
; or U+200E; or another atom of one or two characters among the 22
; of *plain-text-conversion-check-class-alphabet*, before which a mark
; can be put or not; or a comment content atom of one or two
; of those characters.  That is 1,521 atoms and 2,313,441 lines.
;
;   (unicode::plain-text-conversion-check-classes nil
;                                                 (unicode::version-v18.0.0))
;   (unicode::plain-text-conversion-check-classes t
;                                                 (unicode::version-v18.0.0))
;
; With nil the algorithm is that of UTS #55 and with t the conversion
; with the changes, as for the second check.  A run takes
; about two minutes.  The result is a list of pairs of a keyword
; and a number:
;
;   :cases             The lines.
;   :errors            Those for which the algorithm emits an error.
;   :not-idempotent    Those whose converted line is changed
;                      by a second conversion.
;   :plain-isolates    Of the lines without an error, those in which
;                      the converted line as plain text differs from
;                      the converted line displayed with the isolates.
;   :plain-alone       The same, for the converted line displayed
;                      with each atom alone.
;   :plain-both        Of the lines without an error, those in which
;                      it differs from both.
;   :plain-isolates-other  Of the lines counted under :plain-isolates,
;                      those in which no atom has a PDI that matches
;                      no isolate initiator of the atom.
;   :plain-alone-other Of the lines counted under :plain-alone, those
;                      in which no comment content atom ends
;                      with white space.
;   :appearance-other  Of the lines without an error in which no atom
;                      has such a PDI and no comment content atom ends
;                      with white space, those in which the line
;                      and the converted line differ when they are
;                      displayed with the isolates inserted.
;
; and, under :examples, up to four lines counted under :plain-both.
; The same counts are taken on the 328,509 lines of three atoms
; of one character, for which a run takes about fifteen seconds:
;
;   (unicode::plain-text-conversion-check-classes-of-three
;    nil (unicode::version-v18.0.0))
;   (unicode::plain-text-conversion-check-classes-of-three
;    t (unicode::version-v18.0.0))
;
; The fourth check has a third way, with :marks-only in place of nil or t:
; the conversion that puts only marks into the text
; (book ../source-code-plain-text-marks-only), which is not in UTS #55
; and leaves each comment as it is.
;
;   (unicode::plain-text-conversion-check-classes
;    :marks-only (unicode::version-v18.0.0))
;   (unicode::plain-text-conversion-check-classes-of-three
;    :marks-only (unicode::version-v18.0.0))
;
; The converted line as plain text is then compared with the two displays
; of the converted line in which each comment content atom is taken
; as another atom, which is displayed from left to right:
; these are the counts from :plain-isolates to :plain-alone-other.
; The count :appearance-other is taken with the comments as they are.
; There are two more counts, and up to four lines counted under the second
; are under :examples:
;
;   :notes             Of the lines without an error, those with a note:
;                      a comment content atom of the converted line
;                      is a paragraph from right to left
;                      when it is displayed alone.
;   :plain-both-unnoted  Of the lines without an error and without a note,
;                      those in which the converted line as plain text
;                      differs from both displays of the converted line
;                      with its comments as they are.
;
; The counts for each supported version are in the section "Validation"
; of ../README.md.  When this book is certified, the first check runs
; on the lines whose atoms have one character, 3,072 cases,
; the second on the lines of two atoms, 841 cases, both ways,
; the third on the 13,924 lines whose atoms have U+05D0
; and the parentheses only, and the fourth on the 4,761 lines
; whose atoms have one character, in the three ways.

(program)

;;;;;;;;;;;;;;;;;;;; the displays

; Check if a code point is not seen: it is an implicit mark,
; or rule X9 removes it, or it is an isolate formatting character.

(defun plain-text-conversion-check-unseen-p (cp ver)
  (or (member cp '(#x200E #x200F))
      (member-eq (bidi-class-kind (code-point-bidi-class cp ver))
                 '(:left-to-right-embedding
                   :right-to-left-embedding
                   :left-to-right-override
                   :right-to-left-override
                   :pop-directional-format
                   :boundary-neutral
                   :left-to-right-isolate
                   :right-to-left-isolate
                   :first-strong-isolate
                   :pop-directional-isolate))))

; The characters that are seen, from left to right,
; each with the parity of its level:
; from the positions in the order of display,
; the code points and the levels of a text.

(defun plain-text-conversion-check-shown (order cps levels ver)
  (b* (((when (endp order)) nil)
       (position (car order))
       (cp (nth position cps))
       (level (nth position levels))
       (rest (plain-text-conversion-check-shown (cdr order) cps levels ver)))
    (if (plain-text-conversion-check-unseen-p cp ver)
        rest
      (cons (cons cp (and level (oddp level))) rest))))

; A line with the isolates inserted, with each atom alone,
; and as plain text.

(defun plain-text-conversion-check-with-isolates (atoms ver)
  (b* ((order (atom-order-left-to-right))
       (direction (paragraph-direction-first-strong)))
    (plain-text-conversion-check-shown
     (basic-ordering-with-isolates-order atoms order direction ver)
     (source-atom-list-code-points atoms)
     (basic-ordering-with-isolates-levels atoms order direction ver)
     ver)))

(defun plain-text-conversion-check-alone (atoms ver)
  (b* ((order (atom-order-left-to-right)))
    (plain-text-conversion-check-shown
     (basic-ordering-order atoms order ver)
     (source-atom-list-code-points atoms)
     (basic-ordering-levels atoms order ver)
     ver)))

(defun plain-text-conversion-check-plain (cps ver)
  (b* ((direction (paragraph-direction-left-to-right)))
    (plain-text-conversion-check-shown
     (bidi-display-order cps direction ver)
     cps
     (bidi-levels cps direction ver)
     ver)))

;;;;;;;;;;;;;;;;;;;; the two algorithms

; The conversion of the atoms of a line: that of UTS #55,
; or the loop over the atoms of the conversion with the changes.

(defun plain-text-conversion-check-convert (variant atoms terminator ver)
  (cond ((eq variant :marks-only)
         (corrected-plain-text-conversion-of-atoms atoms terminator nil t ver))
        (variant
         (corrected-plain-text-conversion-of-atoms atoms
                                                   terminator
                                                   nil
                                                   nil
                                                   ver))
        (t (plain-text-conversion-of-atoms atoms terminator nil ver))))

;;;;;;;;;;;;;;;;;;;; one case

; Check if a list of code points has a PDI
; that matches no isolate initiator of the list.
; The second argument is the number of isolate initiators
; that can still be matched.

(defun plain-text-conversion-check-stray-p (cps open ver)
  (b* (((when (endp cps)) nil)
       (kind (bidi-class-kind (code-point-bidi-class (car cps) ver))))
    (cond ((member-eq kind '(:left-to-right-isolate
                             :right-to-left-isolate
                             :first-strong-isolate))
           (plain-text-conversion-check-stray-p (cdr cps) (1+ open) ver))
          ((eq kind :pop-directional-isolate)
           (or (zp open)
               (plain-text-conversion-check-stray-p (cdr cps)
                                                    (1- open)
                                                    ver)))
          (t (plain-text-conversion-check-stray-p (cdr cps) open ver)))))

(defun plain-text-conversion-check-line-stray-p (atoms ver)
  (and (consp atoms)
       (or (plain-text-conversion-check-stray-p
            (source-atom->code-points (conversion-atom->atom (car atoms)))
            0
            ver)
           (plain-text-conversion-check-line-stray-p (cdr atoms) ver))))

; Check if a comment content atom of a line ends with white space.

(defun plain-text-conversion-check-comment-ends-white-p (atoms ver)
  (and (consp atoms)
       (or (b* (((source-atom atom) (conversion-atom->atom (car atoms))))
             (and (equal (source-atom-kind-kind atom.kind) :comment-content)
                  (consp atom.code-points)
                  (eq (bidi-class-kind
                       (code-point-bidi-class (car (last atom.code-points))
                                              ver))
                      :white-space)))
           (plain-text-conversion-check-comment-ends-white-p (cdr atoms)
                                                             ver))))

; An atom as it is shown in an example.

(defun plain-text-conversion-check-show (atoms)
  (b* (((when (endp atoms)) nil)
       ((conversion-atom catom) (car atoms))
       ((source-atom atom) catom.atom))
    (cons (list (source-atom-kind-kind atom.kind)
                atom.code-points
                catom.mark-allowed)
          (plain-text-conversion-check-show (cdr atoms)))))

; Add one to the count of a key, and keep the case as an example
; if the key has fewer than four.

(defun plain-text-conversion-check-count-examples (key examples)
  (cond ((endp examples) 0)
        ((eq (car (car examples)) key)
         (1+ (plain-text-conversion-check-count-examples key
                                                         (cdr examples))))
        (t (plain-text-conversion-check-count-examples key (cdr examples)))))

(defun plain-text-conversion-check-add (key example counts)
  (b* ((counts (put-assoc-eq key (1+ (cdr (assoc-eq key counts))) counts))
       ((unless example) counts)
       (examples (cdr (assoc-eq :examples counts)))
       ((unless (< (plain-text-conversion-check-count-examples key examples)
                   4))
        counts))
    (put-assoc-eq :examples (cons (cons key example) examples) counts)))

(defun plain-text-conversion-check-case (variant atoms terminator ver counts)
  (b* (((mv error new &)
        (plain-text-conversion-check-convert variant atoms terminator ver))
       ((mv & again &)
        (plain-text-conversion-check-convert variant new terminator ver))
       (example (list (plain-text-conversion-check-show atoms) terminator))
       (old-atoms (conversion-atom-list-atoms atoms))
       (new-atoms (conversion-atom-list-atoms new))
       (stray (plain-text-conversion-check-line-stray-p atoms ver))
       (new-isolates (plain-text-conversion-check-with-isolates new-atoms ver))
       (new-alone (plain-text-conversion-check-alone new-atoms ver))
       (plain (plain-text-conversion-check-plain
               (conversion-atom-list-code-points new)
               ver))
       (appearance (not (equal new-isolates
                               (plain-text-conversion-check-with-isolates
                                old-atoms ver))))
       (appearance-alone (not (equal new-alone
                                     (plain-text-conversion-check-alone
                                      old-atoms ver))))
       (plain-differs (and (not error) (not (equal plain new-isolates))))
       (plain-alone (and (not error) (not (equal plain new-alone))))
       (counts (plain-text-conversion-check-add :cases nil counts))
       (counts (if error
                   (plain-text-conversion-check-add :errors nil counts)
                 counts))
       (counts (if (equal again new)
                   counts
                 (plain-text-conversion-check-add :not-idempotent
                                                  example
                                                  counts)))
       ((when stray)
        (b* ((counts (plain-text-conversion-check-add :stray nil counts))
             (counts (if appearance
                         (plain-text-conversion-check-add :stray-appearance
                                                          nil
                                                          counts)
                       counts)))
          (if plain-differs
              (plain-text-conversion-check-add :stray-plain nil counts)
            counts)))
       (counts (if appearance
                   (plain-text-conversion-check-add :appearance
                                                    example
                                                    counts)
                 counts))
       (counts (if (and appearance
                        (not (plain-text-conversion-check-comment-ends-white-p
                              atoms ver)))
                   (plain-text-conversion-check-add :appearance-other
                                                    example
                                                    counts)
                 counts))
       (counts (if plain-differs
                   (plain-text-conversion-check-add :plain example counts)
                 counts))
       (counts (if appearance-alone
                   (plain-text-conversion-check-add :appearance-alone
                                                    nil
                                                    counts)
                 counts)))
    (if plain-alone
        (plain-text-conversion-check-add :plain-alone nil counts)
      counts)))

(defconst *plain-text-conversion-check-counts*
  '((:cases . 0)
    (:errors . 0)
    (:not-idempotent . 0)
    (:stray . 0)
    (:appearance . 0)
    (:appearance-other . 0)
    (:plain . 0)
    (:appearance-alone . 0)
    (:plain-alone . 0)
    (:stray-appearance . 0)
    (:stray-plain . 0)
    (:examples . nil)))

;;;;;;;;;;;;;;;;;;;; the atoms

; The lists of exactly N elements of an alphabet,
; and those of 1 to N elements.

(defun plain-text-conversion-check-prepend (cp lists)
  (if (endp lists)
      nil
    (cons (cons cp (car lists))
          (plain-text-conversion-check-prepend cp (cdr lists)))))

(defun plain-text-conversion-check-prepend-each (alphabet lists)
  (if (endp alphabet)
      nil
    (append (plain-text-conversion-check-prepend (car alphabet) lists)
            (plain-text-conversion-check-prepend-each (cdr alphabet) lists))))

(defun plain-text-conversion-check-lists (alphabet n)
  (if (zp n)
      (list nil)
    (plain-text-conversion-check-prepend-each
     alphabet
     (plain-text-conversion-check-lists alphabet (1- n)))))

(defun plain-text-conversion-check-lists-up-to (alphabet n)
  (if (zp n)
      nil
    (append (plain-text-conversion-check-lists-up-to alphabet (1- n))
            (plain-text-conversion-check-lists alphabet n))))

; The atoms of a kind with the code points of each list of a list,
; before which a mark can be put or not, as each element
; of a list of Booleans says.

(defun plain-text-conversion-check-atoms-with (cps kind allowed)
  (if (endp allowed)
      nil
    (cons (make-conversion-atom
           :atom (make-source-atom :code-points cps :kind kind)
           :mark-allowed (car allowed))
          (plain-text-conversion-check-atoms-with cps kind (cdr allowed)))))

(defun plain-text-conversion-check-atoms-of (lists kind allowed)
  (if (endp lists)
      nil
    (append (plain-text-conversion-check-atoms-with (car lists) kind allowed)
            (plain-text-conversion-check-atoms-of (cdr lists) kind allowed))))

; The letter a (class L), U+05D0 HEBREW LETTER ALEF (R), the space (WS),
; the digit 1 (EN), U+202B RIGHT-TO-LEFT EMBEDDING (RLE),
; U+202C POP DIRECTIONAL FORMATTING (PDF), U+2067 RIGHT-TO-LEFT ISOLATE (RLI),
; U+2069 POP DIRECTIONAL ISOLATE (PDI) and the tab (S).

(defconst *plain-text-conversion-check-alphabet*
  '(#x0061 #x05D0 #x0020 #x0031 #x202B #x202C #x2067 #x2069 #x0009))

; Without the space and the tab, and with the plus sign (ES).

(defconst *plain-text-conversion-check-other-alphabet*
  '(#x0061 #x05D0 #x0031 #x002B #x202B #x202C #x2067 #x2069))

; The atoms of at most N characters.

(defun plain-text-conversion-check-atoms (n)
  (append
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to '(#x0020 #x0009 #x200E) n)
    (source-atom-kind-whitespace)
    '(t))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to '(#x0031 #x0061) n)
    (source-atom-kind-numeric)
    '(t nil))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to
     *plain-text-conversion-check-alphabet* n)
    (source-atom-kind-comment-content)
    '(nil))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to
     *plain-text-conversion-check-other-alphabet* n)
    (source-atom-kind-other)
    '(t nil))))

; The atoms of the second check: a space; the digit 1;
; ten other atoms, with the letters, U+0661 ARABIC-INDIC DIGIT ONE,
; the plus sign, and a letter in an override that ends in the atom;
; and six comment content atoms, with a letter in an override
; that the atom leaves open.

(defconst *plain-text-conversion-check-digit-atoms*
  (append
   (plain-text-conversion-check-atoms-of '((#x0020))
                                         (source-atom-kind-whitespace)
                                         '(t))
   (plain-text-conversion-check-atoms-of '((#x0031))
                                         (source-atom-kind-numeric)
                                         '(t nil))
   (plain-text-conversion-check-atoms-of '((#x0061)
                                           (#x05D0)
                                           (#x0661)
                                           (#x002B)
                                           (#x202E #x0061 #x202C)
                                           (#x202E #x05D0 #x202C)
                                           (#x202D #x05D0 #x202C)
                                           (#x0661 #x0061)
                                           (#x0061 #x0661)
                                           (#x05D0 #x0661))
                                         (source-atom-kind-other)
                                         '(t nil))
   (plain-text-conversion-check-atoms-of '((#x0061)
                                           (#x05D0)
                                           (#x0661)
                                           (#x202E #x0061)
                                           (#x202E #x05D0)
                                           (#x202D #x05D0))
                                         (source-atom-kind-comment-content)
                                         '(nil))))

;;;;;;;;;;;;;;;;;;;; the lines

; The lines that start with the atoms of a list (in the opposite order)
; and go on with COUNT atoms of a list, each with each of the characters
; that end a line.

(defun plain-text-conversion-check-terminators (variant atoms terminators
                                                        ver counts)
  (if (endp terminators)
      counts
    (plain-text-conversion-check-terminators
     variant
     atoms
     (cdr terminators)
     ver
     (plain-text-conversion-check-case variant
                                       atoms
                                       (car terminators)
                                       ver
                                       counts))))

(mutual-recursion

 (defun plain-text-conversion-check-lines (variant start count all
                                                   terminators ver counts)
   (if (zp count)
       (plain-text-conversion-check-terminators variant
                                                (reverse start)
                                                terminators
                                                ver
                                                counts)
     (plain-text-conversion-check-next variant start count all all
                                       terminators ver counts)))

 (defun plain-text-conversion-check-next (variant start count atoms all
                                                  terminators ver counts)
   (if (endp atoms)
       counts
     (plain-text-conversion-check-next
      variant start count (cdr atoms) all terminators ver
      (plain-text-conversion-check-lines variant
                                         (cons (car atoms) start)
                                         (1- count)
                                         all
                                         terminators
                                         ver
                                         counts)))))

; The first check on the lines of two atoms of at most N characters each.

(defun plain-text-conversion-check-with (n ver)
  (plain-text-conversion-check-lines nil
                                     nil
                                     2
                                     (plain-text-conversion-check-atoms n)
                                     '(#x000A #x2028 nil)
                                     ver
                                     *plain-text-conversion-check-counts*))

(defun plain-text-conversion-check (ver)
  (plain-text-conversion-check-with 2 ver))

; The second check on the lines of COUNT atoms.

(defun plain-text-conversion-check-digits-with (variant count ver)
  (plain-text-conversion-check-lines variant
                                     nil
                                     count
                                     *plain-text-conversion-check-digit-atoms*
                                     '(#x000A)
                                     ver
                                     *plain-text-conversion-check-counts*))

(defun plain-text-conversion-check-digits (variant ver)
  (plain-text-conversion-check-digits-with variant 3 ver))

;;;;;;;;;;;;;;;;;;;; the third check: the brackets

; Check if a bracket pair of a list has a direction that is not
; the direction of the level of one of its two brackets
; in a list of the levels of the characters of the line.

(defun plain-text-conversion-check-mismatch-p (dpairs levels)
  (b* (((when (endp dpairs)) nil)
       ((directed-bracket-pair dpair) (car dpairs))
       (rtl (equal dpair.direction (bidi-class-right-to-left))))
    (or (and dpair.direction
             (or (not (equal (oddp (nfix (nth dpair.open levels))) rtl))
                 (not (equal (oddp (nfix (nth dpair.close levels))) rtl))))
        (plain-text-conversion-check-mismatch-p (cdr dpairs) levels))))

; One line, ended by U+000A.

(defun plain-text-conversion-check-bracket-case (atoms ver counts)
  (b* (((mv error new &)
        (plain-text-conversion-of-atoms atoms #x000A nil ver))
       (counts (plain-text-conversion-check-add :cases nil counts))
       ((when error) (plain-text-conversion-check-add :errors nil counts))
       (new-atoms (conversion-atom-list-atoms new))
       (plain (not (equal (plain-text-conversion-check-plain
                           (conversion-atom-list-code-points new)
                           ver)
                          (plain-text-conversion-check-with-isolates
                           new-atoms ver))))
       (across (directed-pairs-across-atoms
                (plain-text-directed-bracket-pairs new ver)
                new))
       (warning (directed-pairs-with-direction-p
                 across
                 (bidi-class-right-to-left)))
       (mismatch (plain-text-conversion-check-mismatch-p
                  across
                  (basic-ordering-levels new-atoms
                                         (atom-order-left-to-right)
                                         ver)))
       (counts (if plain
                   (plain-text-conversion-check-add :plain nil counts)
                 counts))
       (counts (if warning
                   (plain-text-conversion-check-add :warnings nil counts)
                 counts))
       (counts (if (and plain (not warning))
                   (plain-text-conversion-check-add
                    :plain-unwarned
                    (list (plain-text-conversion-check-show atoms) #x000A)
                    counts)
                 counts))
       (counts (if (and warning (not plain))
                   (plain-text-conversion-check-add :warned-same nil counts)
                 counts))
       (counts (if mismatch
                   (plain-text-conversion-check-add :mismatches nil counts)
                 counts))
       (reported (plain-text-bracket-error-p new ver))
       (counts (if (and plain (not mismatch))
                   (plain-text-conversion-check-add
                    :plain-unmatched
                    (list (plain-text-conversion-check-show atoms) #x000A)
                    counts)
                 counts))
       (counts (if (and mismatch (not plain))
                   (plain-text-conversion-check-add :mismatched-same
                                                    nil
                                                    counts)
                 counts))
       (counts (if reported
                   (plain-text-conversion-check-add :bracket-errors
                                                    nil
                                                    counts)
                 counts))
       (counts (if (and plain (not reported))
                   (plain-text-conversion-check-add :plain-unreported
                                                    nil
                                                    counts)
                 counts)))
    (if (and reported (not plain))
        (plain-text-conversion-check-add :reported-same nil counts)
      counts)))

(defconst *plain-text-conversion-check-bracket-counts*
  '((:cases . 0)
    (:errors . 0)
    (:plain . 0)
    (:warnings . 0)
    (:plain-unwarned . 0)
    (:warned-same . 0)
    (:mismatches . 0)
    (:plain-unmatched . 0)
    (:mismatched-same . 0)
    (:bracket-errors . 0)
    (:plain-unreported . 0)
    (:reported-same . 0)
    (:examples . nil)))

; The letter a, U+05D0 HEBREW LETTER ALEF, the parentheses
; and the square brackets.

(defconst *plain-text-conversion-check-bracket-alphabet*
  '(#x0061 #x05D0 #x0028 #x0029 #x005B #x005D))

; The atoms of at most N characters of an alphabet.

(defun plain-text-conversion-check-bracket-atoms (alphabet n)
  (append
   (plain-text-conversion-check-atoms-of '((#x0020))
                                         (source-atom-kind-whitespace)
                                         '(t))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to alphabet n)
    (source-atom-kind-other)
    '(t nil))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to alphabet n)
    (source-atom-kind-comment-content)
    '(nil))))

; The lines of two atoms: a first atom with each second atom of a list,
; and each first atom of a list.

(defun plain-text-conversion-check-bracket-seconds (first seconds ver counts)
  (if (endp seconds)
      counts
    (plain-text-conversion-check-bracket-seconds
     first
     (cdr seconds)
     ver
     (plain-text-conversion-check-bracket-case (list first (car seconds))
                                               ver
                                               counts))))

(defun plain-text-conversion-check-bracket-firsts (firsts all ver counts)
  (if (endp firsts)
      counts
    (plain-text-conversion-check-bracket-firsts
     (cdr firsts)
     all
     ver
     (plain-text-conversion-check-bracket-seconds (car firsts)
                                                  all
                                                  ver
                                                  counts))))

(defun plain-text-conversion-check-brackets-with (alphabet n ver)
  (b* ((atoms (plain-text-conversion-check-bracket-atoms alphabet n)))
    (plain-text-conversion-check-bracket-firsts
     atoms
     atoms
     ver
     *plain-text-conversion-check-bracket-counts*)))

(defun plain-text-conversion-check-brackets (ver)
  (plain-text-conversion-check-brackets-with
   *plain-text-conversion-check-bracket-alphabet*
   3
   ver))

; The same counts on the lines of a first atom of one or two characters
; among the letter a, U+05D0 and the two opening brackets,
; and a second atom of one to five characters
; among U+05D0 and the four brackets.

(defun plain-text-conversion-check-long-brackets (ver)
  (plain-text-conversion-check-bracket-firsts
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to '(#x0061 #x05D0 #x0028 #x005B)
                                             2)
    (source-atom-kind-other)
    '(t nil))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to
     '(#x05D0 #x0028 #x0029 #x005B #x005D)
     5)
    (source-atom-kind-other)
    '(t nil))
   ver
   *plain-text-conversion-check-bracket-counts*))

;;;;;;;;;;;;;;;;;;;; the fourth check: all the classes

; One line, ended by U+000A.

(defun plain-text-conversion-check-class-case (variant atoms ver counts)
  (b* (((mv error new &)
        (plain-text-conversion-check-convert variant atoms #x000A ver))
       ((mv & again &)
        (plain-text-conversion-check-convert variant new #x000A ver))
       (counts (plain-text-conversion-check-add :cases nil counts))
       (counts (if (equal again new)
                   counts
                 (plain-text-conversion-check-add :not-idempotent
                                                  nil
                                                  counts)))
       ((when error) (plain-text-conversion-check-add :errors nil counts))
       (marks-only (eq variant :marks-only))
       (actual-atoms (conversion-atom-list-atoms new))
       (new-atoms (if marks-only
                      (conversion-atom-list-atoms
                       (conversion-atom-list-comments-as-other new))
                    actual-atoms))
       (isolates (plain-text-conversion-check-with-isolates new-atoms ver))
       (plain (plain-text-conversion-check-plain
               (conversion-atom-list-code-points new)
               ver))
       (differs-isolates (not (equal plain isolates)))
       (differs-alone
        (not (equal plain
                    (plain-text-conversion-check-alone new-atoms ver))))
       (actual-isolates
        (if marks-only
            (plain-text-conversion-check-with-isolates actual-atoms ver)
          isolates))
       (note (and marks-only
                  (not (comment-atoms-left-to-right-p new ver))))
       (counts (if note
                   (plain-text-conversion-check-add :notes nil counts)
                 counts))
       (counts (if (and marks-only
                        (not note)
                        (not (equal plain actual-isolates))
                        (not (equal plain
                                    (plain-text-conversion-check-alone
                                     actual-atoms
                                     ver))))
                   (plain-text-conversion-check-add
                    :plain-both-unnoted
                    (list (plain-text-conversion-check-show atoms) #x000A)
                    counts)
                 counts))
       (stray (plain-text-conversion-check-line-stray-p atoms ver))
       (white (plain-text-conversion-check-comment-ends-white-p atoms ver))
       (counts (if differs-isolates
                   (plain-text-conversion-check-add :plain-isolates
                                                    nil
                                                    counts)
                 counts))
       (counts (if differs-alone
                   (plain-text-conversion-check-add :plain-alone nil counts)
                 counts))
       (counts (if (and differs-isolates differs-alone)
                   (plain-text-conversion-check-add
                    :plain-both
                    (list (plain-text-conversion-check-show atoms) #x000A)
                    counts)
                 counts))
       (counts (if (and differs-isolates (not stray))
                   (plain-text-conversion-check-add :plain-isolates-other
                                                    nil
                                                    counts)
                 counts))
       (counts (if (and differs-alone (not white))
                   (plain-text-conversion-check-add :plain-alone-other
                                                    nil
                                                    counts)
                 counts)))
    (if (and (not stray)
             (not white)
             (not (equal actual-isolates
                         (plain-text-conversion-check-with-isolates
                          (conversion-atom-list-atoms atoms)
                          ver))))
        (plain-text-conversion-check-add :appearance-other nil counts)
      counts)))

(defconst *plain-text-conversion-check-class-counts*
  '((:cases . 0)
    (:errors . 0)
    (:not-idempotent . 0)
    (:plain-isolates . 0)
    (:plain-alone . 0)
    (:plain-both . 0)
    (:plain-isolates-other . 0)
    (:plain-alone-other . 0)
    (:appearance-other . 0)
    (:notes . 0)
    (:plain-both-unnoted . 0)
    (:examples . nil)))

; A character of each bidirectional class but B:
; the letter a (L), U+05D0 (R), U+0627 ARABIC LETTER ALEF (AL),
; the digit 1 (EN), U+0661 ARABIC-INDIC DIGIT ONE (AN),
; the plus sign (ES), the percent sign (ET), the comma (CS),
; U+0300 COMBINING GRAVE ACCENT (NSM), U+200D ZERO WIDTH JOINER (BN),
; the tab (S), the space (WS), the exclamation mark (ON),
; and the nine explicit directional formatting characters,
; U+202A (LRE), U+202B (RLE), U+202D (LRO), U+202E (RLO), U+202C (PDF),
; U+2066 (LRI), U+2067 (RLI), U+2068 (FSI) and U+2069 (PDI).

(defconst *plain-text-conversion-check-class-alphabet*
  '(#x0061 #x05D0 #x0627 #x0031 #x0661 #x002B #x0025 #x002C #x0300 #x200D
    #x0009 #x0020 #x0021
    #x202A #x202B #x202D #x202E #x202C #x2066 #x2067 #x2068 #x2069))

; The atoms of at most N of those characters.

(defun plain-text-conversion-check-class-atoms (n)
  (append
   (plain-text-conversion-check-atoms-of '((#x0020) (#x0009) (#x200E))
                                         (source-atom-kind-whitespace)
                                         '(t))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to
     *plain-text-conversion-check-class-alphabet*
     n)
    (source-atom-kind-other)
    '(t nil))
   (plain-text-conversion-check-atoms-of
    (plain-text-conversion-check-lists-up-to
     *plain-text-conversion-check-class-alphabet*
     n)
    (source-atom-kind-comment-content)
    '(nil))))

; The lines of two atoms: a first atom with each second atom of a list,
; and each first atom of a list.

(defun plain-text-conversion-check-class-seconds (variant first seconds
                                                          ver counts)
  (if (endp seconds)
      counts
    (plain-text-conversion-check-class-seconds
     variant
     first
     (cdr seconds)
     ver
     (plain-text-conversion-check-class-case variant
                                             (list first (car seconds))
                                             ver
                                             counts))))

(defun plain-text-conversion-check-class-firsts (variant firsts all
                                                         ver counts)
  (if (endp firsts)
      counts
    (plain-text-conversion-check-class-firsts
     variant
     (cdr firsts)
     all
     ver
     (plain-text-conversion-check-class-seconds variant
                                                (car firsts)
                                                all
                                                ver
                                                counts))))

(defun plain-text-conversion-check-classes-with (variant n ver)
  (b* ((atoms (plain-text-conversion-check-class-atoms n)))
    (plain-text-conversion-check-class-firsts
     variant
     atoms
     atoms
     ver
     *plain-text-conversion-check-class-counts*)))

(defun plain-text-conversion-check-classes (variant ver)
  (plain-text-conversion-check-classes-with variant 2 ver))

; The lines of three atoms of one character.

(defun plain-text-conversion-check-class-thirds (variant first second thirds
                                                         ver counts)
  (if (endp thirds)
      counts
    (plain-text-conversion-check-class-thirds
     variant
     first
     second
     (cdr thirds)
     ver
     (plain-text-conversion-check-class-case
      variant
      (list first second (car thirds))
      ver
      counts))))

(defun plain-text-conversion-check-class-middles (variant first seconds all
                                                          ver counts)
  (if (endp seconds)
      counts
    (plain-text-conversion-check-class-middles
     variant
     first
     (cdr seconds)
     all
     ver
     (plain-text-conversion-check-class-thirds variant
                                               first
                                               (car seconds)
                                               all
                                               ver
                                               counts))))

(defun plain-text-conversion-check-class-starts (variant firsts all
                                                         ver counts)
  (if (endp firsts)
      counts
    (plain-text-conversion-check-class-starts
     variant
     (cdr firsts)
     all
     ver
     (plain-text-conversion-check-class-middles variant
                                                (car firsts)
                                                all
                                                all
                                                ver
                                                counts))))

(defun plain-text-conversion-check-classes-of-three (variant ver)
  (b* ((atoms (plain-text-conversion-check-class-atoms 1)))
    (plain-text-conversion-check-class-starts
     variant
     atoms
     atoms
     ver
     *plain-text-conversion-check-class-counts*)))

;;;;;;;;;;;;;;;;;;;; when the book is certified

(defun plain-text-conversion-check-numbers (keys counts)
  (if (endp keys)
      nil
    (cons (cdr (assoc-eq (car keys) counts))
          (plain-text-conversion-check-numbers (cdr keys) counts))))

; The first check on the atoms of one character, in the newest version.

(assert-event
 (b* ((counts (plain-text-conversion-check-with 1 (version-v18.0.0))))
   (equal (plain-text-conversion-check-numbers
           '(:cases :not-idempotent :appearance :plain)
           counts)
          '(3072 0 0 0))))

; The second check on the lines of two atoms, in the newest version:
; the algorithm of UTS #55 leaves lines that are displayed
; in another order as plain text, and the conversion with the changes
; leaves none.

(assert-event
 (b* ((ver (version-v18.0.0))
      (counts (plain-text-conversion-check-digits-with nil 2 ver))
      (variant-counts (plain-text-conversion-check-digits-with t 2 ver)))
   (and (equal (plain-text-conversion-check-numbers
                '(:cases :not-idempotent :appearance)
                counts)
               '(841 0 0))
        (< 0 (cdr (assoc-eq :plain counts)))
        (equal (plain-text-conversion-check-numbers
                '(:cases :not-idempotent :appearance :plain)
                variant-counts)
               '(841 0 0 0)))))

; The third check on the lines whose atoms have U+05D0 and the parentheses,
; in the newest version: the test of UTS #55, Section 5.2.1, passes 106
; of the 138 lines that are displayed in another order as plain text,
; and the conversion with the changes reports them all.

(assert-event
 (b* ((counts (plain-text-conversion-check-brackets-with
               '(#x05D0 #x0028 #x0029)
               3
               (version-v18.0.0))))
   (equal (plain-text-conversion-check-numbers
           '(:cases :errors :plain :warnings :plain-unwarned :warned-same
             :mismatches :plain-unmatched :mismatched-same
             :plain-unreported)
           counts)
          '(13924 3750 138 32 106 0 138 0 0 0))))

; The fourth check on the 4,761 lines whose atoms have one character,
; in the newest version: the algorithm of UTS #55 converts 20 of them
; without an error that are displayed in another order as plain text,
; and the conversion with the changes none.
; The conversion that puts only marks converts none either
; that is displayed in another order than with each comment
; from left to right; 152 lines have a note, and none without a note
; is displayed in another order than the basic ordering.

(assert-event
 (b* ((ver (version-v18.0.0))
      (keys '(:cases :errors :not-idempotent :plain-isolates :plain-alone
              :plain-both :appearance-other)))
   (and (equal (plain-text-conversion-check-numbers
                keys
                (plain-text-conversion-check-classes-with nil 1 ver))
               '(4761 1308 0 20 20 20 0))
        (equal (plain-text-conversion-check-numbers
                keys
                (plain-text-conversion-check-classes-with t 1 ver))
               '(4761 1538 0 0 0 0 0))
        (equal (plain-text-conversion-check-numbers
                (append keys '(:notes :plain-both-unnoted))
                (plain-text-conversion-check-classes-with :marks-only 1 ver))
               '(4761 1839 0 0 0 0 0 152 0)))))
