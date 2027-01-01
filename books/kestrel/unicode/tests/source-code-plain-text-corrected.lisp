; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the conversion of source code to plain text
; with the four changes of this library, next to the algorithm
; of [UTS #55, Section 5.2].

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-plain-text-corrected")

; For the displays of a line.
(include-book "../tools/plain-text-conversion-check")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; Atoms: another atom, before which a mark can be put or not,
; and a whitespace atom, before which a mark can be put.

(defun other (allowed cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps :kind (source-atom-kind-other))
   :mark-allowed allowed))

(defun white (cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps
                           :kind (source-atom-kind-whitespace))
   :mark-allowed t))

; The conversion of the atoms of a line, ended by U+000A,
; by the algorithm of the specification; by the loop over the atoms
; with the changes; and by the conversion with the changes,
; which also looks at the bracket pairs.
; Each is the list of whether there is an error and of the atoms.

(defun published (atoms ver)
  (mv-let (error new needs-mark)
      (plain-text-conversion-of-atoms atoms #xA nil ver)
    (declare (ignore needs-mark))
    (list error new)))

(defun corrected (atoms ver)
  (mv-let (error new needs-mark)
      (corrected-plain-text-conversion-of-atoms atoms #xA nil nil ver)
    (declare (ignore needs-mark))
    (list error new)))

(defun corrected-line (atoms ver)
  (mv-let (error new needs-mark)
      (corrected-plain-text-conversion-of-line atoms #xA nil nil ver)
    (declare (ignore needs-mark))
    (list error new)))

; Two displays of the atoms of a line, with the atoms from left to right:
; with the isolates inserted, and as plain text in a paragraph
; from left to right.  Each is the list of the characters that are seen,
; from left to right, each with the parity of its level.

(defun with-isolates (atoms ver)
  (plain-text-conversion-check-with-isolates
   (conversion-atom-list-atoms atoms) ver))

(defun plain (atoms ver)
  (plain-text-conversion-check-plain
   (conversion-atom-list-code-points atoms) ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The example of [UTS #55, Section 5.2]: U+05EA U+05D5 := X;
; The conversion with the changes gives what the algorithm gives:
; a U+200E after the two Hebrew letters.

(defconst *statement*
  (list (other t '(#x5EA #x5D5))
        (white '(#x20))
        (other t '(#x3A #x3D))
        (white '(#x20))
        (other t '(#x58))
        (other t '(#x3B))))

(assert-in-all-versions
 (and (equal (corrected-line *statement* ver) (published *statement* ver))
      (equal (conversion-atom-list-code-points
              (second (corrected-line *statement* ver)))
             '(#x5EA #x5D5 #x200E #x20 #x3A #x3D #x20 #x58 #x3B))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The first change: the class AN in the test of the end of an atom.
; a U+0661 = U+05D0; where the identifier ends with
; U+0661 ARABIC-INDIC DIGIT ONE.  The algorithm puts no mark
; after the identifier, and the line is displayed in another order
; as plain text.  With the change a mark is put there,
; and the line is displayed in the basic ordering.

(defconst *digit*
  (list (other t '(#x61 #x661))
        (white '(#x20))
        (other t '(#x3D))
        (white '(#x20))
        (other t '(#x5D0))
        (other t '(#x3B))))

(assert-in-all-versions
 (b* (((list error new) (published *digit* ver))
      ((list corrected-error corrected-new) (corrected-line *digit* ver)))
   (and (not error)
        (equal (conversion-atom-list-code-points new)
               '(#x61 #x661 #x20 #x3D #x20 #x5D0 #x200E #x3B))
        (not (equal (plain new ver) (with-isolates new ver)))
        (not corrected-error)
        (equal (conversion-atom-list-code-points corrected-new)
               '(#x61 #x661 #x200E #x20 #x3D #x20 #x5D0 #x200E #x3B))
        (equal (plain corrected-new ver)
               (with-isolates corrected-new ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The second change: the overrides in the test of the start of an atom.
; U+05D0, then an atom before which no mark can be put:
; U+202E RIGHT-TO-LEFT OVERRIDE, the letter a
; and U+202C POP DIRECTIONAL FORMATTING.
; The algorithm emits no error, and as plain text the letter a
; is displayed before the Hebrew letter.  With the change it is an error.

(defconst *override*
  (list (other t '(#x5D0))
        (other nil '(#x202E #x61 #x202C))))

(assert-in-all-versions
 (and (equal (published *override* ver) (list nil *override*))
      (equal (with-isolates *override* ver) '((#x5D0 . t) (#x61 . t)))
      (equal (plain *override* ver) '((#x61 . t) (#x5D0 . t)))
      (first (corrected *override* ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The third change: an atom that starts with a nonspacing mark
; or with a European terminator.

; U+05D0, then an atom before which no mark can be put:
; U+0300 COMBINING GRAVE ACCENT and the letter a.
; The first character of that atom of one of the ten classes
; is the letter a: the algorithm emits no error.
; As plain text rule W1 gives the mark the class of the Hebrew letter,
; and the mark is displayed with it, from right to left;
; in its atom it is displayed from left to right.

(defconst *mark*
  (list (other t '(#x5D0))
        (other nil '(#x300 #x61))))

(assert-in-all-versions
 (and (equal (published *mark* ver) (list nil *mark*))
      (equal (with-isolates *mark* ver)
             '((#x5D0 . t) (#x300 . nil) (#x61 . nil)))
      (equal (plain *mark* ver)
             '((#x300 . t) (#x5D0 . t) (#x61 . nil)))
      (first (corrected *mark* ver))))

; U+05D0 and the digit 1, then an atom before which no mark can be put:
; the percent sign, of the class ET, and the letter a.
; The algorithm emits no error.  As plain text rule W5 makes
; the percent sign a part of the number, and it is displayed
; with the digit, before the Hebrew letter.

(defconst *terminator*
  (list (other t '(#x5D0 #x31))
        (other nil '(#x25 #x61))))

(assert-in-all-versions
 (and (equal (published *terminator* ver) (list nil *terminator*))
      (equal (with-isolates *terminator* ver)
             '((#x31 . nil) (#x5D0 . t) (#x25 . nil) (#x61 . nil)))
      (equal (plain *terminator* ver)
             '((#x31 . nil) (#x25 . nil) (#x5D0 . t) (#x61 . nil)))
      (first (corrected *terminator* ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fourth change: the bracket pairs of the converted line.

; The call f("U+05D0)U+05D1"), whose argument is a string
; with a closing parenthesis between two Hebrew letters.
; The loop over the atoms reports no error, with the changes or without,
; and the converted line is displayed in another order as plain text.
; The parenthesis of the string, an atom with characters
; from right to left, is paired with the one that opens the arguments:
; the conversion with the changes reports an error.

(defconst *call-with-string*
  (list (other t '(#x66))
        (other t '(#x28))
        (other t '(#x22))
        (other nil '(#x5D0 #x29 #x5D1))
        (other nil '(#x22))
        (other t '(#x29))))

(assert-in-all-versions
 (b* (((list error new) (corrected *call-with-string* ver)))
   (and (not error)
        (equal (published *call-with-string* ver) (list nil new))
        (not (equal (plain new ver) (with-isolates new ver)))
        (plain-text-bracket-error-p new ver)
        (not (plain-text-bracket-warning-p new ver))
        (equal (corrected-line *call-with-string* ver) (list t new)))))

; The example of [UTS #55, Section 5.2.1], R"( "U+05D0(U+05D1 )":
; an error too.

(defconst *raw-string*
  (list (other t '(#x52))
        (other nil '(#x22 #x28))
        (other nil '(#x22 #x5D0 #x28 #x5D1))
        (other nil '(#x29 #x22))))

(assert-in-all-versions
 (equal (corrected-line *raw-string* ver) (list t *raw-string*)))

; The call f(a), whose parentheses are in two atoms without a character
; from right to left, and a string whose text is U+05D0(U+05D1)U+05D2,
; with its two parentheses in one atom: no error.

(defconst *call*
  (list (other t '(#x66))
        (other t '(#x28))
        (other t '(#x61))
        (other t '(#x29))))

(defconst *string-with-pair*
  (list (other t '(#x22))
        (other nil '(#x5D0 #x28 #x5D1 #x29 #x5D2))
        (other nil '(#x22))))

(assert-in-all-versions
 (and (equal (corrected-line *call* ver) (list nil *call*))
      (equal (corrected-line *string-with-pair* ver)
             (list nil *string-with-pair*))))

; A line that the conversion with the changes reports
; and that is displayed in the basic ordering as plain text:
; the call f("U+05D0)"), whose string ends with a closing parenthesis.
; That parenthesis is paired with the one that opens the arguments,
; and rule N0 sets the two to L; alone, at the end of its atom,
; it is displayed from left to right too.
; The check of the bracket pairs does not tell this line
; from the one above.

(defconst *call-with-label*
  (list (other t '(#x66))
        (other t '(#x28))
        (other t '(#x22))
        (other nil '(#x5D0 #x29))
        (other nil '(#x22))
        (other t '(#x29))))

(assert-in-all-versions
 (b* (((list error new) (corrected *call-with-label* ver)))
   (and (not error)
        (equal (plain new ver) (with-isolates new ver))
        (equal (corrected-line *call-with-label* ver) (list t new)))))

; The search for the bracket pairs gives up at the 64th opening bracket
; that waits for its closing bracket: an error.

(assert-in-all-versions
 (and (not (plain-text-bracket-overflow-p (list (other t (repeat 63 #x28)))
                                          ver))
      (plain-text-bracket-overflow-p (list (other t (repeat 64 #x28))) ver)
      (plain-text-bracket-error-p (list (other t (repeat 64 #x28))) ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Two lines.  The first is U+05D0 and ends with U+2028 LINE SEPARATOR,
; which is not a paragraph separator: Needs_LRM stays set,
; and a mark is put before the letter b of the second line.
; The two conversions give the same lines, without an error.

(assert-in-all-versions
 (b* ((lines (list (make-conversion-line :atoms (list (other t '(#x5D0)))
                                         :terminator #x2028)
                   (make-conversion-line :atoms (list (other t '(#x62)))
                                         :terminator #xA)))
      ((mv errors new-lines)
       (corrected-plain-text-conversion-of-lines lines nil nil ver))
      ((mv published-errors published-lines)
       (plain-text-conversion-of-lines lines nil ver)))
   (and (equal errors '(nil nil))
        (equal published-errors '(nil nil))
        (equal new-lines published-lines)
        (equal (conversion-atom-list-code-points
                (conversion-line->atoms (second new-lines)))
               '(#x200E #x62)))))
