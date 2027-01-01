; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lines for the theorems about the display of a line
; that the conversion with the changes converts without an error.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-plain-text-corrected-theorem")

; For the atoms of the lines of the count.
(include-book "../tools/plain-text-conversion-check")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

(defun other (allowed cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps :kind (source-atom-kind-other))
   :mark-allowed allowed))

(defun white (cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps
                           :kind (source-atom-kind-whitespace))
   :mark-allowed t))

; The conditions of the theorem
; plain-text-display-after-corrected-conversion for a line ended
; by U+000A and its conversion, each as a Boolean:
; the atoms are regular; there is no error; the converted line is plain;
; each converted atom with a character from right to left
; asks for a mark after it; the bracket pairs are apart;
; each comment content atom is a paragraph from left to right.

(defun conditions (atoms ver)
  (b* (((mv error new &)
        (corrected-plain-text-conversion-of-atoms atoms #xA nil nil ver)))
    (list (conversion-atoms-regular-p atoms ver)
          (not error)
          (bidi-plain-p (conversion-atom-list-code-points new) ver)
          (conversion-atoms-end-right-to-left-p new ver)
          (conversion-atoms-brackets-apart-p new ver)
          (comment-atoms-left-to-right-p new ver))))

; Check that the converted line is displayed as plain text
; in the basic ordering, with the atoms from left to right.

(defun displayed-in-basic-ordering-p (atoms ver)
  (b* (((mv & new &)
        (corrected-plain-text-conversion-of-atoms atoms #xA nil nil ver)))
    (equal (bidi-display (conversion-atom-list-code-points new)
                         (paragraph-direction-left-to-right)
                         ver)
           (basic-ordering-display (conversion-atom-list-atoms new)
                                   (atom-order-left-to-right)
                                   ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Two lines that meet the six conditions:
; the statement U+05EA U+05D5 := X; of [UTS #55, Section 5.2],
; and a U+0661 = U+05D0; whose identifier ends with a digit
; of the class AN.

(defconst *statement*
  (list (other t '(#x5EA #x5D5))
        (white '(#x20))
        (other t '(#x3A #x3D))
        (white '(#x20))
        (other t '(#x58))
        (other t '(#x3B))))

(defconst *digit*
  (list (other t '(#x61 #x661))
        (white '(#x20))
        (other t '(#x3D))
        (white '(#x20))
        (other t '(#x5D0))
        (other t '(#x3B))))

(assert-in-all-versions
 (and (equal (conditions *statement* ver) '(t t t t t t))
      (displayed-in-basic-ordering-p *statement* ver)
      (equal (conditions *digit* ver) '(t t t t t t))
      (displayed-in-basic-ordering-p *digit* ver)))

; A line that does not meet the fourth condition:
; the text of a string is U+05D0, a space and the letter a,
; and its last letter is from left to right.
; The theorem says nothing of it; it is displayed in the basic ordering.

(defconst *mixed-string*
  (list (other t '(#x22))
        (other nil '(#x5D0 #x20 #x61))
        (other nil '(#x22))
        (other t '(#x3B))))

(assert-in-all-versions
 (and (equal (conditions *mixed-string* ver) '(t t t nil t t))
      (displayed-in-basic-ordering-p *mixed-string* ver)))

; A line that does not meet the fifth condition:
; the call f("U+05D0)U+05D1") of the tests
; source-code-plain-text-corrected.
; It is not displayed in the basic ordering.

(defconst *call-with-string*
  (list (other t '(#x66))
        (other t '(#x28))
        (other t '(#x22))
        (other nil '(#x5D0 #x29 #x5D1))
        (other nil '(#x22))
        (other t '(#x29))))

(assert-in-all-versions
 (and (equal (conditions *call-with-string* ver) '(t t t t nil t))
      (not (displayed-in-basic-ordering-p *call-with-string* ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions of the theorem
; plain-text-display-after-corrected-conversion-of-line,
; which is about the conversion of a line with its check
; of the bracket pairs: the five conditions above
; without the one on the bracket pairs,
; and the error is that of the conversion of the line.

(defun line-conditions (atoms ver)
  (b* (((mv error new &)
        (corrected-plain-text-conversion-of-line atoms #xA nil nil ver)))
    (list (conversion-atoms-regular-p atoms ver)
          (not error)
          (bidi-plain-p (conversion-atom-list-code-points new) ver)
          (conversion-atoms-end-right-to-left-p new ver)
          (comment-atoms-left-to-right-p new ver))))

; The two lines that meet the six conditions meet these five.
; The call with a string is an error of the conversion of the line:
; the check of the bracket pairs reports it.
; The string with a letter from right to left and then the letter a
; does not meet the fourth condition.

(assert-in-all-versions
 (and (equal (line-conditions *statement* ver) '(t t t t t))
      (equal (line-conditions *digit* ver) '(t t t t t))
      (equal (line-conditions *call-with-string* ver) '(t nil t t t))
      (equal (line-conditions *mixed-string* ver) '(t t t nil t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A count on the lines of two atoms.  The result is the list of:
; the lines; those without an error; of those, the ones
; whose converted line is plain; of those, the ones for which
; the condition on the bracket pairs of the theorem
; (conversion-atoms-brackets-apart-p) is the negation of the check
; of the conversion (plain-text-bracket-error-p),
; which the theorem plain-text-bracket-error-p-when-plain says of all;
; the lines that meet the six conditions; and, of those, the ones
; that are displayed in the basic ordering.

(defun count-line (atoms ver totals)
  (b* (((mv error new &)
        (corrected-plain-text-conversion-of-atoms atoms #xA nil nil ver))
       ((list lines converted plain agree meeting displayed) totals)
       (lines (1+ lines))
       ((when error) (list lines converted plain agree meeting displayed))
       (converted (1+ converted))
       ((unless (bidi-plain-p (conversion-atom-list-code-points new) ver))
        (list lines converted plain agree meeting displayed))
       (plain (1+ plain))
       (agree (if (equal (conversion-atoms-brackets-apart-p new ver)
                         (not (plain-text-bracket-error-p new ver)))
                  (1+ agree)
                agree))
       ((unless (equal (conditions atoms ver) '(t t t t t t)))
        (list lines converted plain agree meeting displayed)))
    (list lines
          converted
          plain
          agree
          (1+ meeting)
          (if (displayed-in-basic-ordering-p atoms ver)
              (1+ displayed)
            displayed))))

(defun count-seconds (first seconds ver totals)
  (if (endp seconds)
      totals
    (count-seconds first
                   (cdr seconds)
                   ver
                   (count-line (list first (car seconds)) ver totals))))

(defun count-firsts (firsts all ver totals)
  (if (endp firsts)
      totals
    (count-firsts (cdr firsts)
                  all
                  ver
                  (count-seconds (car firsts) all ver totals))))

(defun count-lines (alphabet n ver)
  (b* ((atoms (plain-text-conversion-check-bracket-atoms alphabet n)))
    (count-firsts atoms atoms ver '(0 0 0 0 0 0))))

(local (comp t))

; The 13,924 lines whose atoms are a space, or one to three characters
; among U+05D0 and the parentheses, in each version:
; 7,399 are plain after a conversion without an error,
; and the two checks of the bracket pairs agree on all of them;
; 6,101 meet the six conditions, and are displayed in the basic ordering.

(assert-in-all-versions
 (equal (count-lines '(#x5D0 #x28 #x29) 3 ver)
        '(13924 10174 7399 7399 6101 6101)))

; The 3,721 lines whose atoms are a space, or one or two characters
; among the letter a, U+05D0 and the parentheses, in the newest version.

(assert-event
 (equal (count-lines '(#x61 #x5D0 #x28 #x29) 2 (version-v18.0.0))
        '(3721 3413 2811 2811 2486 2486)))
