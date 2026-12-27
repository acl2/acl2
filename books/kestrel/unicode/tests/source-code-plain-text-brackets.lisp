; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the check of the bracket pairs of a line of source code
; that is displayed as plain text [UTS #55, Section 5.2.1].

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-plain-text-brackets")

; For the displays of a line.
(include-book "../tools/plain-text-conversion-check")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; An atom that is not white space, a comment or a number,
; before which a mark can be put or not.

(defun other (allowed cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps :kind (source-atom-kind-other))
   :mark-allowed allowed))

; The conversion of the atoms of a line, ended by U+000A:
; whether there is an error, and the atoms.

(defun converted (atoms ver)
  (mv-let (error new needs-mark)
      (plain-text-conversion-of-atoms atoms #xA nil ver)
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

; The bracket pairs of a line as plain text, each as the positions
; of its two brackets and the keyword of its direction, or nil.

(defun shown-pairs (dpairs)
  (if (endp dpairs)
      nil
    (b* (((directed-bracket-pair dpair) (car dpairs)))
      (cons (list dpair.open
                  dpair.close
                  (and dpair.direction (bidi-class-kind dpair.direction)))
            (shown-pairs (cdr dpairs))))))

(defun pairs (atoms ver)
  (shown-pairs (plain-text-directed-bracket-pairs atoms ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Two positions of the line f() with the atoms f and ():
; in the same atom, in two atoms, and after the line.

(assert-event
 (let ((atoms (list (other t '(#x66)) (other t '(#x28 #x29)))))
   (and (positions-in-one-atom-p 0 0 atoms)
        (positions-in-one-atom-p 1 2 atoms)
        (not (positions-in-one-atom-p 0 1 atoms))
        (not (positions-in-one-atom-p 1 3 atoms))
        (not (positions-in-one-atom-p 3 3 atoms)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The example of [UTS #55, Section 5.2.1]:
; R"( "U+05D0(U+05D1 )" where the string is delimited by a quotation mark
; and a parenthesis.  No mark can be put inside the token.
; The conversion changes nothing and emits no error.
; As plain text, rule N0 pairs the parenthesis of the text of the string
; with the one of the closing delimiter and sets the two to R:
; the closing parenthesis is displayed before the letters.
; The check finds the pair, whose brackets are in two atoms.

(defconst *raw-string*
  (list (other t '(#x52))
        (other nil '(#x22 #x28))
        (other nil '(#x22 #x5D0 #x28 #x5D1))
        (other nil '(#x29 #x22))))

(assert-in-all-versions
 (and (equal (converted *raw-string* ver) (list nil *raw-string*))
      (equal (pairs *raw-string* ver) '((5 7 :right-to-left)))
      (plain-text-bracket-warning-p *raw-string* ver)
      (not (equal (plain *raw-string* ver)
                  (with-isolates *raw-string* ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The line f(a), of four atoms.  The two parentheses are a pair
; whose brackets are in two atoms, and rule N0 sets them to L:
; the check passes, and the line is displayed in the same order
; in the two ways.

(defconst *call*
  (list (other t '(#x66))
        (other t '(#x28))
        (other t '(#x61))
        (other t '(#x29))))

(assert-in-all-versions
 (and (equal (converted *call* ver) (list nil *call*))
      (equal (pairs *call* ver) '((1 3 :left-to-right)))
      (not (plain-text-bracket-warning-p *call* ver))
      (equal (plain *call* ver) (with-isolates *call* ver))))

; A string whose text is U+05D0(U+05D1)U+05D2.
; Rule N0 sets the two parentheses to R, and they are in one atom:
; the check passes, and the line is displayed in the same order
; in the two ways.

(defconst *string-with-pair*
  (list (other t '(#x22))
        (other nil '(#x5D0 #x28 #x5D1 #x29 #x5D2))
        (other nil '(#x22))))

(assert-in-all-versions
 (and (equal (converted *string-with-pair* ver)
             (list nil *string-with-pair*))
      (equal (pairs *string-with-pair* ver) '((2 4 :right-to-left)))
      (not (plain-text-bracket-warning-p *string-with-pair* ver))
      (equal (plain *string-with-pair* ver)
             (with-isolates *string-with-pair* ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A line that the check passes and that is displayed in another order
; as plain text: the call f("U+05D0)U+05D1"), whose argument is a string
; with a closing parenthesis between two Hebrew letters.
; No delimiter has a bracket.  The conversion emits no error;
; it puts U+200E after the string, before the last parenthesis.
; As plain text, rule N0 pairs the parenthesis that opens the arguments
; with the one of the string and sets the two to L,
; since the letter f before them is L.
; With the isolates the parenthesis of the string is between
; two letters of its atom that are R, and it is R:
; the text of the string is displayed from right to left as a whole.
; As plain text that parenthesis is L, and the two letters
; are displayed in the opposite order.
; The check of [UTS #55, Section 5.2.1] looks at the pairs
; that rule N0 sets to R, and this pair is not one of them.

(defconst *call-with-string*
  (list (other t '(#x66))
        (other t '(#x28))
        (other t '(#x22))
        (other nil '(#x5D0 #x29 #x5D1))
        (other nil '(#x22))
        (other t '(#x29))))

(assert-in-all-versions
 (b* (((list error new) (converted *call-with-string* ver)))
   (and (not error)
        (equal (conversion-atom-list-code-points new)
               '(#x66 #x28 #x22 #x5D0 #x29 #x5D1 #x22 #x200E #x29))
        (equal (pairs new ver) '((1 4 :left-to-right)))
        (not (plain-text-bracket-warning-p new ver))
        (equal (with-isolates new ver)
               '((#x66 . nil) (#x28 . nil) (#x22 . nil)
                 (#x5D1 . t) (#x29 . t) (#x5D0 . t)
                 (#x22 . nil) (#x29 . nil)))
        (equal (plain new ver)
               '((#x66 . nil) (#x28 . nil) (#x22 . nil)
                 (#x5D0 . t) (#x29 . nil) (#x5D1 . t)
                 (#x22 . nil) (#x29 . nil))))))
