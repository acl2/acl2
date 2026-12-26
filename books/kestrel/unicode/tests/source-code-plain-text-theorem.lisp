; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples for the theorems that the conversion of source code to plain
; text [UTS #55, Section 5.2] is idempotent: a line that meets the three
; conditions of the theorems, and a line for each condition
; that does not meet it and meets the two others.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-plain-text-theorem")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; An atom of a kind, before which a mark can be put or not.

(defun atom-of (kind allowed cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps :kind kind)
   :mark-allowed allowed))

(defconst *other* (source-atom-kind-other))

(defconst *white* (source-atom-kind-whitespace))

(defconst *comment* (source-atom-kind-comment-content))

; The atoms of a line after one conversion and after two,
; the value of Needs_LRM after each, and the error of each.

(defun twice (atoms terminator needs-mark ver)
  (mv-let (error1 atoms1 needs-mark1)
      (plain-text-conversion-of-atoms atoms terminator needs-mark ver)
    (mv-let (error2 atoms2 needs-mark2)
        (plain-text-conversion-of-atoms atoms1 terminator needs-mark ver)
      (list (list error1 atoms1 needs-mark1)
            (list error2 atoms2 needs-mark2)))))

(defun same-atoms (results)
  (equal (second (first results)) (second (second results))))

(defun same-needs-mark (results)
  (equal (third (first results)) (third (second results))))

(defun same-error (results)
  (equal (first (first results)) (first (second results))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A line that meets the conditions: an identifier of one Hebrew letter,
; a space, the delimiter of a comment, and a comment
; with U+2067 RIGHT-TO-LEFT ISOLATE and a Hebrew letter, ended by U+000A.
; The first conversion puts a mark before the space,
; U+2068 at the start of the comment; the comment ends its paragraph,
; so nothing is put at its end.  The second conversion changes nothing.

(defconst *regular-line*
  (list (atom-of *other* t '(#x5D0))
        (atom-of *white* t '(#x20))
        (atom-of *other* t '(#x2F #x2F))
        (atom-of *comment* t '(#x2067 #x5D1))))

(assert-in-all-versions
 (let ((results (twice *regular-line* #xA nil ver)))
   (and (conversion-atoms-regular-p *regular-line* ver)
        (equal (first results)
               (list nil
                     (list (atom-of *other* t '(#x5D0))
                           (atom-of *white* t '(#x200E #x20))
                           (atom-of *other* t '(#x2F #x2F))
                           (atom-of *comment* t '(#x2068 #x2067 #x5D1)))
                     nil))
        (same-atoms results)
        (same-needs-mark results)
        (same-error results))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An atom with a paragraph separator.  The line is an identifier
; of one Hebrew letter and a comment content atom that is
; U+2029 PARAGRAPH SEPARATOR and a Hebrew letter, at the end of the text.
; In the first conversion the identifier is followed by the separator,
; so Needs_LRM is not set after it, and U+2068 is put at the start
; of the comment.  In the second the identifier is followed by U+2068,
; Needs_LRM is set, and a mark is put before the comment.

(defconst *separator-line*
  (list (atom-of *other* t '(#x5D0))
        (atom-of *comment* t '(#x2029 #x5D0))))

(assert-in-all-versions
 (let ((results (twice *separator-line* nil nil ver)))
   (and (not (conversion-atoms-regular-p *separator-line* ver))
        (conversion-atoms-regular-p
         (list (atom-of *other* t '(#x5D0))
               (atom-of *comment* t '(#x5D0)))
         ver)
        (equal (second (first results))
               (list (atom-of *other* t '(#x5D0))
                     (atom-of *comment* t '(#x2068 #x2029 #x5D0))))
        (equal (second (second results))
               (list (atom-of *other* t '(#x5D0))
                     (atom-of *white* t '(#x200E))
                     (atom-of *comment* t '(#x2068 #x2029 #x5D0)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An atom without a code point.  The line is an identifier of one Hebrew
; letter, a comment content atom of one Hebrew letter before which no mark
; can be put, and a whitespace atom without a code point, ended by U+000A.
; In the first conversion the comment is followed by the end of the line:
; U+2068 is put at its start and nothing at its end,
; and a mark is put in the whitespace atom.
; In the second the comment is followed by that mark,
; and U+2069 is put at its end.

(defconst *empty-atom-line*
  (list (atom-of *other* t '(#x5D0))
        (atom-of *comment* nil '(#x5D0))
        (atom-of *white* t nil)))

(assert-in-all-versions
 (let ((results (twice *empty-atom-line* #xA nil ver)))
   (and (not (conversion-atoms-regular-p *empty-atom-line* ver))
        (conversion-atoms-regular-p (butlast *empty-atom-line* 1) ver)
        (equal (second (first results))
               (list (atom-of *other* t '(#x5D0))
                     (atom-of *comment* nil '(#x2068 #x5D0))
                     (atom-of *white* t '(#x200E))))
        (equal (second (second results))
               (list (atom-of *other* t '(#x5D0))
                     (atom-of *comment* nil '(#x2068 #x5D0 #x2069))
                     (atom-of *white* t '(#x200E)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A whitespace atom before which no mark can be put.  The line is
; an identifier of one Hebrew letter and a whitespace atom that is
; U+200E, ended by U+000A.  The first conversion takes the mark out,
; and Needs_LRM is set after the line: the identifier was followed by
; the mark.  In the second the identifier is followed by the end of the
; line, and Needs_LRM is not set after the line.  The atoms are the same.

(defconst *no-mark-line*
  (list (atom-of *other* t '(#x5D0))
        (atom-of *white* nil '(#x200E))))

(assert-in-all-versions
 (let ((results (twice *no-mark-line* #xA nil ver)))
   (and (not (conversion-atoms-regular-p *no-mark-line* ver))
        (conversion-atoms-regular-p
         (list (atom-of *other* t '(#x5D0))
               (atom-of *white* t '(#x200E)))
         ver)
        (equal (first results)
               (list nil
                     (list (atom-of *other* t '(#x5D0))
                           (atom-of *white* nil nil))
                     t))
        (same-atoms results)
        (not (same-needs-mark results)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The errors of the two conversions can differ.  The line meets the
; conditions: an atom that is U+2067 RIGHT-TO-LEFT ISOLATE and the
; letter a, and a whitespace atom that is U+200E, ended by U+000A.
; The first conversion reports an error: the isolate of the first atom
; is open, and a mark follows the atom.  It takes the mark out.
; The second reports none: the atom is followed by the end of the line.

(defconst *open-isolate-line*
  (list (atom-of *other* t '(#x2067 #x61))
        (atom-of *white* t '(#x200E))))

(assert-in-all-versions
 (let ((results (twice *open-isolate-line* #xA nil ver)))
   (and (conversion-atoms-regular-p *open-isolate-line* ver)
        (equal (first results)
               (list t
                     (list (atom-of *other* t '(#x2067 #x61))
                           (atom-of *white* t nil))
                     nil))
        (same-atoms results)
        (same-needs-mark results)
        (not (same-error results)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The explicit directional formatting characters whose effect goes on
; after their atom [UTS #55, Section 5.1.6].

; A comment content atom that is U+2067 RIGHT-TO-LEFT ISOLATE and a Hebrew
; letter, followed by the delimiter that ends the comment: the isolate is
; open after the atom.  The conversion puts U+2068 at the start of the atom
; and two U+2069 at its end, and reports no error; in the line that it
; gives, no formatting character has an effect after its atom.

(defconst *open-comment*
  (list (atom-of *other* t '(#x2F #x2A))
        (atom-of *comment* t '(#x2067 #x5D0))
        (atom-of *other* t '(#x2A #x2F))))

(assert-in-all-versions
 (mv-let (error new-atoms needs-mark)
     (plain-text-conversion-of-atoms *open-comment* #xA nil ver)
   (declare (ignore needs-mark))
   (and (conversion-atoms-regular-p *open-comment* ver)
        (directional-formatting-warning-p *open-comment* #xA ver)
        (not error)
        (equal new-atoms
               (list (atom-of *other* t '(#x2F #x2A))
                     (atom-of *comment* t
                              '(#x2068 #x2067 #x5D0 #x2069 #x2069))
                     (atom-of *white* t '(#x200E))
                     (atom-of *other* t '(#x2A #x2F))))
        (not (directional-formatting-warning-p new-atoms #xA ver)))))

; The same characters in a string literal, between its two delimiters:
; the conversion puts nothing in the atom, and reports an error.

(defconst *open-string*
  (list (atom-of *other* t '(#x22))
        (atom-of *other* nil '(#x2067 #x5D0))
        (atom-of *other* nil '(#x22))))

(assert-in-all-versions
 (mv-let (error new-atoms needs-mark)
     (plain-text-conversion-of-atoms *open-string* #xA nil ver)
   (declare (ignore needs-mark))
   (and (directional-formatting-warning-p *open-string* #xA ver)
        error
        (equal new-atoms *open-string*))))

; An isolate that is open at the end of the last atom of a line
; that a paragraph separator ends has no effect after the atom,
; and one that is open at the end of a line that U+2028 LINE SEPARATOR
; ends has: U+2028 ends a line and not a paragraph.

(assert-in-all-versions
 (let ((line (list (atom-of *other* t '(#x2F #x2F))
                   (atom-of *comment* t '(#x2067 #x5D0)))))
   (and (not (directional-formatting-warning-p line #xA ver))
        (not (directional-formatting-warning-p line nil ver))
        (directional-formatting-warning-p line #x2028 ver))))
