; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the conversion of source code to plain text
; [UTS #55, Section 5.2].

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-plain-text")

; For the displays of a line and for a variant of the algorithm.
(include-book "../tools/plain-text-conversion-check")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; Atoms: another atom or a numeric atom, before which a mark
; can be put or not; a whitespace atom, before which a mark can be put;
; a comment content atom, before which no mark can be put.

(defun other (allowed cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps :kind (source-atom-kind-other))
   :mark-allowed allowed))

(defun numeric (allowed cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps :kind (source-atom-kind-numeric))
   :mark-allowed allowed))

(defun white (cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps
                           :kind (source-atom-kind-whitespace))
   :mark-allowed t))

(defun remark (cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps
                           :kind (source-atom-kind-comment-content))
   :mark-allowed nil))

; The conversion of the atoms of a line: whether there is an error,
; and the atoms.

(defun converted (atoms terminator ver)
  (mv-let (error new needs-mark)
      (plain-text-conversion-of-atoms atoms terminator nil ver)
    (declare (ignore needs-mark))
    (list error new)))

; The three displays of the atoms of a line, with the atoms
; from left to right: with the isolates inserted, with each atom alone,
; and as plain text in a paragraph from left to right.
; Each is the list of the characters that are seen, from left to right,
; each with the parity of its level.

(defun with-isolates (atoms ver)
  (plain-text-conversion-check-with-isolates
   (conversion-atom-list-atoms atoms) ver))

(defun alone (atoms ver)
  (plain-text-conversion-check-alone (conversion-atom-list-atoms atoms) ver))

(defun plain (atoms ver)
  (plain-text-conversion-check-plain
   (conversion-atom-list-code-points atoms) ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The example of [UTS #55, Section 5.2]: in the statement
; U+05EA U+05D5 := X; the algorithm puts U+200E LEFT-TO-RIGHT MARK
; after the two Hebrew letters, before the space.
; A second conversion changes nothing.

(defconst *statement*
  (list (other t '(#x5EA #x5D5))
        (white '(#x20))
        (other t '(#x3A #x3D))
        (white '(#x20))
        (other t '(#x58))
        (other t '(#x3B))))

(defconst *converted-statement*
  (list (other t '(#x5EA #x5D5))
        (white '(#x200E #x20))
        (other t '(#x3A #x3D))
        (white '(#x20))
        (other t '(#x58))
        (other t '(#x3B))))

(assert-in-all-versions
 (and (equal (converted *statement* #xA ver)
             (list nil *converted-statement*))
      (equal (converted *converted-statement* #xA ver)
             (list nil *converted-statement*))))

; The statement U+05EA U+05D5 := 1 + X; of the same section.
; As plain text it is not displayed in the basic ordering:
; the digit is displayed before the Hebrew letters.
; After the conversion it is.

(defconst *sum*
  (list (other t '(#x5EA #x5D5))
        (white '(#x20))
        (other t '(#x3A #x3D))
        (white '(#x20))
        (numeric t '(#x31))
        (white '(#x20))
        (other t '(#x2B))
        (white '(#x20))
        (other t '(#x58))
        (other t '(#x3B))))

(assert-in-all-versions
 (b* (((list error new) (converted *sum* #xA ver)))
   (and (not error)
        (not (equal (plain *sum* ver) (with-isolates *sum* ver)))
        (equal (car (plain *sum* ver)) '(#x31 . nil))
        (equal (plain new ver) (with-isolates new ver))
        (equal (plain new ver) (alone new ver))
        (equal (with-isolates new ver) (with-isolates *sum* ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comments.

; A block comment whose text is a space, two Hebrew letters and a space,
; followed by a space and y.
; The comment content atom gets U+2068 FIRST STRONG ISOLATE at its start
; and U+2069 POP DIRECTIONAL ISOLATE at its end.
; No mark can be put before the delimiter that ends the comment,
; so the mark is put before the space that follows it.

(defconst *block-comment*
  (list (other t '(#x2F #x2A))
        (remark '(#x20 #x5D0 #x5D1 #x20))
        (other nil '(#x2A #x2F))
        (white '(#x20))
        (other t '(#x79))))

(assert-in-all-versions
 (b* ((expected (list (other t '(#x2F #x2A))
                      (remark '(#x2068 #x20 #x5D0 #x5D1 #x20 #x2069))
                      (other nil '(#x2A #x2F))
                      (white '(#x200E #x20))
                      (other t '(#x79)))))
   (and (equal (converted *block-comment* #xA ver) (list nil expected))
        (equal (converted expected #xA ver) (list nil expected))
        (equal (plain expected ver) (with-isolates expected ver))
        (equal (with-isolates expected ver)
               (with-isolates *block-comment* ver)))))

; With each atom displayed alone, for which rule L1 applies
; at the end of each atom, the comment is not displayed in the same way
; before and after the conversion: before, the atom is a paragraph
; from right to left, with a space on each side of the letters;
; after, it is a paragraph from left to right
; whose last space is put at the level of the paragraph by rule L1,
; and the two spaces are on the right of the letters.

(assert-in-all-versions
 (b* (((list & new) (converted *block-comment* #xA ver)))
   (and (equal (alone *block-comment* ver)
               '((#x2F . nil) (#x2A . nil)
                 (#x20 . t) (#x5D1 . t) (#x5D0 . t) (#x20 . t)
                 (#x2A . nil) (#x2F . nil) (#x20 . nil) (#x79 . nil)))
        (equal (alone new ver)
               '((#x2F . nil) (#x2A . nil)
                 (#x5D1 . t) (#x5D0 . t) (#x20 . t) (#x20 . nil)
                 (#x2A . nil) (#x2F . nil) (#x20 . nil) (#x79 . nil))))))

; A comment to the end of the line: x, a space, two solidi,
; and the text of the comment, which is a space, U+05D0,
; U+2067 RIGHT-TO-LEFT ISOLATE and U+05D1.
; The atom gets the FSI.  When U+000A ends the line,
; or when the line ends the text, nothing is put at its end:
; the paragraph ends there.
; When U+2028 LINE SEPARATOR ends the line,
; the atom gets two PDI, for the FSI and for its own isolate initiator.

(defconst *line-comment*
  (list (other t '(#x78))
        (white '(#x20))
        (other t '(#x2F #x2F))
        (remark '(#x20 #x5D0 #x2067 #x5D1))))

(assert-in-all-versions
 (b* ((start (list (other t '(#x78))
                   (white '(#x20))
                   (other t '(#x2F #x2F))))
      (open (append start
                    (list (remark '(#x2068 #x20 #x5D0 #x2067 #x5D1)))))
      (closed (append start
                      (list (remark '(#x2068 #x20 #x5D0 #x2067 #x5D1
                                       #x2069 #x2069))))))
   (and (equal (converted *line-comment* #xA ver) (list nil open))
        (equal (converted *line-comment* nil ver) (list nil open))
        (equal (converted *line-comment* #x2028 ver) (list nil closed)))))

; The characters at the end of a comment content atom:
; for U+202B RIGHT-TO-LEFT EMBEDDING and U+05D0, the FSI and a PDI,
; and no U+202C POP DIRECTIONAL FORMATTING, since the embedding
; is then in an isolate; for a, the embedding and U+05D0,
; no FSI, since the first letter is written from left to right,
; and a PDF.

(assert-in-all-versions
 (and (equal (plain-text-conversion-of-comment '(#x202B #x5D0) t ver)
             '(#x2068 #x202B #x5D0 #x2069))
      (equal (plain-text-conversion-of-comment '(#x61 #x202B #x5D0) t ver)
             '(#x61 #x202B #x5D0 #x202C))
      (equal (plain-text-conversion-of-comment '(#x61 #x202B #x5D0) nil ver)
             '(#x61 #x202B #x5D0))
      (equal (unmatched-embedding-initiators
              '(#x202B #x2067 #x202B #x2069 #x202E #x202C)
              0 0 ver)
             1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Errors.

; A string literal with an escape sequence between Hebrew letters:
; a quotation mark, U+05D0 U+05D1, a reverse solidus and a quotation mark,
; U+05D2 U+05D3, a quotation mark.  No mark can be put inside the literal,
; and the atom after the escape sequence starts with a Hebrew letter:
; the line cannot be converted.

(assert-in-all-versions
 (equal (car (converted (list (other t '(#x22))
                              (other nil '(#x5D0 #x5D1))
                              (other nil '(#x5C #x22))
                              (other nil '(#x5D2 #x5D3))
                              (other nil '(#x22)))
                        #xA
                        ver))
        t))

; A string literal with an isolate initiator and no PDI
; cannot be converted; with the PDI it can.

(assert-in-all-versions
 (and (equal (car (converted (list (other t '(#x22))
                                   (other nil '(#x2067 #x61))
                                   (other nil '(#x22)))
                             #xA
                             ver))
             t)
      (equal (car (converted (list (other t '(#x22))
                                   (other nil '(#x2067 #x61 #x2069))
                                   (other nil '(#x22)))
                             #xA
                             ver))
             nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Several lines.

; A line with U+05D0 alone, then a line with x.
; When U+2028 LINE SEPARATOR ends the first line,
; the mark that the Hebrew letter asks for is put at the start
; of the second line: the two lines are one paragraph
; for the Unicode Bidirectional Algorithm.
; When U+000A ends the first line, nothing is put.

(defun two-lines (terminator second)
  (list (make-conversion-line :atoms (list (other t '(#x5D0)))
                              :terminator terminator)
        (make-conversion-line :atoms second
                              :terminator #xA)))

(assert-in-all-versions
 (b* ((second (list (other t '(#x78)))))
   (and (equal (mv-list 2 (plain-text-conversion-of-lines
                           (two-lines #x2028 second) nil ver))
               (list '(nil nil)
                     (two-lines #x2028 (cons (white '(#x200E)) second))))
        (equal (mv-list 2 (plain-text-conversion-of-lines
                           (two-lines #xA second) nil ver))
               (list '(nil nil) (two-lines #xA second))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lines that are converted without an error and that are not displayed
; in the basic ordering as plain text.

; An identifier that ends with U+0661 ARABIC-INDIC DIGIT ONE,
; whose bidirectional class is AN: a U+0661 = U+05D0;
; The identifier has no character of the classes R, AL, PDF and PDI,
; so no mark is put after it; one is put after the Hebrew letter.
; As plain text the digit is displayed after the Hebrew letter,
; away from the letter a: a, U+05D0, =, U+0661.

(defconst *digit*
  (list (other t '(#x61 #x661))
        (white '(#x20))
        (other t '(#x3D))
        (white '(#x20))
        (other t '(#x5D0))
        (other t '(#x3B))))

(assert-in-all-versions
 (b* (((list error new) (converted *digit* #xA ver)))
   (and (not error)
        (equal new
               (list (other t '(#x61 #x661))
                     (white '(#x20))
                     (other t '(#x3D))
                     (white '(#x20))
                     (other t '(#x5D0))
                     (white '(#x200E))
                     (other t '(#x3B))))
        (equal (with-isolates new ver)
               '((#x61 . nil) (#x661 . nil) (#x20 . nil) (#x3D . nil)
                 (#x20 . nil) (#x5D0 . t) (#x3B . nil)))
        (equal (alone new ver) (with-isolates new ver))
        (equal (plain new ver)
               '((#x61 . nil) (#x5D0 . t) (#x20 . t) (#x3D . t)
                 (#x20 . t) (#x661 . nil) (#x3B . nil))))))

; With the class AN among those of the test of the end of an atom,
; a mark is put after the identifier too,
; and the line is displayed in the basic ordering as plain text.

(assert-in-all-versions
 (mv-let (error new needs-mark)
     (plain-text-conversion-check-variant *digit* #xA nil ver)
   (declare (ignore needs-mark))
   (and (not error)
        (equal (conversion-atom-list-code-points new)
               '(#x61 #x661 #x200E #x20 #x3D #x20 #x5D0 #x200E #x3B))
        (equal (plain new ver) (with-isolates new ver)))))

; U+05D0, then an atom before which no mark can be put
; and that starts with U+202E RIGHT-TO-LEFT OVERRIDE:
; the override, a and U+202C POP DIRECTIONAL FORMATTING.
; The first character of that atom of one of the ten classes
; of the test is the letter a, of the class L, so there is no error;
; the override is not of one of the ten classes.
; As plain text the letter a is displayed before the Hebrew letter.

(defconst *override*
  (list (other t '(#x5D0))
        (other nil '(#x202E #x61 #x202C))))

(assert-in-all-versions
 (and (equal (converted *override* #xA ver) (list nil *override*))
      (equal (with-isolates *override* ver) '((#x5D0 . t) (#x61 . t)))
      (equal (plain *override* ver) '((#x61 . t) (#x5D0 . t)))
      (mv-let (error new needs-mark)
          (plain-text-conversion-check-variant *override* #xA nil ver)
        (declare (ignore new needs-mark))
        error)))

; The example of [UTS #55, Section 5.2.1]:
; R"( "U+05D0(U+05D1 )" where the string is delimited by a quotation mark
; and a parenthesis.  No mark can be put inside the token.
; There is no error, and as plain text the closing parenthesis
; of the delimiter is displayed before the letters:
; the section says that the algorithm does not handle such a line.

(defconst *raw-string*
  (list (other t '(#x52))
        (other nil '(#x22 #x28))
        (other nil '(#x22 #x5D0 #x28 #x5D1))
        (other nil '(#x29 #x22))))

(assert-in-all-versions
 (and (equal (converted *raw-string* #xA ver) (list nil *raw-string*))
      (equal (with-isolates *raw-string* ver)
             '((#x52 . nil) (#x22 . nil) (#x28 . nil)
               (#x22 . nil) (#x5D1 . t) (#x28 . t) (#x5D0 . t)
               (#x29 . nil) (#x22 . nil)))
      (equal (plain *raw-string* ver)
             '((#x52 . nil) (#x22 . nil) (#x28 . nil) (#x22 . nil)
               (#x29 . t) (#x5D1 . t) (#x28 . t) (#x5D0 . t)
               (#x22 . nil)))))
