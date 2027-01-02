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

(include-book "../source-code-plain-text-marks-only")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the conversion to plain text that puts only marks.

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

(defun comment-atom (cps)
  (make-conversion-atom
   :atom (make-source-atom :code-points cps
                           :kind (source-atom-kind-comment-content))
   :mark-allowed nil))

; The error, the note, the code points and the atoms of a converted line.

(defun marks-only (atoms ver)
  (mv-let (error note new needs-mark)
      (marks-only-plain-text-conversion-of-line atoms #xA nil ver)
    (declare (ignore needs-mark))
    (list error note (conversion-atom-list-code-points new) new)))

; The code points of a line after the conversion with the four changes,
; without the flag.

(defun corrected (atoms ver)
  (mv-let (error new needs-mark)
      (corrected-plain-text-conversion-of-line atoms #xA nil nil ver)
    (declare (ignore error needs-mark))
    (conversion-atom-list-code-points new)))

; Two displays of the atoms of a line, with the atoms from left to right:
; as plain text, and in the basic ordering.

(defun plain-display (atoms ver)
  (bidi-display (conversion-atom-list-code-points atoms)
                (paragraph-direction-left-to-right)
                ver))

(defun basic-display (atoms ver)
  (basic-ordering-display (conversion-atom-list-atoms atoms)
                          (atom-order-left-to-right)
                          ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A line comment with Hebrew text and an exclamation mark,
; after a statement: f; // followed by a space, U+05D0, U+05D1 and !.
; The comment stays as it is and there is a note.
; The line is displayed in the basic ordering
; with the comment from left to right, and not in the basic ordering:
; inside the comment, the space and the exclamation mark
; are on the other sides of the letters.
; Without the flag, the conversion changes the comment.

(defconst *comment*
  (list (other t '(#x66))
        (other t '(#x3B))
        (white '(#x20))
        (other t '(#x2F #x2F))
        (comment-atom '(#x20 #x5D0 #x5D1 #x21))))

(assert-in-all-versions
 (b* (((list error note cps new) (marks-only *comment* ver)))
   (and (not error)
        note
        (equal cps (conversion-atom-list-code-points *comment*))
        (equal (plain-display new ver)
               (basic-display (conversion-atom-list-comments-as-other new)
                              ver))
        (not (equal (plain-display new ver)
                    (basic-display new ver)))
        (not (equal (corrected *comment* ver) cps)))))

; A comment from left to right: no note,
; and the line is displayed in the basic ordering.

(defconst *comment-left-to-right*
  (list (other t '(#x66))
        (white '(#x20))
        (other t '(#x2F #x2F))
        (comment-atom '(#x20 #x61 #x20 #x5D0))))

(assert-in-all-versions
 (b* (((list error note cps new) (marks-only *comment-left-to-right* ver)))
   (and (not error)
        (not note)
        (equal cps (conversion-atom-list-code-points *comment-left-to-right*))
        (equal (plain-display new ver)
               (basic-display new ver)))))

; A whitespace atom that has only marks becomes one U+200E:
; one mark between two identifiers, which without the flag is removed;
; a mark after a Hebrew letter, where a mark is needed;
; U+200F; and two marks.

(assert-in-all-versions
 (b* ((atoms (list (other t '(#x6C #x65 #x74))
                   (white '(#x200E))
                   (other t '(#x78))))
      ((list error note cps &) (marks-only atoms ver)))
   (and (not error)
        (not note)
        (equal cps '(#x6C #x65 #x74 #x200E #x78))
        (equal (corrected atoms ver) '(#x6C #x65 #x74 #x78)))))

(assert-in-all-versions
 (b* ((atoms (list (other t '(#x5D0))
                   (white '(#x200E))
                   (other t '(#x78))))
      ((list error & cps &) (marks-only atoms ver)))
   (and (not error)
        (equal cps '(#x5D0 #x200E #x78)))))

(assert-in-all-versions
 (b* ((atoms (list (other t '(#x61))
                   (white '(#x200F))
                   (other t '(#x62))))
      ((list error & cps &) (marks-only atoms ver)))
   (and (not error)
        (equal cps '(#x61 #x200E #x62)))))

(assert-in-all-versions
 (b* ((atoms (list (other t '(#x61))
                   (white '(#x200E #x200F))
                   (other t '(#x62))))
      ((list error & cps &) (marks-only atoms ver)))
   (and (not error)
        (equal cps '(#x61 #x200E #x62)))))

; A whitespace atom with a mark and a space loses the mark.

(assert-in-all-versions
 (b* ((atoms (list (other t '(#x61))
                   (white '(#x200E #x20))
                   (other t '(#x62))))
      ((list error & cps &) (marks-only atoms ver)))
   (and (not error)
        (equal cps '(#x61 #x20 #x62)))))

; A string with a Hebrew letter, then a block comment with one:
; a mark is put before the comment, the comment stays as it is,
; and the line is displayed in the basic ordering
; with the comment from left to right.

(defconst *string-and-comment*
  (list (other t '(#x22))
        (other nil '(#x5D0))
        (other nil '(#x22))
        (other t '(#x2F #x2A))
        (comment-atom '(#x5D1))
        (other nil '(#x2A #x2F))))

(assert-in-all-versions
 (b* (((list error note cps new) (marks-only *string-and-comment* ver)))
   (and (not error)
        note
        (equal cps '(#x22 #x5D0 #x22 #x200E #x2F #x2A #x5D1 #x2A #x2F))
        (equal (plain-display new ver)
               (basic-display (conversion-atom-list-comments-as-other new)
                              ver)))))

; A comment with U+2067 RIGHT-TO-LEFT ISOLATE that is not closed,
; before other atoms: an error, since nothing is put into the comment.

(assert-in-all-versions
 (b* ((atoms (list (other t '(#x2F #x2A))
                   (comment-atom '(#x2067 #x61))
                   (other nil '(#x2A #x2F))
                   (white '(#x20))
                   (other t '(#x78))))
      ((list error & cps &) (marks-only atoms ver)))
   (and error
        (equal cps (conversion-atom-list-code-points atoms)))))

; A comment that starts with a Hebrew letter right after a Hebrew letter:
; an error, since no mark can be put before the text of a comment.

(assert-in-all-versions
 (b* ((atoms (list (other t '(#x5D0))
                   (comment-atom '(#x5D1))))
      ((list error & & &) (marks-only atoms ver)))
   error))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The places of the marks, and the converted text from them.
; In the line of the string and of the comment above,
; a mark is put before the fourth atom only.

(assert-in-all-versions
 (mv-let (marks needs-mark)
     (marks-only-conversion-marks-of-atoms *string-and-comment* #xA nil ver)
   (declare (ignore needs-mark))
   (and (equal marks '(nil nil nil t nil nil))
        (equal (conversion-atom-list-code-points-with-marks
                *string-and-comment*
                marks)
               '(#x22 #x5D0 #x22 #x200E #x2F #x2A #x5D1 #x2A #x2F)))))

; A mark that is wanted before an atom that does not allow one is not put.

(assert-event
 (equal (conversion-atom-list-code-points-with-marks *string-and-comment*
                                                     '(t t t t t t))
        '(#x200E #x22 #x5D0 #x22 #x200E #x2F #x2A #x5D1 #x2A #x2F)))

; White space loses its marks, with or without a mark put before it;
; white space that is only marks becomes one U+200E.

(assert-event
 (and (equal (conversion-atom-code-points-with-mark
              (white '(#x20 #x200F #x20 #x200E))
              nil)
             '(#x20 #x20))
      (equal (conversion-atom-code-points-with-mark
              (white '(#x20 #x200F #x20 #x200E))
              t)
             '(#x200E #x20 #x20))
      (equal (conversion-atom-code-points-with-mark (white '(#x200F #x200F))
                                                    nil)
             '(#x200E))
      (equal (conversion-atom-code-points-with-mark (white '(#x200F #x200F))
                                                    t)
             '(#x200E))))

; Two lines: a Hebrew letter, and a letter, with U+000B between them,
; which is not a paragraph separator.
; The mark that is needed after the first line is put on the second line.
; The converted lines have the code points
; that the places of the marks give.

(defconst *two-lines*
  (list (make-conversion-line :atoms (list (other t '(#x5D0)))
                              :terminator #xB)
        (make-conversion-line :atoms (list (other t '(#x61)))
                              :terminator nil)))

(assert-in-all-versions
 (b* ((marks (marks-only-conversion-marks-of-lines *two-lines* nil ver))
      ((mv & & new-lines)
       (marks-only-plain-text-conversion-of-lines *two-lines* nil ver)))
   (and (equal marks '(nil t))
        (equal (conversion-line-list-code-points *two-lines*)
               '(#x5D0 #xB #x61))
        (equal (conversion-line-list-code-points new-lines)
               '(#x5D0 #xB #x200E #x61))
        (equal (conversion-line-list-code-points-with-marks *two-lines*
                                                            marks)
               '(#x5D0 #xB #x200E #x61)))))
