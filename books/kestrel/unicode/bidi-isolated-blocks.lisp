; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-trailing-classes")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems
; of the book source-code-ordering-theorem.lisp,
; which includes it locally through other books.
; See that book for the outline of the proof.
;
; This book has the definitions that the other books of the proof share:
;
; - A block is an isolate initiator and a list of characters,
;   the content of the isolate (recognizer BIDI-BLOCK-LISTP).
;   A line of blocks is the isolate initiator AI,
;   then each block followed by a PDI (Pop Directional Isolate),
;   then a last PDI (function BIDI-LINE-CHARS).
;   This is the form of a line of source code after the isolate insertion
;   of UTS #55, Section 4.1.2.1, when each atom contains the PDI
;   of each of its isolates.
;
; - The level that rules X1 to X8 of the Unicode Bidirectional Algorithm
;   give to the isolate initiator of each block
;   (function BIDI-LINE-OUTER-LEVEL), and the level
;   that the content of a block starts at (function BIDI-BLOCK-LEVEL).
;
; - Rule L1 on a list of classes that is a part of a line
;   (function BIDI-RESET-CLASSES), with a flag that says
;   whether only white space and isolate formatting characters
;   follow the part, up to a separator or to the end of the line
;   (function BIDI-TRAILING-FLAG).
;
; - The paragraph embedding level of the line
;   for a paragraph direction (function BIDI-LINE-PARAGRAPH-LEVEL).

;;;;;;;;;;;;;;;;;;;; a line of isolates

; Whether an isolate initiator starts an isolate from right to left,
; from the classes of the content of the isolate.
(define bidi-isolate-rtl-p ((initiator bidi-class-p)
                            (content bidi-class-listp))
  :returns (yes/no booleanp)
  (bidi-class-case initiator
                   :right-to-left-isolate t
                   :first-strong-isolate
                   (equal (bidi-first-strong-level content nil) 1)
                   :otherwise nil)
  :hooks nil)

; A block is an isolate initiator and the characters of the isolate,
; as a pair of a character and a list of characters.
; The line is an isolate initiator, the blocks, each closed by a PDI,
; and one more PDI.

(define bidi-block-p (x)
  :returns (yes/no booleanp)
  (and (consp x)
       (bidi-char-p (car x))
       (bidi-char-listp (cdr x)))
  :hooks nil)

(define bidi-block-listp (x)
  :returns (yes/no booleanp)
  (if (atom x)
      (null x)
    (and (bidi-block-p (car x))
         (bidi-block-listp (cdr x))))
  :hooks nil)

(local (in-theory (enable bidi-block-p bidi-block-listp)))

(define bidi-blocks-chars ((blocks bidi-block-listp) (pdi bidi-char-p))
  :returns (chars bidi-char-listp)
  (if (endp blocks)
      nil
    (cons (bidi-char-fix (caar blocks))
          (append (bidi-char-list-fix (cdar blocks))
                  (cons (bidi-char-fix pdi)
                        (bidi-blocks-chars (cdr blocks) pdi)))))
  :hooks nil)

(define bidi-line-chars ((ai bidi-char-p)
                         (blocks bidi-block-listp)
                         (pdi bidi-char-p))
  :returns (chars bidi-char-listp)
  (cons (bidi-char-fix ai)
        (append (bidi-blocks-chars blocks pdi)
                (list (bidi-char-fix pdi))))
  :hooks nil)

; The level of the content of the first isolate of the line,
; which is the level of the isolate initiator of each block.
(define bidi-line-outer-level ((paragraph-level natp) (ai bidi-char-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (least-greater-level paragraph-level
                       (equal (bidi-class-kind (bidi-char->class ai))
                              :right-to-left-isolate))
  :hooks nil)

; The level that the content of a block starts at,
; where LOUT is the level of its isolate initiator.
(define bidi-block-level ((lout natp) (block bidi-block-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (least-greater-level
   lout
   (bidi-isolate-rtl-p (bidi-char->class (car block))
                       (bidi-char-list-classes (cdr block))))
  :hooks nil)

; The paragraph embedding level of the line.
; With the direction from the first strong character it is 0,
; because the line starts with the isolate initiator AI
; and ends with its PDI.
(define bidi-line-paragraph-level ((direction paragraph-direction-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (paragraph-direction-case direction
                            :right-to-left 1
                            :otherwise 0)
  :hooks nil)

;;;;;;;;;;;;;;;;;;;; rule L1 on a part of a line

; Whether everything from the start of a list of classes
; to its first separator is white space or isolate formatting characters,
; where FLAG says the same of what follows the list.
(define bidi-trailing-flag ((classes bidi-class-listp) (flag booleanp))
  :returns (yes/no booleanp)
  (cond ((endp classes) (and flag t))
        ((or (equal (bidi-class-kind (car classes)) :segment-separator)
             (equal (bidi-class-kind (car classes)) :paragraph-separator))
         t)
        ((or (equal (bidi-class-kind (car classes)) :white-space)
             (bidi-class-isolate-formatting-p (car classes)))
         (bidi-trailing-flag (cdr classes) flag))
        (t nil))
  :hooks nil)

; Rule L1 on a list of classes that is followed by more of the line.
(define bidi-reset-classes ((classes bidi-class-listp)
                            (levels nat-listp)
                            (pl natp)
                            (flag booleanp))
  :returns (new-levels nat-listp)
  (cond ((or (endp classes) (endp levels)) nil)
        ((or (equal (bidi-class-kind (car classes)) :segment-separator)
             (equal (bidi-class-kind (car classes)) :paragraph-separator))
         (cons (nfix pl)
               (bidi-reset-classes (cdr classes) (cdr levels) pl flag)))
        ((or (equal (bidi-class-kind (car classes)) :white-space)
             (bidi-class-isolate-formatting-p (car classes)))
         (cons (if (bidi-trailing-flag (cdr classes) flag)
                   (nfix pl)
                 (nfix (car levels)))
               (bidi-reset-classes (cdr classes) (cdr levels) pl flag)))
        (t (cons (nfix (car levels))
                 (bidi-reset-classes (cdr classes) (cdr levels) pl flag))))
  :hooks nil)

; The white space and the isolate formatting characters
; at the end of a list have the level LEVEL.
(define bidi-trailing-at-level-p ((classes bidi-class-listp)
                                  (levels nat-listp)
                                  (level natp))
  :returns (yes/no booleanp)
  (or (endp classes)
      (and (or (not (bidi-trailing-classes-p classes))
               (equal (car levels) level))
           (bidi-trailing-at-level-p (cdr classes) (cdr levels) level)))
  :hooks nil)
