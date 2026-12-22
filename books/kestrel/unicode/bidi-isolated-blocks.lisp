; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-guarded-plain")
(include-book "bidi-trailing-classes")

(local (include-book "bidi-sequence-levels"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))
(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorem
; of the book source-code-ordering-theorem.lisp,
; which includes it locally through the book
; source-code-ordering-blocks.lisp.
; See that book for the outline of the proof.
;
; A class is plain if it is not B (Paragraph Separator),
; not one of the classes that rule X9 of the Unicode Bidirectional Algorithm
; removes, and not the class of an isolate formatting character
; (see the book bidi-guarded-plain.lisp).
; A block is an isolate initiator and a list of characters of plain classes,
; its content (recognizers BIDI-BLOCK-LISTP and BIDI-BLOCKS-OK-P).
; A line of blocks is the isolate initiator AI, which is LRI or RLI,
; then each block followed by PDI, then a last PDI (function BIDI-LINE-CHARS).
; This is the form of a line of source code after the isolate insertion
; of UTS #55, Section 4.1.2.1, when the atoms have plain classes.
;
; This book finds the levels that the algorithm gives to such a line
; as a paragraph, at the paragraph embedding level 0 or 1
; (theorem BIDI-PARAGRAPH-LEVELS-OF-LINE, function BIDI-LINE-FINAL):
;
; - Rules X1 to X8 give the paragraph embedding level to AI
;   and to the last PDI; the next level in the direction of AI,
;   called LOUT here, to the isolate initiator of each block
;   and to the PDI after the block; and to the content of a block
;   the next level after LOUT in the direction of its isolate initiator
;   (function BIDI-BLOCK-LEVEL).  Rule X9 removes nothing.
;
; - After rule X10, the content of a block has the levels
;   of one call of BIDI-RESOLVE-SEQUENCE (function BIDI-BLOCK-RESOLVED),
;   and every inserted character keeps its level.
;   The two theorems of the book bidi-sequence-levels.lisp give this
;   position by position.
;
; - Rule L1 is BIDI-RESET-CLASSES on the content of each block,
;   with a flag that says whether only white space
;   and isolate formatting characters follow, up to a separator
;   or to the end of the line (function BIDI-TRAILING-FLAG).
;
; The book also gives the levels of a paragraph of plain classes
; at any paragraph embedding level (theorem BIDI-PARAGRAPH-LEVELS-WHEN-PLAIN,
; function BIDI-PLAIN-FINAL), three properties of those levels
; before rule L1 (function BIDI-PLAIN-RESOLVED),
; the paragraph embedding level of the line,
; and the order of display of the line and of a text of plain classes
; from their levels (theorems BIDI-ORDER-OF-CHARS-OF-LINE
; and BIDI-ORDER-OF-CHARS-WHEN-PLAIN).

(local (in-theory (enable fix)))

(defrulel nfix-when-natp-local
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;; rules X1 to X8 on plain classes

(defrulel bidi-explicit-step-when-plain
  (implies (and (bidi-plain-class-p class)
                (equal (directional-override-kind
                        (directional-status->override
                         (explicit-state->top st)))
                       :neutral))
           (equal (bidi-explicit-step class rest st paragraph-level)
                  (mv (directional-status->level (explicit-state->top st))
                      (bidi-class-fix class)
                      (explicit-state-fix st))))
  :enable (bidi-explicit-step
           bidi-plain-class-p
           bidi-class-removed-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p
           apply-directional-override))

(defrulel bidi-explicit-levels-from-of-append-of-plain
  (implies (and (bidi-plain-class-listp x)
                (equal (directional-override-kind
                        (directional-status->override
                         (explicit-state->top st)))
                       :neutral))
           (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                  (append x y) st paragraph-level))
                       (append (repeat (len x)
                                       (directional-status->level
                                        (explicit-state->top st)))
                               (mv-nth 0 (bidi-explicit-levels-from
                                          y st paragraph-level))))
                (equal (mv-nth 1 (bidi-explicit-levels-from
                                  (append x y) st paragraph-level))
                       (append (bidi-class-list-fix x)
                               (mv-nth 1 (bidi-explicit-levels-from
                                          y st paragraph-level))))))
  :induct (len x)
  :enable (len append repeat bidi-class-list-fix)
  :expand ((:free (a b)
            (bidi-explicit-levels-from (cons a b) st paragraph-level))))

;;;;;;;;;;;;;;;;;;;; rules X1 to X8 on an isolate with plain content

(defrulel bidi-first-strong-of-plain-content
  (implies (and (bidi-plain-class-listp x)
                (equal (bidi-class-kind pdi) :pop-directional-isolate))
           (equal (bidi-first-strong (append x (cons pdi rest)) 0 t)
                  (bidi-first-strong x 0 nil)))
  :induct (len x)
  :enable (len append bidi-first-strong bidi-plain-class-p
               bidi-class-isolate-formatting-p)
  :expand ((:free (a b in) (bidi-first-strong (cons a b) 0 in))
           (bidi-first-strong x 0 nil)))

; The state of rules X1 to X8 inside one isolate
; at the paragraph embedding level.
(local
 (defun state-in-isolate (paragraph-level lout)
   (make-explicit-state
    :top (make-directional-status :level lout
                                  :override (directional-override-neutral)
                                  :isolate t)
    :below (list (make-directional-status
                  :level paragraph-level
                  :override (directional-override-neutral)
                  :isolate nil))
    :overflow-isolates 0
    :overflow-embeddings 0
    :valid-isolates 1)))

; Whether an isolate initiator with a plain content
; starts an isolate from right to left.
(define bidi-isolate-rtl-p ((initiator bidi-class-p)
                            (content bidi-class-listp))
  :returns (yes/no booleanp)
  (bidi-class-case initiator
                   :right-to-left-isolate t
                   :first-strong-isolate
                   (equal (bidi-first-strong-level content nil) 1)
                   :otherwise nil)
  :hooks nil)

(local (in-theory (enable bidi-isolate-rtl-p)))

(defrulel bidi-explicit-levels-from-of-isolate-with-plain-content
  (implies (and (bidi-class-isolate-initiator-p initiator)
                (bidi-plain-class-listp x)
                (equal (bidi-class-kind pdi) :pop-directional-isolate)
                (natp lout)
                (natp paragraph-level)
                (<= lout 100))
           (b* ((st (state-in-isolate paragraph-level lout))
                (e (least-greater-level lout (bidi-isolate-rtl-p initiator x))))
             (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                    (cons initiator (append x (cons pdi rest)))
                                    st
                                    paragraph-level))
                         (cons lout
                               (append (repeat (len x) e)
                                       (cons lout
                                             (mv-nth
                                              0
                                              (bidi-explicit-levels-from
                                               rest st paragraph-level))))))
                  (equal (mv-nth 1 (bidi-explicit-levels-from
                                    (cons initiator (append x (cons pdi rest)))
                                    st
                                    paragraph-level))
                         (cons (bidi-class-fix initiator)
                               (append (bidi-class-list-fix x)
                                       (cons (bidi-class-fix pdi)
                                             (mv-nth
                                              1
                                              (bidi-explicit-levels-from
                                               rest st paragraph-level)))))))))
  :enable (bidi-explicit-step
           bidi-class-isolate-initiator-p
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           directional-status-pop-to-isolate
           apply-directional-override
           least-greater-level
           bidi-max-depth
           bidi-first-strong-level
           natp
           nfix)
  :expand ((:free (a b st)
            (bidi-explicit-levels-from (cons a b) st paragraph-level))))

;;;;;;;;;;;;;;;;;;;; a line of isolates with plain contents

; A block is an isolate initiator and the plain characters of the isolate,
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

(define bidi-blocks-ok-p ((blocks bidi-block-listp))
  :returns (yes/no booleanp)
  (or (endp blocks)
      (and (bidi-class-isolate-initiator-p (bidi-char->class (caar blocks)))
           (bidi-plain-class-listp (bidi-char-list-classes (cdar blocks)))
           (bidi-blocks-ok-p (cdr blocks))))
  :hooks nil)

(local (in-theory (enable bidi-blocks-ok-p)))

(define bidi-blocks-chars ((blocks bidi-block-listp) (pdi bidi-char-p))
  :returns (chars bidi-char-listp)
  (if (endp blocks)
      nil
    (cons (bidi-char-fix (caar blocks))
          (append (bidi-char-list-fix (cdar blocks))
                  (cons (bidi-char-fix pdi)
                        (bidi-blocks-chars (cdr blocks) pdi)))))
  :hooks nil)

(local (in-theory (enable bidi-blocks-chars)))

(define bidi-block-level ((lout natp) (block bidi-block-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (least-greater-level
   lout
   (bidi-isolate-rtl-p (bidi-char->class (car block))
                       (bidi-char-list-classes (cdr block))))
  :hooks nil)

(local (in-theory (enable bidi-block-level)))

(local
 (defun blocks-levels (blocks lout)
   (if (endp blocks)
       nil
     (cons lout
           (append (repeat (len (cdar blocks))
                           (bidi-block-level lout (car blocks)))
                   (cons lout
                         (blocks-levels (cdr blocks) lout)))))))

(defrulel bidi-char-list-classes-of-append
  (equal (bidi-char-list-classes (append x y))
         (append (bidi-char-list-classes x)
                 (bidi-char-list-classes y)))
  :induct (len x)
  :enable (len append bidi-char-list-classes))

(defrulel bidi-char-list-classes-of-cons
  (equal (bidi-char-list-classes (cons a x))
         (cons (bidi-char->class a)
               (bidi-char-list-classes x)))
  :enable bidi-char-list-classes)

(defrulel bidi-char-list-classes-of-bidi-char-list-fix
  (equal (bidi-char-list-classes (bidi-char-list-fix x))
         (bidi-char-list-classes x)))

(defrulel bidi-explicit-levels-from-of-blocks
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (natp paragraph-level)
                (<= lout 100))
           (b* ((st (state-in-isolate paragraph-level lout)))
             (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                    (append (bidi-char-list-classes
                                             (bidi-blocks-chars blocks pdi))
                                            rest)
                                    st
                                    paragraph-level))
                         (append (blocks-levels blocks lout)
                                 (mv-nth 0 (bidi-explicit-levels-from
                                            rest st paragraph-level))))
                  (equal (mv-nth 1 (bidi-explicit-levels-from
                                    (append (bidi-char-list-classes
                                             (bidi-blocks-chars blocks pdi))
                                            rest)
                                    st
                                    paragraph-level))
                         (append (bidi-char-list-classes
                                  (bidi-blocks-chars blocks pdi))
                                 (mv-nth 1 (bidi-explicit-levels-from
                                            rest st paragraph-level)))))))
  :induct (len blocks)
  :enable len
  :disable (state-in-isolate
            bidi-isolate-rtl-p
            bidi-class-fix-when-pop-directional-isolate
            bidi-class-fix-when-left-to-right-isolate
            bidi-class-fix-when-right-to-left-isolate
            bidi-class-fix-when-first-strong-isolate))

(define bidi-line-chars ((ai bidi-char-p)
                         (blocks bidi-block-listp)
                         (pdi bidi-char-p))
  :returns (chars bidi-char-listp)
  (cons (bidi-char-fix ai)
        (append (bidi-blocks-chars blocks pdi)
                (list (bidi-char-fix pdi))))
  :hooks nil)

(local (in-theory (enable bidi-line-chars)))

; The level of the content of the first isolate of the line.
(define bidi-line-outer-level ((paragraph-level natp) (ai bidi-char-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (least-greater-level paragraph-level
                       (equal (bidi-class-kind (bidi-char->class ai))
                              :right-to-left-isolate))
  :hooks nil)

(local (in-theory (enable bidi-line-outer-level)))

(defrulel bidi-explicit-levels-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp paragraph-level)
                (<= paragraph-level 1))
           (and (equal (mv-nth 0 (bidi-explicit-levels
                                  (bidi-char-list-classes
                                   (bidi-line-chars ai blocks pdi))
                                  paragraph-level))
                       (cons paragraph-level
                             (append (blocks-levels
                                      blocks
                                      (bidi-line-outer-level paragraph-level
                                                             ai))
                                     (list paragraph-level))))
                (equal (mv-nth 1 (bidi-explicit-levels
                                  (bidi-char-list-classes
                                   (bidi-line-chars ai blocks pdi))
                                  paragraph-level))
                       (bidi-char-list-classes
                        (bidi-line-chars ai blocks pdi)))))
  :enable (bidi-explicit-levels
           bidi-explicit-step
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           directional-status-pop-to-isolate
           apply-directional-override
           least-greater-level
           bidi-max-depth
           natp nfix)
  :expand ((:free (a b st)
            (bidi-explicit-levels-from (cons a b) st paragraph-level))
           (:free (st)
            (bidi-explicit-levels-from nil st paragraph-level)))
  :use ((:instance bidi-explicit-levels-from-of-blocks
                   (lout (bidi-line-outer-level paragraph-level ai))
                   (rest (list (bidi-char->class pdi)))))
  :disable (bidi-explicit-levels-from-of-blocks
            bidi-isolate-rtl-p
            bidi-blocks-chars
            blocks-levels
            bidi-class-fix-when-pop-directional-isolate
            bidi-class-fix-when-left-to-right-isolate
            bidi-class-fix-when-right-to-left-isolate))

;;;;;;;;;;;;;;;;;;;; the characters of the line with their levels

(local
 (defun mk-lchar (char level)
   (make-bidi-leveled-char :original (bidi-char->class char)
                           :class (bidi-char->class char)
                           :bracket (bidi-char->bracket char)
                           :level level)))

(defrulel fields-of-mk-lchar
  (and (equal (bidi-leveled-char->level (mk-lchar char level))
              (nfix level))
       (equal (bidi-leveled-char->original (mk-lchar char level))
              (bidi-char->class char))
       (equal (bidi-leveled-char->class (mk-lchar char level))
              (bidi-char->class char))
       (equal (bidi-leveled-char->bracket (mk-lchar char level))
              (bidi-char->bracket char))
       (bidi-leveled-char-p (mk-lchar char level))))

(local
 (defun flat-lchars (chars level)
   (if (endp chars)
       nil
     (cons (mk-lchar (car chars) level)
           (flat-lchars (cdr chars) level)))))

(local
 (defun blocks-lchars (blocks pdi lout)
   (if (endp blocks)
       nil
     (cons (mk-lchar (caar blocks) lout)
           (append (flat-lchars (cdar blocks)
                                (bidi-block-level lout (car blocks)))
                   (cons (mk-lchar pdi lout)
                         (blocks-lchars (cdr blocks) pdi lout)))))))

(local
 (defun line-lchars (ai blocks pdi paragraph-level)
   (cons (mk-lchar ai paragraph-level)
         (append (blocks-lchars blocks
                                pdi
                                (bidi-line-outer-level paragraph-level ai))
                 (list (mk-lchar pdi paragraph-level))))))

(defrulel bidi-leveled-chars-of-append
  (implies (and (equal (len levels1) (len chars1))
                (equal (len classes1) (len chars1)))
           (equal (bidi-leveled-chars (append chars1 chars2)
                                      (append levels1 levels2)
                                      (append classes1 classes2))
                  (append (bidi-leveled-chars chars1 levels1 classes1)
                          (bidi-leveled-chars chars2 levels2 classes2))))
  :induct (bidi-leveled-chars chars1 levels1 classes1)
  :enable (bidi-leveled-chars len append))

(defrulel bidi-leveled-chars-of-flat
  (equal (bidi-leveled-chars chars
                             (repeat (len chars) level)
                             (bidi-char-list-classes chars))
         (flat-lchars chars level))
  :induct (len chars)
  :enable (len repeat bidi-leveled-chars bidi-char-list-classes))

(defrulel len-of-blocks-levels
  (equal (len (blocks-levels blocks lout))
         (len (bidi-blocks-chars blocks pdi)))
  :induct (len blocks)
  :enable len)

(defrulel bidi-leveled-chars-of-blocks
  (equal (bidi-leveled-chars (bidi-blocks-chars blocks pdi)
                             (blocks-levels blocks lout)
                             (bidi-char-list-classes
                              (bidi-blocks-chars blocks pdi)))
         (blocks-lchars blocks pdi lout))
  :induct (len blocks)
  :enable (len bidi-leveled-chars)
  :disable bidi-block-level
  :expand ((:free (a b c d e f) (bidi-leveled-chars (cons a b)
                                                    (cons c d)
                                                    (cons e f)))))

(defrulel bidi-remove-by-x9-of-append
  (equal (bidi-remove-by-x9 (append x y))
         (append (bidi-remove-by-x9 x)
                 (bidi-remove-by-x9 y)))
  :induct (len x)
  :enable (len append bidi-remove-by-x9))

(defrulel bidi-remove-by-x9-of-flat-lchars
  (implies (bidi-plain-class-listp (bidi-char-list-classes chars))
           (equal (bidi-remove-by-x9 (flat-lchars chars level))
                  (flat-lchars chars level)))
  :induct (len chars)
  :enable (len bidi-remove-by-x9 bidi-plain-class-p bidi-char-list-classes))

(defrulel bidi-remove-by-x9-of-blocks-lchars
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-remove-by-x9 (blocks-lchars blocks pdi lout))
                  (blocks-lchars blocks pdi lout)))
  :induct (len blocks)
  :enable (len bidi-remove-by-x9 bidi-class-isolate-initiator-p
               bidi-class-removed-p)
  :disable bidi-block-level)

; The characters of the line after rule X9, with their explicit levels.
(defruledl lchars-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp paragraph-level)
                (<= paragraph-level 1))
           (b* ((chars (bidi-line-chars ai blocks pdi))
                ((mv levels classes)
                 (bidi-explicit-levels (bidi-char-list-classes chars)
                                       paragraph-level)))
             (equal (bidi-remove-by-x9
                     (bidi-leveled-chars chars levels classes))
                    (line-lchars ai blocks pdi paragraph-level))))
  :enable (bidi-leveled-chars bidi-remove-by-x9 bidi-class-removed-p)
  :disable (bidi-blocks-chars blocks-levels blocks-lchars bidi-line-outer-level
                              bidi-leveled-chars-of-append
                              bidi-explicit-levels-of-line)
  :use (bidi-explicit-levels-of-line
        (:instance bidi-leveled-chars-of-append
                  (chars1 (bidi-blocks-chars blocks pdi))
                  (levels1 (blocks-levels
                            blocks
                            (bidi-line-outer-level paragraph-level ai)))
                  (classes1 (bidi-char-list-classes
                             (bidi-blocks-chars blocks pdi)))
                  (chars2 (list (bidi-char-fix pdi)))
                  (levels2 (list paragraph-level))
                  (classes2 (list (bidi-char->class pdi))))))

;;;;;;;;;;;;;;;;;;;; the line meets the conditions of the book
;;;;;;;;;;;;;;;;;;;; bidi-sequence-levels.lisp

(local (in-theory (disable mk-lchar)))

(defrulel bidi-level-classes-trailing-p-of-append
  (equal (bidi-level-classes-trailing-p e (append x y))
         (and (bidi-level-classes-trailing-p e x)
              (bidi-level-classes-trailing-p e y)))
  :induct (len x)
  :enable (len append bidi-level-classes-trailing-p))

(defrulel bidi-level-classes-trailing-p-of-flat-lchars
  (implies (and (natp level)
                (natp e)
                (not (equal level e)))
           (bidi-level-classes-trailing-p e (flat-lchars chars level)))
  :induct (len chars)
  :enable (len bidi-level-classes-trailing-p))

(defrulel block-level-above-lout
  (implies (natp lout)
           (< lout (bidi-block-level lout block)))
  :rule-classes :linear
  :enable (least-greater-level nfix))

(defrulel natp-of-block-level
  (natp (bidi-block-level lout block))
  :rule-classes :type-prescription)

(defrulel block-level-is-not-lout
  (implies (natp lout)
           (not (equal (bidi-block-level lout block) lout)))
  :use block-level-above-lout
  :disable (bidi-block-level block-level-above-lout))

(defrulel bidi-level-classes-trailing-p-of-blocks-lchars
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout))
           (bidi-level-classes-trailing-p lout
                                          (blocks-lchars blocks pdi lout)))
  :induct (len blocks)
  :enable (len bidi-level-classes-trailing-p bidi-trailing-class-p
               bidi-class-isolate-formatting-p)
  :disable bidi-block-level)

(defrulel bidi-level-ends-low-p-of-append-of-flat-lchars
  (implies (and (natp level)
                (natp e)
                (not (equal level e))
                (bidi-level-ends-low-p e rest))
           (bidi-level-ends-low-p e (append (flat-lchars chars level) rest)))
  :induct (len chars)
  :enable (len bidi-level-ends-low-p))

(defrulel level-of-car-of-blocks-lchars-and-post
  (implies (and (natp lout)
                (or (endp post)
                    (<= (bidi-leveled-char->level (car post)) lout)))
           (<= (bidi-leveled-char->level
                (car (append (blocks-lchars blocks pdi lout) post)))
               lout))
  :rule-classes (:rewrite :linear)
  :expand ((blocks-lchars blocks pdi lout))
  :disable bidi-block-level)

(defrulel level-of-car-of-blocks-lchars
  (implies (natp lout)
           (<= (bidi-leveled-char->level (car (blocks-lchars blocks pdi lout)))
               lout))
  :rule-classes (:rewrite :linear)
  :expand ((blocks-lchars blocks pdi lout))
  :disable bidi-block-level)

(defrulel bidi-level-ends-low-p-of-pdi-and-blocks
  (implies (and (bidi-level-ends-low-p lout
                                       (append (blocks-lchars blocks pdi lout)
                                               post))
                (natp lout)
                (or (endp post)
                    (<= (bidi-leveled-char->level (car post)) lout)))
           (bidi-level-ends-low-p
            lout
            (cons (mk-lchar pdi lout)
                  (append (blocks-lchars blocks pdi lout) post))))
  :expand ((:free (a b) (bidi-level-ends-low-p lout (cons a b))))
  :disable (bidi-block-level blocks-lchars))

(defrulel bidi-level-ends-low-p-of-blocks-lchars
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (bidi-level-ends-low-p lout post)
                (or (endp post)
                    (<= (bidi-leveled-char->level (car post)) lout)))
           (bidi-level-ends-low-p lout
                                  (append (blocks-lchars blocks pdi lout)
                                          post)))
  :induct (len blocks)
  :enable len
  :disable bidi-block-level
  :expand ((:free (a b) (bidi-level-ends-low-p lout (cons a b)))))

(defrulel len-of-flat-lchars
  (equal (len (flat-lchars chars level))
         (len chars))
  :induct (len chars)
  :enable len)

(defrulel bidi-matching-pdi-of-append-of-flat-lchars
  (implies (bidi-plain-class-listp (bidi-char-list-classes chars))
           (equal (bidi-matching-pdi (append (flat-lchars chars level) rest)
                                     depth)
                  (and (bidi-matching-pdi rest depth)
                       (+ (len chars) (bidi-matching-pdi rest depth)))))
  :induct (len chars)
  :enable (len bidi-matching-pdi bidi-plain-class-p
               bidi-class-isolate-formatting-p)
  :expand ((:free (a b) (bidi-matching-pdi (cons a b) depth))))

(defrulel bidi-matching-pdi-of-append-of-blocks-lchars
  (implies (and (bidi-blocks-ok-p blocks)
                (natp depth)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-matching-pdi (append (blocks-lchars blocks pdi lout)
                                             post)
                                     depth)
                  (and (bidi-matching-pdi post depth)
                       (+ (len (blocks-lchars blocks pdi lout))
                          (bidi-matching-pdi post depth)))))
  :induct (len blocks)
  :enable (len nfix natp bidi-class-isolate-initiator-p)
  :disable bidi-block-level
  :expand ((:free (a b depth) (bidi-matching-pdi (cons a b) depth))))

(defrulel bidi-leveled-char-at-of-len-of-append
  (implies (consp y)
           (equal (bidi-leveled-char-at (len x) (append x y))
                  (bidi-leveled-char-fix (car y))))
  :induct (len x)
  :enable (len append bidi-leveled-char-at))

(defrulel bidi-leveled-char-at-after-flat-lchars
  (implies (consp y)
           (equal (bidi-leveled-char-at (len chars)
                                        (append (flat-lchars chars level) y))
                  (bidi-leveled-char-fix (car y))))
  :use (:instance bidi-leveled-char-at-of-len-of-append
                  (x (flat-lchars chars level)))
  :disable bidi-leveled-char-at-of-len-of-append)

(defrulel bidi-isolates-keep-level-p-of-append-of-flat-lchars
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (bidi-isolates-keep-level-p rest))
           (bidi-isolates-keep-level-p (append (flat-lchars chars level)
                                               rest)))
  :induct (len chars)
  :enable (len bidi-isolates-keep-level-p bidi-plain-class-p
               bidi-class-isolate-formatting-p))

(defrulel bidi-isolates-keep-level-p-of-blocks-lchars
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (bidi-isolates-keep-level-p post))
           (bidi-isolates-keep-level-p (append (blocks-lchars blocks pdi lout)
                                               post)))
  :induct (len blocks)
  :enable (len bidi-class-isolate-initiator-p)
  :disable bidi-block-level
  :expand ((:free (a b) (bidi-isolates-keep-level-p (cons a b)))
           (:free (a b) (bidi-matching-pdi (cons a b) 0))))

;;;;;;;;;;;;;;;;;;;; the content of a block is a flat range

(defrulel bidi-leveled-char-at-of-cons
  (implies (natp k)
           (equal (bidi-leveled-char-at k (cons a b))
                  (if (equal k 0)
                      (bidi-leveled-char-fix a)
                    (bidi-leveled-char-at (- k 1) b))))
  :enable (natp nfix)
  :expand ((bidi-leveled-char-at k (cons a b))))

(defrulel bidi-leveled-char-at-of-append-after
  (implies (natp k)
           (equal (bidi-leveled-char-at (+ k (len x)) (append x y))
                  (bidi-leveled-char-at k y)))
  :induct (len x)
  :enable (len append natp nfix))

(defrulel bidi-flat-range-p-of-append-after
  (implies (natp a)
           (equal (bidi-flat-range-p e (+ a (len x)) n (append x y))
                  (bidi-flat-range-p e a n y)))
  :induct (bidi-flat-range-p e a n y)
  :enable (bidi-flat-range-p natp nfix)
  :expand ((bidi-flat-range-p e (+ a (len x)) n (append x y))))

(defrulel bidi-flat-range-p-of-cons-after
  (implies (natp a)
           (equal (bidi-flat-range-p e (+ 1 a) n (cons c y))
                  (bidi-flat-range-p e a n y)))
  :use (:instance bidi-flat-range-p-of-append-after (x (list c)))
  :disable bidi-flat-range-p-of-append-after
  :enable len)

(defrulel bidi-flat-range-p-of-0
  (bidi-flat-range-p e a 0 lchars)
  :enable bidi-flat-range-p)

(defrulel bidi-flat-range-p-of-flat-lchars
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes content))
                (natp e))
           (bidi-flat-range-p e
                              0
                              (len content)
                              (append (flat-lchars content e) rest)))
  :induct (len content)
  :enable (len bidi-plain-class-p)
  :expand ((:free (a b) (bidi-flat-range-p e 0 (+ 1 (len (cdr content)))
                                           (cons a b))))
  :hints ('(:use ((:instance bidi-flat-range-p-of-cons-after
                             (a 0)
                             (n (len (cdr content)))
                             (c (mk-lchar (car content) e))
                             (y (append (flat-lchars (cdr content) e)
                                        rest)))))))

;;;;;;;;;;;;;;;;;;;; two lists are equal if they are equal at each position

(local
 (defun nth-diff (x y)
   (if (or (atom x)
           (atom y)
           (not (equal (car x) (car y))))
       0
     (+ 1 (nth-diff (cdr x) (cdr y))))))

(defruledl equal-when-nth-of-nth-diff
  (implies (and (true-listp x)
                (true-listp y)
                (equal (len x) (len y))
                (not (equal x y)))
           (and (< (nth-diff x y) (len x))
                (not (equal (nth (nth-diff x y) x)
                            (nth (nth-diff x y) y)))))
  :induct (nth-diff x y)
  :enable (len nth))

;;;;;;;;;;;;;;;;;;;; the levels of one block after rule X10

(define bidi-plain-resolved ((chars bidi-char-listp) (level natp))
  :returns (levels nat-listp)
  (bidi-resolve-sequence (bidi-char-list-classes chars)
                         (bidi-char-list-brackets chars)
                         (bidi-level-direction level)
                         (bidi-level-direction level)
                         level)
  :hooks nil)

(local (in-theory (enable bidi-plain-resolved)))

(define bidi-block-resolved ((lout natp) (block bidi-block-p))
  :returns (levels nat-listp)
  (bidi-plain-resolved (cdr block) (bidi-block-level lout block))
  :hooks nil)

(local (in-theory (enable bidi-block-resolved)))

(defrulel len-of-block-resolved
  (equal (len (bidi-block-resolved lout block))
         (len (cdr block)))
  :disable bidi-block-level)

(defrulel classes-and-brackets-of-flat-lchars
  (and (equal (bidi-leveled-char-list-classes (flat-lchars chars level))
              (bidi-char-list-classes chars))
       (equal (bidi-leveled-char-list-brackets (flat-lchars chars level))
              (bidi-char-list-brackets chars)))
  :induct (len chars)
  :enable (len bidi-leveled-char-list-classes bidi-leveled-char-list-brackets
               bidi-char-list-classes bidi-char-list-brackets))

(defrulel take-of-len-of-append-of-flat-lchars
  (equal (take (len chars) (append (flat-lchars chars level) y))
         (flat-lchars chars level))
  :induct (len chars)
  :enable (len take))

(defrulel nthcdr-of-len-and-append
  (implies (natp k)
           (equal (nthcdr (+ k (len x)) (append x y))
                  (nthcdr k y)))
  :induct (len x)
  :enable (len append nthcdr natp))

; The level of a character of the content of a block.
(defruledl nth-of-resolved-in-block-content
  (implies (and (equal lc (append pre
                                  (cons (mk-lchar init lout)
                                        (append (flat-lchars content e)
                                                (cons (mk-lchar pdi lout)
                                                      rest)))))
                (equal e (bidi-block-level lout (cons init content)))
                (bidi-plain-class-listp (bidi-char-list-classes content))
                (natp lout)
                (<= (nfix paragraph-level) lout)
                (natp k)
                (< k (len content)))
           (equal (nth (+ 1 k (len pre))
                       (bidi-resolve-sequences-from
                        0
                        lc
                        paragraph-level
                        (bidi-leveled-char-list-levels lc)))
                  (nth k (bidi-block-resolved lout (cons init content)))))
  :use (:instance nth-of-bidi-resolve-sequences-from-in-flat-range
                  (lchars lc)
                  (levels (bidi-leveled-char-list-levels lc))
                  (a (+ 1 (len pre)))
                  (n (len content))
                  (p (+ 1 k (len pre))))
  :enable (natp nfix len)
  :disable (bidi-block-level
            bidi-flat-range-p-of-cons-after
            bidi-flat-range-p-of-append-after
            bidi-leveled-char-at-of-append-after
            nthcdr-of-len-and-append)
  :hints ('(:use ((:instance bidi-flat-range-p-of-append-after
                             (x pre)
                             (a 1)
                             (n (len content))
                             (y (cons (mk-lchar init lout)
                                      (append (flat-lchars content e)
                                              (cons (mk-lchar pdi lout)
                                                    rest)))))
                  (:instance bidi-flat-range-p-of-cons-after
                             (a 0)
                             (n (len content))
                             (c (mk-lchar init lout))
                             (y (append (flat-lchars content e)
                                        (cons (mk-lchar pdi lout) rest))))
                  (:instance bidi-leveled-char-at-of-append-after
                             (x pre)
                             (k 0)
                             (y (cons (mk-lchar init lout)
                                      (append (flat-lchars content e)
                                              (cons (mk-lchar pdi lout)
                                                    rest)))))
                  (:instance bidi-leveled-char-at-of-append-after
                             (x pre)
                             (k (+ 1 (len content)))
                             (y (cons (mk-lchar init lout)
                                      (append (flat-lchars content e)
                                              (cons (mk-lchar pdi lout)
                                                    rest)))))
                  (:instance nthcdr-of-len-and-append
                             (x pre)
                             (k 1)
                             (y (cons (mk-lchar init lout)
                                      (append (flat-lchars content e)
                                              (cons (mk-lchar pdi lout)
                                                    rest)))))))))

;;;;;;;;;;;;;;;;;;;; the levels of the blocks after rule X10

(local
 (defun blocks-resolved (blocks lout)
   (if (endp blocks)
       nil
     (cons lout
           (append (bidi-block-resolved lout (car blocks))
                   (cons lout
                         (blocks-resolved (cdr blocks) lout)))))))

(defrulel bidi-leveled-char-at-of-append
  (implies (natp q)
           (equal (bidi-leveled-char-at q (append x y))
                  (if (< q (len x))
                      (bidi-leveled-char-at q x)
                    (bidi-leveled-char-at (- q (len x)) y))))
  :induct (nth q x)
  :enable (len append natp nfix nth)
  :disable (bidi-leveled-char-at-of-append-after
            bidi-leveled-char-at-of-len-of-append)
  :expand ((bidi-leveled-char-at q x)
           (bidi-leveled-char-at 0 x)
           (bidi-leveled-char-at 0 (append x y))))

; An isolate initiator or PDI that was inserted.
(defruledl nth-of-resolved-at-lout
  (implies (and (equal levels (bidi-leveled-char-list-levels lc))
                (bidi-isolates-keep-level-p lc)
                (bidi-level-classes-trailing-p lout lc)
                (bidi-level-ends-low-p lout lc)
                (natp lout)
                (<= (nfix paragraph-level) lout)
                (natp q)
                (< q (len lc))
                (equal (bidi-leveled-char->level (bidi-leveled-char-at q lc))
                       lout))
           (equal (nth q
                       (bidi-resolve-sequences-from 0 lc paragraph-level
                                                    levels))
                  lout))
  :use (:instance nth-of-bidi-resolve-sequences-from-when-level-is-trailing
                  (lchars lc)
                  (e lout)
                  (p q)))

; A character of the content of a block, by its position in the line.
(defruledl nth-of-resolved-in-block-content-at
  (implies (and (equal levels
                       (bidi-leveled-char-list-levels
                        (append pre
                                (cons (mk-lchar (car block) lout)
                                      (append (flat-lchars
                                               (cdr block)
                                               (bidi-block-level lout block))
                                              (cons (mk-lchar pdi lout)
                                                    rest))))))
                (bidi-plain-class-listp (bidi-char-list-classes (cdr block)))
                (natp lout)
                (<= (nfix paragraph-level) lout)
                (natp q)
                (<= (len pre) q)
                (not (equal q (len pre)))
                (<= q (+ (len pre) (len (cdr block)))))
           (equal (nth q
                       (bidi-resolve-sequences-from
                        0
                        (append pre
                                (cons (mk-lchar (car block) lout)
                                      (append (flat-lchars
                                               (cdr block)
                                               (bidi-block-level lout block))
                                              (cons (mk-lchar pdi lout)
                                                    rest))))
                        paragraph-level
                        levels))
                  (nth (- q (+ 1 (len pre)))
                       (bidi-block-resolved lout block))))
  :use (:instance nth-of-resolved-in-block-content
                  (lc (append pre
                              (cons (mk-lchar (car block) lout)
                                    (append (flat-lchars
                                             (cdr block)
                                             (bidi-block-level lout block))
                                            (cons (mk-lchar pdi lout)
                                                  rest)))))
                  (init (car block))
                  (content (cdr block))
                  (e (bidi-block-level lout block))
                  (k (- q (+ 1 (len pre)))))
  :disable (bidi-block-level bidi-block-resolved)
  :enable (natp nfix))

(local
 (defun peel-induction (q pre blocks pdi lout)
   (declare (xargs :measure (len blocks)
                   :hints (("Goal" :in-theory (enable len o-p o-finp
                                                      o< natp)))))
   (cond ((endp blocks) (list q pre pdi lout))
         ((equal q (len pre)) nil)
         ((<= q (+ (len pre) (len (cdar blocks)))) nil)
         ((equal q (+ 1 (len pre) (len (cdar blocks)))) nil)
         (t (peel-induction
             q
             (append pre
                     (cons (mk-lchar (caar blocks) lout)
                           (append (flat-lchars (cdar blocks)
                                                (bidi-block-level lout
                                                                  (car blocks)))
                                   (list (mk-lchar pdi lout)))))
             (cdr blocks)
             pdi
             lout)))))

(defrulel len-of-blocks-resolved
  (equal (len (blocks-resolved blocks lout))
         (len (blocks-lchars blocks pdi lout)))
  :induct (len blocks)
  :enable len
  :disable (bidi-block-level bidi-block-resolved))

; The PDI that closes a block.
(defruledl nth-of-resolved-at-pdi-of-block
  (b* ((lc (append pre
                   (cons (mk-lchar (car block) lout)
                         (append (flat-lchars (cdr block)
                                              (bidi-block-level lout block))
                                 (cons (mk-lchar pdi lout)
                                       rest))))))
    (implies (and (bidi-isolates-keep-level-p lc)
                  (bidi-level-classes-trailing-p lout lc)
                  (bidi-level-ends-low-p lout lc)
                  (natp lout)
                  (<= (nfix paragraph-level) lout))
             (equal (nth (+ 1 (len pre) (len (cdr block)))
                         (bidi-resolve-sequences-from
                          0 lc paragraph-level
                          (bidi-leveled-char-list-levels lc)))
                    lout)))
  :use (:instance nth-of-resolved-at-lout
                  (lc (append pre
                              (cons (mk-lchar (car block) lout)
                                    (append (flat-lchars
                                             (cdr block)
                                             (bidi-block-level lout block))
                                            (cons (mk-lchar pdi lout)
                                                  rest)))))
                  (levels (bidi-leveled-char-list-levels
                           (append pre
                                   (cons (mk-lchar (car block) lout)
                                         (append (flat-lchars
                                                  (cdr block)
                                                  (bidi-block-level lout block))
                                                 (cons (mk-lchar pdi lout)
                                                       rest))))))
                  (q (+ 1 (len pre) (len (cdr block)))))
  :enable (len natp nfix)
  :disable (bidi-block-level
            bidi-leveled-char-at-of-append-after
            bidi-leveled-char-at-of-len-of-append
            bidi-level-classes-trailing-p-of-append
            bidi-level-classes-trailing-p-of-flat-lchars
            bidi-level-classes-trailing-p-of-blocks-lchars
            bidi-level-ends-low-p-of-append-of-flat-lchars
            bidi-level-ends-low-p-of-blocks-lchars
            bidi-level-ends-low-p-of-pdi-and-blocks
            bidi-isolates-keep-level-p-of-append-of-flat-lchars
            bidi-isolates-keep-level-p-of-blocks-lchars))

(defrulel nth-of-cons-when-natp
  (implies (natp n)
           (equal (nth n (cons a x))
                  (if (equal n 0)
                      a
                    (nth (- n 1) x))))
  :enable (nth natp))

(defruledl nth-of-resolved-in-blocks
  (b* ((lc (append pre (append (blocks-lchars blocks pdi lout) post))))
    (implies (and (bidi-blocks-ok-p blocks)
                  (bidi-isolates-keep-level-p lc)
                  (bidi-level-classes-trailing-p lout lc)
                  (bidi-level-ends-low-p lout lc)
                  (natp lout)
                  (<= (nfix paragraph-level) lout)
                  (natp q)
                  (<= (len pre) q)
                  (< q (+ (len pre) (len (blocks-lchars blocks pdi lout)))))
             (equal (nth q
                         (bidi-resolve-sequences-from
                          0 lc paragraph-level
                          (bidi-leveled-char-list-levels lc)))
                    (nth (- q (len pre))
                         (blocks-resolved blocks lout)))))
  :induct (peel-induction q pre blocks pdi lout)
  :expand ((blocks-lchars blocks pdi lout)
           (blocks-resolved blocks lout))
  :enable (len natp
               nth-of-resolved-at-lout
               nth-of-resolved-at-pdi-of-block
               nth-of-resolved-in-block-content-at)
  :disable (bidi-block-level bidi-block-resolved
            bidi-leveled-char-at-of-append-after
            bidi-leveled-char-at-of-len-of-append
            bidi-level-classes-trailing-p-of-append
            bidi-level-classes-trailing-p-of-flat-lchars
            bidi-level-classes-trailing-p-of-blocks-lchars
            bidi-level-ends-low-p-of-append-of-flat-lchars
            bidi-level-ends-low-p-of-blocks-lchars
            bidi-level-ends-low-p-of-pdi-and-blocks
            bidi-isolates-keep-level-p-of-append-of-flat-lchars
            bidi-isolates-keep-level-p-of-blocks-lchars))

;;;;;;;;;;;;;;;;;;;; the conditions for the whole line

(local
 (defun levels-above-p (e lchars)
   (or (endp lchars)
       (and (< e (bidi-leveled-char->level (car lchars)))
            (levels-above-p e (cdr lchars))))))

(defrulel levels-above-p-of-append
  (equal (levels-above-p e (append x y))
         (and (levels-above-p e x)
              (levels-above-p e y)))
  :induct (len x)
  :enable (len append))

(defrulel levels-above-p-of-flat-lchars
  (implies (and (natp level)
                (< e level))
           (levels-above-p e (flat-lchars chars level)))
  :induct (len chars)
  :enable len)

(defrulel levels-above-p-of-blocks-lchars
  (implies (and (natp lout)
                (< e lout))
           (levels-above-p e (blocks-lchars blocks pdi lout)))
  :induct (len blocks)
  :enable len
  :disable bidi-block-level)

(defrulel bidi-level-classes-trailing-p-when-levels-above-p
  (implies (and (levels-above-p e lchars)
                (natp e))
           (bidi-level-classes-trailing-p e lchars))
  :induct (len lchars)
  :enable (len bidi-level-classes-trailing-p))

(defrulel bidi-level-ends-low-p-of-append-when-levels-above-p
  (implies (and (levels-above-p e x)
                (natp e))
           (equal (bidi-level-ends-low-p e (append x y))
                  (bidi-level-ends-low-p e y)))
  :induct (len x)
  :enable (len append bidi-level-ends-low-p))

(defrulel bidi-level-ends-low-p-of-one
  (bidi-level-ends-low-p e (list lchar))
  :enable bidi-level-ends-low-p)

(defruledl conditions-of-line
  (b* ((lc (cons (mk-lchar ai paragraph-level)
                 (append (blocks-lchars blocks pdi lout)
                         (list (mk-lchar pdi paragraph-level))))))
    (implies (and (bidi-blocks-ok-p blocks)
                  (bidi-class-isolate-initiator-p (bidi-char->class ai))
                  (equal (bidi-class-kind (bidi-char->class pdi))
                         :pop-directional-isolate)
                  (natp paragraph-level)
                  (natp lout)
                  (< paragraph-level lout))
             (and (bidi-isolates-keep-level-p lc)
                  (bidi-level-classes-trailing-p lout lc)
                  (bidi-level-ends-low-p lout lc)
                  (bidi-level-classes-trailing-p paragraph-level lc)
                  (bidi-level-ends-low-p paragraph-level lc))))
  :enable (bidi-trailing-class-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p)
  :expand ((:free (a b) (bidi-isolates-keep-level-p (cons a b)))
           (:free (e a b) (bidi-level-classes-trailing-p e (cons a b)))
           (:free (e a b) (bidi-level-ends-low-p e (cons a b)))
           (:free (a b) (bidi-matching-pdi (cons a b) 0))))

;;;;;;;;;;;;;;;;;;;; the levels of the line after rule X10

(defruledl nth-of-resolved-of-line
  (b* ((lc (cons (mk-lchar ai paragraph-level)
                 (append (blocks-lchars blocks pdi lout)
                         (list (mk-lchar pdi paragraph-level))))))
    (implies (and (bidi-blocks-ok-p blocks)
                  (bidi-class-isolate-initiator-p (bidi-char->class ai))
                  (equal (bidi-class-kind (bidi-char->class pdi))
                         :pop-directional-isolate)
                  (natp paragraph-level)
                  (natp lout)
                  (< paragraph-level lout)
                  (natp q)
                  (< q (len lc)))
             (equal (nth q
                         (bidi-resolve-sequences-from
                          0 lc paragraph-level
                          (bidi-leveled-char-list-levels lc)))
                    (nth q
                         (cons paragraph-level
                               (append (blocks-resolved blocks lout)
                                       (list paragraph-level)))))))
  :cases ((equal q 0)
          (equal q (+ 1 (len (blocks-lchars blocks pdi lout)))))
  :use (conditions-of-line
        (:instance nth-of-resolved-in-blocks
                   (pre (list (mk-lchar ai paragraph-level)))
                   (post (list (mk-lchar pdi paragraph-level))))
        (:instance nth-of-resolved-at-lout
                   (lc (cons (mk-lchar ai paragraph-level)
                             (append (blocks-lchars blocks pdi lout)
                                     (list (mk-lchar pdi paragraph-level)))))
                   (levels (bidi-leveled-char-list-levels
                            (cons (mk-lchar ai paragraph-level)
                                  (append (blocks-lchars blocks pdi lout)
                                          (list (mk-lchar
                                                 pdi paragraph-level))))))
                   (lout paragraph-level)))
  :enable (len natp)
  :disable (bidi-block-level
            bidi-level-classes-trailing-p-of-append
            bidi-level-classes-trailing-p-of-flat-lchars
            bidi-level-classes-trailing-p-of-blocks-lchars
            bidi-level-ends-low-p-of-append-of-flat-lchars
            bidi-level-ends-low-p-of-blocks-lchars
            bidi-level-ends-low-p-of-pdi-and-blocks
            bidi-level-ends-low-p-of-append-when-levels-above-p
            bidi-level-classes-trailing-p-when-levels-above-p
            bidi-isolates-keep-level-p-of-append-of-flat-lchars
            bidi-isolates-keep-level-p-of-blocks-lchars))

(defruledl resolved-of-line
  (b* ((lc (cons (mk-lchar ai paragraph-level)
                 (append (blocks-lchars blocks pdi lout)
                         (list (mk-lchar pdi paragraph-level))))))
    (implies (and (bidi-blocks-ok-p blocks)
                  (bidi-class-isolate-initiator-p (bidi-char->class ai))
                  (equal (bidi-class-kind (bidi-char->class pdi))
                         :pop-directional-isolate)
                  (natp paragraph-level)
                  (natp lout)
                  (< paragraph-level lout))
             (equal (bidi-resolve-sequences-from
                     0 lc paragraph-level
                     (bidi-leveled-char-list-levels lc))
                    (cons paragraph-level
                          (append (blocks-resolved blocks lout)
                                  (list paragraph-level))))))
  :use ((:instance equal-when-nth-of-nth-diff
                   (x (bidi-resolve-sequences-from
                       0
                       (cons (mk-lchar ai paragraph-level)
                             (append (blocks-lchars blocks pdi lout)
                                     (list (mk-lchar pdi paragraph-level))))
                       paragraph-level
                       (bidi-leveled-char-list-levels
                        (cons (mk-lchar ai paragraph-level)
                              (append (blocks-lchars blocks pdi lout)
                                      (list (mk-lchar
                                             pdi paragraph-level)))))))
                   (y (cons paragraph-level
                            (append (blocks-resolved blocks lout)
                                    (list paragraph-level)))))
        (:instance nth-of-resolved-of-line
                   (q (nth-diff
                       (bidi-resolve-sequences-from
                        0
                        (cons (mk-lchar ai paragraph-level)
                              (append (blocks-lchars blocks pdi lout)
                                      (list (mk-lchar pdi paragraph-level))))
                        paragraph-level
                        (bidi-leveled-char-list-levels
                         (cons (mk-lchar ai paragraph-level)
                               (append (blocks-lchars blocks pdi lout)
                                       (list (mk-lchar
                                              pdi paragraph-level))))))
                       (cons paragraph-level
                             (append (blocks-resolved blocks lout)
                                     (list paragraph-level)))))))
  :enable len
  :disable (bidi-block-level nth-diff nth-of-cons-when-natp))

;;;;;;;;;;;;;;;;;;;; rule L1 on the line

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

(local (in-theory (enable bidi-trailing-flag)))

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

(local (in-theory (enable bidi-reset-classes)))

(defrulel booleanp-of-mv-nth-1-of-bidi-reset-levels
  (booleanp (mv-nth 1 (bidi-reset-levels lchars levels pl)))
  :rule-classes :type-prescription)

(defrulel bidi-char-list-classes-when-not-consp-local
  (implies (not (consp chars))
           (equal (bidi-char-list-classes chars)
                  nil))
  :enable bidi-char-list-classes)

(local
 (defun two-lists (x y)
   (if (or (atom x) (atom y))
       (list x y)
     (two-lists (cdr x) (cdr y)))))

(defrulel bidi-reset-levels-of-append-of-flat-lchars
  (implies (equal (len lv) (len chars))
           (b* (((mv rest-levels rest-flag)
                 (bidi-reset-levels rest rest-lv pl)))
             (and (equal (mv-nth 0 (bidi-reset-levels
                                    (append (flat-lchars chars e) rest)
                                    (append lv rest-lv)
                                    pl))
                         (append (bidi-reset-classes
                                  (bidi-char-list-classes chars)
                                  lv pl rest-flag)
                                 rest-levels))
                  (equal (mv-nth 1 (bidi-reset-levels
                                    (append (flat-lchars chars e) rest)
                                    (append lv rest-lv)
                                    pl))
                         (bidi-trailing-flag (bidi-char-list-classes chars)
                                             rest-flag)))))
  :induct (two-lists chars lv)
  :enable (len)
  :expand ((:free (a b c d) (bidi-reset-levels (cons a b) (cons c d) pl))))

(define bidi-blocks-trailing-flag ((blocks bidi-block-listp) (flag booleanp))
  :returns (yes/no booleanp)
  (if (endp blocks)
      (and flag t)
    (bidi-trailing-flag (bidi-char-list-classes (cdar blocks))
                        (bidi-blocks-trailing-flag (cdr blocks) flag)))
  :hooks nil)

(local (in-theory (enable bidi-blocks-trailing-flag)))

(define bidi-blocks-final ((blocks bidi-block-listp)
                           (lout natp)
                           (pl natp)
                           (flag booleanp))
  :returns (levels nat-listp :hyp (and (natp lout) (natp pl)))
  (if (endp blocks)
      nil
    (b* ((rest-flag (bidi-blocks-trailing-flag (cdr blocks) flag))
         (classes (bidi-char-list-classes (cdar blocks))))
      (cons (if (bidi-trailing-flag classes rest-flag) pl lout)
            (append (bidi-reset-classes classes
                                        (bidi-block-resolved lout (car blocks))
                                        pl
                                        rest-flag)
                    (cons (if rest-flag pl lout)
                          (bidi-blocks-final (cdr blocks) lout pl flag))))))
  :hooks nil)

(local (in-theory (enable bidi-blocks-final)))

(defrulel bidi-reset-levels-of-blocks
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (natp pl))
           (b* (((mv post-levels post-flag)
                 (bidi-reset-levels post post-lv pl)))
             (and (equal (mv-nth 0 (bidi-reset-levels
                                    (append (blocks-lchars blocks pdi lout)
                                            post)
                                    (append (blocks-resolved blocks lout)
                                            post-lv)
                                    pl))
                         (append (bidi-blocks-final blocks lout pl post-flag)
                                 post-levels))
                  (equal (mv-nth 1 (bidi-reset-levels
                                    (append (blocks-lchars blocks pdi lout)
                                            post)
                                    (append (blocks-resolved blocks lout)
                                            post-lv)
                                    pl))
                         (bidi-blocks-trailing-flag blocks post-flag)))))
  :induct (len blocks)
  :enable (len bidi-class-isolate-formatting-p
               bidi-class-isolate-initiator-p)
  :disable (bidi-block-level bidi-block-resolved)
  :expand ((:free (a b c d) (bidi-reset-levels (cons a b) (cons c d) pl))))

;;;;;;;;;;;;;;;;;;;; the levels of the line

(define bidi-line-final ((blocks bidi-block-listp) (lout natp) (pl natp))
  :returns (levels nat-listp :hyp (and (natp lout) (natp pl)))
  (cons pl
        (append (bidi-blocks-final blocks lout pl t)
                (list pl)))
  :hooks nil)

(local (in-theory (enable bidi-line-final)))

(defruledl bidi-reset-levels-of-line
  (implies (and (bidi-blocks-ok-p blocks)
                (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (natp pl))
           (equal (mv-nth 0 (bidi-reset-levels
                             (cons (mk-lchar ai pl)
                                   (append (blocks-lchars blocks pdi lout)
                                           (list (mk-lchar pdi pl))))
                             (cons pl
                                   (append (blocks-resolved blocks lout)
                                           (list pl)))
                             pl))
                  (bidi-line-final blocks lout pl)))
  :enable (bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p)
  :expand ((:free (a b c d) (bidi-reset-levels (cons a b) (cons c d) pl))
           (:free (a) (bidi-reset-levels nil a pl))))

(defun none-removed-p (classes)
  (or (endp classes)
      (and (not (bidi-class-removed-p (car classes)))
           (none-removed-p (cdr classes)))))

(defrulel none-removed-p-of-append
  (equal (none-removed-p (append x y))
         (and (none-removed-p x)
              (none-removed-p y)))
  :induct (len x)
  :enable (len append))

(defrulel none-removed-p-when-plain
  (implies (bidi-plain-class-listp classes)
           (none-removed-p classes))
  :induct (len classes)
  :enable (len bidi-plain-class-p))

(defrulel none-removed-p-of-blocks-chars
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (none-removed-p
            (bidi-char-list-classes (bidi-blocks-chars blocks pdi))))
  :induct (len blocks)
  :enable (len bidi-class-removed-p bidi-class-isolate-initiator-p))

(defrulel bidi-expand-levels-when-none-removed-p
  (implies (and (none-removed-p originals)
                (equal (len levels) (len originals)))
           (equal (bidi-expand-levels originals levels)
                  (nat-list-fix levels)))
  :induct (two-lists originals levels)
  :enable (len bidi-expand-levels nat-list-fix))

(defrulel len-of-reset-list
  (implies (equal (len levels) (len classes))
           (equal (len (bidi-reset-classes classes levels pl flag))
                  (len classes)))
  :induct (two-lists classes levels)
  :enable len)

(defrulel nat-listp-of-reset-list
  (nat-listp (bidi-reset-classes classes levels pl flag))
  :induct (two-lists classes levels))

(defrulel len-of-blocks-final
  (implies (bidi-blocks-ok-p blocks)
           (equal (len (bidi-blocks-final blocks lout pl flag))
                  (len (bidi-blocks-chars blocks pdi))))
  :induct (len blocks)
  :enable len
  :disable (bidi-block-level bidi-block-resolved))

(defrulel nat-listp-of-blocks-final
  (implies (and (natp lout)
                (natp pl))
           (nat-listp (bidi-blocks-final blocks lout pl flag)))
  :induct (len blocks)
  :enable len
  :disable (bidi-block-level bidi-block-resolved))

(defrulel line-lout-above
  (implies (natp paragraph-level)
           (< paragraph-level (bidi-line-outer-level paragraph-level ai)))
  :rule-classes :linear
  :enable (least-greater-level nfix))

(defrulel natp-of-line-lout
  (natp (bidi-line-outer-level paragraph-level ai))
  :rule-classes :type-prescription)

(local (in-theory (disable bidi-line-outer-level)))

(defruledl resolved-of-line-lchars
  (implies (and (bidi-blocks-ok-p blocks)
                (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp paragraph-level))
           (equal (bidi-resolve-sequences-from
                   0
                   (line-lchars ai blocks pdi paragraph-level)
                   paragraph-level
                   (bidi-leveled-char-list-levels
                    (line-lchars ai blocks pdi paragraph-level)))
                  (cons paragraph-level
                        (append (blocks-resolved
                                 blocks
                                 (bidi-line-outer-level paragraph-level ai))
                                (list paragraph-level)))))
  :use (:instance resolved-of-line
                  (lout (bidi-line-outer-level paragraph-level ai)))
  :disable (blocks-lchars blocks-resolved))

(defruledl bidi-reset-levels-of-line-lchars
  (implies (and (bidi-blocks-ok-p blocks)
                (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp paragraph-level))
           (equal (mv-nth 0 (bidi-reset-levels
                             (line-lchars ai blocks pdi paragraph-level)
                             (cons paragraph-level
                                   (append (blocks-resolved
                                            blocks
                                            (bidi-line-outer-level
                                             paragraph-level ai))
                                           (list paragraph-level)))
                             paragraph-level))
                  (bidi-line-final blocks
                                   (bidi-line-outer-level paragraph-level ai)
                                   paragraph-level)))
  :use (:instance bidi-reset-levels-of-line
                  (pl paragraph-level)
                  (lout (bidi-line-outer-level paragraph-level ai)))
  :disable (blocks-lchars blocks-resolved bidi-line-final))

(defruledl bidi-expand-levels-of-line-final
  (implies (and (bidi-blocks-ok-p blocks)
                (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (natp paragraph-level))
           (equal (bidi-expand-levels
                   (bidi-char-list-classes (bidi-line-chars ai blocks pdi))
                   (bidi-line-final blocks lout paragraph-level))
                  (bidi-line-final blocks lout paragraph-level)))
  :enable (bidi-class-removed-p bidi-class-isolate-initiator-p len)
  :disable (bidi-blocks-chars bidi-blocks-final))

; The levels of the characters of the line.
(defruled bidi-paragraph-levels-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp paragraph-level)
                (<= paragraph-level 1))
           (equal (bidi-paragraph-levels (bidi-line-chars ai blocks pdi)
                                         paragraph-level)
                  (bidi-line-final blocks
                                   (bidi-line-outer-level paragraph-level ai)
                                   paragraph-level)))
  :enable (bidi-paragraph-levels
           bidi-class-isolate-initiator-p
           lchars-of-line
           resolved-of-line-lchars
           bidi-reset-levels-of-line-lchars
           bidi-expand-levels-of-line-final)
  :disable (bidi-line-final bidi-line-chars line-lchars
                            bidi-explicit-levels-of-line))

;;;;;;;;;;;;;;;;;;;; the levels of a paragraph of plain classes

(defrulel len-of-plain-resolved
  (equal (len (bidi-plain-resolved chars level))
         (len chars)))

(defruledl nth-of-resolved-of-flat-lchars
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (natp level)
                (natp q)
                (< q (len chars)))
           (equal (nth q
                       (bidi-resolve-sequences-from
                        0
                        (flat-lchars chars level)
                        level
                        (bidi-leveled-char-list-levels
                         (flat-lchars chars level))))
                  (nth q (bidi-plain-resolved chars level))))
  :use ((:instance nth-of-bidi-resolve-sequences-from-in-flat-range
                   (lchars (flat-lchars chars level))
                   (levels (bidi-leveled-char-list-levels
                            (flat-lchars chars level)))
                   (e level)
                   (a 0)
                   (n (len chars))
                   (p q)
                   (paragraph-level level))
        (:instance bidi-flat-range-p-of-flat-lchars
                   (content chars)
                   (e level)
                   (rest nil)))
  :disable bidi-flat-range-p-of-flat-lchars)

(defruledl resolved-of-flat-lchars
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (natp level))
           (equal (bidi-resolve-sequences-from
                   0
                   (flat-lchars chars level)
                   level
                   (bidi-leveled-char-list-levels (flat-lchars chars level)))
                  (bidi-plain-resolved chars level)))
  :use ((:instance equal-when-nth-of-nth-diff
                   (x (bidi-resolve-sequences-from
                       0
                       (flat-lchars chars level)
                       level
                       (bidi-leveled-char-list-levels
                        (flat-lchars chars level))))
                   (y (bidi-plain-resolved chars level)))
        (:instance nth-of-resolved-of-flat-lchars
                   (q (nth-diff
                       (bidi-resolve-sequences-from
                        0
                        (flat-lchars chars level)
                        level
                        (bidi-leveled-char-list-levels
                         (flat-lchars chars level)))
                       (bidi-plain-resolved chars level)))))
  :disable (nth-diff bidi-plain-resolved))

(defruledl bidi-reset-levels-of-flat-lchars
  (implies (equal (len lv) (len chars))
           (equal (mv-nth 0 (bidi-reset-levels (flat-lchars chars e) lv pl))
                  (bidi-reset-classes (bidi-char-list-classes chars) lv pl t)))
  :use (:instance bidi-reset-levels-of-append-of-flat-lchars
                  (rest nil)
                  (rest-lv nil))
  :disable bidi-reset-levels-of-append-of-flat-lchars
  :expand ((bidi-reset-levels nil nil pl))
  :prep-lemmas
  ((defrule true-listp-of-flat-lchars
     (true-listp (flat-lchars chars e))
     :rule-classes :type-prescription)
   (defrule true-listp-of-reset-list
     (true-listp (bidi-reset-classes classes levels pl flag))
     :rule-classes :type-prescription)))

(define bidi-plain-final ((chars bidi-char-listp) (level natp))
  :returns (levels nat-listp)
  (bidi-reset-classes (bidi-char-list-classes chars)
                      (bidi-plain-resolved chars level)
                      level
                      t)
  :hooks nil)

(local (in-theory (enable bidi-plain-final)))

; The levels of the characters of a paragraph of plain classes.
(defruled bidi-paragraph-levels-when-plain
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (natp level))
           (equal (bidi-paragraph-levels chars level)
                  (bidi-plain-final chars level)))
  :enable (bidi-paragraph-levels
           bidi-explicit-levels
           resolved-of-flat-lchars
           bidi-reset-levels-of-flat-lchars
           len)
  :disable (bidi-plain-resolved bidi-explicit-levels-from-of-append-of-plain)
  :use (:instance bidi-explicit-levels-from-of-append-of-plain
                  (x (bidi-char-list-classes chars))
                  (y nil)
                  (st (make-explicit-state
                       :top (make-directional-status
                             :level level
                             :override (directional-override-neutral)
                             :isolate nil)
                       :below nil
                       :overflow-isolates 0
                       :overflow-embeddings 0
                       :valid-isolates 0))
                  (paragraph-level level))
  :expand ((:free (st pl) (bidi-explicit-levels-from nil st pl))))

;;;;;;;;;;;;;;;;;;;; properties of the levels of plain classes

; The levels at a level higher by an even number.
(defruled bidi-plain-resolved-of-+-of-even
  (implies (and (natp d)
                (evenp d)
                (natp level))
           (equal (bidi-plain-resolved chars (+ d level))
                  (nat-list-add (bidi-plain-resolved chars level) d)))
  :enable (bidi-level-direction)
  :use (:instance bidi-resolve-sequence-of-+-of-even
                  (classes (bidi-char-list-classes chars))
                  (roles (bidi-char-list-brackets chars))
                  (sos (bidi-level-direction level))
                  (eos (bidi-level-direction level))))

; Every level is LEVEL or higher.
(define bidi-levels-at-least-p ((levels nat-listp) (level natp))
  :returns (yes/no booleanp)
  (or (endp levels)
      (and (<= level (car levels))
           (bidi-levels-at-least-p (cdr levels) level)))
  :hooks nil)

(local (in-theory (enable bidi-levels-at-least-p)))

(defrulel levels-at-least-p-of-bidi-implicit-levels
  (implies (natp level)
           (bidi-levels-at-least-p (bidi-implicit-levels classes level) level))
  :induct (len classes)
  :enable (len bidi-implicit-levels bidi-implicit-level))

(defruled bidi-levels-at-least-p-of-bidi-plain-resolved
  (implies (natp level)
           (bidi-levels-at-least-p (bidi-plain-resolved chars level) level))
  :enable bidi-resolve-sequence)

; The white space at the end has the level LEVEL.
(define bidi-trailing-at-level-p ((classes bidi-class-listp)
                                  (levels nat-listp)
                                  (level natp))
  :returns (yes/no booleanp)
  (or (endp classes)
      (and (or (not (bidi-trailing-classes-p classes))
               (equal (car levels) level))
           (bidi-trailing-at-level-p (cdr classes) (cdr levels) level)))
  :hooks nil)

(local (in-theory (enable bidi-trailing-at-level-p)))

(local
 (defun prefix-induction (pre suf)
   (if (atom suf)
       pre
     (prefix-induction (append pre (list (car suf))) (cdr suf)))))

(defrulel car-of-repeat-when-posp
  (implies (posp n)
           (equal (car (repeat n x))
                  x))
  :expand ((repeat n x))
  :enable (posp))

(defruledl nthcdr-of-+-of-1
  (implies (natp a)
           (equal (nthcdr (+ 1 a) l)
                  (cdr (nthcdr a l))))
  :induct (nthcdr a l)
  :enable (nthcdr natp))

(defruledl trailing-at-level-p-of-nthcdr-of-bidi-resolve-sequence
  (implies (and (equal (bidi-class-fix eos) (bidi-level-direction level))
                (natp level))
           (bidi-trailing-at-level-p
            suf
            (nthcdr (len pre)
                    (bidi-resolve-sequence (append pre suf)
                                                roles sos eos level))
            level))
  :induct (prefix-induction pre suf)
  :enable (len nthcdr-of-+-of-1)
  :expand ((:free (levels) (bidi-trailing-at-level-p suf levels level)))
  :hints ('(:use (:instance
                  nthcdr-of-bidi-resolve-sequence-of-append-of-trailing
                  (x pre)
                  (y suf)))))

(defruled bidi-trailing-at-level-p-of-bidi-plain-resolved
  (implies (natp level)
           (bidi-trailing-at-level-p (bidi-char-list-classes chars)
                                     (bidi-plain-resolved chars level)
                                     level))
  :use (:instance trailing-at-level-p-of-nthcdr-of-bidi-resolve-sequence
                  (pre nil)
                  (suf (bidi-char-list-classes chars))
                  (roles (bidi-char-list-brackets chars))
                  (sos (bidi-level-direction level))
                  (eos (bidi-level-direction level))))

;;;;;;;;;;;;;;;;;;;; the paragraph embedding level of the line

(define bidi-line-paragraph-level ((direction paragraph-direction-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (paragraph-direction-case direction
                            :right-to-left 1
                            :otherwise 0)
  :hooks nil)

(local (in-theory (enable bidi-line-paragraph-level)))

(defrulel bidi-first-strong-of-append-of-plain-in-isolate
  (implies (and (bidi-plain-class-listp x)
                (posp depth))
           (equal (bidi-first-strong (append x rest) depth in)
                  (bidi-first-strong rest depth in)))
  :induct (len x)
  :enable (len append bidi-plain-class-p bidi-class-isolate-formatting-p)
  :expand ((:free (a b) (bidi-first-strong (cons a b) depth in))))

(defrulel bidi-first-strong-of-blocks
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (posp depth))
           (equal (bidi-first-strong
                   (append (bidi-char-list-classes
                            (bidi-blocks-chars blocks pdi))
                           rest)
                   depth in)
                  (bidi-first-strong rest depth in)))
  :induct (len blocks)
  :enable (len bidi-class-isolate-initiator-p)
  :expand ((:free (a b d) (bidi-first-strong (cons a b) d in))))

(defruled bidi-paragraph-embedding-level-of-line
  (implies (and (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-paragraph-embedding-level
                   (bidi-line-chars ai blocks pdi)
                   direction)
                  (bidi-line-paragraph-level direction)))
  :enable (bidi-paragraph-embedding-level
           bidi-first-strong-level
           bidi-class-isolate-initiator-p)
  :disable bidi-blocks-chars
  :expand ((:free (a b d in) (bidi-first-strong (cons a b) d in))
           (:free (d in) (bidi-first-strong nil d in))))

;;;;;;;;;;;;;;;;;;;; a text that is one paragraph

(defun no-separator-p (chars)
  (or (endp chars)
      (and (not (equal (bidi-class-kind (bidi-char->class (car chars)))
                       :paragraph-separator))
           (no-separator-p (cdr chars)))))

(defrulel bidi-paragraph-length-when-no-separator-p
  (implies (no-separator-p chars)
           (equal (bidi-paragraph-length chars)
                  (len chars)))
  :induct (len chars)
  :enable (len bidi-paragraph-length))

(defrulel nat-list-add-of-0
  (equal (nat-list-add list 0)
         (nat-list-fix list))
  :induct (len list)
  :enable (len nat-list-add nat-list-fix))

(defrulel no-separator-p-of-bidi-char-list-fix
  (equal (no-separator-p (bidi-char-list-fix chars))
         (no-separator-p chars))
  :induct (len chars)
  :enable (len bidi-char-list-fix))

(defrulel bidi-order-of-chars-of-nthcdr-of-len
  (equal (bidi-order-of-chars (nthcdr (len chars) chars) direction offset)
         nil)
  :enable bidi-order-of-chars
  :prep-lemmas
  ((defrule not-consp-of-nthcdr-of-len
     (not (consp (nthcdr (len x) x)))
     :induct (len x)
     :enable (len nthcdr))))

(defruledl bidi-order-of-chars-when-no-separator-p
  (implies (and (no-separator-p chars)
                (consp chars))
           (equal (bidi-order-of-chars chars direction 0)
                  (bidi-paragraph-order
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :expand ((bidi-order-of-chars chars direction 0)
           (:free (o) (bidi-order-of-chars nil direction o))))

(defrulel no-separator-p-of-append
  (equal (no-separator-p (append x y))
         (and (no-separator-p x)
              (no-separator-p y)))
  :induct (len x)
  :enable (len append))

(defrulel no-separator-p-when-plain
  (implies (bidi-plain-class-listp (bidi-char-list-classes chars))
           (no-separator-p chars))
  :induct (len chars)
  :enable (len bidi-plain-class-p))

(defrulel no-separator-p-of-blocks-chars
  (implies (and (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (no-separator-p (bidi-blocks-chars blocks pdi)))
  :induct (len blocks)
  :enable (len bidi-class-isolate-initiator-p))

(defrulel no-separator-p-of-line-chars
  (implies (and (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (and (no-separator-p (bidi-line-chars ai blocks pdi))
                (consp (bidi-line-chars ai blocks pdi))))
  :enable bidi-class-isolate-initiator-p
  :disable bidi-blocks-chars)

(defrulel line-paragraph-level-bound
  (and (natp (bidi-line-paragraph-level direction))
       (<= (bidi-line-paragraph-level direction) 1))
  :rule-classes ((:type-prescription
                  :corollary (natp (bidi-line-paragraph-level direction)))
                 (:linear
                  :corollary (<= (bidi-line-paragraph-level direction) 1))))

; The order of display of the line.
(defruled bidi-order-of-chars-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-order-of-chars (bidi-line-chars ai blocks pdi)
                                       direction
                                       0)
                  (bidi-order-of-levels
                   (bidi-line-final
                    blocks
                    (bidi-line-outer-level (bidi-line-paragraph-level direction)
                                           ai)
                    (bidi-line-paragraph-level direction)))))
  :enable (bidi-paragraph-order
           bidi-paragraph-embedding-level-of-line
           bidi-paragraph-levels-of-line
           bidi-class-isolate-initiator-p
           bidi-order-of-chars-when-no-separator-p)
  :disable (bidi-line-final bidi-line-chars bidi-line-paragraph-level))

; The order of display of a text of plain classes.
(defruled bidi-order-of-chars-when-plain
  (implies (bidi-plain-class-listp (bidi-char-list-classes chars))
           (equal (bidi-order-of-chars chars direction 0)
                  (bidi-order-of-levels
                   (bidi-plain-final
                    chars
                    (bidi-paragraph-embedding-level chars direction)))))
  :enable (bidi-paragraph-order
           bidi-paragraph-levels-when-plain)
  :disable (bidi-plain-final)
  :cases ((consp chars))
  :expand ((bidi-order-of-chars chars direction 0)
           (:free (l) (bidi-plain-final chars l)))
  :use bidi-order-of-chars-when-no-separator-p)

;;;;;;;;;;;;;;;;;;;; the levels of a text that is one paragraph

(defrulel bidi-levels-of-chars-of-nthcdr-of-len
  (equal (bidi-levels-of-chars (nthcdr (len chars) chars) direction)
         nil)
  :enable bidi-levels-of-chars
  :prep-lemmas
  ((defrule not-consp-of-nthcdr-of-len
     (not (consp (nthcdr (len x) x)))
     :induct (len x)
     :enable (len nthcdr))))

(defruledl bidi-levels-of-chars-when-no-separator-p
  (implies (and (no-separator-p chars)
                (consp chars))
           (equal (bidi-levels-of-chars chars direction)
                  (bidi-paragraph-levels
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :expand ((bidi-levels-of-chars chars direction)
           (bidi-levels-of-chars nil direction)))

; The levels of the characters of the line.
(defruled bidi-levels-of-chars-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-ok-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-levels-of-chars (bidi-line-chars ai blocks pdi)
                                        direction)
                  (bidi-line-final
                   blocks
                   (bidi-line-outer-level (bidi-line-paragraph-level direction)
                                          ai)
                   (bidi-line-paragraph-level direction))))
  :enable (bidi-paragraph-embedding-level-of-line
           bidi-paragraph-levels-of-line
           bidi-class-isolate-initiator-p
           bidi-levels-of-chars-when-no-separator-p)
  :disable (bidi-line-final bidi-line-chars bidi-line-paragraph-level))

; The levels of the characters of a text of plain classes.
(defruled bidi-levels-of-chars-when-plain
  (implies (bidi-plain-class-listp (bidi-char-list-classes chars))
           (equal (bidi-levels-of-chars chars direction)
                  (bidi-plain-final
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :enable (bidi-paragraph-levels-when-plain)
  :disable (bidi-plain-final)
  :cases ((consp chars))
  :expand ((bidi-levels-of-chars chars direction)
           (:free (l) (bidi-plain-final chars l)))
  :use bidi-levels-of-chars-when-no-separator-p)
