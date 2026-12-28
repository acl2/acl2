; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-closed-explicit")
(include-book "bidi-isolated-blocks")
(include-book "source-code-ordering-segments")

(local (include-book "bidi-sequence-levels"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))
(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems
; of the book source-code-ordering-theorem.lisp.
; See that book for the outline of the proof.
;
; A block is an isolate initiator and the characters of the isolate,
; its content, and a line of blocks is an isolate initiator AI,
; then each block followed by PDI, then a last PDI
; (see the book bidi-isolated-blocks.lisp).
; In this book the content of a block is closed
; (see the book bidi-closed-classes.lisp): it can have embeddings,
; overrides and isolates, which end in it.  The other condition
; on a block (function BIDI-BLOCK-CLOSED-P) is that the characters
; of trailing classes at the end of the content, among the characters
; that rule X9 of the Unicode Bidirectional Algorithm keeps,
; have the paragraph embedding level of the content
; as their explicit level when the content is a paragraph of its own.
;
; This book finds the levels that the algorithm gives to such a line
; as a paragraph, at the paragraph embedding level 0 or 1
; (theorem BIDI-PARAGRAPH-LEVELS-OF-CLOSED-LINE), in terms of the segments
; of the book source-code-ordering-segments.lisp.  The segment of a block
; (function BIDI-BLOCK-SEG) is the direction of the content,
; the levels that rule X10 gives to the characters that rule X9 keeps
; when the content is a paragraph of its own, and these characters.
; The same levels, after rule L1, are those of the content
; as a paragraph of its own
; (theorem BIDI-PARAGRAPH-LEVELS-OF-CLOSED-CONTENT).
;
; - Rules X1 to X8 give the paragraph embedding level to AI
;   and to the last PDI; the next level in the direction of AI,
;   called LOUT here, to the isolate initiator of each block
;   and to the PDI after the block; and to each character of the content
;   of a block its explicit level in the content alone
;   plus an even number.  This is the theorem
;   of the book bidi-closed-explicit.lisp, block after block.
;
; - After rule X10, a character of a content has its level
;   in the content alone plus the same even number,
;   and every inserted character keeps its level.
;   The second and the first theorems of the book bidi-sequence-levels.lisp
;   give this position by position.  The conditions of the first one
;   are about the characters at the level LOUT, or at the paragraph
;   embedding level, and the contents do not matter to them:
;   their levels are higher, and their isolates end in them.
;
; - Rule L1 gives the paragraph embedding level to characters
;   of trailing classes, in the line and in a content alone.
;   The levels of a segment are read through BIDI-FIX-RESOLVED;
;   here they are what a paragraph has: no level is lower
;   than the paragraph embedding level (fourth theorem of the book
;   bidi-sequence-levels.lisp), and the characters of trailing classes
;   at the end keep that level through rule X10 (third theorem).

(local (in-theory (enable fix)))

(defrulel nfix-when-natp-local
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;; blocks with closed contents

; The characters of a list that rule X9 does not remove.
(define bidi-kept-chars ((chars bidi-char-listp))
  :returns (kept bidi-char-listp)
  (cond ((endp chars) nil)
        ((bidi-class-removed-p (bidi-char->class (car chars)))
         (bidi-kept-chars (cdr chars)))
        (t (cons (bidi-char-fix (car chars))
                 (bidi-kept-chars (cdr chars)))))
  :hooks nil)

; The paragraph embedding level of the content of a block
; as a paragraph of its own.
(define bidi-block-paragraph-level ((block bidi-block-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (if (bidi-isolate-rtl-p (bidi-char->class (car block))
                          (bidi-char-list-classes (cdr block)))
      1
    0)
  :guard-hints (("Goal" :in-theory (enable bidi-block-p)))
  :hooks nil)

; The characters of a paragraph that rule X9 does not remove,
; with their explicit levels.
(define bidi-content-lchars ((chars bidi-char-listp) (p natp))
  :returns (lchars bidi-leveled-char-listp)
  (b* (((mv levels classes)
        (bidi-explicit-levels (bidi-char-list-classes chars) p)))
    (bidi-remove-by-x9 (bidi-leveled-chars chars levels classes)))
  :hooks nil)

; The levels of these characters after rule X10.
(define bidi-content-resolved ((chars bidi-char-listp) (p natp))
  :returns (levels nat-listp)
  (b* ((lchars (bidi-content-lchars chars p)))
    (bidi-resolve-sequences-from 0
                                 lchars
                                 p
                                 (bidi-leveled-char-list-levels lchars)))
  :hooks nil)

; A block whose content is closed, and in which the white space
; and the isolate formatting characters at the end of the content
; have the paragraph embedding level of the content as their explicit level
; (see the book bidi-closed-classes.lisp).
(define bidi-block-closed-p ((block bidi-block-p))
  :returns (yes/no booleanp)
  (b* ((p (bidi-block-paragraph-level block))
       (classes (bidi-char-list-classes (cdr block)))
       ((mv levels &) (bidi-explicit-levels classes p)))
    (and (bidi-class-isolate-initiator-p (bidi-char->class (car block)))
         (bidi-closed-classes-p classes p)
         (bidi-white-end-at-level-p classes levels p)))
  :guard-hints (("Goal" :in-theory (enable bidi-block-p)))
  :hooks nil)

(define bidi-blocks-closed-p ((blocks bidi-block-listp))
  :returns (yes/no booleanp)
  (or (endp blocks)
      (and (bidi-block-closed-p (car blocks))
           (bidi-blocks-closed-p (cdr blocks))))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp)))
  :hooks nil)

; The segment of a block.
(define bidi-block-seg ((block bidi-block-p))
  :returns (seg bidi-seg-p :hints (("Goal" :in-theory (enable bidi-seg-p))))
  (cons (cons (bidi-isolate-rtl-p (bidi-char->class (car block))
                                  (bidi-char-list-classes (cdr block)))
              (bidi-content-resolved (cdr block)
                                     (bidi-block-paragraph-level block)))
        (bidi-kept-chars (cdr block)))
  :guard-hints (("Goal" :in-theory (enable bidi-block-p)))
  :hooks nil)

(define bidi-blocks-segs ((blocks bidi-block-listp))
  :returns (segs bidi-seg-listp
                 :hints (("Goal" :induct t
                                 :in-theory (enable bidi-seg-listp))))
  (if (endp blocks)
      nil
    (cons (bidi-block-seg (car blocks))
          (bidi-blocks-segs (cdr blocks))))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp)))
  :hooks nil)

(local (in-theory (enable bidi-block-p
                          bidi-block-listp
                          bidi-blocks-chars
                          bidi-line-chars
                          bidi-line-outer-level
                          bidi-blocks-closed-p)))

;;;;;;;;;;;;;;;;;;;; rules X1 to X8 on an isolate with a closed content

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

(defrulel bidi-explicit-levels-from-of-isolate-with-closed-content
  (implies (and (bidi-class-isolate-initiator-p initiator)
                (bidi-closed-classes-p x
                                       (if (bidi-isolate-rtl-p initiator x)
                                           1
                                         0))
                (equal (bidi-class-kind pdi) :pop-directional-isolate)
                (natp lout)
                (natp paragraph-level)
                (<= lout 3))
           (b* ((st (state-in-isolate paragraph-level lout))
                (rtl (bidi-isolate-rtl-p initiator x))
                (p (if rtl 1 0))
                (e (least-greater-level lout rtl))
                ((mv xl xc) (bidi-explicit-levels x p)))
             (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                    (cons initiator (append x (cons pdi rest)))
                                    st
                                    paragraph-level))
                         (cons lout
                               (append (nat-list-add xl (- e p))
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
                               (append xc
                                       (cons (bidi-class-fix pdi)
                                             (mv-nth
                                              1
                                              (bidi-explicit-levels-from
                                               rest st paragraph-level)))))))))
  :cases ((equal lout 0) (equal lout 1) (equal lout 2) (equal lout 3))
  :enable (bidi-explicit-step
           bidi-class-isolate-initiator-p
           bidi-isolate-rtl-p
           explicit-state-enter-isolate
           apply-directional-override
           least-greater-level
           bidi-max-depth
           bidi-first-strong-level
           bidi-first-strong-of-append-of-matched-and-pdi
           bidi-classes-matched-p-when-bidi-closed-classes-p
           natp
           nfix)
  :expand ((:free (a b st)
            (bidi-explicit-levels-from (cons a b) st paragraph-level)))
  :use ((:instance bidi-explicit-levels-from-of-closed-and-pdi
                   (p (if (bidi-isolate-rtl-p initiator x) 1 0))
                   (d (- (least-greater-level
                          lout
                          (bidi-isolate-rtl-p initiator x))
                         (if (bidi-isolate-rtl-p initiator x) 1 0)))
                   (k 2)
                   (outer (list (make-directional-status
                                 :level lout
                                 :override (directional-override-neutral)
                                 :isolate t)
                                (make-directional-status
                                 :level paragraph-level
                                 :override (directional-override-neutral)
                                 :isolate nil))))))

;;;;;;;;;;;;;;;;;;;; rules X1 to X8 on the line

; How much higher the explicit levels of the content of a block are
; in the line.
(local
 (defun block-shift (block lout)
   (- (bidi-block-level lout block)
      (bidi-block-paragraph-level block))))

(defrulel block-shift-facts
  (implies (natp lout)
           (and (natp (block-shift block lout))
                (evenp (block-shift block lout))
                (< lout (+ (bidi-block-paragraph-level block)
                           (block-shift block lout)))))
  :enable (bidi-block-level bidi-block-paragraph-level least-greater-level))

(local
 (defun block-xlevels (block)
   (b* (((mv levels &)
         (bidi-explicit-levels (bidi-char-list-classes (cdr block))
                               (bidi-block-paragraph-level block))))
     levels)))

(local
 (defun block-xclasses (block)
   (b* (((mv & classes)
         (bidi-explicit-levels (bidi-char-list-classes (cdr block))
                               (bidi-block-paragraph-level block))))
     classes)))

(local
 (defun blocks-xlevels (blocks lout)
   (if (endp blocks)
       nil
     (cons lout
           (append (nat-list-add (block-xlevels (car blocks))
                                 (block-shift (car blocks) lout))
                   (cons lout
                         (blocks-xlevels (cdr blocks) lout)))))))

(local
 (defun blocks-xclasses (blocks pdi)
   (if (endp blocks)
       nil
     (cons (bidi-char->class (caar blocks))
           (append (block-xclasses (car blocks))
                   (cons (bidi-char->class pdi)
                         (blocks-xclasses (cdr blocks) pdi)))))))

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
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (natp paragraph-level)
                (<= lout 3))
           (b* ((st (state-in-isolate paragraph-level lout)))
             (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                    (append (bidi-char-list-classes
                                             (bidi-blocks-chars blocks pdi))
                                            rest)
                                    st
                                    paragraph-level))
                         (append (blocks-xlevels blocks lout)
                                 (mv-nth 0 (bidi-explicit-levels-from
                                            rest st paragraph-level))))
                  (equal (mv-nth 1 (bidi-explicit-levels-from
                                    (append (bidi-char-list-classes
                                             (bidi-blocks-chars blocks pdi))
                                            rest)
                                    st
                                    paragraph-level))
                         (append (blocks-xclasses blocks pdi)
                                 (mv-nth 1 (bidi-explicit-levels-from
                                            rest st paragraph-level)))))))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-block-paragraph-level
           bidi-block-level)
  :disable (state-in-isolate
            bidi-isolate-rtl-p
            bidi-class-fix-when-pop-directional-isolate
            bidi-class-fix-when-left-to-right-isolate
            bidi-class-fix-when-right-to-left-isolate
            bidi-class-fix-when-first-strong-isolate))

(defrulel bidi-explicit-levels-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp paragraph-level)
                (<= paragraph-level 1))
           (and (equal (mv-nth 0 (bidi-explicit-levels
                                  (bidi-char-list-classes
                                   (bidi-line-chars ai blocks pdi))
                                  paragraph-level))
                       (cons paragraph-level
                             (append (blocks-xlevels
                                      blocks
                                      (bidi-line-outer-level paragraph-level
                                                             ai))
                                     (list paragraph-level))))
                (equal (mv-nth 1 (bidi-explicit-levels
                                  (bidi-char-list-classes
                                   (bidi-line-chars ai blocks pdi))
                                  paragraph-level))
                       (cons (bidi-char->class ai)
                             (append (blocks-xclasses blocks pdi)
                                     (list (bidi-char->class pdi)))))))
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
            blocks-xlevels
            blocks-xclasses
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

; The characters of the content of a block that rule X9 keeps,
; with their explicit levels in the line.
(local
 (defun block-lchars (block lout)
   (bidi-leveled-chars-raise
    (bidi-content-lchars (cdr block) (bidi-block-paragraph-level block))
    (block-shift block lout))))

(local
 (defun blocks-lchars (blocks pdi lout)
   (if (endp blocks)
       nil
     (cons (mk-lchar (caar blocks) lout)
           (append (block-lchars (car blocks) lout)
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

(defrulel bidi-remove-by-x9-of-append
  (equal (bidi-remove-by-x9 (append x y))
         (append (bidi-remove-by-x9 x)
                 (bidi-remove-by-x9 y)))
  :induct (len x)
  :enable (len append bidi-remove-by-x9))

; Rule X9 on characters with higher levels.
(defrulel bidi-remove-by-x9-of-bidi-leveled-chars-of-nat-list-add
  (implies (natp d)
           (equal (bidi-remove-by-x9
                   (bidi-leveled-chars chars (nat-list-add levels d) classes))
                  (bidi-leveled-chars-raise
                   (bidi-remove-by-x9
                    (bidi-leveled-chars chars levels classes))
                   d)))
  :induct (bidi-leveled-chars chars levels classes)
  :enable (bidi-leveled-chars
           bidi-remove-by-x9
           bidi-leveled-chars-raise
           nat-list-add))

(defrulel len-of-nat-list-add-local-2
  (equal (len (nat-list-add list offset))
         (len list))
  :induct (len list)
  :enable (len nat-list-add))

(defrulel len-of-blocks-xlevels
  (equal (len (blocks-xlevels blocks lout))
         (len (bidi-blocks-chars blocks pdi)))
  :induct (len blocks)
  :enable len)

(defrulel len-of-blocks-xclasses
  (equal (len (blocks-xclasses blocks pdi))
         (len (bidi-blocks-chars blocks pdi)))
  :induct (len blocks)
  :enable len)

(defrulel lchars-of-blocks
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout))
           (equal (bidi-remove-by-x9
                   (bidi-leveled-chars (bidi-blocks-chars blocks pdi)
                                       (blocks-xlevels blocks lout)
                                       (blocks-xclasses blocks pdi)))
                  (blocks-lchars blocks pdi lout)))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-content-lchars
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-class-isolate-initiator-p
           bidi-class-removed-p)
  :disable (block-shift)
  :expand ((:free (a b c d e f) (bidi-leveled-chars (cons a b)
                                                    (cons c d)
                                                    (cons e f)))))

; The characters of the line after rule X9, with their explicit levels.
(defruledl lchars-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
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
  :disable (bidi-blocks-chars blocks-xlevels blocks-xclasses blocks-lchars
                              bidi-line-outer-level
                              bidi-explicit-levels-of-line
                              lchars-of-blocks)
  :use (bidi-explicit-levels-of-line
        (:instance lchars-of-blocks
                   (lout (bidi-line-outer-level paragraph-level ai)))))

;;;;;;;;;;;;;;;;;;;; the characters of a closed content with their levels

(local (in-theory (enable bidi-matching-pdi-of-append-when-found
                          bidi-matching-pdi-when-bidi-isolates-matched-p
                          bidi-matching-pdi-of-append-when-matched
                          bidi-leveled-char-at-of-append-low
                          bidi-leveled-char-at-of-append-high
                          len-of-bidi-leveled-chars-raise
                          bidi-leveled-char-at-of-bidi-leveled-chars-raise
                          bidi-isolates-matched-p-of-bidi-leveled-chars-raise
                          bidi-matching-pdi-of-bidi-leveled-chars-raise)))

(local
 (defun three-lists (x y z)
   (if (or (endp x) (endp y) (endp z))
       (list x y z)
     (three-lists (cdr x) (cdr y) (cdr z)))))

; The isolates are matched.
(defrulel bidi-isolates-matched-p-of-kept
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars))
                (natp depth))
           (equal (bidi-isolates-matched-p
                   (bidi-remove-by-x9
                    (bidi-leveled-chars chars levels classes))
                   depth)
                  (bidi-classes-matched-p (bidi-char-list-classes chars)
                                          depth)))
  :induct (four chars levels classes depth)
  :enable (len
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-isolates-matched-p
           bidi-classes-matched-p
           bidi-char-list-classes
           bidi-class-removed-p
           bidi-class-isolate-initiator-p
           nfix)
  :prep-lemmas
  ((defun four (chars levels classes depth)
     (cond ((or (endp chars) (endp levels) (endp classes))
            (list chars levels classes depth))
           ((bidi-class-isolate-initiator-p (bidi-char->class (car chars)))
            (four (cdr chars) (cdr levels) (cdr classes)
                  (+ 1 (nfix depth))))
           ((equal (bidi-class-kind (bidi-char->class (car chars)))
                   :pop-directional-isolate)
            (four (cdr chars) (cdr levels) (cdr classes)
                  (- (nfix depth) 1)))
           (t (four (cdr chars) (cdr levels) (cdr classes) depth))))))

(defrulel bidi-isolates-matched-p-of-bidi-content-lchars
  (implies (bidi-closed-classes-p (bidi-char-list-classes chars) p)
           (bidi-isolates-matched-p (bidi-content-lchars chars p) 0))
  :enable (bidi-content-lchars
           bidi-classes-matched-p-when-bidi-closed-classes-p))

; No level is lower than the paragraph embedding level.
(defrulel bidi-leveled-chars-at-least-p-of-kept
  (implies (and (bidi-levels-at-least-p levels p)
                (nat-listp levels)
                (natp p))
           (bidi-leveled-chars-at-least-p
            p
            (bidi-remove-by-x9 (bidi-leveled-chars chars levels classes))))
  :induct (three-lists chars levels classes)
  :enable (bidi-leveled-chars
           bidi-remove-by-x9
           bidi-leveled-chars-at-least-p
           bidi-levels-at-least-p))

(defrulel bidi-leveled-chars-at-least-p-of-bidi-content-lchars
  (implies (natp p)
           (bidi-leveled-chars-at-least-p p (bidi-content-lchars chars p)))
  :enable (bidi-content-lchars
           bidi-levels-at-least-p-of-bidi-explicit-levels))

; The original classes are those of the characters that rule X9 keeps.
(local
 (defun lchars-originals (lchars)
   (if (endp lchars)
       nil
     (cons (bidi-leveled-char->original (car lchars))
           (lchars-originals (cdr lchars))))))

(defrulel lchars-originals-of-kept
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars)))
           (equal (lchars-originals
                   (bidi-remove-by-x9
                    (bidi-leveled-chars chars levels classes)))
                  (bidi-char-list-classes (bidi-kept-chars chars))))
  :induct (three-lists chars levels classes)
  :enable (len
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-kept-chars
           bidi-char-list-classes))

(defrulel lchars-originals-of-bidi-content-lchars
  (equal (lchars-originals (bidi-content-lchars chars p))
         (bidi-char-list-classes (bidi-kept-chars chars)))
  :enable bidi-content-lchars)

; The condition on the end of a content,
; on the characters that rule X9 keeps.
(defrulel bidi-trailing-classes-p-of-kept
  (equal (bidi-trailing-classes-p
          (bidi-char-list-classes (bidi-kept-chars chars)))
         (bidi-classes-white-to-end-p (bidi-char-list-classes chars)))
  :induct (len chars)
  :enable (len
           bidi-kept-chars
           bidi-char-list-classes
           bidi-trailing-classes-p
           bidi-trailing-class-p
           bidi-classes-white-to-end-p
           bidi-class-removed-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p))

(defrulel bidi-trailing-at-level-p-of-kept
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars))
                (nat-listp levels)
                (natp p))
           (equal (bidi-trailing-at-level-p
                   (bidi-char-list-classes (bidi-kept-chars chars))
                   (bidi-leveled-char-list-levels
                    (bidi-remove-by-x9
                     (bidi-leveled-chars chars levels classes)))
                   p)
                  (bidi-white-end-at-level-p (bidi-char-list-classes chars)
                                             levels
                                             p)))
  :induct (three-lists chars levels classes)
  :enable (len
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-leveled-char-list-levels
           bidi-trailing-at-level-p
           bidi-white-end-at-level-p
           bidi-trailing-class-p)
  :expand ((bidi-kept-chars chars)
           (bidi-char-list-classes chars)
           (:free (a b) (bidi-trailing-classes-p (cons a b)))
           (:free (a b) (bidi-classes-white-to-end-p (cons a b))))
  :disable bidi-trailing-classes-p-of-kept
  :hints ('(:use ((:instance bidi-trailing-classes-p-of-kept
                             (chars (cdr chars)))))))

(defrulel bidi-trailing-at-level-p-of-bidi-content-lchars
  (implies (natp p)
           (equal (bidi-trailing-at-level-p
                   (bidi-char-list-classes (bidi-kept-chars chars))
                   (bidi-leveled-char-list-levels
                    (bidi-content-lchars chars p))
                   p)
                  (bidi-white-end-at-level-p
                   (bidi-char-list-classes chars)
                   (mv-nth 0 (bidi-explicit-levels
                              (bidi-char-list-classes chars)
                              p))
                   p)))
  :enable bidi-content-lchars)

; A PDI has the level of the isolate initiator that it closes.
(local
 (defun four-lists (chars levels classes depth)
   (cond ((or (endp chars) (endp levels) (endp classes))
          (list chars levels classes depth))
         ((bidi-class-isolate-initiator-p (bidi-char->class (car chars)))
          (four-lists (cdr chars) (cdr levels) (cdr classes)
                      (+ 1 (nfix depth))))
         ((equal (bidi-class-kind (bidi-char->class (car chars)))
                 :pop-directional-isolate)
          (four-lists (cdr chars) (cdr levels) (cdr classes)
                      (- (nfix depth) 1)))
         (t (four-lists (cdr chars) (cdr levels) (cdr classes) depth)))))

(defrulel bidi-leveled-char-at-of-cons
  (equal (bidi-leveled-char-at q (cons a x))
         (if (zp q)
             (bidi-leveled-char-fix a)
           (bidi-leveled-char-at (- q 1) x)))
  :enable (bidi-leveled-char-at nfix zp))

(defruledl level-of-bidi-matching-pdi-of-kept
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars))
                (nat-listp levels)
                (natp depth)
                (bidi-matching-pdi
                 (bidi-remove-by-x9 (bidi-leveled-chars chars levels classes))
                 depth))
           (equal (bidi-leveled-char->level
                   (bidi-leveled-char-at
                    (bidi-matching-pdi
                     (bidi-remove-by-x9
                      (bidi-leveled-chars chars levels classes))
                     depth)
                    (bidi-remove-by-x9
                     (bidi-leveled-chars chars levels classes))))
                  (bidi-closing-pdi-level (bidi-char-list-classes chars)
                                          levels
                                          depth)))
  :induct (four-lists chars levels classes depth)
  :enable (len
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-matching-pdi
           bidi-closing-pdi-level
           bidi-char-list-classes
           bidi-class-removed-p
           bidi-class-isolate-initiator-p
           nfix))

(defrulel bidi-isolates-keep-level-p-of-kept
  (implies (and (bidi-classes-keep-level-p (bidi-char-list-classes chars)
                                           levels)
                (equal (len levels) (len chars))
                (equal (len classes) (len chars))
                (nat-listp levels))
           (bidi-isolates-keep-level-p
            (bidi-remove-by-x9 (bidi-leveled-chars chars levels classes))))
  :induct (three-lists chars levels classes)
  :enable (len
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-isolates-keep-level-p
           bidi-classes-keep-level-p
           bidi-char-list-classes)
  :hints ('(:use ((:instance level-of-bidi-matching-pdi-of-kept
                             (chars (cdr chars))
                             (levels (cdr levels))
                             (classes (cdr classes))
                             (depth 0))))))

(defrulel bidi-isolates-keep-level-p-of-bidi-content-lchars
  (implies (bidi-closed-classes-p (bidi-char-list-classes chars) p)
           (bidi-isolates-keep-level-p (bidi-content-lchars chars p)))
  :enable (bidi-content-lchars
           bidi-classes-keep-level-p-of-bidi-explicit-levels))

; A character at the paragraph embedding level has its own class.
(local
 (defun lchars-plain-at-p (lchars p)
   (or (endp lchars)
       (and (or (not (equal (bidi-leveled-char->level (car lchars)) p))
                (equal (bidi-leveled-char->class (car lchars))
                       (bidi-leveled-char->original (car lchars))))
            (lchars-plain-at-p (cdr lchars) p)))))

(defrulel lchars-plain-at-p-of-kept
  (implies (and (bidi-classes-same-at-level-p (bidi-char-list-classes chars)
                                              levels
                                              classes
                                              p)
                (equal (len levels) (len chars))
                (equal (len classes) (len chars))
                (nat-listp levels)
                (bidi-class-listp classes))
           (lchars-plain-at-p
            (bidi-remove-by-x9 (bidi-leveled-chars chars levels classes))
            p))
  :induct (three-lists chars levels classes)
  :enable (len
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-classes-same-at-level-p
           bidi-char-list-classes))

(defrulel lchars-plain-at-p-of-bidi-content-lchars
  (implies (natp p)
           (lchars-plain-at-p (bidi-content-lchars chars p) p))
  :enable (bidi-content-lchars
           bidi-classes-same-at-level-p-of-bidi-explicit-levels))

;;;;;;;;;;;;;;;;;;;; the trailing classes at the end of a closed content

(defrulel bidi-isolates-keep-level-at-p-when-keep-level
  (implies (bidi-isolates-keep-level-p lchars)
           (bidi-isolates-keep-level-at-p e lchars))
  :induct (len lchars)
  :enable (len bidi-isolates-keep-level-p bidi-isolates-keep-level-at-p))

(defrulel lchars-originals-of-nthcdr
  (equal (lchars-originals (nthcdr i lchars))
         (nthcdr i (lchars-originals lchars)))
  :induct (nthcdr i lchars)
  :enable nthcdr)

(defrulel bidi-leveled-char-list-levels-of-nthcdr
  (equal (bidi-leveled-char-list-levels (nthcdr i lchars))
         (nthcdr i (bidi-leveled-char-list-levels lchars)))
  :induct (nthcdr i lchars)
  :enable (nthcdr bidi-leveled-char-list-levels))

(local
 (defun nthcdr-two (i x y)
   (if (zp i)
       (list x y)
     (nthcdr-two (- i 1) (cdr x) (cdr y)))))

(defrulel bidi-trailing-at-level-p-of-nthcdr
  (implies (bidi-trailing-at-level-p classes levels p)
           (bidi-trailing-at-level-p (nthcdr i classes) (nthcdr i levels) p))
  :induct (nthcdr-two i classes levels)
  :enable (nthcdr bidi-trailing-at-level-p))

(defrulel lchars-plain-at-p-of-nthcdr
  (implies (lchars-plain-at-p lchars p)
           (lchars-plain-at-p (nthcdr i lchars) p))
  :induct (nthcdr i lchars)
  :enable nthcdr)

(defrulel bidi-leveled-chars-trailing-at-p-when-trailing
  (implies (and (bidi-trailing-classes-p (lchars-originals y))
                (bidi-trailing-at-level-p (lchars-originals y)
                                          (bidi-leveled-char-list-levels y)
                                          p)
                (lchars-plain-at-p y p)
                (natp p))
           (bidi-leveled-chars-trailing-at-p p y))
  :induct (len y)
  :enable (len
           bidi-trailing-classes-p
           bidi-trailing-at-level-p
           bidi-leveled-chars-trailing-at-p
           bidi-leveled-char-list-levels))

; One position.
(defruledl nth-of-resolved-in-trailing-end
  (implies (and (natp i)
                (< i (len k))
                (bidi-trailing-classes-p (nthcdr i (lchars-originals k)))
                (bidi-trailing-at-level-p (lchars-originals k)
                                          (bidi-leveled-char-list-levels k)
                                          p)
                (lchars-plain-at-p k p)
                (bidi-isolates-keep-level-p k)
                (natp p))
           (equal (nth i (bidi-resolve-sequences-from
                          0
                          k
                          p
                          (bidi-leveled-char-list-levels k)))
                  p))
  :use ((:instance nth-of-bidi-resolve-sequences-from-in-trailing-end
                   (x (take i k))
                   (y (nthcdr i k))
                   (e p)
                   (paragraph-level p)
                   (p i))))

; The first position at which a list of levels
; is not as BIDI-TRAILING-AT-LEVEL-P says.
(local
 (defun tal-bad (classes levels level)
   (cond ((endp classes) 0)
         ((and (bidi-trailing-classes-p classes)
               (not (equal (car levels) level)))
          0)
         (t (+ 1 (tal-bad (cdr classes) (cdr levels) level))))))

(defruledl bidi-trailing-at-level-p-by-tal-bad
  (implies (not (bidi-trailing-at-level-p classes levels level))
           (b* ((j (tal-bad classes levels level)))
             (and (natp j)
                  (< j (len classes))
                  (bidi-trailing-classes-p (nthcdr j classes))
                  (not (equal (nth j levels) level)))))
  :induct (tal-bad classes levels level)
  :enable (bidi-trailing-at-level-p len nthcdr nth))

(defrulel len-of-lchars-originals
  (equal (len (lchars-originals lchars))
         (len lchars))
  :induct (len lchars)
  :enable len)

; All the positions.
(defruledl bidi-trailing-at-level-p-of-resolved
  (implies (and (bidi-trailing-at-level-p (lchars-originals k)
                                          (bidi-leveled-char-list-levels k)
                                          p)
                (lchars-plain-at-p k p)
                (bidi-isolates-keep-level-p k)
                (natp p))
           (bidi-trailing-at-level-p
            (lchars-originals k)
            (bidi-resolve-sequences-from 0
                                         k
                                         p
                                         (bidi-leveled-char-list-levels k))
            p))
  :use ((:instance bidi-trailing-at-level-p-by-tal-bad
                   (classes (lchars-originals k))
                   (levels (bidi-resolve-sequences-from
                            0
                            k
                            p
                            (bidi-leveled-char-list-levels k)))
                   (level p))
        (:instance nth-of-resolved-in-trailing-end
                   (i (tal-bad (lchars-originals k)
                               (bidi-resolve-sequences-from
                                0
                                k
                                p
                                (bidi-leveled-char-list-levels k))
                               p)))))

;;;;;;;;;;;;;;;;;;;; the segment of a block

(defrulel cdr-of-bidi-block-seg
  (equal (cdr (bidi-block-seg block))
         (bidi-kept-chars (cdr block)))
  :enable bidi-block-seg)

(defrulel cdar-of-bidi-block-seg
  (equal (cdr (car (bidi-block-seg block)))
         (bidi-content-resolved (cdr block)
                                (bidi-block-paragraph-level block)))
  :enable bidi-block-seg)

(defrulel bidi-seg-paragraph-level-of-bidi-block-seg
  (equal (bidi-seg-paragraph-level (bidi-block-seg block))
         (bidi-block-paragraph-level block))
  :enable (bidi-seg-paragraph-level
           bidi-block-seg
           bidi-block-paragraph-level))

(defrulel bidi-seg-level-of-bidi-block-seg
  (equal (bidi-seg-level lout (bidi-block-seg block))
         (bidi-block-level lout block))
  :enable (bidi-seg-level bidi-block-seg bidi-block-level))

(defrulel len-of-bidi-content-resolved
  (equal (len (bidi-content-resolved chars p))
         (len (bidi-content-lchars chars p)))
  :enable bidi-content-resolved)

(defrulel len-of-kept
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars)))
           (equal (len (bidi-remove-by-x9
                        (bidi-leveled-chars chars levels classes)))
                  (len (bidi-kept-chars chars))))
  :induct (three-lists chars levels classes)
  :enable (len bidi-leveled-chars bidi-remove-by-x9 bidi-kept-chars))

(defrulel len-of-bidi-content-lchars
  (equal (len (bidi-content-lchars chars p))
         (len (bidi-kept-chars chars)))
  :enable bidi-content-lchars)

; The levels of the segment are those of the content after rule X10.
(defrulel bidi-seg-alone-resolved-of-bidi-block-seg
  (implies (bidi-block-closed-p block)
           (equal (bidi-seg-alone-resolved (bidi-block-seg block))
                  (bidi-content-resolved (cdr block)
                                         (bidi-block-paragraph-level block))))
  :enable (bidi-seg-alone-resolved
           bidi-block-closed-p
           bidi-fix-resolved-when-resolved
           bidi-levels-at-least-p-of-bidi-resolve-sequences-from)
  :use ((:instance bidi-trailing-at-level-p-of-resolved
                   (k (bidi-content-lchars (cdr block)
                                           (bidi-block-paragraph-level block)))
                   (p (bidi-block-paragraph-level block))))
  :expand ((bidi-content-resolved (cdr block)
                                  (bidi-block-paragraph-level block))))

;;;;;;;;;;;;;;;;;;;; rule L1

(local
 (defun two-lists (x y)
   (if (or (atom x) (atom y))
       (list x y)
     (two-lists (cdr x) (cdr y)))))

(defrulel booleanp-of-mv-nth-1-of-bidi-reset-levels
  (booleanp (mv-nth 1 (bidi-reset-levels lchars levels pl)))
  :rule-classes :type-prescription)

(defrulel bidi-reset-levels-of-append
  (implies (equal (len lv) (len k))
           (b* (((mv post-levels post-flag)
                 (bidi-reset-levels post post-lv pl)))
             (and (equal (mv-nth 0 (bidi-reset-levels (append k post)
                                                      (append lv post-lv)
                                                      pl))
                         (append (bidi-reset-classes (lchars-originals k)
                                                     lv
                                                     pl
                                                     post-flag)
                                 post-levels))
                  (equal (mv-nth 1 (bidi-reset-levels (append k post)
                                                      (append lv post-lv)
                                                      pl))
                         (bidi-trailing-flag (lchars-originals k)
                                             post-flag)))))
  :induct (two-lists k lv)
  :enable (len append bidi-reset-classes bidi-trailing-flag)
  :expand ((:free (a b c d) (bidi-reset-levels (cons a b) (cons c d) pl))))

(defrulel bidi-reset-levels-in-terms-of-bidi-reset-classes
  (implies (and (equal (len lv) (len k))
                (true-listp k)
                (true-listp lv))
           (equal (mv-nth 0 (bidi-reset-levels k lv pl))
                  (bidi-reset-classes (lchars-originals k) lv pl t)))
  :use ((:instance bidi-reset-levels-of-append
                   (post nil)
                   (post-lv nil)))
  :disable bidi-reset-levels-of-append
  :expand ((bidi-reset-levels nil nil pl)))

;;;;;;;;;;;;;;;;;;;; the content of a block as a paragraph

(defruled bidi-paragraph-levels-of-closed-content
  (implies (bidi-block-closed-p block)
           (equal (bidi-paragraph-levels (cdr block)
                                         (bidi-block-paragraph-level block))
                  (bidi-expand-levels
                   (bidi-char-list-classes (cdr block))
                   (bidi-seg-final (bidi-block-seg block)))))
  :enable (bidi-paragraph-levels bidi-seg-final)
  :use ((:instance bidi-reset-levels-in-terms-of-bidi-reset-classes
                   (k (bidi-content-lchars (cdr block)
                                           (bidi-block-paragraph-level block)))
                   (lv (bidi-content-resolved
                        (cdr block)
                        (bidi-block-paragraph-level block)))
                   (pl (bidi-block-paragraph-level block))))
  :expand ((bidi-content-resolved (cdr block)
                                  (bidi-block-paragraph-level block))
           (bidi-content-lchars (cdr block)
                                (bidi-block-paragraph-level block))))

;;;;;;;;;;;;;;;;;;;; a range of higher levels with matched isolates

(defrulel bidi-matching-pdi-upper-bound-local
  (implies (bidi-matching-pdi lchars depth)
           (< (bidi-matching-pdi lchars depth) (len lchars)))
  :rule-classes :linear
  :induct (bidi-matching-pdi lchars depth)
  :enable (bidi-matching-pdi len))

(local
 (defun matched-induction (m j)
   (b* (((when (endp m)) j)
        (original (bidi-leveled-char->original (car m))))
     (cond ((bidi-class-isolate-initiator-p original)
            (matched-induction (cdr m) (+ 1 (nfix j))))
           ((equal (bidi-class-kind original) :pop-directional-isolate)
            (matched-induction (cdr m) (- (nfix j) 1)))
           (t (matched-induction (cdr m) j))))))

; The range does not matter to whether a matching PDI has the level E
; exactly when its isolate initiator has it.
(defrulel bidi-isolates-keep-level-at-p-of-append-of-higher
  (implies (and (bidi-isolates-matched-p m j)
                (bidi-leveled-chars-at-least-p f m)
                (natp j)
                (natp e)
                (natp f)
                (< e f))
           (equal (bidi-isolates-keep-level-at-p e (append m y))
                  (bidi-isolates-keep-level-at-p e y)))
  :induct (matched-induction m j)
  :enable (append
           bidi-isolates-matched-p
           bidi-leveled-chars-at-least-p
           bidi-isolates-keep-level-at-p
           nfix)
  :expand ((bidi-isolates-matched-p m j))
  :hints ('(:use ((:instance
                   level-lower-bound-when-bidi-leveled-chars-at-least-p
                   (p f)
                   (m (cdr m))
                   (q (bidi-matching-pdi (cdr m) 0))))))
  :disable level-lower-bound-when-bidi-leveled-chars-at-least-p)

(defrulel bidi-level-classes-trailing-p-of-append-of-higher
  (implies (and (bidi-leveled-chars-at-least-p f m)
                (natp e)
                (natp f)
                (< e f))
           (equal (bidi-level-classes-trailing-p e (append m y))
                  (bidi-level-classes-trailing-p e y)))
  :induct (len m)
  :enable (len
           append
           bidi-leveled-chars-at-least-p
           bidi-level-classes-trailing-p))

(defrulel bidi-level-ends-low-p-of-append-of-higher
  (implies (and (bidi-leveled-chars-at-least-p f m)
                (natp e)
                (natp f)
                (< e f))
           (equal (bidi-level-ends-low-p e (append m y))
                  (bidi-level-ends-low-p e y)))
  :induct (len m)
  :enable (len
           append
           bidi-leveled-chars-at-least-p
           bidi-level-ends-low-p))

; The isolates of a list after a range with matched isolates.
(defruledl bidi-isolates-matched-p-of-append-lemma
  (implies (and (bidi-isolates-matched-p m j)
                (natp j)
                (natp r)
                (<= j r))
           (equal (bidi-isolates-matched-p (append m y) r)
                  (bidi-isolates-matched-p y (- r j))))
  :induct (two-depths m j r)
  :enable (append bidi-isolates-matched-p nfix)
  :prep-lemmas
  ((defun two-depths (m j r)
     (b* (((when (endp m)) (list j r))
          (original (bidi-leveled-char->original (car m))))
       (cond ((bidi-class-isolate-initiator-p original)
              (two-depths (cdr m) (+ 1 j) (+ 1 r)))
             ((equal (bidi-class-kind original) :pop-directional-isolate)
              (two-depths (cdr m) (- j 1) (- r 1)))
             (t (two-depths (cdr m) j r)))))))

(defrulel bidi-isolates-matched-p-of-append
  (implies (and (bidi-isolates-matched-p m 0)
                (natp r))
           (equal (bidi-isolates-matched-p (append m y) r)
                  (bidi-isolates-matched-p y r)))
  :use (:instance bidi-isolates-matched-p-of-append-lemma (j 0)))

;;;;;;;;;;;;;;;;;;;; the line meets the conditions of the book
;;;;;;;;;;;;;;;;;;;; bidi-sequence-levels.lisp

(local (in-theory (disable mk-lchar)))

(defrulel bidi-leveled-chars-at-least-p-of-bidi-leveled-chars-raise
  (implies (and (bidi-leveled-chars-at-least-p p k)
                (natp p)
                (natp d))
           (bidi-leveled-chars-at-least-p (+ p d)
                                          (bidi-leveled-chars-raise k d)))
  :induct (len k)
  :enable (len bidi-leveled-chars-at-least-p bidi-leveled-chars-raise))

(defrulel bidi-isolates-matched-p-of-block-lchars
  (implies (bidi-block-closed-p block)
           (bidi-isolates-matched-p (block-lchars block lout) 0))
  :enable bidi-block-closed-p)

(defrulel bidi-leveled-chars-at-least-p-of-block-lchars
  (implies (natp lout)
           (bidi-leveled-chars-at-least-p
            (+ (bidi-block-paragraph-level block)
               (block-shift block lout))
            (block-lchars block lout)))
  :disable block-shift)

(defrulel conditions-of-append-of-block-lchars
  (implies (and (bidi-block-closed-p block)
                (natp lout)
                (natp e)
                (<= e lout))
           (and (equal (bidi-isolates-keep-level-at-p
                        e
                        (append (block-lchars block lout) y))
                       (bidi-isolates-keep-level-at-p e y))
                (equal (bidi-level-classes-trailing-p
                        e
                        (append (block-lchars block lout) y))
                       (bidi-level-classes-trailing-p e y))
                (equal (bidi-level-ends-low-p
                        e
                        (append (block-lchars block lout) y))
                       (bidi-level-ends-low-p e y))))
  :use ((:instance bidi-isolates-keep-level-at-p-of-append-of-higher
                   (m (block-lchars block lout))
                   (j 0)
                   (f (+ (bidi-block-paragraph-level block)
                         (block-shift block lout))))
        (:instance bidi-level-classes-trailing-p-of-append-of-higher
                   (m (block-lchars block lout))
                   (f (+ (bidi-block-paragraph-level block)
                         (block-shift block lout))))
        (:instance bidi-level-ends-low-p-of-append-of-higher
                   (m (block-lchars block lout))
                   (f (+ (bidi-block-paragraph-level block)
                         (block-shift block lout))))
        block-shift-facts)
  :disable (block-shift
            block-lchars
            block-shift-facts
            bidi-isolates-keep-level-at-p-of-append-of-higher
            bidi-level-classes-trailing-p-of-append-of-higher
            bidi-level-ends-low-p-of-append-of-higher))

(defrulel len-of-block-lchars
  (equal (len (block-lchars block lout))
         (len (bidi-kept-chars (cdr block)))))

(local (in-theory (disable block-lchars block-shift)))

(defrulel bidi-isolates-matched-p-of-blocks-lchars
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (bidi-isolates-matched-p (blocks-lchars blocks pdi lout) 0))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-isolates-matched-p
           bidi-class-isolate-initiator-p))

(defrulel level-of-car-of-blocks-lchars
  (implies (and (blocks-lchars blocks pdi lout)
                (natp lout))
           (equal (bidi-leveled-char->level
                   (car (blocks-lchars blocks pdi lout)))
                  lout))
  :expand ((blocks-lchars blocks pdi lout)))

(defrulel conditions-of-append-of-blocks-lchars
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp lout)
                (natp e)
                (<= e lout)
                (consp post)
                (<= (bidi-leveled-char->level (car post)) lout))
           (and (equal (bidi-isolates-keep-level-at-p
                        e
                        (append (blocks-lchars blocks pdi lout) post))
                       (bidi-isolates-keep-level-at-p e post))
                (equal (bidi-level-classes-trailing-p
                        e
                        (append (blocks-lchars blocks pdi lout) post))
                       (bidi-level-classes-trailing-p e post))
                (equal (bidi-level-ends-low-p
                        e
                        (append (blocks-lchars blocks pdi lout) post))
                       (bidi-level-ends-low-p e post))))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-isolates-keep-level-at-p
           bidi-level-classes-trailing-p
           bidi-level-ends-low-p
           bidi-matching-pdi
           bidi-trailing-class-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p))

(defruledl conditions-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp pl)
                (member-equal e (list pl (bidi-line-outer-level pl ai))))
           (b* ((lk (line-lchars ai blocks pdi pl)))
             (and (bidi-isolates-keep-level-at-p e lk)
                  (bidi-level-classes-trailing-p e lk)
                  (bidi-level-ends-low-p e lk))))
  :enable (bidi-isolates-keep-level-at-p
           bidi-level-classes-trailing-p
           bidi-level-ends-low-p
           bidi-matching-pdi
           bidi-trailing-class-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p
           least-greater-level))

;;;;;;;;;;;;;;;;;;;; the levels of the line after rule X10

(local
 (defun blocks-resolved (blocks lout)
   (if (endp blocks)
       nil
     (cons lout
           (append (nat-list-add
                    (bidi-content-resolved
                     (cdar blocks)
                     (bidi-block-paragraph-level (car blocks)))
                    (block-shift (car blocks) lout))
                   (cons lout
                         (blocks-resolved (cdr blocks) lout)))))))

; An isolate initiator or PDI that was inserted.
(defruledl nth-of-resolved-at-level
  (implies (and (bidi-isolates-keep-level-at-p e lc)
                (bidi-level-classes-trailing-p e lc)
                (bidi-level-ends-low-p e lc)
                (natp e)
                (<= (nfix paragraph-level) e)
                (natp q)
                (< q (len lc))
                (equal (bidi-leveled-char->level (bidi-leveled-char-at q lc))
                       e))
           (equal (nth q
                       (bidi-resolve-sequences-from
                        0
                        lc
                        paragraph-level
                        (bidi-leveled-char-list-levels lc)))
                  e))
  :use (:instance nth-of-bidi-resolve-sequences-from-at-trailing-level
                  (lchars lc)
                  (p q)))

(defrulel bidi-leveled-char-listp-of-block-lchars
  (bidi-leveled-char-listp (block-lchars block lout))
  :enable block-lchars)

; A character of the content of a block.
(defruledl nth-of-resolved-in-content
  (implies (and (bidi-leveled-char-listp pre)
                (bidi-leveled-char-listp rest)
                (bidi-block-closed-p block)
                (natp lout)
                (natp k)
                (< k (len (bidi-kept-chars (cdr block)))))
           (equal (nth (+ 1 k (len pre))
                       (bidi-resolve-sequences-from
                        0
                        (append pre
                                (cons (mk-lchar (car block) lout)
                                      (append (block-lchars block lout)
                                              (cons (mk-lchar pdi lout)
                                                    rest))))
                        paragraph-level
                        (bidi-leveled-char-list-levels
                         (append pre
                                 (cons (mk-lchar (car block) lout)
                                       (append (block-lchars block lout)
                                               (cons (mk-lchar pdi lout)
                                                     rest)))))))
                  (+ (block-shift block lout)
                     (nth k (bidi-content-resolved
                             (cdr block)
                             (bidi-block-paragraph-level block))))))
  :use ((:instance nth-of-bidi-resolve-sequences-from-in-closed-range
                   (x (append pre (list (mk-lchar (car block) lout))))
                   (m (bidi-content-lchars (cdr block)
                                           (bidi-block-paragraph-level block)))
                   (y (cons (mk-lchar pdi lout) rest))
                   (d (block-shift block lout))
                   (p (bidi-block-paragraph-level block))
                   (j k))
        block-shift-facts)
  :enable (block-lchars bidi-content-resolved bidi-block-closed-p)
  :disable block-shift-facts)

(defrulel bidi-leveled-char-listp-of-blocks-lchars
  (bidi-leveled-char-listp (blocks-lchars blocks pdi lout))
  :induct (len blocks)
  :enable len)

(defrulel len-of-blocks-lchars
  (equal (len (blocks-lchars blocks pdi lout))
         (len (blocks-resolved blocks lout)))
  :induct (len blocks)
  :enable len)

(local
 (defun nth-add-induction (j q)
   (if (or (zp j) (endp q))
       (list j q)
     (nth-add-induction (- j 1) (cdr q)))))

(defrulel nth-of-nat-list-add
  (implies (and (natp j)
                (< j (len q))
                (nat-listp q)
                (natp d))
           (equal (nth j (nat-list-add q d))
                  (+ d (nth j q))))
  :induct (nth-add-induction j q)
  :enable (nth nat-list-add len nat-listp))

(defrulel nth-of-cons-when-natp
  (implies (natp n)
           (equal (nth n (cons a x))
                  (if (equal n 0)
                      a
                    (nth (- n 1) x))))
  :enable (nth natp))

(defrulel nth-of-append-local
  (implies (natp n)
           (equal (nth n (append x y))
                  (if (< n (len x))
                      (nth n x)
                    (nth (- n (len x)) y))))
  :induct (nth-add-induction n x)
  :enable (nth append len natp))

(local
 (defun peel-induction (k pre blocks pdi lout)
   (declare (xargs :measure (len blocks)
                   :hints (("Goal"
                            :in-theory (enable len o-p o-finp o< natp)))))
   (cond ((endp blocks) (list k pre))
         ((<= k (+ 1 (len (bidi-kept-chars (cdar blocks))))) (list k pre))
         (t (peel-induction
             (- k (+ 2 (len (bidi-kept-chars (cdar blocks)))))
             (append pre
                     (cons (mk-lchar (caar blocks) lout)
                           (append (block-lchars (car blocks) lout)
                                   (list (mk-lchar pdi lout)))))
             (cdr blocks)
             pdi
             lout)))))

; A character of the blocks, by its position in the line.
(defruledl nth-of-resolved-in-blocks
  (implies (and (bidi-leveled-char-listp pre)
                (bidi-leveled-char-listp post)
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (bidi-isolates-keep-level-at-p
                 lout
                 (append pre (append (blocks-lchars blocks pdi lout) post)))
                (bidi-level-classes-trailing-p
                 lout
                 (append pre (append (blocks-lchars blocks pdi lout) post)))
                (bidi-level-ends-low-p
                 lout
                 (append pre (append (blocks-lchars blocks pdi lout) post)))
                (natp lout)
                (<= (nfix paragraph-level) lout)
                (natp k)
                (< k (len (blocks-resolved blocks lout))))
           (equal (nth (+ k (len pre))
                       (bidi-resolve-sequences-from
                        0
                        (append pre
                                (append (blocks-lchars blocks pdi lout) post))
                        paragraph-level
                        (bidi-leveled-char-list-levels
                         (append pre
                                 (append (blocks-lchars blocks pdi lout)
                                         post)))))
                  (nth k (blocks-resolved blocks lout))))
  :induct (peel-induction k pre blocks pdi lout)
  :enable (len natp)
  :expand ((blocks-lchars blocks pdi lout)
           (blocks-resolved blocks lout))
  :hints ('(:use ((:instance nth-of-resolved-at-level
                             (e lout)
                             (lc (append pre
                                         (append (blocks-lchars blocks pdi lout)
                                                 post)))
                             (q (+ k (len pre))))
                  (:instance nth-of-resolved-in-content
                             (block (car blocks))
                             (k (- k 1))
                             (rest (append (blocks-lchars (cdr blocks)
                                                          pdi
                                                          lout)
                                           post)))
                  (:instance block-shift-facts
                             (block (car blocks))))))
  :disable block-shift-facts)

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

(local (in-theory (disable line-lchars)))

(defrulel len-of-line-lchars
  (equal (len (line-lchars ai blocks pdi paragraph-level))
         (+ 2 (len (blocks-resolved
                    blocks
                    (bidi-line-outer-level paragraph-level ai)))))
  :enable (line-lchars len))

(defruledl nth-of-resolved-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp paragraph-level)
                (natp q)
                (< q (len (line-lchars ai blocks pdi paragraph-level))))
           (equal (nth q
                       (bidi-resolve-sequences-from
                        0
                        (line-lchars ai blocks pdi paragraph-level)
                        paragraph-level
                        (bidi-leveled-char-list-levels
                         (line-lchars ai blocks pdi paragraph-level))))
                  (nth q
                       (cons paragraph-level
                             (append (blocks-resolved
                                      blocks
                                      (bidi-line-outer-level paragraph-level
                                                             ai))
                                     (list paragraph-level))))))
  :cases ((equal q 0)
          (equal q (+ 1 (len (blocks-resolved
                              blocks
                              (bidi-line-outer-level paragraph-level ai))))))
  :use ((:instance conditions-of-line
                   (pl paragraph-level)
                   (e paragraph-level))
        (:instance conditions-of-line
                   (pl paragraph-level)
                   (e (bidi-line-outer-level paragraph-level ai)))
        (:instance nth-of-resolved-in-blocks
                   (pre (list (mk-lchar ai paragraph-level)))
                   (post (list (mk-lchar pdi paragraph-level)))
                   (lout (bidi-line-outer-level paragraph-level ai))
                   (k (- q 1)))
        (:instance nth-of-resolved-at-level
                   (lc (line-lchars ai blocks pdi paragraph-level))
                   (e paragraph-level)))
  :enable (line-lchars len natp least-greater-level))

(defruledl resolved-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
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
  :use ((:instance equal-when-nth-of-nth-diff
                   (x (bidi-resolve-sequences-from
                       0
                       (line-lchars ai blocks pdi paragraph-level)
                       paragraph-level
                       (bidi-leveled-char-list-levels
                        (line-lchars ai blocks pdi paragraph-level))))
                   (y (cons paragraph-level
                            (append (blocks-resolved
                                     blocks
                                     (bidi-line-outer-level paragraph-level
                                                            ai))
                                    (list paragraph-level)))))
        (:instance nth-of-resolved-of-line
                   (q (nth-diff
                       (bidi-resolve-sequences-from
                        0
                        (line-lchars ai blocks pdi paragraph-level)
                        paragraph-level
                        (bidi-leveled-char-list-levels
                         (line-lchars ai blocks pdi paragraph-level)))
                       (cons paragraph-level
                             (append (blocks-resolved
                                      blocks
                                      (bidi-line-outer-level paragraph-level
                                                             ai))
                                     (list paragraph-level)))))))
  :enable len
  :disable bidi-line-outer-level)

;;;;;;;;;;;;;;;;;;;; rule L1 on the line

(defrulel lchars-originals-of-bidi-leveled-chars-raise
  (equal (lchars-originals (bidi-leveled-chars-raise k d))
         (lchars-originals k))
  :induct (len k)
  :enable (len bidi-leveled-chars-raise))

(defrulel lchars-originals-of-block-lchars
  (equal (lchars-originals (block-lchars block lout))
         (bidi-char-list-classes (bidi-kept-chars (cdr block))))
  :enable block-lchars)

(defrulel bidi-seg-resolved-of-bidi-block-seg
  (implies (bidi-block-closed-p block)
           (equal (bidi-seg-resolved lout (bidi-block-seg block))
                  (nat-list-add
                   (bidi-content-resolved (cdr block)
                                          (bidi-block-paragraph-level block))
                   (block-shift block lout))))
  :enable (bidi-seg-resolved block-shift))

(defrulel bidi-reset-levels-of-blocks
  (implies (and (bidi-blocks-closed-p blocks)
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
                         (append (bidi-segs-final (bidi-blocks-segs blocks)
                                                  lout
                                                  pl
                                                  post-flag)
                                 post-levels))
                  (equal (mv-nth 1 (bidi-reset-levels
                                    (append (blocks-lchars blocks pdi lout)
                                            post)
                                    (append (blocks-resolved blocks lout)
                                            post-lv)
                                    pl))
                         (bidi-segs-trailing-flag (bidi-blocks-segs blocks)
                                                  post-flag)))))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-blocks-segs
           bidi-segs-final
           bidi-segs-trailing-flag
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p)
  :expand ((:free (a b c d) (bidi-reset-levels (cons a b) (cons c d) pl))))

(defruledl bidi-reset-levels-of-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp pl))
           (equal (mv-nth 0 (bidi-reset-levels
                             (line-lchars ai blocks pdi pl)
                             (cons pl
                                   (append (blocks-resolved
                                            blocks
                                            (bidi-line-outer-level pl ai))
                                           (list pl)))
                             pl))
                  (bidi-segs-line-final (bidi-blocks-segs blocks)
                                        (bidi-line-outer-level pl ai)
                                        pl)))
  :enable (line-lchars
           bidi-segs-line-final
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p)
  :expand ((:free (a b c d) (bidi-reset-levels (cons a b) (cons c d) pl))
           (:free (a) (bidi-reset-levels nil a pl))))

;;;;;;;;;;;;;;;;;;;; the levels of the line

; The theorem of this book.
(defruled bidi-paragraph-levels-of-closed-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp pl)
                (<= pl 1))
           (equal (bidi-paragraph-levels (bidi-line-chars ai blocks pdi) pl)
                  (bidi-expand-levels
                   (bidi-char-list-classes (bidi-line-chars ai blocks pdi))
                   (bidi-segs-line-final (bidi-blocks-segs blocks)
                                         (bidi-line-outer-level pl ai)
                                         pl))))
  :enable (bidi-paragraph-levels
           resolved-of-line
           bidi-reset-levels-of-line)
  :use ((:instance lchars-of-line (paragraph-level pl)))
  :disable (bidi-line-chars bidi-line-outer-level))
