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
(include-book "bidi-closed-explicit")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems
; of the book source-code-ordering-theorem.lisp,
; which includes it locally through other books.
; See that book for the outline of the proof.
;
; Rule X10 of the Unicode Bidirectional Algorithm cuts a paragraph
; into isolating run sequences and resolves each one
; (function BIDI-RESOLVE-SEQUENCES-FROM, on the characters
; that rule X9 left, with their explicit levels).
; This book proves four facts about the level
; that a position has in the result:
;
; - If every character at the explicit level E has a trailing class
;   (white space or an isolate formatting character),
;   a matching PDI has the level E exactly when its isolate initiator
;   has it, and every character at the level E
;   that is not an isolate initiator is followed by a character
;   at the level E or lower, or by nothing,
;   then every character at the level E keeps the level E (theorem
;   NTH-OF-BIDI-RESOLVE-SEQUENCES-FROM-AT-TRAILING-LEVEL).
;   Each sequence at that level has only trailing classes,
;   and its eos has the direction of E.
;
; - A range of characters in which every PDI closes
;   an isolate initiator of the range and every isolate initiator
;   has its PDI (function BIDI-ISOLATES-MATCHED-P), with lower levels
;   or nothing just before it and just after it, has the levels
;   that it has as a paragraph of its own.  If its explicit levels
;   are those of the paragraph plus an even number,
;   so are the levels in the result (theorem
;   NTH-OF-BIDI-RESOLVE-SEQUENCES-FROM-IN-CLOSED-RANGE).
;   The sequences of the range are those of the paragraph,
;   and the sequences outside the range have no position in it.
;
; - If the characters at the end of the paragraph have
;   the explicit level E and trailing classes,
;   the paragraph embedding level is E or lower,
;   and a matching PDI has the level E exactly when
;   its isolate initiator has it, then these characters keep the level E
;   (theorem NTH-OF-BIDI-RESOLVE-SEQUENCES-FROM-IN-TRAILING-END).
;   A sequence at the level E ends with its positions among these,
;   which have trailing classes, and its eos has the direction of E.
;
; - No level of the result is lower than the lowest explicit level
;   (theorem BIDI-LEVELS-AT-LEAST-P-OF-BIDI-RESOLVE-SEQUENCES-FROM).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable fix)))

(defrulel nfix-when-natp-local
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;; the level of one position after rule X10

(defrulel nth-of-nat-list-fix
  (implies (< (nfix p) (len list))
           (equal (nth p (nat-list-fix list))
                  (nfix (nth p list))))
  :induct (nth p list)
  :enable (nth nat-list-fix len nfix))

(local
 (defun set-induction (p q list)
   (if (or (endp list) (zp q) (zp p))
       (list p q list)
     (set-induction (- p 1) (- q 1) (cdr list)))))

(defrulel nth-of-nat-list-set-lemma
  (implies (and (natp p)
                (natp q)
                (< p (len list)))
           (equal (nth p (nat-list-set q value list))
                  (if (equal p q)
                      (nfix value)
                    (nfix (nth p list)))))
  :induct (set-induction p q list)
  :enable (nat-list-set nth len nfix natp)
  :expand ((:free (a b) (nth p (cons a b)))
           (nth p list)))

(defrulel nth-of-nat-list-set
  (implies (and (natp p)
                (< p (len list)))
           (equal (nth p (nat-list-set q value list))
                  (if (equal p (nfix q))
                      (nfix value)
                    (nfix (nth p list)))))
  :use (:instance nth-of-nat-list-set-lemma (q (nfix q)))
  :disable nth-of-nat-list-set-lemma)

; The element at position P after NAT-LIST-SET-LIST,
; from the element V that was there.
(local
 (defun written (p positions values v)
   (if (or (endp positions)
           (endp values))
       (nfix v)
     (written p
              (cdr positions)
              (cdr values)
              (if (equal (nfix (car positions)) p)
                  (nfix (car values))
                v)))))

(defrulel written-of-nfix
  (equal (written p positions values (nfix v))
         (written p positions values v))
  :induct (written p positions values v))

(defrulel nth-of-nat-list-set-list
  (implies (and (natp p)
                (< p (len list)))
           (equal (nth p (nat-list-set-list positions values list))
                  (written p positions values (nth p list))))
  :induct (nat-list-set-list positions values list)
  :enable nat-list-set-list)

; The level of position P after the sequences that start at Q or later
; have been resolved, from the level V that it had.
(local
 (defun level-after-x10 (p q lchars paragraph-level v)
   (declare (xargs :measure (nfix (- (len lchars) (nfix q)))
                   :hints (("Goal"
                            :in-theory (enable nfix natp o-p o-finp o<)))))
   (b* ((q (nfix q))
        ((unless (< q (len lchars))) (nfix v))
        ((unless (bidi-sequence-start-p q lchars))
         (level-after-x10 p (+ 1 q) lchars paragraph-level v))
        (positions (bidi-sequence-from q lchars)))
     (level-after-x10 p
                      (+ 1 q)
                      lchars
                      paragraph-level
                      (written p
                               positions
                               (bidi-resolve-sequence-at positions
                                                         lchars
                                                         paragraph-level)
                               v)))))

(defruledl nth-of-bidi-resolve-sequences-from
  (implies (and (natp p)
                (natp q)
                (< p (len levels)))
           (equal (nth p (bidi-resolve-sequences-from q
                                                      lchars
                                                      paragraph-level
                                                      levels))
                  (level-after-x10 p q lchars paragraph-level
                                   (nth p levels))))
  :induct (bidi-resolve-sequences-from q lchars paragraph-level levels)
  :enable (bidi-resolve-sequences-from nfix natp))

;;;;;;;;;;;;;;;;;;;; facts about the positions of a sequence

(local
 (defun positions-in-range-p (lo hi positions)
   (or (endp positions)
       (and (<= lo (nfix (car positions)))
            (< (nfix (car positions)) hi)
            (positions-in-range-p lo hi (cdr positions))))))

(defrulel bidi-sequence-successor-bounds
  (implies (and (bidi-sequence-successor q lchars)
                (natp q))
           (and (< q (bidi-sequence-successor q lchars))
                (< (bidi-sequence-successor q lchars) (len lchars))))
  :rule-classes (:rewrite :linear)
  :enable (bidi-sequence-successor nfix natp)
  :prep-lemmas
  ((defrule bidi-matching-pdi-upper-bound
     (implies (bidi-matching-pdi lchars depth)
              (< (bidi-matching-pdi lchars depth) (len lchars)))
     :rule-classes :linear
     :induct (bidi-matching-pdi lchars depth)
     :enable (bidi-matching-pdi len))))

(defrulel positions-in-range-p-when-lower
  (implies (and (positions-in-range-p lo hi positions)
                (<= lo2 lo))
           (positions-in-range-p lo2 hi positions))
  :induct (len positions)
  :enable len)

(defrulel positions-in-range-p-of-bidi-sequence-from
  (implies (natp q)
           (positions-in-range-p q (len lchars) (bidi-sequence-from q lchars)))
  :induct (bidi-sequence-from q lchars)
  :enable (bidi-sequence-from nfix natp))

(defrulel written-when-positions-in-range-p
  (implies (and (positions-in-range-p lo hi positions)
                (or (< p lo) (<= hi p)))
           (equal (written p positions values v)
                  (nfix v)))
  :induct (written p positions values v))

; The sequences that start after a position do not change its level.
(defrulel level-after-x10-when-after
  (implies (and (natp p)
                (< p (nfix q)))
           (equal (level-after-x10 p q lchars paragraph-level v)
                  (nfix v)))
  :induct (level-after-x10 p q lchars paragraph-level v)
  :enable (nfix natp)
  :hints ('(:use ((:instance written-when-positions-in-range-p
                             (lo (nfix q))
                             (hi (len lchars))
                             (positions (bidi-sequence-from (nfix q) lchars))
                             (values (bidi-resolve-sequence-at
                                      (bidi-sequence-from (nfix q) lchars)
                                      lchars
                                      paragraph-level)))))))

;;;;;;;;;;;;;;;;;;;; the characters at a level where every character
;;;;;;;;;;;;;;;;;;;; is white space or an isolate formatting character

(defruledl nthcdr-of-+-of-1
  (implies (natp a)
           (equal (nthcdr (+ 1 a) l)
                  (cdr (nthcdr a l))))
  :induct (nthcdr a l)
  :enable (nthcdr natp))

; The matching PDI of each isolate initiator has the level of the initiator.
(define bidi-isolates-keep-level-p ((lchars bidi-leveled-char-listp))
  :returns (yes/no booleanp)
  (or (endp lchars)
      (and (b* ((offset? (bidi-matching-pdi (cdr lchars) 0)))
             (or (not (bidi-class-isolate-initiator-p
                       (bidi-leveled-char->original (car lchars))))
                 (not offset?)
                 (equal (bidi-leveled-char->level
                         (bidi-leveled-char-at offset? (cdr lchars)))
                        (bidi-leveled-char->level (car lchars)))))
           (bidi-isolates-keep-level-p (cdr lchars))))
  :hooks nil)

; The matching PDI of each isolate initiator has the level E
; exactly when the initiator has it.
(define bidi-isolates-keep-level-at-p ((e natp)
                                       (lchars bidi-leveled-char-listp))
  :returns (yes/no booleanp)
  (or (endp lchars)
      (and (b* ((offset? (bidi-matching-pdi (cdr lchars) 0)))
             (or (not (bidi-class-isolate-initiator-p
                       (bidi-leveled-char->original (car lchars))))
                 (not offset?)
                 (equal (equal (bidi-leveled-char->level
                                (bidi-leveled-char-at offset? (cdr lchars)))
                               (lnfix e))
                        (equal (bidi-leveled-char->level (car lchars))
                               (lnfix e)))))
           (bidi-isolates-keep-level-at-p e (cdr lchars))))
  :hooks nil)

; Every character at the level E has a trailing class.
(define bidi-level-classes-trailing-p ((e natp)
                                       (lchars bidi-leveled-char-listp))
  :returns (yes/no booleanp)
  (or (endp lchars)
      (and (or (not (equal (bidi-leveled-char->level (car lchars)) (lnfix e)))
               (bidi-trailing-class-p (bidi-leveled-char->class (car lchars))))
           (bidi-level-classes-trailing-p e (cdr lchars))))
  :hooks nil)

; Every character at the level E that is not an isolate initiator
; is followed by a character at the level E or lower, or by nothing.
(define bidi-level-ends-low-p ((e natp) (lchars bidi-leveled-char-listp))
  :returns (yes/no booleanp)
  (or (endp lchars)
      (and (or (not (equal (bidi-leveled-char->level (car lchars)) (lnfix e)))
               (bidi-class-isolate-initiator-p
                (bidi-leveled-char->original (car lchars)))
               (endp (cdr lchars))
               (<= (bidi-leveled-char->level (cadr lchars)) (lnfix e)))
           (bidi-level-ends-low-p e (cdr lchars))))
  :hooks nil)

(defrulel bidi-leveled-char-at-of-cdr
  (implies (natp q)
           (equal (bidi-leveled-char-at q (cdr lchars))
                  (bidi-leveled-char-at (+ 1 q) lchars)))
  :enable (bidi-leveled-char-at natp nfix)
  :expand ((bidi-leveled-char-at (+ 1 q) lchars)
           (bidi-leveled-char-at q nil)))

(defrulel bidi-leveled-char-at-of-0
  (implies (consp lchars)
           (equal (bidi-leveled-char-at 0 lchars)
                  (bidi-leveled-char-fix (car lchars))))
  :enable bidi-leveled-char-at)

(local
 (defun at-induction (q lchars)
   (if (or (zp q) (endp lchars))
       (list q lchars)
     (at-induction (- q 1) (cdr lchars)))))

(defrulel bidi-isolates-keep-level-at-p-when-bidi-isolates-keep-level-p
  (implies (bidi-isolates-keep-level-p lchars)
           (bidi-isolates-keep-level-at-p e lchars))
  :induct (len lchars)
  :enable (len bidi-isolates-keep-level-p bidi-isolates-keep-level-at-p))

(defrulel level-of-matching-pdi-when-bidi-isolates-keep-level-at-p
  (implies (and (bidi-isolates-keep-level-at-p e lchars)
                (natp e)
                (natp q)
                (< q (len lchars))
                (bidi-class-isolate-initiator-p
                 (bidi-leveled-char->original
                  (bidi-leveled-char-at q lchars)))
                (bidi-matching-pdi (nthcdr (+ 1 q) lchars) 0))
           (equal (equal (bidi-leveled-char->level
                          (bidi-leveled-char-at
                           (+ 1 q (bidi-matching-pdi (nthcdr (+ 1 q) lchars)
                                                     0))
                           lchars))
                         e)
                  (equal (bidi-leveled-char->level
                          (bidi-leveled-char-at q lchars))
                         e)))
  :induct (at-induction q lchars)
  :enable (bidi-isolates-keep-level-at-p len nthcdr natp nfix
                                         nthcdr-of-+-of-1)
  :expand ((bidi-leveled-char-at q lchars)
           (bidi-isolates-keep-level-at-p e lchars))
  :disable bidi-leveled-char-at-of-cdr
  :hints ('(:use ((:instance bidi-leveled-char-at-of-cdr
                             (q (+ q (bidi-matching-pdi
                                      (cdr (nthcdr q lchars))
                                      0))))))))

; The successor of a character is at the level E
; exactly when the character is.
(defrulel level-of-bidi-sequence-successor
  (implies (and (bidi-isolates-keep-level-at-p e lchars)
                (natp e)
                (natp q)
                (bidi-sequence-successor q lchars))
           (equal (equal (bidi-leveled-char->level
                          (bidi-leveled-char-at
                           (bidi-sequence-successor q lchars)
                           lchars))
                         e)
                  (equal (bidi-leveled-char->level
                          (bidi-leveled-char-at q lchars))
                         e)))
  :enable (bidi-sequence-successor nfix natp))

(local
 (defun positions-at-level-p (f positions lchars)
   (or (endp positions)
       (and (equal (bidi-leveled-char->level
                    (bidi-leveled-char-at (car positions) lchars))
                   f)
            (positions-at-level-p f (cdr positions) lchars)))))

(local
 (defun positions-off-level-p (f positions lchars)
   (or (endp positions)
       (and (not (equal (bidi-leveled-char->level
                         (bidi-leveled-char-at (car positions) lchars))
                        f))
            (positions-off-level-p f (cdr positions) lchars)))))

(defrulel positions-at-level-p-of-bidi-sequence-from
  (implies (and (bidi-isolates-keep-level-at-p e lchars)
                (natp e)
                (natp q)
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at q lchars))
                       e))
           (positions-at-level-p e (bidi-sequence-from q lchars) lchars))
  :induct (bidi-sequence-from q lchars)
  :enable (bidi-sequence-from nfix natp))

(defrulel positions-off-level-p-of-bidi-sequence-from
  (implies (and (bidi-isolates-keep-level-at-p e lchars)
                (natp e)
                (natp q)
                (not (equal (bidi-leveled-char->level
                             (bidi-leveled-char-at q lchars))
                            e)))
           (positions-off-level-p e (bidi-sequence-from q lchars) lchars))
  :induct (bidi-sequence-from q lchars)
  :enable (bidi-sequence-from nfix natp))

(defrulel written-when-positions-off-level
  (implies (and (positions-off-level-p e positions lchars)
                (natp p)
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at p lchars))
                       e))
           (equal (written p positions values v)
                  (nfix v)))
  :induct (written p positions values v))

(local
 (defun written-repeat-induction (p positions n v e)
   (if (or (endp positions)
           (zp n))
       (list p v e)
     (written-repeat-induction p
                               (cdr positions)
                               (- n 1)
                               (if (equal (nfix (car positions)) p) e v)
                               e))))

(defrulel written-of-repeat
  (implies (and (equal (nfix v) e)
                (natp e))
           (equal (written p positions (repeat n e) v)
                  e))
  :induct (written-repeat-induction p positions n v e)
  :enable repeat
  :expand ((repeat n e)
           (repeat n (nfix v))))

(defrulel class-at-level-when-bidi-level-classes-trailing-p
  (implies (and (bidi-level-classes-trailing-p e lchars)
                (natp e)
                (natp q)
                (< q (len lchars))
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at q lchars))
                       e))
           (bidi-trailing-class-p
            (bidi-leveled-char->class (bidi-leveled-char-at q lchars))))
  :induct (at-induction q lchars)
  :enable (bidi-level-classes-trailing-p len natp nfix)
  :expand ((bidi-leveled-char-at q lchars)))

(defrulel bidi-trailing-classes-p-of-classes-at-level
  (implies (and (positions-at-level-p e positions lchars)
                (positions-in-range-p 0 (len lchars) positions)
                (nat-listp positions)
                (bidi-level-classes-trailing-p e lchars)
                (natp e))
           (bidi-trailing-classes-p
            (bidi-leveled-char-list-classes
             (bidi-leveled-chars-at positions lchars))))
  :induct (len positions)
  :enable (len bidi-leveled-chars-at bidi-leveled-char-list-classes
               bidi-trailing-classes-p))

(defrulel level-after-when-bidi-level-ends-low-p
  (implies (and (bidi-level-ends-low-p e lchars)
                (natp e)
                (natp q)
                (< q (len lchars))
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at q lchars))
                       e)
                (not (bidi-class-isolate-initiator-p
                      (bidi-leveled-char->original
                       (bidi-leveled-char-at q lchars))))
                (<= (nfix paragraph-level) e))
           (<= (bidi-level-at (+ 1 q) lchars paragraph-level) e))
  :rule-classes (:rewrite :linear)
  :induct (at-induction q lchars)
  :enable (bidi-level-ends-low-p bidi-level-at len natp nfix)
  :disable bidi-leveled-char-at-of-cdr
  :expand ((bidi-leveled-char-at q lchars)
           (bidi-leveled-char-at 1 lchars)
           (bidi-leveled-char-at (+ 1 q) lchars)))

(defrulel last-of-positions-at-level
  (implies (and (positions-at-level-p e positions lchars)
                (positions-in-range-p 0 hi positions)
                (nat-listp positions)
                (consp positions))
           (and (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at (nat-list-last positions)
                                              lchars))
                       e)
                (< (nat-list-last positions) hi)))
  :induct (len positions)
  :enable (len nat-list-last nfix))

(defrulel bidi-resolve-sequence-at-when-all-trailing
  (implies (and (positions-at-level-p e positions lchars)
                (positions-in-range-p 0 (len lchars) positions)
                (nat-listp positions)
                (bidi-level-classes-trailing-p e lchars)
                (bidi-level-ends-low-p e lchars)
                (<= (nfix paragraph-level) e)
                (natp e))
           (equal (bidi-resolve-sequence-at positions lchars paragraph-level)
                  (repeat (len positions) e)))
  :enable (bidi-resolve-sequence-at max nfix natp)
  :use ((:instance nthcdr-of-bidi-resolve-sequence-of-append-of-trailing
                   (x nil)
                   (y (bidi-leveled-char-list-classes
                       (bidi-leveled-chars-at positions lchars)))
                   (roles (bidi-leveled-char-list-brackets
                           (bidi-leveled-chars-at positions lchars)))
                   (sos (bidi-level-direction
                         (max e
                              (if (equal (car positions) 0)
                                  (nfix paragraph-level)
                                (bidi-level-at (- (car positions) 1)
                                               lchars
                                               paragraph-level)))))
                   (eos (bidi-level-direction e))
                   (level e))
        (:instance last-of-positions-at-level (hi (len lchars)))
        (:instance level-after-when-bidi-level-ends-low-p
                   (q (nat-list-last positions))))
  :disable (last-of-positions-at-level
            level-after-when-bidi-level-ends-low-p))

(defrulel positions-in-range-p-of-bidi-sequence-from-and-0
  (implies (natp q)
           (positions-in-range-p 0 (len lchars) (bidi-sequence-from q lchars)))
  :use positions-in-range-p-of-bidi-sequence-from
  :disable positions-in-range-p-of-bidi-sequence-from)

; What a sequence that starts at Q writes at a position P at the level E,
; when the level E is all trailing classes: the level E, or nothing.
(defruledl written-by-a-sequence-when-level-is-trailing
  (implies (and (bidi-isolates-keep-level-at-p e lchars)
                (bidi-level-classes-trailing-p e lchars)
                (bidi-level-ends-low-p e lchars)
                (<= (nfix paragraph-level) e)
                (natp e)
                (natp p)
                (natp q)
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at p lchars))
                       e)
                (equal (nfix v) e))
           (equal (written p
                           (bidi-sequence-from q lchars)
                           (bidi-resolve-sequence-at
                            (bidi-sequence-from q lchars)
                            lchars
                            paragraph-level)
                           v)
                  e))
  :cases ((equal (bidi-leveled-char->level (bidi-leveled-char-at q lchars))
                 e))
  :use (positions-at-level-p-of-bidi-sequence-from
        positions-off-level-p-of-bidi-sequence-from)
  :disable (positions-at-level-p-of-bidi-sequence-from
            positions-off-level-p-of-bidi-sequence-from))

(defrulel level-after-x10-when-level-is-trailing
  (implies (and (bidi-isolates-keep-level-at-p e lchars)
                (bidi-level-classes-trailing-p e lchars)
                (bidi-level-ends-low-p e lchars)
                (<= (nfix paragraph-level) e)
                (natp e)
                (natp p)
                (natp q)
                (< p (len lchars))
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at p lchars))
                       e)
                (equal (nfix v) e))
           (equal (level-after-x10 p q lchars paragraph-level v)
                  e))
  :induct (level-after-x10 p q lchars paragraph-level v)
  :enable (written-by-a-sequence-when-level-is-trailing natp))

(defrulel nth-of-bidi-leveled-char-list-levels
  (implies (and (natp p)
                (< p (len lchars)))
           (equal (nth p (bidi-leveled-char-list-levels lchars))
                  (bidi-leveled-char->level (bidi-leveled-char-at p lchars))))
  :induct (at-induction p lchars)
  :enable (bidi-leveled-char-list-levels len nth natp nfix)
  :disable bidi-leveled-char-at-of-cdr
  :expand ((bidi-leveled-char-at p lchars)))

; The first theorem of this book.
(defruled nth-of-bidi-resolve-sequences-from-at-trailing-level
  (implies (and (bidi-isolates-keep-level-at-p e lchars)
                (bidi-level-classes-trailing-p e lchars)
                (bidi-level-ends-low-p e lchars)
                (<= (nfix paragraph-level) e)
                (natp e)
                (natp p)
                (< p (len lchars))
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at p lchars))
                       e))
           (equal (nth p (bidi-resolve-sequences-from
                          0
                          lchars
                          paragraph-level
                          (bidi-leveled-char-list-levels lchars)))
                  e))
  :enable nth-of-bidi-resolve-sequences-from)

;;;;;;;;;;;;;;;;;;;; a range of characters whose isolates are matched in it

(local (in-theory (disable bidi-leveled-char-at-of-cdr
                           bidi-leveled-char-at-of-0)))

; Every PDI of the list ends an isolate that starts in the list,
; and every isolate initiator of the list has its PDI in the list,
; DEPTH being the number of isolates that are open before the list.
(define bidi-isolates-matched-p ((lchars bidi-leveled-char-listp)
                                 (depth natp))
  :returns (yes/no booleanp)
  (b* (((when (endp lchars)) (equal (lnfix depth) 0))
       (original (bidi-leveled-char->original (car lchars))))
    (cond ((bidi-class-isolate-initiator-p original)
           (bidi-isolates-matched-p (cdr lchars) (+ 1 (lnfix depth))))
          ((equal (bidi-class-kind original) :pop-directional-isolate)
           (and (< 0 (lnfix depth))
                (bidi-isolates-matched-p (cdr lchars) (- (lnfix depth) 1))))
          (t (bidi-isolates-matched-p (cdr lchars) depth))))
  :hooks nil)

; The characters with their levels raised by D.
(define bidi-leveled-chars-raise ((lchars bidi-leveled-char-listp)
                                  (d natp))
  :returns (new-lchars bidi-leveled-char-listp)
  (if (endp lchars)
      nil
    (cons (change-bidi-leveled-char
           (car lchars)
           :level (+ (lnfix d) (bidi-leveled-char->level (car lchars))))
          (bidi-leveled-chars-raise (cdr lchars) d)))
  :hooks nil)

; Every character has the level E or a higher one.
(define bidi-leveled-chars-at-least-p ((e natp)
                                       (lchars bidi-leveled-char-listp))
  :returns (yes/no booleanp)
  (or (endp lchars)
      (and (<= (lnfix e) (bidi-leveled-char->level (car lchars)))
           (bidi-leveled-chars-at-least-p e (cdr lchars))))
  :hooks nil)

(local (in-theory (enable bidi-isolates-matched-p
                          bidi-leveled-chars-raise
                          bidi-leveled-chars-at-least-p)))

(defrulel not-pdi-when-bidi-class-isolate-initiator-p
  (implies (bidi-class-isolate-initiator-p class)
           (not (equal (bidi-class-kind class) :pop-directional-isolate)))
  :rule-classes (:rewrite :forward-chaining)
  :enable bidi-class-isolate-initiator-p)

;;;;;;;;;; lists

(local
 (defun closed-at-induction (q lchars)
   (if (or (zp q) (endp lchars))
       (list q lchars)
     (closed-at-induction (- q 1) (cdr lchars)))))

(defruled len-of-bidi-leveled-chars-raise
  (equal (len (bidi-leveled-chars-raise m d))
         (len m))
  :induct (len m)
  :enable len)

(local (in-theory (enable len-of-bidi-leveled-chars-raise)))

(defruled bidi-leveled-char-at-of-append-low
  (implies (< (nfix q) (len x))
           (equal (bidi-leveled-char-at q (append x w))
                  (bidi-leveled-char-at q x)))
  :induct (closed-at-induction q x)
  :enable (bidi-leveled-char-at append len nfix zp))

(local (in-theory (enable bidi-leveled-char-at-of-append-low)))

(defruled bidi-leveled-char-at-of-append-high
  (implies (and (natp q)
                (<= (len x) q))
           (equal (bidi-leveled-char-at q (append x w))
                  (bidi-leveled-char-at (- q (len x)) w)))
  :induct (closed-at-induction q x)
  :enable (bidi-leveled-char-at append len nfix zp))

(local (in-theory (enable bidi-leveled-char-at-of-append-high)))

(defruled bidi-leveled-char-at-of-bidi-leveled-chars-raise
  (implies (and (natp q)
                (< q (len m)))
           (and (equal (bidi-leveled-char->original
                        (bidi-leveled-char-at q
                                              (bidi-leveled-chars-raise m d)))
                       (bidi-leveled-char->original
                        (bidi-leveled-char-at q m)))
                (equal (bidi-leveled-char->class
                        (bidi-leveled-char-at q
                                              (bidi-leveled-chars-raise m d)))
                       (bidi-leveled-char->class
                        (bidi-leveled-char-at q m)))
                (equal (bidi-leveled-char->bracket
                        (bidi-leveled-char-at q
                                              (bidi-leveled-chars-raise m d)))
                       (bidi-leveled-char->bracket
                        (bidi-leveled-char-at q m)))
                (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at q
                                              (bidi-leveled-chars-raise m d)))
                       (+ (nfix d)
                          (bidi-leveled-char->level
                           (bidi-leveled-char-at q m))))))
  :induct (closed-at-induction q m)
  :enable (bidi-leveled-char-at len nfix zp))

(local (in-theory (enable bidi-leveled-char-at-of-bidi-leveled-chars-raise)))

(defrulel nthcdr-of-append-high
  (implies (and (natp q)
                (<= (len x) q))
           (equal (nthcdr q (append x w))
                  (nthcdr (- q (len x)) w)))
  :induct (closed-at-induction q x)
  :enable (nthcdr append len zp))

(defrulel nthcdr-of-append-low
  (implies (and (natp q)
                (<= q (len x)))
           (equal (nthcdr q (append x w))
                  (append (nthcdr q x) w)))
  :induct (closed-at-induction q x)
  :enable (nthcdr append len zp))

(defrulel nthcdr-of-bidi-leveled-chars-raise
  (equal (nthcdr q (bidi-leveled-chars-raise m d))
         (bidi-leveled-chars-raise (nthcdr q m) d))
  :induct (closed-at-induction q m)
  :enable (nthcdr zp))

(defruled level-lower-bound-when-bidi-leveled-chars-at-least-p
  (implies (and (bidi-leveled-chars-at-least-p p m)
                (natp p)
                (< (nfix q) (len m)))
           (<= p (bidi-leveled-char->level (bidi-leveled-char-at q m))))
  :rule-classes (:rewrite :linear)
  :induct (closed-at-induction q m)
  :enable (bidi-leveled-char-at len nfix zp))

(local
 (in-theory (enable level-lower-bound-when-bidi-leveled-chars-at-least-p)))

;;;;;;;;;; matching PDIs

(defruled bidi-matching-pdi-of-bidi-leveled-chars-raise
  (equal (bidi-matching-pdi (bidi-leveled-chars-raise m d) depth)
         (bidi-matching-pdi m depth))
  :induct (bidi-matching-pdi m depth)
  :enable bidi-matching-pdi)

(local (in-theory (enable bidi-matching-pdi-of-bidi-leveled-chars-raise)))

(defruled bidi-isolates-matched-p-of-bidi-leveled-chars-raise
  (equal (bidi-isolates-matched-p (bidi-leveled-chars-raise m d) k)
         (bidi-isolates-matched-p m k))
  :induct (bidi-isolates-matched-p m k))

(local (in-theory (enable bidi-isolates-matched-p-of-bidi-leveled-chars-raise)))

(defruled bidi-matching-pdi-of-append-when-found
  (implies (bidi-matching-pdi s depth)
           (equal (bidi-matching-pdi (append s w) depth)
                  (bidi-matching-pdi s depth)))
  :induct (bidi-matching-pdi s depth)
  :enable (bidi-matching-pdi append))

(local (in-theory (enable bidi-matching-pdi-of-append-when-found)))

; A list that closes more isolates than DEPTH has the PDI
; that closes the one at that depth.
(defruled bidi-matching-pdi-when-bidi-isolates-matched-p
  (implies (and (bidi-isolates-matched-p s k)
                (natp k)
                (natp depth)
                (< depth k))
           (bidi-matching-pdi s depth))
  :induct (two-depths s depth k)
  :enable (bidi-matching-pdi nfix)
  :prep-lemmas
  ((defun two-depths (s depth k)
     (b* (((when (endp s)) (list depth k))
          (original (bidi-leveled-char->original (car s))))
       (cond ((bidi-class-isolate-initiator-p original)
              (two-depths (cdr s) (+ 1 depth) (+ 1 k)))
             ((equal (bidi-class-kind original) :pop-directional-isolate)
              (two-depths (cdr s) (- depth 1) (- k 1)))
             (t (two-depths (cdr s) depth k)))))))

(local (in-theory (enable bidi-matching-pdi-when-bidi-isolates-matched-p)))

; A list whose isolates are matched is passed over.
(defruledl bidi-matching-pdi-of-append-when-matched-lemma
  (implies (and (bidi-isolates-matched-p s k)
                (natp k)
                (natp c))
           (equal (bidi-matching-pdi (append s w) (+ c k))
                  (and (bidi-matching-pdi w c)
                       (+ (len s) (bidi-matching-pdi w c)))))
  :induct (bidi-isolates-matched-p s k)
  :enable (bidi-matching-pdi append len nfix))

(defruled bidi-matching-pdi-of-append-when-matched
  (implies (and (bidi-isolates-matched-p s 0)
                (natp c))
           (equal (bidi-matching-pdi (append s w) c)
                  (and (bidi-matching-pdi w c)
                       (+ (len s) (bidi-matching-pdi w c)))))
  :use (:instance bidi-matching-pdi-of-append-when-matched-lemma (k 0))
  :disable bidi-isolates-matched-p)

(local (in-theory (enable bidi-matching-pdi-of-append-when-matched)))

(defrulel bidi-matching-pdi-after-initiator-lemma
  (implies (and (bidi-isolates-matched-p s k)
                (natp k)
                (natp j)
                (< j (len s))
                (bidi-class-isolate-initiator-p
                 (bidi-leveled-char->original (bidi-leveled-char-at j s))))
           (bidi-matching-pdi (nthcdr (+ 1 j) s) 0))
  :induct (after-induction j s k)
  :enable (bidi-leveled-char-at len nthcdr nfix zp)
  :prep-lemmas
  ((defun after-induction (j s k)
     (b* (((when (or (zp j) (endp s))) (list j s k))
          (original (bidi-leveled-char->original (car s))))
       (cond ((bidi-class-isolate-initiator-p original)
              (after-induction (- j 1) (cdr s) (+ 1 k)))
             ((equal (bidi-class-kind original) :pop-directional-isolate)
              (after-induction (- j 1) (cdr s) (- k 1)))
             (t (after-induction (- j 1) (cdr s) k)))))))

;;;;;;;;;; open isolates

(defrulel bidi-open-isolates-of-bidi-leveled-chars-raise
  (implies (and (natp j)
                (natp c))
           (equal (bidi-open-isolates (bidi-leveled-chars-raise m d) j c)
                  (bidi-open-isolates m j c)))
  :induct (bidi-open-isolates m j c)
  :enable bidi-open-isolates)

(defrulel bidi-open-isolates-of-append-high
  (implies (and (natp q)
                (natp c)
                (<= (len x) q))
           (equal (bidi-open-isolates (append x w) q c)
                  (bidi-open-isolates w
                                      (- q (len x))
                                      (bidi-open-isolates x (len x) c))))
  :induct (bidi-open-isolates x q c)
  :enable (bidi-open-isolates append len nfix))

(defrulel bidi-open-isolates-of-append-low
  (implies (and (natp q)
                (natp c)
                (<= q (len x)))
           (equal (bidi-open-isolates (append x w) q c)
                  (bidi-open-isolates x q c)))
  :induct (bidi-open-isolates x q c)
  :enable (bidi-open-isolates append len nfix))

; In a list whose isolates are matched, some isolate is open at each PDI.
(defrulel bidi-open-isolates-at-pdi
  (implies (and (bidi-isolates-matched-p s k)
                (natp k)
                (natp c)
                (<= k c)
                (natp j)
                (< j (len s))
                (equal (bidi-class-kind
                        (bidi-leveled-char->original
                         (bidi-leveled-char-at j s)))
                       :pop-directional-isolate))
           (< 0 (bidi-open-isolates s j c)))
  :rule-classes (:rewrite :linear)
  :induct (open-induction s j c k)
  :enable (bidi-open-isolates bidi-leveled-char-at len nfix)
  :prep-lemmas
  ((defun open-induction (s j c k)
     (b* (((when (or (zp j) (endp s))) (list j c k))
          (original (bidi-leveled-char->original (car s))))
       (cond ((bidi-class-isolate-initiator-p original)
              (open-induction (cdr s) (- j 1) (+ 1 c) (+ 1 k)))
             ((equal (bidi-class-kind original) :pop-directional-isolate)
              (open-induction (cdr s) (- j 1) (- c 1) (- k 1)))
             (t (open-induction (cdr s) (- j 1) c k)))))))

;;;;;;;;;; the sequences of the range

(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(defrulel bidi-level-direction-of-+-of-even-local
  (implies (and (natp d)
                (evenp d)
                (natp level))
           (equal (bidi-level-direction (+ d level))
                  (bidi-level-direction level)))
  :enable (bidi-level-direction nfix natp))

; The text X, the range M with its levels raised by D, and the text Y.
; The levels of M are P or higher, and the characters next to the range
; have levels lower than P + D.
(local
 (defun closed-range-p (x m y d p)
   (and (bidi-leveled-char-listp x)
        (bidi-leveled-char-listp m)
        (bidi-leveled-char-listp y)
        (consp x)
        (consp y)
        (natp d)
        (evenp d)
        (natp p)
        (bidi-isolates-matched-p m 0)
        (bidi-leveled-chars-at-least-p p m)
        (< (bidi-leveled-char->level
            (bidi-leveled-char-at (- (len x) 1) x))
           (+ p d))
        (< (bidi-leveled-char->level (bidi-leveled-char-at 0 y))
           (+ p d)))))

(defrulel closed-range-p-forward
  (implies (closed-range-p x m y d p)
           (and (bidi-leveled-char-listp x)
                (bidi-leveled-char-listp m)
                (bidi-leveled-char-listp y)
                (consp x)
                (consp y)
                (natp d)
                (evenp d)
                (natp p)
                (bidi-isolates-matched-p m 0)
                (bidi-leveled-chars-at-least-p p m)))
  :rule-classes :forward-chaining)

(defruledl bidi-sequence-successor-in-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp q)
                (<= (len x) q)
                (< q (+ (len x) (len m))))
           (equal (bidi-sequence-successor
                   q
                   (append x (bidi-leveled-chars-raise m d) y))
                  (and (bidi-sequence-successor (- q (len x)) m)
                       (+ (len x)
                          (bidi-sequence-successor (- q (len x)) m)))))
  :enable (bidi-sequence-successor nfix)
  :disable (bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p)
  :cases ((< (+ 1 q) (+ (len x) (len m))))
  :use (:instance bidi-matching-pdi-after-initiator-lemma
                  (s m)
                  (k 0)
                  (j (- q (len x)))))

(defruledl bidi-sequence-from-in-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp j)
                (< j (len m)))
           (equal (bidi-sequence-from
                   (+ j (len x))
                   (append x (bidi-leveled-chars-raise m d) y))
                  (nat-list-add (bidi-sequence-from j m) (len x))))
  :induct (bidi-sequence-from j m)
  :enable (bidi-sequence-from
           bidi-sequence-successor-in-closed-range
           nat-list-add
           nfix)
  :disable (closed-range-p
            bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p)
  :expand ((bidi-sequence-from
            (+ j (len x))
            (append x (bidi-leveled-chars-raise m d) y))))

(defrulel bidi-open-isolates-of-0
  (equal (bidi-open-isolates lchars 0 c)
         (nfix c))
  :enable bidi-open-isolates)

(defruledl bidi-sequence-start-p-in-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp q)
                (<= (len x) q)
                (< q (+ (len x) (len m))))
           (equal (bidi-sequence-start-p
                   q
                   (append x (bidi-leveled-chars-raise m d) y))
                  (bidi-sequence-start-p (- q (len x)) m)))
  :enable (bidi-sequence-start-p nfix)
  :disable (bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p
            bidi-open-isolates-at-pdi)
  :cases ((equal q (len x)))
  :use ((:instance bidi-open-isolates-at-pdi
                   (s m)
                   (k 0)
                   (c 0)
                   (j (- q (len x))))
        (:instance bidi-open-isolates-at-pdi
                   (s m)
                   (k 0)
                   (c (bidi-open-isolates x (len x) 0))
                   (j (- q (len x))))))

;;;;;;;;;; the resolution of a sequence of the range

(defrulel consp-of-bidi-sequence-from
  (implies (and (natp j)
                (< j (len m)))
           (and (consp (bidi-sequence-from j m))
                (equal (car (bidi-sequence-from j m)) j)))
  :enable (bidi-sequence-from nfix)
  :expand ((bidi-sequence-from j m)))

(defrulel consp-of-nat-list-add
  (and (equal (consp (nat-list-add ps a))
              (consp ps))
       (iff (nat-list-add ps a)
            (consp ps)))
  :expand ((nat-list-add ps a)))

(defrulel nat-list-last-of-nat-list-add
  (implies (consp ps)
           (equal (nat-list-last (nat-list-add ps a))
                  (+ (nat-list-last ps) (nfix a))))
  :induct (len ps)
  :enable (len nat-list-last nat-list-add))

(defrulel car-of-nat-list-add
  (implies (consp ps)
           (equal (car (nat-list-add ps a))
                  (+ (nfix (car ps)) (nfix a))))
  :enable nat-list-add)

(defrulel nat-list-last-of-bidi-sequence-from-bounds
  (implies (and (natp j)
                (< j (len m)))
           (and (<= j (nat-list-last (bidi-sequence-from j m)))
                (< (nat-list-last (bidi-sequence-from j m)) (len m))))
  :rule-classes (:rewrite :linear)
  :induct (bidi-sequence-from j m)
  :enable (bidi-sequence-from nat-list-last nfix))

; The last character of a sequence has no successor.
(defrulel bidi-sequence-successor-of-nat-list-last
  (implies (and (natp j)
                (< j (len m)))
           (not (bidi-sequence-successor
                 (nat-list-last (bidi-sequence-from j m))
                 m)))
  :induct (bidi-sequence-from j m)
  :enable (bidi-sequence-from nat-list-last nfix))

; In a list whose isolates are matched,
; an isolate initiator has a successor.
(defrulel bidi-sequence-successor-of-initiator
  (implies (and (bidi-isolates-matched-p m 0)
                (bidi-leveled-char-listp m)
                (natp l)
                (< l (len m))
                (bidi-class-isolate-initiator-p
                 (bidi-leveled-char->original (bidi-leveled-char-at l m))))
           (bidi-sequence-successor l m))
  :enable (bidi-sequence-successor nfix)
  :disable (bidi-isolates-matched-p
            bidi-matching-pdi-after-initiator-lemma)
  :use (:instance bidi-matching-pdi-after-initiator-lemma
                  (s m)
                  (k 0)
                  (j l)))

(defrulel last-of-bidi-sequence-from-is-not-initiator
  (implies (and (bidi-isolates-matched-p m 0)
                (bidi-leveled-char-listp m)
                (natp j)
                (< j (len m)))
           (not (bidi-class-isolate-initiator-p
                 (bidi-leveled-char->original
                  (bidi-leveled-char-at
                   (nat-list-last (bidi-sequence-from j m))
                   m)))))
  :disable (bidi-isolates-matched-p
            bidi-sequence-successor-of-initiator
            bidi-sequence-successor-of-nat-list-last)
  :use ((:instance bidi-sequence-successor-of-initiator
                   (l (nat-list-last (bidi-sequence-from j m))))
        bidi-sequence-successor-of-nat-list-last))

; The classes and the brackets of the characters at positions of the range.
(defrulel bidi-leveled-chars-at-in-closed-range
  (implies (and (positions-in-range-p lo (len m) ps)
                (nat-listp ps)
                (natp lo))
           (and (equal (bidi-leveled-char-list-classes
                        (bidi-leveled-chars-at
                         (nat-list-add ps (len x))
                         (append x (bidi-leveled-chars-raise m d) y)))
                       (bidi-leveled-char-list-classes
                        (bidi-leveled-chars-at ps m)))
                (equal (bidi-leveled-char-list-brackets
                        (bidi-leveled-chars-at
                         (nat-list-add ps (len x))
                         (append x (bidi-leveled-chars-raise m d) y)))
                       (bidi-leveled-char-list-brackets
                        (bidi-leveled-chars-at ps m)))))
  :induct (len ps)
  :enable (len
           nat-list-add
           bidi-leveled-chars-at
           bidi-leveled-char-list-classes
           bidi-leveled-char-list-brackets
           nat-listp
           nfix)
  :disable (bidi-leveled-chars-raise))

(defruledl bidi-resolve-sequence-at-in-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp j)
                (< j (len m)))
           (equal (bidi-resolve-sequence-at
                   (nat-list-add (bidi-sequence-from j m) (len x))
                   (append x (bidi-leveled-chars-raise m d) y)
                   paragraph-level)
                  (nat-list-add
                   (bidi-resolve-sequence-at (bidi-sequence-from j m) m p)
                   d)))
  :enable (bidi-resolve-sequence-at
           bidi-level-at
           max
           nfix
           bidi-resolve-sequence-of-+-of-even)
  :disable (bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p
            bidi-leveled-chars-at-in-closed-range
            last-of-bidi-sequence-from-is-not-initiator)
  :cases ((equal j 0))
  :use ((:instance bidi-leveled-chars-at-in-closed-range
                   (lo j)
                   (ps (bidi-sequence-from j m)))
        last-of-bidi-sequence-from-is-not-initiator
        (:instance level-lower-bound-when-bidi-leveled-chars-at-least-p
                   (q (nat-list-last (bidi-sequence-from j m))))
        (:instance level-lower-bound-when-bidi-leveled-chars-at-least-p
                   (q j))))

;;;;;;;;;; the levels of the range after rule X10

(defrulel written-of-nat-list-add
  (implies (and (natp j)
                (natp v)
                (natp a)
                (natp d)
                (nat-listp ps)
                (nat-listp vals))
           (equal (written (+ j a)
                           (nat-list-add ps a)
                           (nat-list-add vals d)
                           (+ d v))
                  (+ d (written j ps vals v))))
  :induct (written j ps vals v)
  :enable (nat-list-add nat-listp nfix))

; The sequences that start outside the range do not write in it.

(local
 (defun positions-outside-p (lo hi positions)
   (or (endp positions)
       (and (or (< (nfix (car positions)) lo)
                (<= hi (nfix (car positions))))
            (positions-outside-p lo hi (cdr positions))))))

(defrulel written-when-positions-outside-p
  (implies (and (positions-outside-p lo hi positions)
                (<= lo p)
                (< p hi))
           (equal (written p positions values v)
                  (nfix v)))
  :induct (written p positions values v))

(defrulel bidi-matching-pdi-avoids-matched
  (implies (and (bidi-isolates-matched-p s 0)
                (natp depth)
                (bidi-matching-pdi (append x2 s w) depth))
           (or (< (bidi-matching-pdi (append x2 s w) depth) (len x2))
               (<= (+ (len x2) (len s))
                   (bidi-matching-pdi (append x2 s w) depth))))
  :rule-classes nil
  :induct (bidi-matching-pdi x2 depth)
  :enable (bidi-matching-pdi append len nfix)
  :disable bidi-isolates-matched-p)

(defrulel bidi-sequence-successor-before-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp q)
                (< q (len x))
                (bidi-sequence-successor
                 q
                 (append x (bidi-leveled-chars-raise m d) y)))
           (or (< (bidi-sequence-successor
                   q
                   (append x (bidi-leveled-chars-raise m d) y))
                  (len x))
               (<= (+ (len x) (len m))
                   (bidi-sequence-successor
                    q
                    (append x (bidi-leveled-chars-raise m d) y)))))
  :rule-classes nil
  :enable (bidi-sequence-successor nfix)
  :disable (bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p)
  :cases ((< (+ 1 q) (len x)))
  :use ((:instance bidi-matching-pdi-avoids-matched
                   (x2 (nthcdr (+ 1 q) x))
                   (s (bidi-leveled-chars-raise m d))
                   (w y)
                   (depth 0))
        (:instance level-lower-bound-when-bidi-leveled-chars-at-least-p
                   (q 0))))

(local
 (defun outside-induction (q lchars)
   (declare (xargs :measure (nfix (- (len lchars) (nfix q)))
                   :hints (("Goal"
                            :in-theory (enable nfix natp o-p o-finp o<)))))
   (b* ((q (nfix q))
        ((unless (< q (len lchars))) nil)
        (next? (bidi-sequence-successor q lchars))
        ((unless (and next? (< q next?))) nil))
     (outside-induction next? lchars))))

(defrulel positions-outside-p-of-bidi-sequence-from
  (implies (and (closed-range-p x m y d p)
                (natp q)
                (or (< q (len x))
                    (<= (+ (len x) (len m)) q)))
           (positions-outside-p
            (len x)
            (+ (len x) (len m))
            (bidi-sequence-from
             q
             (append x (bidi-leveled-chars-raise m d) y))))
  :induct (outside-induction
           q
           (append x (bidi-leveled-chars-raise m d) y))
  :enable (bidi-sequence-from nfix)
  :disable (closed-range-p
            bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p)
  :hints ('(:use bidi-sequence-successor-before-closed-range)))

(defrulel written-of-bidi-sequence-from-outside-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp q)
                (or (< q (len x))
                    (<= (+ (len x) (len m)) q))
                (natp j)
                (< j (len m)))
           (equal (written (+ j (len x))
                           (bidi-sequence-from
                            q
                            (append x (bidi-leveled-chars-raise m d) y))
                           values
                           v)
                  (nfix v)))
  :disable (closed-range-p
            bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p
            written-when-positions-outside-p
            positions-outside-p-of-bidi-sequence-from)
  :use (positions-outside-p-of-bidi-sequence-from
        (:instance written-when-positions-outside-p
                   (lo (len x))
                   (hi (+ (len x) (len m)))
                   (p (+ j (len x)))
                   (positions (bidi-sequence-from
                               q
                               (append x
                                       (bidi-leveled-chars-raise m d)
                                       y))))))

; The sequences that start in the range.
(defruledl level-after-x10-in-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp j)
                (< j (len m))
                (natp k)
                (<= k (len m))
                (natp v))
           (equal (level-after-x10
                   (+ j (len x))
                   (+ k (len x))
                   (append x (bidi-leveled-chars-raise m d) y)
                   paragraph-level
                   (+ d v))
                  (+ d (level-after-x10 j k m p v))))
  :induct (level-after-x10 j k m p v)
  :enable (bidi-sequence-start-p-in-closed-range
           bidi-sequence-from-in-closed-range
           bidi-resolve-sequence-at-in-closed-range)
  :disable (closed-range-p
            bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p)
  :expand ((level-after-x10
            (+ j (len x))
            (+ k (len x))
            (append x (bidi-leveled-chars-raise m d) y)
            paragraph-level
            (+ d v))))

; The sequences that start before the range.

(local
 (defun before-induction (q a)
   (declare (xargs :measure (nfix (- (nfix a) (nfix q)))
                   :hints (("Goal"
                            :in-theory (enable nfix natp o-p o-finp o<)))))
   (if (or (not (natp q))
           (not (natp a))
           (<= a q))
       nil
     (before-induction (+ 1 q) a))))

(defruledl level-after-x10-before-closed-range
  (implies (and (closed-range-p x m y d p)
                (natp j)
                (< j (len m))
                (natp q)
                (<= q (len x))
                (natp v))
           (equal (level-after-x10
                   (+ j (len x))
                   q
                   (append x (bidi-leveled-chars-raise m d) y)
                   paragraph-level
                   v)
                  (level-after-x10
                   (+ j (len x))
                   (len x)
                   (append x (bidi-leveled-chars-raise m d) y)
                   paragraph-level
                   v)))
  :induct (before-induction q (len x))
  :disable (closed-range-p
            bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p)
  :expand ((level-after-x10
            (+ j (len x))
            q
            (append x (bidi-leveled-chars-raise m d) y)
            paragraph-level
            v)))

; The second theorem of this book.
(defruled nth-of-bidi-resolve-sequences-from-in-closed-range
  (implies (and (bidi-leveled-char-listp x)
                (bidi-leveled-char-listp m)
                (bidi-leveled-char-listp y)
                (consp x)
                (consp y)
                (natp d)
                (evenp d)
                (natp p)
                (bidi-isolates-matched-p m 0)
                (bidi-leveled-chars-at-least-p p m)
                (< (bidi-leveled-char->level
                    (bidi-leveled-char-at (- (len x) 1) x))
                   (+ p d))
                (< (bidi-leveled-char->level (bidi-leveled-char-at 0 y))
                   (+ p d))
                (natp j)
                (< j (len m)))
           (equal (nth (+ j (len x))
                       (bidi-resolve-sequences-from
                        0
                        (append x (bidi-leveled-chars-raise m d) y)
                        paragraph-level
                        (bidi-leveled-char-list-levels
                         (append x (bidi-leveled-chars-raise m d) y))))
                  (+ d
                     (nth j
                          (bidi-resolve-sequences-from
                           0
                           m
                           p
                           (bidi-leveled-char-list-levels m))))))
  :enable (nth-of-bidi-resolve-sequences-from)
  :disable (bidi-isolates-matched-p
            bidi-leveled-chars-raise
            bidi-leveled-chars-at-least-p)
  :use ((:instance level-after-x10-before-closed-range
                   (q 0)
                   (v (+ d
                         (bidi-leveled-char->level
                          (bidi-leveled-char-at j m)))))
        (:instance level-after-x10-in-closed-range
                   (k 0)
                   (v (bidi-leveled-char->level
                       (bidi-leveled-char-at j m))))))

;;;;;;;;;;;;;;;;;;;; characters of trailing classes at the end, at one level

; Every character has the level E and a trailing class.
(define bidi-leveled-chars-trailing-at-p ((e natp)
                                          (lchars bidi-leveled-char-listp))
  :returns (yes/no booleanp)
  (or (endp lchars)
      (and (equal (bidi-leveled-char->level (car lchars)) (lnfix e))
           (bidi-trailing-class-p (bidi-leveled-char->class (car lchars)))
           (bidi-leveled-chars-trailing-at-p e (cdr lchars))))
  :hooks nil)

(defrulel char-at-when-bidi-leveled-chars-trailing-at-p
  (implies (and (bidi-leveled-chars-trailing-at-p e y)
                (natp e)
                (natp j)
                (< j (len y)))
           (and (equal (bidi-leveled-char->level (bidi-leveled-char-at j y))
                       e)
                (bidi-trailing-class-p
                 (bidi-leveled-char->class (bidi-leveled-char-at j y)))))
  :induct (closed-at-induction j y)
  :enable (bidi-leveled-chars-trailing-at-p bidi-leveled-char-at len nfix zp))

; The positions of a list before the first one that is S or higher,
; and the other positions.
(local
 (defun low-part (positions s)
   (if (or (endp positions)
           (<= s (nfix (car positions))))
       nil
     (cons (car positions)
           (low-part (cdr positions) s)))))

(local
 (defun high-part (positions s)
   (if (or (endp positions)
           (<= s (nfix (car positions))))
       positions
     (high-part (cdr positions) s))))

(defrulel append-of-low-part-and-high-part
  (equal (append (low-part positions s)
                 (high-part positions s))
         positions)
  :induct (low-part positions s)
  :enable append)

(local
 (defun all-below-p (positions s)
   (or (endp positions)
       (and (< (nfix (car positions)) s)
            (all-below-p (cdr positions) s)))))

(defrulel all-below-p-of-low-part
  (all-below-p (low-part positions s) s)
  :induct (low-part positions s))

(defrulel nat-listp-of-low-part
  (implies (nat-listp positions)
           (nat-listp (low-part positions s)))
  :induct (low-part positions s))

(defrulel nat-listp-of-high-part
  (implies (nat-listp positions)
           (nat-listp (high-part positions s)))
  :induct (high-part positions s))

(defrulel positions-in-range-p-of-high-part-of-bidi-sequence-from
  (implies (and (natp q)
                (natp s))
           (positions-in-range-p s
                                 (len lchars)
                                 (high-part (bidi-sequence-from q lchars) s)))
  :induct (bidi-sequence-from q lchars)
  :enable (bidi-sequence-from nfix natp)
  :hints ('(:use ((:instance positions-in-range-p-of-bidi-sequence-from)
                  (:instance positions-in-range-p-when-lower
                             (lo q)
                             (lo2 s)
                             (hi (len lchars))
                             (positions (bidi-sequence-from q lchars))))))
  :disable (positions-in-range-p-of-bidi-sequence-from
            positions-in-range-p-when-lower))

; The values at the positions that are S or higher are all E.
(local
 (defun tail-values-p (positions values s e)
   (or (endp positions)
       (endp values)
       (and (or (< (nfix (car positions)) s)
                (equal (nfix (car values)) e))
            (tail-values-p (cdr positions) (cdr values) s e)))))

(defruledl written-when-tail-values-p-lemma
  (implies (and (tail-values-p positions values s e)
                (natp p)
                (<= s p)
                (natp e))
           (equal (written p positions values e)
                  e))
  :induct (written p positions values e))

(defrulel written-when-tail-values-p
  (implies (and (tail-values-p positions values s e)
                (natp p)
                (<= s p)
                (equal (nfix v) e))
           (equal (written p positions values v)
                  e))
  :use (written-when-tail-values-p-lemma
        written-of-nfix)
  :disable written-of-nfix)

(local
 (defun two-cdrs (x v)
   (if (endp x)
       (list x v)
     (two-cdrs (cdr x) (cdr v)))))

(defrulel tail-values-p-of-append
  (implies (all-below-p x s)
           (equal (tail-values-p (append x y) v s e)
                  (tail-values-p y (nthcdr (len x) v) s e)))
  :induct (two-cdrs x v)
  :enable (append len nthcdr))

(local
 (defun repeat-induction (y n)
   (if (or (endp y) (zp n))
       (list y n)
     (repeat-induction (cdr y) (- n 1)))))

(defrulel tail-values-p-of-repeat
  (implies (natp e)
           (tail-values-p y (repeat n e) s e))
  :induct (repeat-induction y n)
  :enable repeat)

(defrulel positions-at-level-p-of-append
  (equal (positions-at-level-p f (append x y) lchars)
         (and (positions-at-level-p f x lchars)
              (positions-at-level-p f y lchars)))
  :induct (len x)
  :enable (len append))

(defrulel bidi-leveled-chars-at-of-append-local
  (equal (bidi-leveled-chars-at (append x y) lchars)
         (append (bidi-leveled-chars-at x lchars)
                 (bidi-leveled-chars-at y lchars)))
  :induct (len x)
  :enable (len append bidi-leveled-chars-at))

(defrulel len-of-bidi-leveled-chars-at-local
  (equal (len (bidi-leveled-chars-at x lchars))
         (len x))
  :induct (len x)
  :enable (len bidi-leveled-chars-at))

(defrulel bidi-leveled-char-list-classes-of-append-local
  (equal (bidi-leveled-char-list-classes (append x y))
         (append (bidi-leveled-char-list-classes x)
                 (bidi-leveled-char-list-classes y)))
  :induct (len x)
  :enable (len append bidi-leveled-char-list-classes))

(defrulel len-of-bidi-leveled-char-list-classes-local
  (equal (len (bidi-leveled-char-list-classes x))
         (len x))
  :induct (len x)
  :enable (len bidi-leveled-char-list-classes))

(defrulel trailing-classes-in-trailing-end
  (implies (and (positions-in-range-p (len x) (+ (len x) (len y)) ps)
                (nat-listp ps)
                (bidi-leveled-chars-trailing-at-p e y)
                (natp e))
           (bidi-trailing-classes-p
            (bidi-leveled-char-list-classes
             (bidi-leveled-chars-at ps (append x y)))))
  :induct (len ps)
  :enable (len bidi-leveled-chars-at bidi-leveled-char-list-classes
               bidi-trailing-classes-p))

(defrulel nat-list-last-of-append-local
  (implies (consp y)
           (equal (nat-list-last (append x y))
                  (nat-list-last y)))
  :induct (len x)
  :enable (len append nat-list-last))

(defrulel nat-list-last-when-positions-in-range-p
  (implies (and (positions-in-range-p lo hi ps)
                (nat-listp ps)
                (consp ps))
           (and (<= lo (nat-list-last ps))
                (< (nat-list-last ps) hi)))
  :rule-classes :linear
  :induct (len ps)
  :enable (len nat-list-last nfix))

(defrulel level-at-car-when-positions-at-level-p
  (implies (and (positions-at-level-p f ps lchars)
                (consp ps))
           (equal (bidi-leveled-char->level
                   (bidi-leveled-char-at (car ps) lchars))
                  f)))

(defrulel level-at-nat-list-last-when-positions-at-level-p
  (implies (and (positions-at-level-p f ps lchars)
                (consp ps))
           (equal (bidi-leveled-char->level
                   (bidi-leveled-char-at (nat-list-last ps) lchars))
                  f))
  :induct (len ps)
  :enable (len nat-list-last))

(defrulel nthcdr-of-bidi-resolve-sequence-of-append-of-trailing-rule
  (implies (and (bidi-trailing-classes-p y)
                (equal (bidi-class-fix eos) (bidi-level-direction level))
                (equal n (len x)))
           (equal (nthcdr n
                          (bidi-resolve-sequence (append x y)
                                                 roles
                                                 sos
                                                 eos
                                                 level))
                  (repeat (len y) (nfix level))))
  :enable nthcdr-of-bidi-resolve-sequence-of-append-of-trailing)

(defrulel tail-values-p-when-all-below-p
  (implies (all-below-p ps s)
           (tail-values-p ps v s e))
  :induct (two-cdrs ps v))

(defrulel bidi-leveled-chars-at-of-nil
  (equal (bidi-leveled-chars-at nil lchars)
         nil)
  :enable bidi-leveled-chars-at)

(defrulel tail-values-p-of-bidi-resolve-sequence-of-trailing
  (implies (and (bidi-trailing-classes-p y)
                (equal (bidi-class-fix eos) (bidi-level-direction level))
                (natp level))
           (tail-values-p ps
                          (bidi-resolve-sequence y roles sos eos level)
                          s
                          level))
  :use ((:instance nthcdr-of-bidi-resolve-sequence-of-append-of-trailing
                   (x nil)))
  :disable nthcdr-of-bidi-resolve-sequence-of-append-of-trailing-rule)

(defruledl tail-values-p-of-bidi-resolve-sequence-at-lemma
  (implies (and (nat-listp ps1)
                (nat-listp ps2)
                (all-below-p ps1 (len x))
                (positions-in-range-p (len x) (+ (len x) (len y)) ps2)
                (positions-at-level-p e (append ps1 ps2) (append x y))
                (bidi-leveled-chars-trailing-at-p e y)
                (natp e)
                (<= (nfix paragraph-level) e))
           (tail-values-p (append ps1 ps2)
                          (bidi-resolve-sequence-at (append ps1 ps2)
                                                    (append x y)
                                                    paragraph-level)
                          (len x)
                          e))
  :cases ((consp ps2))
  :enable (bidi-resolve-sequence-at max nfix natp bidi-level-at))

(defruledl tail-values-p-of-bidi-resolve-sequence-at
  (implies (and (nat-listp ps)
                (positions-in-range-p (len x)
                                      (+ (len x) (len y))
                                      (high-part ps (len x)))
                (positions-at-level-p e ps (append x y))
                (bidi-leveled-chars-trailing-at-p e y)
                (natp e)
                (<= (nfix paragraph-level) e))
           (tail-values-p ps
                          (bidi-resolve-sequence-at ps
                                                    (append x y)
                                                    paragraph-level)
                          (len x)
                          e))
  :use ((:instance tail-values-p-of-bidi-resolve-sequence-at-lemma
                   (ps1 (low-part ps (len x)))
                   (ps2 (high-part ps (len x))))))

; What a sequence that starts at Q writes
; at a position P of the trailing end: the level E, or nothing.
(defruledl written-by-a-sequence-in-trailing-end
  (implies (and (bidi-isolates-keep-level-at-p e (append x y))
                (bidi-leveled-chars-trailing-at-p e y)
                (natp e)
                (<= (nfix paragraph-level) e)
                (natp q)
                (natp p)
                (<= (len x) p)
                (< p (+ (len x) (len y)))
                (equal (nfix v) e))
           (equal (written p
                           (bidi-sequence-from q (append x y))
                           (bidi-resolve-sequence-at
                            (bidi-sequence-from q (append x y))
                            (append x y)
                            paragraph-level)
                           v)
                  e))
  :cases ((equal (bidi-leveled-char->level
                  (bidi-leveled-char-at q (append x y)))
                 e))
  :use ((:instance positions-at-level-p-of-bidi-sequence-from
                   (lchars (append x y)))
        (:instance positions-off-level-p-of-bidi-sequence-from
                   (lchars (append x y)))
        (:instance tail-values-p-of-bidi-resolve-sequence-at
                   (ps (bidi-sequence-from q (append x y))))
        (:instance positions-in-range-p-of-high-part-of-bidi-sequence-from
                   (lchars (append x y))
                   (s (len x))))
  :disable (positions-at-level-p-of-bidi-sequence-from
            positions-off-level-p-of-bidi-sequence-from
            positions-in-range-p-of-high-part-of-bidi-sequence-from))

(defrulel level-after-x10-in-trailing-end
  (implies (and (bidi-isolates-keep-level-at-p e (append x y))
                (bidi-leveled-chars-trailing-at-p e y)
                (natp e)
                (<= (nfix paragraph-level) e)
                (natp q)
                (natp p)
                (<= (len x) p)
                (< p (+ (len x) (len y)))
                (equal (nfix v) e))
           (equal (level-after-x10 p q (append x y) paragraph-level v)
                  e))
  :induct (level-after-x10 p q (append x y) paragraph-level v)
  :enable (written-by-a-sequence-in-trailing-end natp))

; The third theorem of this book.
(defruled nth-of-bidi-resolve-sequences-from-in-trailing-end
  (implies (and (bidi-isolates-keep-level-at-p e (append x y))
                (bidi-leveled-chars-trailing-at-p e y)
                (natp e)
                (<= (nfix paragraph-level) e)
                (natp p)
                (<= (len x) p)
                (< p (+ (len x) (len y))))
           (equal (nth p (bidi-resolve-sequences-from
                          0
                          (append x y)
                          paragraph-level
                          (bidi-leveled-char-list-levels (append x y))))
                  e))
  :enable nth-of-bidi-resolve-sequences-from)

;;;;;;;;;;;;;;;;;;;; no level under the lowest explicit level

(defrulel bidi-levels-at-least-p-of-nat-list-set
  (implies (and (bidi-levels-at-least-p list e)
                (nat-listp list)
                (<= e (nfix value)))
           (bidi-levels-at-least-p (nat-list-set q value list) e))
  :induct (nat-list-set q value list)
  :enable (nat-list-set bidi-levels-at-least-p))

(defrulel bidi-levels-at-least-p-of-nat-list-set-list
  (implies (and (bidi-levels-at-least-p list e)
                (nat-listp list)
                (bidi-levels-at-least-p values e)
                (nat-listp values))
           (bidi-levels-at-least-p (nat-list-set-list positions values list)
                                   e))
  :induct (nat-list-set-list positions values list)
  :enable (nat-list-set-list bidi-levels-at-least-p))

(defrulel bidi-levels-at-least-p-of-bidi-implicit-levels
  (implies (and (natp level)
                (<= e level))
           (bidi-levels-at-least-p (bidi-implicit-levels classes level) e))
  :induct (len classes)
  :enable (len bidi-implicit-levels bidi-implicit-level
               bidi-levels-at-least-p))

(defrulel bidi-levels-at-least-p-of-bidi-resolve-sequence
  (implies (and (natp level)
                (<= e level))
           (bidi-levels-at-least-p
            (bidi-resolve-sequence classes roles sos eos level)
            e))
  :enable bidi-resolve-sequence)

(defrulel bidi-levels-at-least-p-of-bidi-resolve-sequence-at
  (implies (and (bidi-leveled-chars-at-least-p e lchars)
                (natp e)
                (natp q)
                (< q (len lchars)))
           (bidi-levels-at-least-p
            (bidi-resolve-sequence-at (bidi-sequence-from q lchars)
                                      lchars
                                      paragraph-level)
            e))
  :enable (bidi-resolve-sequence-at nfix natp)
  :expand ((bidi-sequence-from q lchars)))

(defrulel bidi-levels-at-least-p-of-bidi-leveled-char-list-levels
  (implies (and (bidi-leveled-chars-at-least-p e lchars)
                (natp e))
           (bidi-levels-at-least-p (bidi-leveled-char-list-levels lchars) e))
  :induct (len lchars)
  :enable (len bidi-leveled-char-list-levels bidi-levels-at-least-p))

(defruledl bidi-levels-at-least-p-of-bidi-resolve-sequences-from-lemma
  (implies (and (bidi-leveled-chars-at-least-p e lchars)
                (natp e)
                (natp q)
                (nat-listp levels)
                (bidi-levels-at-least-p levels e))
           (bidi-levels-at-least-p
            (bidi-resolve-sequences-from q lchars paragraph-level levels)
            e))
  :induct (bidi-resolve-sequences-from q lchars paragraph-level levels)
  :enable (bidi-resolve-sequences-from nfix natp))

; The fourth theorem of this book.
(defruled bidi-levels-at-least-p-of-bidi-resolve-sequences-from
  (implies (and (bidi-leveled-chars-at-least-p e lchars)
                (natp e))
           (bidi-levels-at-least-p
            (bidi-resolve-sequences-from
             0
             lchars
             paragraph-level
             (bidi-leveled-char-list-levels lchars))
            e))
  :enable bidi-levels-at-least-p-of-bidi-resolve-sequences-from-lemma)
