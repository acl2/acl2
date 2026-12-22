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

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorem
; of the book source-code-ordering-theorem.lisp,
; which includes it locally through other books.
; See that book for the outline of the proof.
;
; Rule X10 of the Unicode Bidirectional Algorithm cuts a paragraph
; into isolating run sequences and resolves each one
; (function BIDI-RESOLVE-SEQUENCES-FROM, on the characters
; that rule X9 left, with their explicit levels).
; This book proves two facts about the level
; that a position has in the result:
;
; - A range of positions that all have the explicit level E,
;   with no isolate formatting character, and with a lower level
;   or nothing just before it and just after it, is one sequence,
;   with sos and eos in the direction of E.  The levels of the range
;   are those of one call of BIDI-RESOLVE-SEQUENCE
;   (theorem NTH-OF-BIDI-RESOLVE-SEQUENCES-FROM-IN-FLAT-RANGE).
;
; - If every character at the explicit level E has a trailing class
;   (white space or an isolate formatting character),
;   every matching PDI has the level of its isolate initiator,
;   and every character at the level E that is not an isolate initiator
;   is followed by a character at the level E or lower, or by nothing,
;   then every character at the level E keeps the level E (theorem
;   NTH-OF-BIDI-RESOLVE-SEQUENCES-FROM-WHEN-LEVEL-IS-TRAILING).
;   Each sequence at that level has only trailing classes,
;   and its eos has the direction of E.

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

;;;;;;;;;;;;;;;;;;;; a run of characters at one level, without isolates

; The N characters from position A on are at the level E
; and none is an isolate formatting character.
(define bidi-flat-range-p ((e natp)
                           (a natp)
                           (n natp)
                           (lchars bidi-leveled-char-listp))
  :returns (yes/no booleanp)
  (or (zp n)
      (and (equal (bidi-leveled-char->level (bidi-leveled-char-at a lchars))
                  (lnfix e))
           (not (bidi-class-isolate-formatting-p
                 (bidi-leveled-char->original
                  (bidi-leveled-char-at a lchars))))
           (bidi-flat-range-p e (+ 1 (lnfix a)) (- n 1) lchars)))
  :measure (nfix n)
  :hints (("Goal" :in-theory (enable nfix natp o-p o-finp o<)))
  :hooks nil)

(defrulel bidi-leveled-char-at-in-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp q)
                (<= a q)
                (< q (+ a n)))
           (and (equal (bidi-leveled-char->level
                        (bidi-leveled-char-at q lchars))
                       e)
                (not (bidi-class-isolate-formatting-p
                      (bidi-leveled-char->original
                       (bidi-leveled-char-at q lchars))))
                (not (bidi-class-isolate-initiator-p
                      (bidi-leveled-char->original
                       (bidi-leveled-char-at q lchars))))
                (not (equal (bidi-class-kind
                             (bidi-leveled-char->original
                              (bidi-leveled-char-at q lchars)))
                            :pop-directional-isolate))))
  :induct (bidi-flat-range-p e a n lchars)
  :enable (bidi-flat-range-p nfix natp bidi-class-isolate-formatting-p))

(defrulel bidi-sequence-successor-in-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp q)
                (<= a q)
                (< q (+ a n))
                (<= (+ a n) (len lchars))
                (or (equal (+ a n) (len lchars))
                    (not (equal (bidi-leveled-char->level
                                 (bidi-leveled-char-at (+ a n) lchars))
                                e))))
           (equal (bidi-sequence-successor q lchars)
                  (if (< (+ 1 q) (+ a n))
                      (+ 1 q)
                    nil)))
  :enable (bidi-sequence-successor nfix natp)
  :cases ((equal (+ 1 q) (+ a n))))

(local
 (defun count-from (a n)
   (if (zp n)
       nil
     (cons a (count-from (+ 1 a) (- n 1))))))

(defrulel count-from-when-zp
  (implies (zp n)
           (equal (count-from a n)
                  nil)))

(defrulel count-from-when-posp
  (implies (posp n)
           (equal (count-from a n)
                  (cons a (count-from (+ 1 a) (- n 1))))))

(local (in-theory (disable count-from)))

(local
 (defun run-induction (q m)
   (declare (xargs :measure (nfix (- (nfix m) (nfix q)))
                   :hints (("Goal" :in-theory (enable nfix natp o-p o-finp
                                                      o<)))))
   (if (or (not (natp q))
           (not (natp m))
           (>= q m))
       nil
     (run-induction (+ 1 q) m))))

(defrulel bidi-sequence-from-in-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp q)
                (<= a q)
                (< q (+ a n))
                (<= (+ a n) (len lchars))
                (or (equal (+ a n) (len lchars))
                    (not (equal (bidi-leveled-char->level
                                 (bidi-leveled-char-at (+ a n) lchars))
                                e))))
           (equal (bidi-sequence-from q lchars)
                  (count-from q (- (+ a n) q))))
  :induct (run-induction q (+ a n))
  :enable (nfix natp posp)
  :expand ((bidi-sequence-from q lchars)))

(defrulel consp-of-count-from
  (equal (consp (count-from a n))
         (posp n))
  :enable posp
  :expand ((count-from a n)))

(defrulel count-from-under-iff
  (iff (count-from a n)
       (posp n))
  :enable posp
  :expand ((count-from a n)))

(defrulel car-of-count-from
  (implies (posp n)
           (equal (car (count-from a n))
                  a))
  :expand ((count-from a n)))

(defrulel len-of-count-from
  (equal (len (count-from a n))
         (nfix n))
  :induct (count-from a n)
  :enable (count-from len nfix))

(local (in-theory (disable count-from-when-posp)))

(defrulel bidi-sequence-start-p-in-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp q)
                (<= a q)
                (< q (+ a n))
                (<= (+ a n) (len lchars))
                (or (equal a 0)
                    (not (equal (bidi-leveled-char->level
                                 (bidi-leveled-char-at (- a 1) lchars))
                                e))))
           (equal (bidi-sequence-start-p q lchars)
                  (equal q a)))
  :enable (bidi-sequence-start-p nfix natp))

(defrulel not-bidi-sequence-start-p-inside-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp q)
                (< a q)
                (< q (+ a n))
                (<= (+ a n) (len lchars)))
           (not (bidi-sequence-start-p q lchars)))
  :enable (bidi-sequence-start-p nfix natp)
  :use ((:instance bidi-leveled-char-at-in-flat-range)
        (:instance bidi-leveled-char-at-in-flat-range (q (- q 1))))
  :disable bidi-leveled-char-at-in-flat-range)

(defrulel nat-list-last-of-count-from
  (implies (and (posp n)
                (natp a))
           (equal (nat-list-last (count-from a n))
                  (+ a n -1)))
  :induct (count-from a n)
  :enable (count-from nat-list-last posp natp nfix))

(defruledl nthcdr-of-+-of-1
  (implies (natp a)
           (equal (nthcdr (+ 1 a) l)
                  (cdr (nthcdr a l))))
  :induct (nthcdr a l)
  :enable (nthcdr natp))

(defruledl take-of-nthcdr-step
  (implies (and (posp n)
                (natp a)
                (< a (len l)))
           (equal (take n (nthcdr a l))
                  (cons (nth a l)
                        (take (- n 1) (nthcdr (+ 1 a) l)))))
  :enable (take nthcdr-of-+-of-1 posp natp))

(defrulel bidi-leveled-chars-at-of-count-from
  (implies (and (natp a)
                (natp n)
                (<= (+ a n) (len lchars)))
           (equal (bidi-leveled-chars-at (count-from a n) lchars)
                  (bidi-leveled-char-list-fix (take n (nthcdr a lchars)))))
  :induct (count-from a n)
  :enable (count-from bidi-leveled-chars-at take-of-nthcdr-step natp nfix
                      posp)
  :prep-lemmas
  ((defrule bidi-leveled-char-at-in-terms-of-nth
     (implies (and (natp a)
                   (< a (len lchars)))
              (equal (bidi-leveled-char-at a lchars)
                     (bidi-leveled-char-fix (nth a lchars))))
     :induct (nth a lchars)
     :enable (bidi-leveled-char-at nth len natp nfix))))

(local
 (defun written-count-induction (a n values v k)
   (if (or (zp n)
           (endp values))
       (list a v k)
     (written-count-induction (+ 1 a)
                              (- n 1)
                              (cdr values)
                              (if (zp k) (nfix (car values)) v)
                              (- k 1)))))

(defrulel written-of-count-from-after
  (implies (and (natp a)
                (natp p)
                (< p a))
           (equal (written p (count-from a n) values v)
                  (nfix v)))
  :induct (written-count-induction a n values v 1)
  :enable (count-from natp nfix posp))

(defrulel written-of-count-from
  (implies (and (natp a)
                (natp k)
                (natp n)
                (< k n)
                (<= n (len values)))
           (equal (written (+ a k) (count-from a n) values v)
                  (nfix (nth k values))))
  :induct (written-count-induction a n values v k)
  :enable (count-from nth natp nfix posp len))

; The values that rule X10 gives to the characters of a flat range
; whose neighbours are at lower levels.
(local
 (defun flat-range-values (e a n lchars paragraph-level)
   (declare (ignorable e))
   (bidi-resolve-sequence-at (count-from a n) lchars paragraph-level)))

(defruledl flat-range-values-rewrite
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (posp n)
                (<= (+ a n) (len lchars))
                (<= (nfix paragraph-level) e)
                (or (equal a 0)
                    (< (bidi-leveled-char->level
                        (bidi-leveled-char-at (- a 1) lchars))
                       e))
                (or (equal (+ a n) (len lchars))
                    (< (bidi-leveled-char->level
                        (bidi-leveled-char-at (+ a n) lchars))
                       e)))
           (equal (flat-range-values e a n lchars paragraph-level)
                  (bidi-resolve-sequence
                   (bidi-leveled-char-list-classes (take n (nthcdr a lchars)))
                   (bidi-leveled-char-list-brackets (take n (nthcdr a lchars)))
                   (bidi-level-direction e)
                   (bidi-level-direction e)
                   e)))
  :enable (bidi-resolve-sequence-at bidi-level-at max nfix natp posp)
  :use ((:instance bidi-leveled-char-at-in-flat-range (q a))
        (:instance bidi-leveled-char-at-in-flat-range (q (+ a n -1))))
  :disable bidi-leveled-char-at-in-flat-range)

(defrulel level-after-x10-inside-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp p)
                (natp q)
                (< a q)
                (<= a p)
                (< p (+ a n))
                (<= (+ a n) (len lchars)))
           (equal (level-after-x10 p q lchars paragraph-level v)
                  (nfix v)))
  :induct (level-after-x10 p q lchars paragraph-level v)
  :enable (nfix natp)
  :hints ('(:cases ((< p q)))))

(defrulel level-after-x10-at-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp p)
                (<= a p)
                (< p (+ a n))
                (<= (+ a n) (len lchars))
                (or (equal a 0)
                    (not (equal (bidi-leveled-char->level
                                 (bidi-leveled-char-at (- a 1) lchars))
                                e)))
                (or (equal (+ a n) (len lchars))
                    (not (equal (bidi-leveled-char->level
                                 (bidi-leveled-char-at (+ a n) lchars))
                                e))))
           (equal (level-after-x10 p a lchars paragraph-level v)
                  (nfix (nth (- p a)
                             (flat-range-values e a n lchars
                                                paragraph-level)))))
  :enable (nfix natp)
  :expand ((level-after-x10 p a lchars paragraph-level v))
  :use (:instance written-of-count-from
                  (k (- p a))
                  (values (bidi-resolve-sequence-at (count-from a n)
                                                    lchars
                                                    paragraph-level)))
  :disable written-of-count-from)

(defrulel level-after-x10-before-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp p)
                (natp q)
                (<= q a)
                (<= a p)
                (< p (+ a n))
                (<= (+ a n) (len lchars))
                (or (equal a 0)
                    (not (equal (bidi-leveled-char->level
                                 (bidi-leveled-char-at (- a 1) lchars))
                                e)))
                (or (equal (+ a n) (len lchars))
                    (not (equal (bidi-leveled-char->level
                                 (bidi-leveled-char-at (+ a n) lchars))
                                e))))
           (equal (level-after-x10 p q lchars paragraph-level v)
                  (nfix (nth (- p a)
                             (flat-range-values e a n lchars
                                                paragraph-level)))))
  :induct (level-after-x10 p q lchars paragraph-level v)
  :enable (nfix natp)
  :disable (flat-range-values level-after-x10-at-flat-range)
  :hints ('(:use ((:instance level-after-x10-at-flat-range)))))

(defrulel nfix-of-nth-of-bidi-resolve-sequence
  (implies (< (nfix k) (len classes))
           (equal (nfix (nth k (bidi-resolve-sequence classes
                                                      roles
                                                      sos
                                                      eos
                                                      level)))
                  (nth k (bidi-resolve-sequence classes roles sos eos level))))
  :use (:instance nth-of-nat-list-fix
                  (p k)
                  (list (bidi-resolve-sequence classes roles sos eos level)))
  :disable nth-of-nat-list-fix)

; The first theorem of this book.
(defruled nth-of-bidi-resolve-sequences-from-in-flat-range
  (implies (and (bidi-flat-range-p e a n lchars)
                (natp e)
                (natp a)
                (natp n)
                (natp p)
                (<= a p)
                (< p (+ a n))
                (<= (+ a n) (len lchars))
                (<= (nfix paragraph-level) e)
                (or (equal a 0)
                    (< (bidi-leveled-char->level
                        (bidi-leveled-char-at (- a 1) lchars))
                       e))
                (or (equal (+ a n) (len lchars))
                    (< (bidi-leveled-char->level
                        (bidi-leveled-char-at (+ a n) lchars))
                       e))
                (equal (len levels) (len lchars)))
           (equal (nth p (bidi-resolve-sequences-from 0
                                                      lchars
                                                      paragraph-level
                                                      levels))
                  (nth (- p a)
                       (bidi-resolve-sequence
                        (bidi-leveled-char-list-classes
                         (take n (nthcdr a lchars)))
                        (bidi-leveled-char-list-brackets
                         (take n (nthcdr a lchars)))
                        (bidi-level-direction e)
                        (bidi-level-direction e)
                        e))))
  :enable (nth-of-bidi-resolve-sequences-from
           flat-range-values-rewrite
           posp natp)
  :disable (flat-range-values)
  :use ((:instance level-after-x10-before-flat-range
                   (q 0)
                   (v (nth p levels)))
        (:instance nfix-of-nth-of-bidi-resolve-sequence
                   (k (- p a))
                   (classes (bidi-leveled-char-list-classes
                             (take n (nthcdr a lchars))))
                   (roles (bidi-leveled-char-list-brackets
                           (take n (nthcdr a lchars))))
                   (sos (bidi-level-direction e))
                   (eos (bidi-level-direction e))
                   (level e))))

;;;;;;;;;;;;;;;;;;;; the characters at a level where every character
;;;;;;;;;;;;;;;;;;;; is white space or an isolate formatting character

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

(defrulel level-of-matching-pdi-when-bidi-isolates-keep-level-p
  (implies (and (bidi-isolates-keep-level-p lchars)
                (natp q)
                (< q (len lchars))
                (bidi-class-isolate-initiator-p
                 (bidi-leveled-char->original
                  (bidi-leveled-char-at q lchars)))
                (bidi-matching-pdi (nthcdr (+ 1 q) lchars) 0))
           (equal (bidi-leveled-char->level
                   (bidi-leveled-char-at
                    (+ 1 q (bidi-matching-pdi (nthcdr (+ 1 q) lchars) 0))
                    lchars))
                  (bidi-leveled-char->level
                   (bidi-leveled-char-at q lchars))))
  :induct (at-induction q lchars)
  :enable (bidi-isolates-keep-level-p len nthcdr natp nfix
                                      nthcdr-of-+-of-1)
  :expand ((bidi-leveled-char-at q lchars)
           (bidi-isolates-keep-level-p lchars))
  :disable bidi-leveled-char-at-of-cdr
  :hints ('(:use ((:instance bidi-leveled-char-at-of-cdr
                             (q (+ q (bidi-matching-pdi
                                      (cdr (nthcdr q lchars))
                                      0))))))))

(defrulel level-of-bidi-sequence-successor
  (implies (and (bidi-isolates-keep-level-p lchars)
                (natp q)
                (bidi-sequence-successor q lchars))
           (equal (bidi-leveled-char->level
                   (bidi-leveled-char-at (bidi-sequence-successor q lchars)
                                         lchars))
                  (bidi-leveled-char->level
                   (bidi-leveled-char-at q lchars))))
  :enable (bidi-sequence-successor nfix natp))

(local
 (defun positions-at-level-p (f positions lchars)
   (or (endp positions)
       (and (equal (bidi-leveled-char->level
                    (bidi-leveled-char-at (car positions) lchars))
                   f)
            (positions-at-level-p f (cdr positions) lchars)))))

(defrulel positions-at-level-p-of-bidi-sequence-from
  (implies (and (bidi-isolates-keep-level-p lchars)
                (natp q)
                (equal f (bidi-leveled-char->level
                          (bidi-leveled-char-at q lchars))))
           (positions-at-level-p f (bidi-sequence-from q lchars) lchars))
  :induct (bidi-sequence-from q lchars)
  :enable (bidi-sequence-from nfix natp))

(defrulel written-when-positions-at-another-level
  (implies (and (positions-at-level-p f positions lchars)
                (natp p)
                (not (equal (bidi-leveled-char->level
                             (bidi-leveled-char-at p lchars))
                            f)))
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
  (implies (and (bidi-isolates-keep-level-p lchars)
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
  :use (:instance positions-at-level-p-of-bidi-sequence-from
                  (f (bidi-leveled-char->level
                      (bidi-leveled-char-at q lchars))))
  :disable positions-at-level-p-of-bidi-sequence-from)

(defrulel level-after-x10-when-level-is-trailing
  (implies (and (bidi-isolates-keep-level-p lchars)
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

; The second theorem of this book.
(defruled nth-of-bidi-resolve-sequences-from-when-level-is-trailing
  (implies (and (bidi-isolates-keep-level-p lchars)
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
