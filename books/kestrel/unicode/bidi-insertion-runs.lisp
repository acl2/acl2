; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-insertion")
(include-book "bidi-resolved-levels")

(local (include-book "bidi-insertion-lists"))
(local (include-book "bidi-insertion-sequence"))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable fix nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems of the book
; bidi-insertion-theorem.lisp, which includes it locally.
;
; It proves that a character inserted in a paragraph,
; after rule X9 and before the isolating run sequences are found,
; right after a character with its level, changes no level found
; for the other characters of the paragraph, and gets the level of the
; character before it (see bidi-resolve-sequences-from-of-insert-after-nth
; at the end), under the conditions of the book
; bidi-insertion-sequence.lisp on the two characters, and when neither of
; the two is an isolate formatting character.
;
; The inserted character is in the level run of the character before it,
; and so in its isolating run sequence, right after it.  A position in the
; paragraph without the inserted character is SHIFT-POSITION of it in the
; paragraph with it.  The isolating run sequences of the paragraph with it
; are those without it, with SHIFT-POSITION applied to their positions and
; the inserted position put after the position before it (see SHIFT-INS).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Positions.

(local
 (define shift-position ((p natp) (threshold natp))
   :returns (new-p natp :rule-classes (:rewrite :type-prescription))
   (if (<= (nfix p) (nfix threshold))
       (nfix p)
     (+ 1 (nfix p)))
   :hooks nil))

; The positions of a list, each moved as SHIFT-POSITION says,
; with the inserted position after the position before it.

(local
 (define shift-ins ((positions nat-listp) (j natp))
   :returns (new-positions nat-listp)
   (cond ((endp positions) nil)
         ((equal (nfix (car positions)) (nfix j))
          (list* (nfix j)
                 (+ 1 (nfix j))
                 (shift-ins (cdr positions) j)))
         (t (cons (shift-position (car positions) j)
                  (shift-ins (cdr positions) j))))
   :hooks nil))

; A list of values for the positions of a list,
; with the value at the position J repeated for the inserted position.

(local
 (define shift-vals ((positions nat-listp) (values nat-listp) (j natp))
   :returns (new-values nat-listp :hyp (nat-listp values))
   (cond ((or (endp positions) (endp values)) nil)
         ((equal (nfix (car positions)) (nfix j))
          (list* (car values)
                 (car values)
                 (shift-vals (cdr positions) (cdr values) j)))
         (t (cons (car values)
                  (shift-vals (cdr positions) (cdr values) j))))
   :hooks nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters at the positions.

(defrulel bidi-leveled-char-at-in-terms-of-nth
  (equal (bidi-leveled-char-at position lchars)
         (if (< (nfix position) (len lchars))
             (bidi-leveled-char-fix (nth position lchars))
           (make-bidi-leveled-char :original (bidi-class-left-to-right)
                                   :class (bidi-class-left-to-right)
                                   :bracket (bidi-bracket-role-none)
                                   :level 0)))
  :induct (bidi-leveled-char-at position lchars)
  :enable (bidi-leveled-char-at nth len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The matching PDI, and the isolates open before a position.

(local
 (defun matching-pdi-induct (k lchars depth)
   (b* (((when (or (zp k) (endp lchars))) (list k lchars depth))
        (depth (lnfix depth))
        (original (bidi-leveled-char->original (car lchars)))
        (pdi (equal (bidi-class-kind original) :pop-directional-isolate))
        ((when (and pdi (equal depth 0))) nil))
     (matching-pdi-induct (- k 1)
                          (cdr lchars)
                          (cond ((bidi-class-isolate-initiator-p original)
                                 (+ 1 depth))
                                (pdi (- depth 1))
                                (t depth))))))

(defrulel bidi-matching-pdi-of-insert-after-nth
  (implies (and (natp depth)
                (< (nfix k) (len lchars))
                (not (bidi-class-isolate-formatting-p
                      (bidi-leveled-char->original lchar))))
           (equal (bidi-matching-pdi (insert-after-nth k lchar lchars) depth)
                  (b* ((offset? (bidi-matching-pdi lchars depth)))
                    (and offset?
                         (if (<= offset? (nfix k))
                             offset?
                           (+ 1 offset?))))))
  :induct (matching-pdi-induct k lchars depth)
  :enable (bidi-class-isolate-formatting-p len)
  :expand ((insert-after-nth k lchar lchars)
           (:free (d) (bidi-matching-pdi lchars d))
           (:free (a b d) (bidi-matching-pdi (cons a b) d))))

(defrulel bidi-open-isolates-when-zp
  (implies (zp count)
           (equal (bidi-open-isolates lchars count depth)
                  (nfix depth)))
  :expand (bidi-open-isolates lchars count depth))

(local
 (defun open-isolates-induct (k lchars count depth)
   (b* ((count (lnfix count))
        (depth (lnfix depth))
        ((when (or (equal count 0) (zp k) (endp lchars)))
         (list k lchars count depth))
        (original (bidi-leveled-char->original (car lchars))))
     (open-isolates-induct
      (- k 1)
      (cdr lchars)
      (- count 1)
      (cond ((bidi-class-isolate-initiator-p original) (+ 1 depth))
            ((and (equal (bidi-class-kind original) :pop-directional-isolate)
                  (> depth 0))
             (- depth 1))
            (t depth))))))

(defrulel bidi-open-isolates-of-insert-after-nth
  (implies (and (natp k)
                (natp count)
                (< k (len lchars))
                (natp depth)
                (not (bidi-class-isolate-formatting-p
                      (bidi-leveled-char->original lchar))))
           (equal (bidi-open-isolates (insert-after-nth k lchar lchars)
                                      count
                                      depth)
                  (if (<= count (+ 1 k))
                      (bidi-open-isolates lchars count depth)
                    (bidi-open-isolates lchars (- count 1) depth))))
  :induct (open-isolates-induct k lchars count depth)
  :enable (bidi-class-isolate-formatting-p len)
  :expand ((insert-after-nth k lchar lchars)
           (:free (c d) (bidi-open-isolates lchars c d))
           (:free (a b c d) (bidi-open-isolates (cons a b) c d))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions on the inserted character LCHAR, at the position J + 1,
; and on the character at the position J.

(local
 (define insert-ok-p ((j natp)
                      (lchar bidi-leveled-char-p)
                      (lchars bidi-leveled-char-listp))
   :returns (yes/no booleanp)
   (and (natp j)
        (< j (len lchars))
        (bidi-leveled-char-listp lchars)
        (bidi-leveled-char-p lchar)
        (equal (bidi-leveled-char->level lchar)
               (bidi-leveled-char->level (nth j lchars)))
        (not (bidi-class-isolate-formatting-p
              (bidi-leveled-char->original lchar)))
        (not (bidi-class-isolate-formatting-p
              (bidi-leveled-char->original (nth j lchars)))))
   :hooks nil))

(defrulel insert-ok-p-forward
  (implies (insert-ok-p j lchar lchars)
           (and (natp j)
                (< j (len lchars))
                (bidi-leveled-char-listp lchars)
                (bidi-leveled-char-p lchar)
                (equal (bidi-leveled-char->level lchar)
                       (bidi-leveled-char->level (nth j lchars)))
                (not (bidi-class-isolate-initiator-p
                      (bidi-leveled-char->original lchar)))
                (not (equal (bidi-class-kind
                             (bidi-leveled-char->original lchar))
                            :pop-directional-isolate))
                (not (bidi-class-isolate-initiator-p
                      (bidi-leveled-char->original (nth j lchars))))
                (not (equal (bidi-class-kind
                             (bidi-leveled-char->original (nth j lchars)))
                            :pop-directional-isolate))))
  :rule-classes :forward-chaining
  :enable (insert-ok-p bidi-class-isolate-formatting-p))

(defrulel insert-ok-p-not-formatting
  (implies (insert-ok-p j lchar lchars)
           (not (bidi-class-isolate-formatting-p
                 (bidi-leveled-char->original lchar))))
  :enable insert-ok-p)

; The position in the paragraph without the inserted character
; of a position in the paragraph with it, other than J + 1.

(local
 (define unshift ((q natp) (j natp))
   :returns (p natp :rule-classes (:rewrite :type-prescription))
   (if (<= (nfix q) (nfix j))
       (nfix q)
     (- (nfix q) 1))
   :hooks nil))

;;;;;;;;;;;;;;;;;;;;

; The position that follows a position in its isolating run sequence.

(defrulel bidi-sequence-successor-of-insert-after-nth
  (implies (and (insert-ok-p j lchar lchars)
                (natp q))
           (equal (bidi-sequence-successor q (insert-after-nth j lchar lchars))
                  (if (equal q j)
                      (+ 1 j)
                    (b* ((next? (bidi-sequence-successor (unshift q j) lchars)))
                      (and next?
                           (shift-position next? j))))))
  :enable (bidi-sequence-successor shift-position unshift)
  :cases ((< q j) (equal q j) (equal q (+ 1 j))))

;;;;;;;;;;;;;;;;;;;;

; The positions of an isolating run sequence, from one of them on.

(defrulel bidi-sequence-from-when-too-far
  (implies (<= (len lchars) (nfix position))
           (equal (bidi-sequence-from position lchars)
                  nil))
  :expand (bidi-sequence-from position lchars))

(defrulel bidi-sequence-from-of-insert-after-nth
  (implies (and (insert-ok-p j lchar lchars)
                (natp q))
           (equal (bidi-sequence-from q (insert-after-nth j lchar lchars))
                  (if (equal q (+ 1 j))
                      (cons (+ 1 j)
                            (shift-ins (cdr (bidi-sequence-from j lchars)) j))
                    (shift-ins (bidi-sequence-from (unshift q j) lchars) j))))
  :induct (bidi-sequence-from q (insert-after-nth j lchar lchars))
  :enable (shift-ins shift-position unshift
                     (:induction bidi-sequence-from))
  :expand ((bidi-sequence-from q (insert-after-nth j lchar lchars))
           (bidi-sequence-from j (insert-after-nth j lchar lchars))
           (bidi-sequence-from q lchars)
           (bidi-sequence-from (+ -1 q) lchars)
           (bidi-sequence-from j lchars)))

;;;;;;;;;;;;;;;;;;;;

; The starts of the isolating run sequences.

(defrulel bidi-sequence-start-p-of-insert-after-nth
  (implies (and (insert-ok-p j lchar lchars)
                (natp q))
           (equal (bidi-sequence-start-p q (insert-after-nth j lchar lchars))
                  (and (not (equal q (+ 1 j)))
                       (bidi-sequence-start-p (unshift q j) lchars))))
  :enable (bidi-sequence-start-p unshift)
  :cases ((< q j) (equal q j) (equal q (+ 1 j)) (equal q (+ 2 j))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The positions of a sequence are increasing and in the paragraph.

(local
 (define increasing-p ((positions nat-listp))
   :returns (yes/no booleanp)
   (or (endp positions)
       (endp (cdr positions))
       (and (< (nfix (car positions)) (nfix (cadr positions)))
            (increasing-p (cdr positions))))
   :hooks nil))

(local
 (define all-at-least-p ((positions nat-listp) (bound natp))
   :returns (yes/no booleanp)
   (or (endp positions)
       (and (<= (nfix bound) (nfix (car positions)))
            (all-at-least-p (cdr positions) bound)))
   :hooks nil))

(local
 (define all-below-p ((positions nat-listp) (bound natp))
   :returns (yes/no booleanp)
   (or (endp positions)
       (and (< (nfix (car positions)) (nfix bound))
            (all-below-p (cdr positions) bound)))
   :hooks nil))

(defrulel all-at-least-p-when-lower
  (implies (and (all-at-least-p positions bound)
                (<= (nfix bound1) (nfix bound)))
           (all-at-least-p positions bound1))
  :induct (len positions)
  :enable (all-at-least-p len))

(defrulel car-of-bidi-sequence-from
  (implies (< (nfix p) (len lchars))
           (equal (car (bidi-sequence-from p lchars))
                  (nfix p)))
  :expand (bidi-sequence-from p lchars))

(defrulel consp-of-bidi-sequence-from
  (equal (consp (bidi-sequence-from p lchars))
         (< (nfix p) (len lchars)))
  :expand (bidi-sequence-from p lchars))

(defrulel bidi-sequence-from-facts
  (implies (natp p)
           (and (increasing-p (bidi-sequence-from p lchars))
                (all-at-least-p (bidi-sequence-from p lchars) p)
                (all-below-p (bidi-sequence-from p lchars) (len lchars))))
  :induct (bidi-sequence-from p lchars)
  :enable (bidi-sequence-from increasing-p all-at-least-p all-below-p))

(defrulel all-at-least-p-of-cdr-when-increasing-p
  (implies (and (increasing-p positions)
                (nat-listp positions)
                (consp positions))
           (all-at-least-p (cdr positions) (+ 1 (car positions))))
  :induct (len positions)
  :enable (increasing-p all-at-least-p len))

;;;;;;;;;;;;;;;;;;;;

; The index of a position in a list of positions.

(local
 (define pos-index ((j natp) (positions nat-listp))
   :returns (index natp :rule-classes (:rewrite :type-prescription))
   (cond ((endp positions) 0)
         ((equal (nfix (car positions)) (nfix j)) 0)
         (t (+ 1 (pos-index j (cdr positions)))))
   :hooks nil))

(local
 (define pos-member-p ((j natp) (positions nat-listp))
   :returns (yes/no booleanp)
   (and (consp positions)
        (or (equal (nfix (car positions)) (nfix j))
            (pos-member-p j (cdr positions))))
   :hooks nil))

(defrulel pos-index-upper-bound
  (implies (pos-member-p j positions)
           (< (pos-index j positions) (len positions)))
  :rule-classes :linear
  :induct (len positions)
  :enable (pos-index pos-member-p len))

(defrulel not-pos-member-p-when-all-at-least-p
  (implies (and (all-at-least-p positions bound)
                (< (nfix j) (nfix bound)))
           (not (pos-member-p j positions)))
  :induct (len positions)
  :enable (all-at-least-p pos-member-p len))

(local
 (defun cdr2-list-induct (x y)
   (if (endp x)
       (list x y)
     (cdr2-list-induct (cdr x) (cdr y)))))

(defrulel not-pos-member-p-of-car-and-cdr-when-increasing-p
  (implies (and (increasing-p positions)
                (nat-listp positions)
                (consp positions))
           (not (pos-member-p (car positions) (cdr positions))))
  :use (:instance not-pos-member-p-when-all-at-least-p
                  (positions (cdr positions))
                  (bound (+ 1 (car positions)))
                  (j (car positions))))

(defrulel shift-vals-when-not-pos-member-p
  (implies (and (not (pos-member-p j positions))
                (nat-listp values)
                (equal (len values) (len positions)))
           (equal (shift-vals positions values j)
                  values))
  :induct (cdr2-list-induct positions values)
  :enable (shift-vals pos-member-p len))

(defrulel shift-vals-when-pos-member-p
  (implies (and (natp j)
                (nat-listp positions)
                (increasing-p positions)
                (pos-member-p j positions)
                (nat-listp values)
                (equal (len values) (len positions)))
           (equal (shift-vals positions values j)
                  (dup-nth (pos-index j positions) values)))
  :induct (cdr2-list-induct positions values)
  :enable (shift-vals pos-index pos-member-p increasing-p dup-nth len))

;;;;;;;;;;;;;;;;;;;;

; The characters of a sequence.

(defrulel bidi-leveled-chars-at-of-shift-ins
  (implies (and (insert-ok-p j lchar lchars)
                (nat-listp positions)
                (increasing-p positions))
           (equal (bidi-leveled-chars-at (shift-ins positions j)
                                         (insert-after-nth j lchar lchars))
                  (if (pos-member-p j positions)
                      (insert-after-nth (pos-index j positions)
                                        lchar
                                        (bidi-leveled-chars-at positions
                                                               lchars))
                    (bidi-leveled-chars-at positions lchars))))
  :induct (len positions)
  :enable (shift-ins pos-member-p pos-index increasing-p shift-position len
                     bidi-leveled-chars-at insert-after-nth))

;;;;;;;;;;;;;;;;;;;;

; The resolved levels of a sequence.

(local
 (define insert-resolve-ok-p ((j natp)
                              (lchar bidi-leveled-char-p)
                              (lchars bidi-leveled-char-listp))
   :returns (yes/no booleanp)
   (b* (((bidi-leveled-char base) (nth j lchars)))
     (and (insert-ok-p j lchar lchars)
          (bidi-mark-base-class-p base.class)
          (equal (bidi-bracket-role-kind base.bracket) :none)
          (equal (bidi-bracket-role-kind (bidi-leveled-char->bracket lchar))
                 :none)
          (or (equal (bidi-class-kind (bidi-leveled-char->class lchar))
                     :nonspacing-mark)
              (equal (bidi-leveled-char->class lchar) base.class))))
   :verify-guards nil
   :hooks nil))

(defrulel insert-resolve-ok-p-forward
  (implies (insert-resolve-ok-p j lchar lchars)
           (and (insert-ok-p j lchar lchars)
                (bidi-mark-base-class-p
                 (bidi-leveled-char->class (nth j lchars)))
                (equal (bidi-bracket-role-kind
                        (bidi-leveled-char->bracket (nth j lchars)))
                       :none)
                (equal (bidi-bracket-role-kind
                        (bidi-leveled-char->bracket lchar))
                       :none)
                (or (equal (bidi-class-kind (bidi-leveled-char->class lchar))
                           :nonspacing-mark)
                    (equal (bidi-leveled-char->class lchar)
                           (bidi-leveled-char->class (nth j lchars))))))
  :rule-classes :forward-chaining
  :enable insert-resolve-ok-p)

(defrulel bidi-leveled-char->bracket-when-none
  (implies (equal (bidi-bracket-role-kind (bidi-leveled-char->bracket lchar))
                  :none)
           (equal (bidi-leveled-char->bracket lchar)
                  '(:none)))
  :use (:instance bidi-bracket-role-fix-when-none
                  (x (bidi-leveled-char->bracket lchar)))
  :disable bidi-bracket-role-fix-when-none)

(defrulel bidi-leveled-char-list-classes-of-insert-after-nth
  (equal (bidi-leveled-char-list-classes (insert-after-nth n lchar lchars))
         (insert-after-nth n
                           (bidi-leveled-char->class lchar)
                           (bidi-leveled-char-list-classes lchars)))
  :induct (insert-after-nth n lchar lchars)
  :enable (insert-after-nth bidi-leveled-char-list-classes))

(defrulel bidi-leveled-char-list-brackets-of-insert-after-nth
  (equal (bidi-leveled-char-list-brackets (insert-after-nth n lchar lchars))
         (insert-after-nth n
                           (bidi-leveled-char->bracket lchar)
                           (bidi-leveled-char-list-brackets lchars)))
  :induct (insert-after-nth n lchar lchars)
  :enable (insert-after-nth bidi-leveled-char-list-brackets))

(defrulel nth-of-pos-index-of-bidi-leveled-chars-at
  (implies (and (pos-member-p j positions)
                (natp j)
                (< j (len lchars)))
           (equal (nth (pos-index j positions)
                       (bidi-leveled-chars-at positions lchars))
                  (bidi-leveled-char-fix (nth j lchars))))
  :induct (len positions)
  :enable (pos-member-p pos-index bidi-leveled-chars-at nth len))

(defrulel nth-of-bidi-leveled-char-list-classes
  (implies (< (nfix n) (len lchars))
           (equal (nth n (bidi-leveled-char-list-classes lchars))
                  (bidi-leveled-char->class (nth n lchars))))
  :induct (nth n lchars)
  :enable (bidi-leveled-char-list-classes nth len))

(defrulel nth-of-bidi-leveled-char-list-brackets
  (implies (< (nfix n) (len lchars))
           (equal (nth n (bidi-leveled-char-list-brackets lchars))
                  (bidi-leveled-char->bracket (nth n lchars))))
  :induct (nth n lchars)
  :enable (bidi-leveled-char-list-brackets nth len))

(defrulel len-of-bidi-leveled-char-list-brackets
  (equal (len (bidi-leveled-char-list-brackets lchars))
         (len lchars))
  :induct (len lchars)
  :enable (bidi-leveled-char-list-brackets len))

(defrulel car-of-shift-ins
  (implies (consp positions)
           (equal (car (shift-ins positions j))
                  (shift-position (car positions) j)))
  :enable (shift-ins shift-position))

(defrulel consp-of-shift-ins
  (equal (consp (shift-ins positions j))
         (consp positions))
  :expand (shift-ins positions j))

(defrulel nat-list-last-of-shift-ins
  (implies (and (consp positions)
                (nat-listp positions))
           (equal (nat-list-last (shift-ins positions j))
                  (if (equal (nfix (nat-list-last positions)) (nfix j))
                      (+ 1 (nfix j))
                    (shift-position (nat-list-last positions) j))))
  :induct (len positions)
  :enable (shift-ins nat-list-last len))

(defrulel car-upper-bound-when-increasing-p
  (implies (and (increasing-p positions)
                (nat-listp positions)
                (consp positions))
           (<= (car positions) (nat-list-last positions)))
  :rule-classes :linear
  :induct (len positions)
  :enable (increasing-p nat-list-last len))

(defrulel nat-list-last-upper-bound-when-all-below-p
  (implies (and (all-below-p positions bound)
                (nat-listp positions)
                (consp positions))
           (< (nat-list-last positions) (nfix bound)))
  :rule-classes :linear
  :induct (len positions)
  :enable (all-below-p nat-list-last len))

(defrulel pos-member-p-of-car
  (implies (and (consp positions)
                (nat-listp positions))
           (pos-member-p (car positions) positions))
  :enable pos-member-p)

(defrulel pos-member-p-of-nat-list-last
  (implies (and (consp positions)
                (nat-listp positions))
           (pos-member-p (nat-list-last positions) positions))
  :induct (len positions)
  :enable (pos-member-p nat-list-last len))

(defrulel bidi-resolve-sequence-of-chars-at-of-shift-ins
  (implies (and (insert-resolve-ok-p j lchar lchars)
                (nat-listp positions)
                (consp positions)
                (increasing-p positions)
                (all-below-p positions (len lchars))
                (pos-member-p j positions))
           (b* ((sequence (bidi-leveled-chars-at positions lchars)))
             (equal (bidi-resolve-sequence
                     (insert-after-nth (pos-index j positions)
                                       (bidi-leveled-char->class lchar)
                                       (bidi-leveled-char-list-classes
                                        sequence))
                     (insert-after-nth (pos-index j positions)
                                       '(:none)
                                       (bidi-leveled-char-list-brackets
                                        sequence))
                     sos
                     eos
                     level)
                    (dup-nth (pos-index j positions)
                             (bidi-resolve-sequence
                              (bidi-leveled-char-list-classes sequence)
                              (bidi-leveled-char-list-brackets sequence)
                              sos
                              eos
                              level)))))
  :enable bidi-resolve-sequence-of-insert-after-nth
  :cases ((equal (bidi-class-kind (bidi-leveled-char->class lchar))
                 :nonspacing-mark)
          (equal (bidi-leveled-char->class lchar)
                 (bidi-leveled-char->class (nth j lchars)))))

(defrulel bidi-resolve-sequence-at-of-shift-ins
  (implies (and (insert-resolve-ok-p j lchar lchars)
                (nat-listp positions)
                (consp positions)
                (increasing-p positions)
                (all-below-p positions (len lchars)))
           (equal (bidi-resolve-sequence-at (shift-ins positions j)
                                            (insert-after-nth j lchar lchars)
                                            paragraph-level)
                  (shift-vals positions
                              (bidi-resolve-sequence-at positions
                                                        lchars
                                                        paragraph-level)
                              j)))
  :enable (bidi-resolve-sequence-at
           bidi-level-at
           shift-position))

;;;;;;;;;;;;;;;;;;;;

; Setting the resolved levels of a sequence in the list of levels.

(defrulel nat-list-fix-of-dup-nth
  (equal (nat-list-fix (dup-nth n x))
         (dup-nth n (nat-list-fix x)))
  :induct (dup-nth n x)
  :enable (dup-nth nat-list-fix))

(defrulel nat-list-set-of-dup-nth-before
  (implies (and (natp q)
                (natp j)
                (< q j))
           (equal (nat-list-set q value (dup-nth j levels))
                  (dup-nth j (nat-list-set q value levels))))
  :induct (cdr2-pos-induct-q-j q j levels)
  :enable (nat-list-set dup-nth)
  :prep-lemmas
  ((defun cdr2-pos-induct-q-j (q j levels)
     (if (or (zp q) (endp levels))
         (list q j levels)
       (cdr2-pos-induct-q-j (- q 1) (- j 1) (cdr levels))))))

(defrulel nat-list-set-of-dup-nth-after
  (implies (and (natp q)
                (natp j)
                (< j q)
                (< j (len levels)))
           (equal (nat-list-set (+ 1 q) value (dup-nth j levels))
                  (dup-nth j (nat-list-set q value levels))))
  :induct (cdr2-pos-induct-j-q j q levels)
  :enable (nat-list-set dup-nth len)
  :prep-lemmas
  ((defun cdr2-pos-induct-j-q (j q levels)
     (if (or (zp j) (endp levels))
         (list j q levels)
       (cdr2-pos-induct-j-q (- j 1) (- q 1) (cdr levels))))))

(defrulel nat-list-set-of-dup-nth-at
  (implies (and (natp j)
                (< j (len levels)))
           (equal (nat-list-set (+ 1 j) value
                                (nat-list-set j value (dup-nth j levels)))
                  (dup-nth j (nat-list-set j value levels))))
  :induct (dup-nth j levels)
  :enable (nat-list-set dup-nth len))

(local
 (defun set-list-induct (positions values levels)
   (if (or (endp positions) (endp values))
       (list positions values levels)
     (set-list-induct (cdr positions)
                      (cdr values)
                      (nat-list-set (car positions) (car values) levels)))))

(defrulel nat-list-set-list-of-shift-ins
  (implies (and (natp j)
                (< j (len levels))
                (nat-listp positions)
                (nat-listp values)
                (equal (len values) (len positions)))
           (equal (nat-list-set-list (shift-ins positions j)
                                     (shift-vals positions values j)
                                     (dup-nth j levels))
                  (dup-nth j (nat-list-set-list positions values levels))))
  :induct (set-list-induct positions values levels)
  :enable (nat-list-set-list shift-ins shift-vals shift-position len))

;;;;;;;;;;;;;;;;;;;;

; The levels of all the sequences of the paragraph.

(local
 (define unshift2 ((q natp) (j natp))
   :returns (p natp :rule-classes (:rewrite :type-prescription))
   (if (<= (nfix q) (+ 1 (nfix j)))
       (nfix q)
     (- (nfix q) 1))
   :hooks nil))

(local
 (defun sequences-induct (q j lchar lchars paragraph-level levels)
   (declare (xargs :measure (nfix (- (+ 1 (len lchars)) (nfix q)))
                   :hints (("Goal" :in-theory (enable nfix fix natp
                                                      o-p o-finp o<))))
            (irrelevant paragraph-level levels))
   (b* ((q (nfix q))
        ((unless (< q (+ 1 (len lchars)))) nil)
        ((unless (bidi-sequence-start-p q (insert-after-nth j lchar lchars)))
         (sequences-induct (+ 1 q) j lchar lchars paragraph-level levels))
        (positions (bidi-sequence-from (unshift q j) lchars)))
     (sequences-induct (+ 1 q)
                       j
                       lchar
                       lchars
                       paragraph-level
                       (nat-list-set-list positions
                                          (bidi-resolve-sequence-at
                                           positions
                                           lchars
                                           paragraph-level)
                                          levels)))))

(defrulel bidi-resolve-sequences-from-when-too-far
  (implies (<= (len lchars) (nfix position))
           (equal (bidi-resolve-sequences-from position
                                               lchars
                                               paragraph-level
                                               levels)
                  (nat-list-fix levels)))
  :expand (bidi-resolve-sequences-from position
                                       lchars
                                       paragraph-level
                                       levels))

(defrulel bidi-resolve-sequences-from-of-insert-after-nth-lemma
  (implies (and (insert-resolve-ok-p j lchar lchars)
                (natp q)
                (nat-listp levels)
                (equal (len levels) (len lchars)))
           (equal (bidi-resolve-sequences-from q
                                               (insert-after-nth j lchar lchars)
                                               paragraph-level
                                               (dup-nth j levels))
                  (dup-nth j (bidi-resolve-sequences-from (unshift2 q j)
                                                          lchars
                                                          paragraph-level
                                                          levels))))
  :induct (sequences-induct q j lchar lchars paragraph-level levels)
  :enable (unshift unshift2)
  :expand ((bidi-resolve-sequences-from q
                                        (insert-after-nth j lchar lchars)
                                        paragraph-level
                                        (dup-nth j levels))
           (bidi-resolve-sequences-from q lchars paragraph-level levels)
           (bidi-resolve-sequences-from (+ -1 q)
                                        lchars
                                        paragraph-level
                                        levels)))

(defrulel bidi-leveled-char-list-levels-of-insert-after-nth
  (implies (and (natp j)
                (< j (len lchars))
                (equal (bidi-leveled-char->level lchar)
                       (bidi-leveled-char->level (nth j lchars))))
           (equal (bidi-leveled-char-list-levels
                   (insert-after-nth j lchar lchars))
                  (dup-nth j (bidi-leveled-char-list-levels lchars))))
  :induct (dup-nth j lchars)
  :enable (insert-after-nth dup-nth bidi-leveled-char-list-levels nth len))

(defruled bidi-resolve-sequences-from-of-insert-after-nth
  (implies
   (and (natp j)
        (< j (len lchars))
        (bidi-leveled-char-listp lchars)
        (bidi-leveled-char-p lchar)
        (equal (bidi-leveled-char->level lchar)
               (bidi-leveled-char->level (nth j lchars)))
        (not (bidi-class-isolate-formatting-p
              (bidi-leveled-char->original lchar)))
        (not (bidi-class-isolate-formatting-p
              (bidi-leveled-char->original (nth j lchars))))
        (bidi-mark-base-class-p (bidi-leveled-char->class (nth j lchars)))
        (equal (bidi-bracket-role-kind
                (bidi-leveled-char->bracket (nth j lchars)))
               :none)
        (equal (bidi-bracket-role-kind (bidi-leveled-char->bracket lchar))
               :none)
        (or (equal (bidi-class-kind (bidi-leveled-char->class lchar))
                   :nonspacing-mark)
            (equal (bidi-leveled-char->class lchar)
                   (bidi-leveled-char->class (nth j lchars)))))
   (equal (bidi-resolve-sequences-from
           0
           (insert-after-nth j lchar lchars)
           paragraph-level
           (bidi-leveled-char-list-levels (insert-after-nth j lchar lchars)))
          (dup-nth j (bidi-resolve-sequences-from
                      0
                      lchars
                      paragraph-level
                      (bidi-leveled-char-list-levels lchars)))))
  :enable (insert-resolve-ok-p insert-ok-p unshift2)
  :disable bidi-resolve-sequences-from-of-insert-after-nth-lemma
  :use (:instance bidi-resolve-sequences-from-of-insert-after-nth-lemma
                  (q 0)
                  (levels (bidi-leveled-char-list-levels lchars))))
