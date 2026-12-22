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
(include-book "bidi-display")

(local (include-book "bidi-insertion-lists"))
(local (include-book "bidi-insertion-runs"))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable fix nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems of the book
; bidi-insertion-theorem.lisp, which includes it locally.
;
; It proves that, in a paragraph, a character inserted right after
; a character of class L, R, AL, ON or NSM that is not a bracket,
; when the inserted character is a nonspacing mark that is not a bracket
; or the same as the character before it, gets the level of that
; character, and that no other character changes its level
; (see bidi-paragraph-all-levels-of-insert-after-nth at the end).
;
; The proof follows the steps of the algorithm:
; the paragraph embedding level (rules P2 and P3) does not change;
; rules X1 to X8 give the inserted character the level of the character
; before it and do not change the other levels;
; rule X9 keeps both characters;
; the inserted character is in the isolating run sequence of the
; character before it, right after it, and the other sequences
; are those of the paragraph without it
; (with the positions after it moved up by one);
; the books bidi-insertion-sequence.lisp and bidi-insertion-runs.lisp
; do the rest of the work in the sequences;
; and rule L1 does not change either of the two.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists.

(defrulel bidi-class-listp-of-insert-after-nth
  (implies (and (bidi-class-listp x)
                (bidi-class-p elem))
           (bidi-class-listp (insert-after-nth n elem x)))
  :induct t
  :enable insert-after-nth)

(defrulel bidi-char-list-classes-of-insert-after-nth
  (equal (bidi-char-list-classes (insert-after-nth n char chars))
         (insert-after-nth n
                           (bidi-char->class char)
                           (bidi-char-list-classes chars)))
  :induct (insert-after-nth n char chars)
  :enable (insert-after-nth bidi-char-list-classes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rules P2 and P3, and the first strong class of rule X5c.

(local
 (defun first-strong-induct (n classes depth in-isolate)
   (b* (((when (or (zp n) (endp classes)))
         (list n classes depth in-isolate))
        (class (bidi-class-fix (car classes)))
        (depth (lnfix depth)))
     (cond ((bidi-class-isolate-initiator-p class)
            (first-strong-induct (- n 1) (cdr classes) (+ 1 depth) in-isolate))
           ((equal (bidi-class-kind class) :pop-directional-isolate)
            (cond ((> depth 0)
                   (first-strong-induct (- n 1)
                                        (cdr classes)
                                        (- depth 1)
                                        in-isolate))
                  (in-isolate nil)
                  (t (first-strong-induct (- n 1) (cdr classes) 0 in-isolate))))
           (t (first-strong-induct (- n 1) (cdr classes) depth in-isolate))))))

(defrulel bidi-first-strong-of-insert-after-nth
  (implies (and (natp depth)
                (< (nfix n) (len classes))
                (bidi-mark-base-class-p (nth n classes))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-fix mark)
                           (bidi-class-fix (nth n classes)))))
           (equal (bidi-first-strong (insert-after-nth n mark classes)
                                     depth
                                     in-isolate)
                  (bidi-first-strong classes depth in-isolate)))
  :induct (first-strong-induct n classes depth in-isolate)
  :enable (bidi-mark-base-class-p
           bidi-class-isolate-initiator-p
           bidi-class-strong-p
           nth len)
  :expand ((insert-after-nth n mark classes)
           (:free (d i) (bidi-first-strong classes d i))
           (:free (a b d i) (bidi-first-strong (cons a b) d i))))

(defrulel bidi-first-strong-level-of-insert-after-nth
  (implies (and (< (nfix n) (len classes))
                (bidi-mark-base-class-p (nth n classes))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-fix mark)
                           (bidi-class-fix (nth n classes)))))
           (equal (bidi-first-strong-level (insert-after-nth n mark classes)
                                           in-isolate)
                  (bidi-first-strong-level classes in-isolate)))
  :enable bidi-first-strong-level)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rules X1 to X8.  The state when the rules reach a position.

(local
 (defun explicit-state-at (n classes st paragraph-level)
   (b* (((when (or (zp n) (endp classes))) (explicit-state-fix st))
        ((mv & & st) (bidi-explicit-step (car classes)
                                         (cdr classes)
                                         st
                                         paragraph-level)))
     (explicit-state-at (- n 1) (cdr classes) st paragraph-level))))

(local
 (defun explicit-override-at (n classes st paragraph-level)
   (directional-status->override
    (explicit-state->top
     (explicit-state-at n classes st paragraph-level)))))

(local (in-theory (disable explicit-override-at)))

(defrulel bidi-explicit-levels-from-of-insert-after-nth
  (implies (and (< (nfix n) (len classes))
                (bidi-mark-base-class-p (nth n classes))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-fix mark)
                           (bidi-class-fix (nth n classes)))))
           (b* (((mv levels new-classes)
                 (bidi-explicit-levels-from classes st paragraph-level))
                (override
                 (explicit-override-at n classes st paragraph-level)))
             (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                    (insert-after-nth n mark classes)
                                    st
                                    paragraph-level))
                         (dup-nth n levels))
                  (equal (mv-nth 1 (bidi-explicit-levels-from
                                    (insert-after-nth n mark classes)
                                    st
                                    paragraph-level))
                         (insert-after-nth
                          n
                          (apply-directional-override mark override)
                          new-classes)))))
  :induct (explicit-state-at n classes st paragraph-level)
  :enable (bidi-mark-base-class-p
           bidi-explicit-step
           explicit-override-at
           apply-directional-override
           nth len)
  :expand ((insert-after-nth n mark classes)
           (bidi-explicit-levels-from classes st paragraph-level)
           (:free (a b) (bidi-explicit-levels-from (cons a b)
                                                   st
                                                   paragraph-level))))

(defrulel nth-of-bidi-explicit-levels-from
  (implies (and (< (nfix n) (len classes))
                (bidi-mark-base-class-p (nth n classes)))
           (equal (nth n (mv-nth 1 (bidi-explicit-levels-from
                                    classes
                                    st
                                    paragraph-level)))
                  (apply-directional-override
                   (nth n classes)
                   (explicit-override-at n classes st paragraph-level))))
  :induct (explicit-state-at n classes st paragraph-level)
  :enable (bidi-mark-base-class-p
           bidi-explicit-step
           explicit-override-at
           apply-directional-override
           nth len)
  :expand ((bidi-explicit-levels-from classes st paragraph-level)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters with their explicit levels, and rule X9.

(local
 (defun cdr1-induct (n x)
   (if (or (zp n) (endp x))
       (list n x)
     (cdr1-induct (- n 1) (cdr x)))))

(local
 (defun cdr3-list-induct (x y z)
   (if (endp x)
       (list x y z)
     (cdr3-list-induct (cdr x) (cdr y) (cdr z)))))

(local
 (defun cdr2-induct (n x y)
   (if (or (zp n) (endp x))
       (list n x y)
     (cdr2-induct (- n 1) (cdr x) (cdr y)))))

(local
 (defun cdr3-induct (n x y z)
   (if (or (zp n) (endp x))
       (list n x y z)
     (cdr3-induct (- n 1) (cdr x) (cdr y) (cdr z)))))

(defrulel bidi-leveled-chars-of-insert-after-nth
  (implies (and (< (nfix n) (len chars))
                (equal (len levels) (len chars))
                (equal (len classes) (len chars)))
           (equal (bidi-leveled-chars (insert-after-nth n char chars)
                                      (dup-nth n levels)
                                      (insert-after-nth n class classes))
                  (insert-after-nth
                   n
                   (make-bidi-leveled-char
                    :original (bidi-char->class char)
                    :class class
                    :bracket (bidi-char->bracket char)
                    :level (nth n levels))
                   (bidi-leveled-chars chars levels classes))))
  :induct (cdr3-induct n chars levels classes)
  :enable (insert-after-nth dup-nth nth len)
  :expand ((bidi-leveled-chars chars levels classes)
           (:free (a b c d e f)
                  (bidi-leveled-chars (cons a b) (cons c d) (cons e f)))))

(defrulel nth-of-bidi-leveled-chars
  (implies (and (< (nfix n) (len chars))
                (equal (len levels) (len chars))
                (equal (len classes) (len chars)))
           (equal (nth n (bidi-leveled-chars chars levels classes))
                  (make-bidi-leveled-char
                   :original (bidi-char->class (nth n chars))
                   :class (nth n classes)
                   :bracket (bidi-char->bracket (nth n chars))
                   :level (nth n levels))))
  :induct (cdr3-induct n chars levels classes)
  :enable (nth len)
  :expand ((bidi-leveled-chars chars levels classes)))

(defrulel len-of-bidi-leveled-chars
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars)))
           (equal (len (bidi-leveled-chars chars levels classes))
                  (len chars)))
  :induct (cdr3-list-induct chars levels classes)
  :enable len
  :expand ((bidi-leveled-chars chars levels classes)))

; The number of classes of a list that rule X9 does not remove.

(local
 (define kept-count ((classes bidi-class-listp))
   :returns (count natp :rule-classes (:rewrite :type-prescription))
   (cond ((endp classes) 0)
         ((bidi-class-removed-p (car classes)) (kept-count (cdr classes)))
         (t (+ 1 (kept-count (cdr classes)))))
   :hooks nil))

(defrulel bidi-remove-by-x9-of-insert-after-nth
  (implies (and (< (nfix n) (len lchars))
                (not (bidi-class-removed-p
                      (bidi-leveled-char->original (nth n lchars))))
                (not (bidi-class-removed-p
                      (bidi-leveled-char->original lchar))))
           (equal (bidi-remove-by-x9 (insert-after-nth n lchar lchars))
                  (insert-after-nth
                   (len (bidi-remove-by-x9 (take n lchars)))
                   (bidi-leveled-char-fix lchar)
                   (bidi-remove-by-x9 lchars))))
  :induct (cdr1-induct n lchars)
  :enable (insert-after-nth take nth len bidi-remove-by-x9)
  :expand ((bidi-remove-by-x9 lchars)))

(defrulel nth-of-bidi-remove-by-x9
  (implies (and (< (nfix n) (len lchars))
                (not (bidi-class-removed-p
                      (bidi-leveled-char->original (nth n lchars)))))
           (equal (nth (len (bidi-remove-by-x9 (take n lchars)))
                       (bidi-remove-by-x9 lchars))
                  (bidi-leveled-char-fix (nth n lchars))))
  :induct (cdr1-induct n lchars)
  :enable (take nth len bidi-remove-by-x9))

(defrulel len-of-bidi-remove-by-x9-of-bidi-leveled-chars
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars)))
           (equal (len (bidi-remove-by-x9
                        (bidi-leveled-chars chars levels classes)))
                  (kept-count (bidi-char-list-classes chars))))
  :induct (cdr3-list-induct chars levels classes)
  :enable (kept-count bidi-char-list-classes bidi-remove-by-x9 len)
  :expand ((bidi-leveled-chars chars levels classes)))

(defrulel len-of-bidi-remove-by-x9-of-take-of-bidi-leveled-chars
  (implies (and (equal (len levels) (len chars))
                (equal (len classes) (len chars))
                (<= (nfix n) (len chars)))
           (equal (len (bidi-remove-by-x9
                        (take n (bidi-leveled-chars chars levels classes))))
                  (kept-count (take n (bidi-char-list-classes chars)))))
  :induct (cdr3-induct n chars levels classes)
  :enable (kept-count bidi-char-list-classes bidi-remove-by-x9 len take)
  :expand ((bidi-leveled-chars chars levels classes)))

(defrulel nth-of-bidi-remove-by-x9-of-bidi-leveled-chars
  (implies (and (natp n)
                (< n (len chars))
                (equal (len levels) (len chars))
                (equal (len classes) (len chars))
                (not (bidi-class-removed-p (bidi-char->class (nth n chars)))))
           (equal (nth (kept-count (take n (bidi-char-list-classes chars)))
                       (bidi-remove-by-x9
                        (bidi-leveled-chars chars levels classes)))
                  (bidi-leveled-char-fix
                   (nth n (bidi-leveled-chars chars levels classes)))))
  :disable nth-of-bidi-remove-by-x9
  :use (:instance nth-of-bidi-remove-by-x9
                  (lchars (bidi-leveled-chars chars levels classes))))

(defrulel kept-count-of-take-upper-bound
  (implies (and (natp n)
                (< n (len classes))
                (not (bidi-class-removed-p (nth n classes))))
           (< (kept-count (take n classes))
              (kept-count classes)))
  :rule-classes :linear
  :induct (cdr1-induct n classes)
  :enable (kept-count take nth len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule L1, and the levels of all the characters.

(local
 (define reset-kept-p ((class bidi-class-p))
   :returns (yes/no booleanp)
   (not (or (equal (bidi-class-kind class) :segment-separator)
            (equal (bidi-class-kind class) :paragraph-separator)
            (equal (bidi-class-kind class) :white-space)
            (bidi-class-isolate-formatting-p class)
            (bidi-class-removed-p class)))
   :hooks nil))

(defrulel reset-kept-p-when-bidi-mark-base-class-p
  (implies (bidi-mark-base-class-p class)
           (reset-kept-p class))
  :enable (reset-kept-p
           bidi-mark-base-class-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p
           bidi-class-removed-p))

(defrulel len-of-bidi-reset-levels
  (implies (equal (len levels) (len lchars))
           (equal (len (mv-nth 0 (bidi-reset-levels lchars
                                                    levels
                                                    paragraph-level)))
                  (len lchars)))
  :induct (cdr3-list-induct lchars levels levels)
  :enable len
  :expand ((bidi-reset-levels lchars levels paragraph-level)))

(defrulel bidi-reset-levels-of-insert-after-nth
  (implies (and (< (nfix n) (len lchars))
                (equal (len levels) (len lchars))
                (reset-kept-p (bidi-leveled-char->original (nth n lchars)))
                (reset-kept-p (bidi-leveled-char->original lchar)))
           (b* (((mv new-levels trailing)
                 (bidi-reset-levels lchars levels paragraph-level)))
             (and (equal (mv-nth 0 (bidi-reset-levels
                                    (insert-after-nth n lchar lchars)
                                    (dup-nth n levels)
                                    paragraph-level))
                         (dup-nth n new-levels))
                  (equal (mv-nth 1 (bidi-reset-levels
                                    (insert-after-nth n lchar lchars)
                                    (dup-nth n levels)
                                    paragraph-level))
                         trailing))))
  :induct (cdr2-induct n lchars levels)
  :enable (insert-after-nth dup-nth nth len reset-kept-p)
  :expand ((bidi-reset-levels lchars levels paragraph-level)
           (:free (a b c d) (bidi-reset-levels (cons a b)
                                               (cons c d)
                                               paragraph-level))))

(local
 (defun expand-induct (n originals levels)
   (cond ((or (zp n) (endp originals)) (list n originals levels))
         ((bidi-class-removed-p (car originals))
          (expand-induct (- n 1) (cdr originals) levels))
         (t (expand-induct (- n 1) (cdr originals) (cdr levels))))))

(defrulel bidi-expand-levels-of-insert-after-nth
  (implies (and (< (nfix n) (len originals))
                (equal (len levels) (kept-count originals))
                (not (bidi-class-removed-p (nth n originals)))
                (not (bidi-class-removed-p class)))
           (equal (bidi-expand-levels
                   (insert-after-nth n class originals)
                   (dup-nth (kept-count (take n originals)) levels))
                  (dup-nth n (bidi-expand-levels originals levels))))
  :induct (expand-induct n originals levels)
  :enable (insert-after-nth dup-nth nth len take kept-count)
  :expand ((bidi-expand-levels originals levels)
           (:free (a b c) (bidi-expand-levels (cons a b) c))))

(defrulel natp-of-maybe-natp-fix
  (implies (acl2::maybe-natp-fix x)
           (natp (acl2::maybe-natp-fix x)))
  :enable (acl2::maybe-natp-fix natp nfix))

(defrulel bidi-fill-levels-of-dup-nth
  (implies (natp previous)
           (equal (bidi-fill-levels (dup-nth n levels) previous)
                  (dup-nth n (bidi-fill-levels levels previous))))
  :induct (w5-induct-for-fill n levels previous)
  :enable dup-nth
  :expand ((bidi-fill-levels levels previous)
           (:free (a b c) (bidi-fill-levels (cons a b) c))
           (:free (c) (bidi-fill-levels nil c)))
  :prep-lemmas
  ((defun w5-induct-for-fill (n levels previous)
     (if (or (zp n) (endp levels))
         (list n levels previous)
       (w5-induct-for-fill (- n 1)
                           (cdr levels)
                           (or (acl2::maybe-natp-fix (car levels))
                               (lnfix previous)))))))

(defrulel bidi-reset-all-levels-of-insert-after-nth
  (implies (and (< (nfix n) (len classes))
                (equal (len levels) (len classes))
                (reset-kept-p (nth n classes))
                (reset-kept-p class))
           (b* (((mv new-levels trailing)
                 (bidi-reset-all-levels classes levels paragraph-level)))
             (and (equal (mv-nth 0 (bidi-reset-all-levels
                                    (insert-after-nth n class classes)
                                    (dup-nth n levels)
                                    paragraph-level))
                         (dup-nth n new-levels))
                  (equal (mv-nth 1 (bidi-reset-all-levels
                                    (insert-after-nth n class classes)
                                    (dup-nth n levels)
                                    paragraph-level))
                         trailing))))
  :induct (cdr2-induct n classes levels)
  :enable (insert-after-nth dup-nth nth len reset-kept-p)
  :expand ((bidi-reset-all-levels classes levels paragraph-level)
           (:free (a b c d) (bidi-reset-all-levels (cons a b)
                                                   (cons c d)
                                                   paragraph-level))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions on the two characters, as classes and roles.

(defrulel bidi-char-mark-base-p-forward
  (implies (bidi-char-mark-base-p char)
           (and (bidi-mark-base-class-p (bidi-char->class char))
                (equal (bidi-bracket-role-kind (bidi-char->bracket char))
                       :none)))
  :rule-classes :forward-chaining
  :enable bidi-char-mark-base-p)

(defrulel mark-base-facts
  (implies (bidi-mark-base-class-p class)
           (and (not (bidi-class-removed-p class))
                (not (bidi-class-isolate-formatting-p class))
                (reset-kept-p class)))
  :enable (bidi-mark-base-class-p
           bidi-class-removed-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p))

(defrulel nsm-facts
  (implies (equal (bidi-class-kind class) :nonspacing-mark)
           (and (bidi-mark-base-class-p class)
                (not (bidi-class-removed-p class))
                (not (bidi-class-isolate-formatting-p class))
                (reset-kept-p class)))
  :enable (bidi-mark-base-class-p
           bidi-class-removed-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p
           reset-kept-p))

(defrulel bidi-mark-base-class-p-of-apply-directional-override
  (implies (bidi-mark-base-class-p class)
           (bidi-mark-base-class-p
            (apply-directional-override class override)))
  :enable (apply-directional-override bidi-mark-base-class-p))

(defrulel apply-directional-override-of-insertable
  (implies (or (equal (bidi-class-kind class) :nonspacing-mark)
               (equal class base))
           (or (equal (bidi-class-kind
                       (apply-directional-override class override))
                      :nonspacing-mark)
               (equal (apply-directional-override class override)
                      (apply-directional-override base override))))
  :rule-classes nil
  :enable apply-directional-override)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The paragraph embedding level.

(defrulel nth-of-bidi-char-list-classes
  (implies (< (nfix n) (len chars))
           (equal (nth n (bidi-char-list-classes chars))
                  (bidi-char->class (nth n chars))))
  :induct (nth n chars)
  :enable (bidi-char-list-classes nth len))

(defruled bidi-paragraph-embedding-level-of-insert-after-nth
  (implies (and (natp n)
                (< n (len chars))
                (bidi-char-mark-base-p (nth n chars))
                (bidi-char-insertable-p char (nth n chars)))
           (equal (bidi-paragraph-embedding-level
                   (insert-after-nth n char chars)
                   direction)
                  (bidi-paragraph-embedding-level chars direction)))
  :enable (bidi-paragraph-embedding-level
           bidi-char-insertable-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The levels of a paragraph.

(defrulel bidi-explicit-levels-of-insert-after-nth
  (implies (and (natp n)
                (< n (len classes))
                (bidi-mark-base-class-p (nth n classes))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-fix mark)
                           (bidi-class-fix (nth n classes)))))
           (b* (((mv levels new-classes)
                 (bidi-explicit-levels classes paragraph-level))
                (override
                 (explicit-override-at
                  n
                  classes
                  (make-explicit-state
                   :top (make-directional-status
                         :level paragraph-level
                         :override (directional-override-neutral)
                         :isolate nil)
                   :below nil
                   :overflow-isolates 0
                   :overflow-embeddings 0
                   :valid-isolates 0)
                  paragraph-level)))
             (and (equal (mv-nth 0 (bidi-explicit-levels
                                    (insert-after-nth n mark classes)
                                    paragraph-level))
                         (dup-nth n levels))
                  (equal (mv-nth 1 (bidi-explicit-levels
                                    (insert-after-nth n mark classes)
                                    paragraph-level))
                         (insert-after-nth
                          n
                          (apply-directional-override mark override)
                          new-classes)))))
  :enable bidi-explicit-levels)

(defrulel nth-of-bidi-explicit-levels
  (implies (and (natp n)
                (< n (len classes))
                (bidi-mark-base-class-p (nth n classes)))
           (equal (nth n (mv-nth 1 (bidi-explicit-levels classes
                                                         paragraph-level)))
                  (apply-directional-override
                   (nth n classes)
                   (explicit-override-at
                    n
                    classes
                    (make-explicit-state
                     :top (make-directional-status
                           :level paragraph-level
                           :override (directional-override-neutral)
                           :isolate nil)
                     :below nil
                     :overflow-isolates 0
                     :overflow-embeddings 0
                     :valid-isolates 0)
                    paragraph-level))))
  :enable bidi-explicit-levels)

; A character inserted with the class of the character before it
; and no role in a bracket pair is that character, as the algorithm sees it.

(defrulel bidi-char-list-fix-of-insert-after-nth
  (equal (bidi-char-list-fix (insert-after-nth n char chars))
         (insert-after-nth n (bidi-char-fix char) (bidi-char-list-fix chars)))
  :induct (insert-after-nth n char chars)
  :enable insert-after-nth)

(defruledl equal-of-bidi-char-fix-and-bidi-char-fix
  (equal (equal (bidi-char-fix a) (bidi-char-fix b))
         (and (equal (bidi-char->class a) (bidi-char->class b))
              (equal (bidi-char->bracket a) (bidi-char->bracket b))))
  :enable (bidi-char-fix bidi-char->class bidi-char->bracket))

(defrulel bidi-char->bracket-when-none
  (implies (equal (bidi-bracket-role-kind (bidi-char->bracket char))
                  :none)
           (equal (bidi-char->bracket char)
                  '(:none)))
  :use (:instance bidi-bracket-role-fix-when-none
                  (x (bidi-char->bracket char)))
  :disable bidi-bracket-role-fix-when-none)

(defrulel bidi-char-fix-when-same-class-and-no-bracket
  (implies (and (equal (bidi-char->class char) (bidi-char->class base))
                (equal (bidi-bracket-role-kind (bidi-char->bracket char))
                       :none)
                (equal (bidi-bracket-role-kind (bidi-char->bracket base))
                       :none))
           (equal (bidi-char-fix char)
                  (bidi-char-fix base)))
  :rule-classes nil
  :enable equal-of-bidi-char-fix-and-bidi-char-fix)

(defruled bidi-paragraph-levels-of-insert-after-nth-mark
  (implies (and (natp n)
                (< n (len chars))
                (bidi-char-mark-base-p (nth n chars))
                (equal (bidi-class-kind (bidi-char->class char))
                       :nonspacing-mark)
                (equal (bidi-bracket-role-kind (bidi-char->bracket char))
                       :none))
           (equal (bidi-paragraph-levels (insert-after-nth n char chars)
                                         paragraph-level)
                  (dup-nth n (bidi-paragraph-levels chars paragraph-level))))
  :enable (bidi-paragraph-levels
           bidi-resolve-sequences-from-of-insert-after-nth)
  :use ((:instance apply-directional-override-of-insertable
                   (class (bidi-char->class char))
                   (base (bidi-char->class (nth n chars)))
                   (override
                    (explicit-override-at
                     n
                     (bidi-char-list-classes chars)
                     (make-explicit-state
                      :top (make-directional-status
                            :level paragraph-level
                            :override (directional-override-neutral)
                            :isolate nil)
                      :below nil
                      :overflow-isolates 0
                      :overflow-embeddings 0
                      :valid-isolates 0)
                     paragraph-level)))))

(defruled bidi-paragraph-levels-of-dup-nth
  (implies (and (natp n)
                (< n (len chars))
                (bidi-char-mark-base-p (nth n chars)))
           (equal (bidi-paragraph-levels
                   (insert-after-nth n (nth n chars) chars)
                   paragraph-level)
                  (dup-nth n (bidi-paragraph-levels chars paragraph-level))))
  :enable (bidi-paragraph-levels
           bidi-resolve-sequences-from-of-insert-after-nth))

(defruled bidi-paragraph-levels-of-insert-after-nth
  (implies (and (natp n)
                (< n (len chars))
                (bidi-char-mark-base-p (nth n chars))
                (bidi-char-insertable-p char (nth n chars)))
           (equal (bidi-paragraph-levels (insert-after-nth n char chars)
                                         paragraph-level)
                  (dup-nth n (bidi-paragraph-levels chars paragraph-level))))
  :enable (bidi-char-insertable-p
           bidi-paragraph-levels-of-insert-after-nth-mark)
  :use ((:instance bidi-paragraph-levels-of-dup-nth)
        (:instance bidi-char-fix-when-same-class-and-no-bracket
                   (base (nth n chars)))
        (:instance bidi-paragraph-levels-of-bidi-char-list-fix-chars
                   (chars (insert-after-nth n char chars)))
        (:instance bidi-paragraph-levels-of-bidi-char-list-fix-chars
                   (chars (insert-after-nth n (nth n chars) chars))))
  :disable (bidi-paragraph-levels-of-bidi-char-list-fix-chars
            equal-of-bidi-char-fix-and-bidi-char-fix))

(defruled bidi-paragraph-all-levels-of-insert-after-nth
  (implies (and (natp n)
                (< n (len chars))
                (natp paragraph-level)
                (bidi-char-mark-base-p (nth n chars))
                (bidi-char-insertable-p char (nth n chars)))
           (equal (bidi-paragraph-all-levels (insert-after-nth n char chars)
                                             paragraph-level)
                  (dup-nth n (bidi-paragraph-all-levels chars
                                                        paragraph-level))))
  :enable (bidi-paragraph-all-levels
           bidi-paragraph-levels-of-insert-after-nth
           bidi-char-insertable-p))
