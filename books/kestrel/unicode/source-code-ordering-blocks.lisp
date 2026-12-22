; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-ordering")
(include-book "bidi-isolated-blocks")

(local (include-book "bidi-reordering-pairs"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))
(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorem
; of the book source-code-ordering-theorem.lisp, which includes it locally.
; See that book for the outline of the proof.
;
; The book bidi-isolated-blocks.lisp gives the levels of a line of blocks:
; an isolate initiator AI, then blocks, each one an isolate initiator,
; a content of plain classes and a PDI, then a last PDI.
; This book proves that the algorithm displays the characters
; of the contents of such a line in the basic ordering of the blocks
; (theorem BIDI-BLOCKS-ORDER-OF-LINE):
; each content in the order that it has as a paragraph of its own,
; the blocks from left to right if AI is LRI
; and from right to left if AI is RLI (function BIDI-BLOCKS-ORDER).
; The condition (function BIDI-BLOCKS-AGREE-P) is on each block
; in which rule L1 gives the paragraph embedding level to a character
; (function BIDI-RESET-IN-CLASSES-P): that level must be
; the paragraph embedding level of the block as a paragraph of its own
; (function BIDI-BLOCK-PARAGRAPH-LEVEL), and its direction that of AI.
;
; The proof compares the two orders on each pair of characters,
; with the theorem of the book bidi-reordering-pairs.lisp:
; the first of two characters is displayed before the second
; exactly when the lowest level from the one to the other is even.
;
; - Two characters of the same block.  Each level of the block in the line
;   is the level in the block alone plus an even number,
;   or both are the paragraph embedding level.  So the lowest level
;   between the two characters has the same parity in both.
;
; - Two characters of different blocks.  The PDI after the block
;   of the first one is between them, at the level LOUT
;   or at the paragraph embedding level.  Every level between them
;   is LOUT or higher, or it is the paragraph embedding level;
;   in the last case rule L1 has changed the level of a character
;   of a block, so the condition gives that level the direction of AI,
;   which LOUT has too.
;
; Two lists without duplicates that have the same elements
; and that put the elements of each pair in the same order are equal
; (theorem ORDERS-EQUAL-BY-PAIRS).

(local (in-theory (enable fix)))

(defrulel nfix-when-natp-local
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

(defrulel bidi-level-option-listp-when-nat-listp
  (implies (nat-listp x)
           (bidi-level-option-listp x))
  :induct (len x)
  :enable (len bidi-level-option-listp nat-listp))

(local
 (defun two-lists (x y)
   (if (or (atom x) (atom y))
       (list x y)
     (two-lists (cdr x) (cdr y)))))

(defrulel len-of-bidi-reset-classes
  (implies (equal (len levels) (len classes))
           (equal (len (bidi-reset-classes classes levels pl flag))
                  (len classes)))
  :induct (two-lists classes levels)
  :enable (len bidi-reset-classes))

(defrulel len-of-bidi-plain-final
  (equal (len (bidi-plain-final chars level))
         (len chars))
  :enable (bidi-plain-final bidi-plain-resolved))

;;;;;;;;;;;;;;;;;;;; the basic ordering of blocks

(define bidi-block-paragraph-level ((block bidi-block-p))
  :returns (level natp :rule-classes (:rewrite :type-prescription))
  (if (bidi-isolate-rtl-p (bidi-char->class (car block))
                          (bidi-char-list-classes (cdr block)))
      1
    0)
  :guard-hints (("Goal" :in-theory (enable bidi-block-p)))
  :hooks nil)

(define bidi-blocks-count ((blocks bidi-block-listp))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  (if (endp blocks)
      0
    (+ (len (cdar blocks))
       (bidi-blocks-count (cdr blocks))))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

(define bidi-blocks-order ((blocks bidi-block-listp)
                           (rtl booleanp)
                           (position natp))
  :returns (positions nat-listp)
  (b* (((when (endp blocks)) nil)
       (position (lnfix position))
       (content (cdar blocks))
       (first (nat-list-add
               (bidi-order-of-levels
                (bidi-plain-final content
                                  (bidi-block-paragraph-level (car blocks))))
               position))
       (rest (bidi-blocks-order (cdr blocks)
                                rtl
                                (+ position (len content)))))
    (if rtl
        (append rest first)
      (append first rest)))
  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

(define bidi-blocks-origins ((blocks bidi-block-listp) (position natp))
  :returns (origins source-origin-listp)
  (b* (((when (endp blocks)) nil)
       (position (lnfix position))
       (n (len (cdar blocks))))
    (cons nil
          (append (source-origins-from n position)
                  (cons nil
                        (bidi-blocks-origins (cdr blocks) (+ position n))))))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

(define bidi-reset-in-classes-p ((classes bidi-class-listp) (flag booleanp))
  :returns (yes/no booleanp)
  (cond ((endp classes) nil)
        ((or (equal (bidi-class-kind (car classes)) :segment-separator)
             (equal (bidi-class-kind (car classes)) :paragraph-separator))
         t)
        ((or (equal (bidi-class-kind (car classes)) :white-space)
             (bidi-class-isolate-formatting-p (car classes)))
         (or (bidi-trailing-flag (cdr classes) flag)
             (bidi-reset-in-classes-p (cdr classes) flag)))
        (t (bidi-reset-in-classes-p (cdr classes) flag)))
  :hooks nil)

(define bidi-blocks-agree-p ((blocks bidi-block-listp)
                             (pl natp)
                             (rtl booleanp)
                             (flag booleanp))
  :returns (yes/no booleanp)
  (or (endp blocks)
      (and (or (not (bidi-reset-in-classes-p
                     (bidi-char-list-classes (cdar blocks))
                     (bidi-blocks-trailing-flag (cdr blocks) flag)))
               (and (equal (bidi-block-paragraph-level (car blocks))
                           (lnfix pl))
                    (equal (evenp (lnfix pl))
                           (not rtl))))
           (bidi-blocks-agree-p (cdr blocks) pl rtl flag)))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

(local (in-theory (enable bidi-block-paragraph-level
                          bidi-blocks-count
                          bidi-blocks-order
                          bidi-blocks-origins
                          bidi-reset-in-classes-p
                          bidi-blocks-agree-p)))

;;;;;;;;;;;;;;;;;;;; two orders with the same pairs are equal

(local
 (defun before (a b l)
   (cond ((atom l) nil)
         ((equal (car l) a) (and (member-equal b (cdr l)) t))
         (t (before a b (cdr l))))))

(defrulel bidi-displayed-before-p-is-before
  (implies (and (natp x)
                (natp y)
                (nat-listp order))
           (equal (bidi-displayed-before-p x y order)
                  (before x y order)))
  :induct (len order)
  :enable (bidi-displayed-before-p len))

(defrulel before-of-append
  (equal (before a b (append x y))
         (if (member-equal a x)
             (or (before a b x)
                 (and (member-equal b y) t))
           (before a b y)))
  :induct (len x)
  :enable (len append))

(defrulel members-when-before
  (implies (before a b l)
           (and (member-equal a l)
                (member-equal b l)))
  :induct (len l)
  :enable len)

(local
 (defun order-diff (l1 l2)
   (cond ((and (atom l1) (atom l2)) nil)
         ((atom l1) (cons nil (car l2)))
         ((atom l2) (cons (car l1) nil))
         ((equal (car l1) (car l2)) (order-diff (cdr l1) (cdr l2)))
         (t (cons (car l1) (car l2))))))

(defruledl orders-equal-by-pairs
  (implies (and (no-duplicatesp-equal l1)
                (no-duplicatesp-equal l2)
                (true-listp l1)
                (true-listp l2)
                (not (equal l1 l2)))
           (b* ((a (car (order-diff l1 l2)))
                (b (cdr (order-diff l1 l2))))
             (or (and (member-equal a l1)
                      (not (member-equal a l2)))
                 (and (member-equal b l2)
                      (not (member-equal b l1)))
                 (and (member-equal a l1)
                      (member-equal b l1)
                      (member-equal a l2)
                      (member-equal b l2)
                      (not (equal a b))
                      (before a b l1)
                      (not (before a b l2))))))
  :induct (order-diff l1 l2)
  :enable (len no-duplicatesp-equal))

;;;;;;;;;;;;;;;;;;;; the positions of an order

(defrulel member-of-bidi-positions-with-level-when-nat-listp
  (implies (and (nat-listp levels)
                (natp s))
           (iff (member-equal x (bidi-positions-with-level levels s))
                (and (natp x)
                     (<= s x)
                     (< x (+ s (len levels))))))
  :induct (bidi-positions-with-level levels s)
  :enable (bidi-positions-with-level len nat-listp))

(defrulel member-of-bidi-order-of-levels-when-nat-listp
  (implies (nat-listp levels)
           (iff (member-equal x (bidi-order-of-levels levels))
                (and (natp x)
                     (< x (len levels))))))

(defrulel no-duplicatesp-equal-of-bidi-order-of-levels
  (no-duplicatesp-equal (bidi-order-of-levels levels)))

(defrulel member-of-nat-list-add
  (implies (and (nat-listp l)
                (natp s)
                (natp x))
           (iff (member-equal x (nat-list-add l s))
                (and (<= s x)
                     (member-equal (- x s) l))))
  :induct (len l)
  :enable (len nat-list-add nat-listp))

(defrulel no-duplicatesp-equal-of-nat-list-add
  (implies (and (nat-listp l)
                (natp s)
                (no-duplicatesp-equal l))
           (no-duplicatesp-equal (nat-list-add l s)))
  :induct (len l)
  :enable (len nat-list-add nat-listp no-duplicatesp-equal))

(defrulel before-of-nat-list-add
  (implies (and (nat-listp l)
                (natp s)
                (natp a)
                (natp b)
                (<= s a)
                (<= s b))
           (equal (before a b (nat-list-add l s))
                  (before (- a s) (- b s) l)))
  :induct (len l)
  :enable (len nat-list-add nat-listp))

(defrulel member-of-bidi-blocks-order
  (implies (and (natp s)
                (natp x))
           (iff (member-equal x (bidi-blocks-order blocks rtl s))
                (and (<= s x)
                     (< x (+ s (bidi-blocks-count blocks))))))
  :induct (bidi-blocks-order blocks rtl s))

(local
 (defun nats-below-p (l k)
   (or (atom l)
       (and (< (car l) k)
            (nats-below-p (cdr l) k)))))

(local
 (defun below-bad (l k)
   (cond ((atom l) nil)
         ((< (car l) k) (below-bad (cdr l) k))
         (t (car l)))))

(defruledl nats-below-p-by-bad
  (implies (not (nats-below-p l k))
           (and (member-equal (below-bad l k) l)
                (not (< (below-bad l k) k))))
  :induct (len l)
  :enable len)

(defrulel natp-when-member-of-nat-listp
  (implies (and (member-equal x l)
                (nat-listp l))
           (natp x))
  :induct (len l)
  :enable (len nat-listp))

(defrulel nats-below-p-of-shifted-order
  (implies (and (nat-listp levels)
                (natp s))
           (nats-below-p (nat-list-add (bidi-order-of-levels levels) s)
                         (+ s (len levels))))
  :use (:instance nats-below-p-by-bad
                  (l (nat-list-add (bidi-order-of-levels levels) s))
                  (k (+ s (len levels))))
  :cases ((natp (below-bad (nat-list-add (bidi-order-of-levels levels) s)
                           (+ s (len levels))))))

(defrulel not-intersectp-equal-of-low-and-bidi-blocks-order
  (implies (and (nats-below-p l k)
                (nat-listp l)
                (natp s)
                (<= k s))
           (and (not (intersectp-equal l (bidi-blocks-order blocks rtl s)))
                (not (intersectp-equal (bidi-blocks-order blocks rtl s) l))))
  :induct (len l)
  :enable (len intersectp-equal nat-listp)
  :disable bidi-blocks-order)

(defrulel no-duplicatesp-equal-of-append-local
  (equal (no-duplicatesp-equal (append x y))
         (and (no-duplicatesp-equal x)
              (no-duplicatesp-equal y)
              (not (intersectp-equal x y))))
  :induct (len x)
  :enable (len append no-duplicatesp-equal intersectp-equal))

(defrulel no-duplicatesp-equal-of-bidi-blocks-order
  (implies (natp s)
           (no-duplicatesp-equal (bidi-blocks-order blocks rtl s)))
  :induct (bidi-blocks-order blocks rtl s)
  :disable (not-intersectp-equal-of-low-and-bidi-blocks-order
            nats-below-p-of-shifted-order)
  :hints ('(:use ((:instance not-intersectp-equal-of-low-and-bidi-blocks-order
                             (l (nat-list-add
                                 (bidi-order-of-levels
                                  (bidi-plain-final
                                   (cdar blocks)
                                   (bidi-block-paragraph-level (car blocks))))
                                 s))
                             (k (+ s (len (cdar blocks))))
                             (blocks (cdr blocks))
                             (s (+ s (len (cdar blocks)))))
                  (:instance nats-below-p-of-shifted-order
                             (levels (bidi-plain-final
                                      (cdar blocks)
                                      (bidi-block-paragraph-level
                                       (car blocks)))))))))

;;;;;;;;;;;;;;;;;;;; the origins of the characters at a list of positions

; The function SOURCE-ORIGINS-OF-POSITIONS without its fixers.
(local
 (defun sop (l origins)
   (cond ((atom l) nil)
         ((nth (car l) origins)
          (cons (nth (car l) origins)
                (sop (cdr l) origins)))
         (t (sop (cdr l) origins)))))

(defrulel source-origins-of-positions-is-sop
  (implies (and (nat-listp l)
                (source-origin-listp origins))
           (equal (source-origins-of-positions l origins)
                  (sop l origins)))
  :induct (len l)
  :enable (len source-origins-of-positions nat-listp))

; The position of the first origin that is A.
(local
 (defun origin-position (a origins)
   (cond ((atom origins) 0)
         ((equal (car origins) a) 0)
         (t (+ 1 (origin-position a (cdr origins)))))))

; The origins that are not NIL are increasing, from LO on.
(local
 (defun origins-increasing-p (origins lo)
   (cond ((atom origins) t)
         ((car origins)
          (and (natp (car origins))
               (<= lo (car origins))
               (origins-increasing-p (cdr origins) (+ 1 (car origins)))))
         (t (origins-increasing-p (cdr origins) lo)))))

(local
 (defun nth-induction (q l)
   (if (or (zp q) (atom l))
       (list q l)
     (nth-induction (- q 1) (cdr l)))))

(defrulel nth-lower-bound-when-origins-increasing-p
  (implies (and (origins-increasing-p origins lo)
                (natp lo)
                (nth q origins))
           (<= lo (nth q origins)))
  :rule-classes ((:linear :trigger-terms ((nth q origins))))
  :induct (origins-induction q origins lo)
  :enable nth
  :prep-lemmas
  ((defun origins-induction (q origins lo)
     (cond ((or (zp q) (atom origins)) (list q origins lo))
           ((car origins)
            (origins-induction (- q 1) (cdr origins) (+ 1 (car origins))))
           (t (origins-induction (- q 1) (cdr origins) lo))))))

(defrulel nth-of-origin-position
  (implies (member-equal a origins)
           (equal (nth (origin-position a origins) origins)
                  a))
  :induct (len origins)
  :enable (len nth))

(defrulel origin-position-of-nth
  (implies (and (origins-increasing-p origins lo)
                (natp lo)
                (natp q)
                (< q (len origins))
                (nth q origins))
           (equal (origin-position (nth q origins) origins)
                  q))
  :induct (origins-induction q origins lo)
  :enable (nth len)
  :hints ('(:use ((:instance nth-lower-bound-when-origins-increasing-p
                             (q (- q 1))
                             (origins (cdr origins))
                             (lo (+ 1 (car origins)))))))
  :prep-lemmas
  ((defun origins-induction (q origins lo)
     (cond ((or (zp q) (atom origins)) (list q origins lo))
           ((car origins)
            (origins-induction (- q 1) (cdr origins) (+ 1 (car origins))))
           (t (origins-induction (- q 1) (cdr origins) lo))))))

(defrulel member-of-nth-local
  (implies (and (natp q)
                (< q (len l)))
           (member-equal (nth q l) l))
  :induct (nth-induction q l)
  :enable (nth len))

(defrulel member-of-sop
  (implies (and (origins-increasing-p origins lo)
                (natp lo)
                (nats-below-p l (len origins))
                (nat-listp l)
                b
                (member-equal b origins))
           (iff (member-equal b (sop l origins))
                (member-equal (origin-position b origins) l)))
  :induct (len l)
  :enable (len nat-listp))

(defrulel no-duplicatesp-equal-of-sop
  (implies (and (origins-increasing-p origins lo)
                (natp lo)
                (nats-below-p l (len origins))
                (nat-listp l)
                (no-duplicatesp-equal l))
           (no-duplicatesp-equal (sop l origins)))
  :induct (len l)
  :enable (len nat-listp no-duplicatesp-equal))

(defrulel before-of-sop
  (implies (and (origins-increasing-p origins lo)
                (natp lo)
                (nats-below-p l (len origins))
                (nat-listp l)
                a
                b
                (member-equal a origins)
                (member-equal b origins))
           (equal (before a b (sop l origins))
                  (before (origin-position a origins)
                          (origin-position b origins)
                          l)))
  :induct (len l)
  :enable (len nat-listp))

(defrulel member-of-sop-forward
  (implies (and (member-equal a (sop l origins))
                (nats-below-p l (len origins))
                (nat-listp l))
           (and a
                (member-equal a origins)))
  :rule-classes nil
  :induct (len l)
  :enable (len nat-listp))

;;;;;;;;;;;;;;;;;;;; the origins of the characters of the line

(defrulel member-of-source-origins-from
  (implies (and (natp s)
                a)
           (iff (member-equal a (source-origins-from n s))
                (and (natp a)
                     (<= s a)
                     (< a (+ s (nfix n))))))
  :induct (source-origins-from n s)
  :enable (source-origins-from nfix))

(defrulel member-of-bidi-blocks-origins
  (implies (and (natp s)
                a)
           (iff (member-equal a (bidi-blocks-origins blocks s))
                (and (natp a)
                     (<= s a)
                     (< a (+ s (bidi-blocks-count blocks))))))
  :induct (bidi-blocks-origins blocks s))

(defrulel origins-increasing-p-of-append-of-source-origins-from
  (implies (natp s)
           (equal (origins-increasing-p (append (source-origins-from n s) y)
                                        s)
                  (origins-increasing-p y (+ s (nfix n)))))
  :induct (source-origins-from n s)
  :enable (source-origins-from nfix))

(defrulel origins-increasing-p-of-append-of-bidi-blocks-origins
  (implies (natp s)
           (equal (origins-increasing-p
                   (append (bidi-blocks-origins blocks s) y)
                   s)
                  (origins-increasing-p y
                                        (+ s (bidi-blocks-count blocks)))))
  :induct (bidi-blocks-origins blocks s))

(local
 (defun line-origins (blocks)
   (cons nil
         (append (bidi-blocks-origins blocks 0)
                 (list nil)))))

; The position, among the characters of the blocks with their isolates,
; of the character that was at the position A.
(local
 (defun seg-pos (a blocks s)
   (cond ((atom blocks) 0)
         ((< a (+ s (len (cdar blocks))))
          (+ 1 (- a s)))
         (t (+ 2
               (len (cdar blocks))
               (seg-pos a (cdr blocks) (+ s (len (cdar blocks)))))))))

; The number of characters of the blocks with their isolates.
(local
 (defun segs-len (blocks)
   (if (atom blocks)
       0
     (+ 2 (len (cdar blocks)) (segs-len (cdr blocks))))))

(defrulel len-of-bidi-blocks-origins
  (equal (len (bidi-blocks-origins blocks s))
         (segs-len blocks))
  :induct (bidi-blocks-origins blocks s)
  :enable len)

(defrulel natp-of-seg-pos
  (implies (and (natp a)
                (natp s)
                (<= s a))
           (natp (seg-pos a blocks s)))
  :rule-classes (:rewrite :type-prescription)
  :induct (seg-pos a blocks s))

(defrulel seg-pos-bound
  (implies (and (natp a)
                (natp s)
                (<= s a)
                (< a (+ s (bidi-blocks-count blocks))))
           (< (seg-pos a blocks s) (segs-len blocks)))
  :rule-classes :linear
  :induct (seg-pos a blocks s))

(defrulel seg-pos-is-increasing
  (implies (and (natp a)
                (natp b)
                (natp s)
                (<= s a)
                (< a b)
                (< b (+ s (bidi-blocks-count blocks))))
           (< (seg-pos a blocks s) (seg-pos b blocks s)))
  :rule-classes :linear
  :induct (seg-pos a blocks s)
  :expand ((seg-pos b blocks s)))

(defrulel nth-of-source-origins-from
  (implies (and (natp k)
                (natp s)
                (< k (nfix n)))
           (equal (nth k (source-origins-from n s))
                  (+ s k)))
  :induct (ind k n s)
  :enable (source-origins-from nth nfix)
  :expand ((source-origins-from n s))
  :prep-lemmas
  ((defun ind (k n s)
     (if (or (zp k) (zp n))
         (list k n s)
       (ind (- k 1) (- n 1) (+ 1 s))))))

(defrulel nth-of-cons-when-natp
  (implies (natp n)
           (equal (nth n (cons a x))
                  (if (equal n 0)
                      a
                    (nth (- n 1) x))))
  :enable (nth natp))

(defrulel nth-of-seg-pos-of-bidi-blocks-origins
  (implies (and (natp a)
                (natp s)
                (<= s a)
                (< a (+ s (bidi-blocks-count blocks))))
           (equal (nth (seg-pos a blocks s)
                       (bidi-blocks-origins blocks s))
                  a))
  :induct (seg-pos a blocks s))

(defruledl origin-position-in-line-origins
  (implies (and (natp a)
                (< a (bidi-blocks-count blocks)))
           (equal (origin-position a (line-origins blocks))
                  (+ 1 (seg-pos a blocks 0))))
  :use (:instance origin-position-of-nth
                  (origins (line-origins blocks))
                  (lo 0)
                  (q (+ 1 (seg-pos a blocks 0))))
  :enable len
  :disable origin-position-of-nth)

;;;;;;;;;;;;;;;;;;;; the lowest level of a range of positions

; The lowest of the first N+1 levels.
(local
 (defun low-first (n l)
   (if (zp n)
       (car l)
     (let ((rest (low-first (- n 1) (cdr l))))
       (if (< (car l) rest)
           (car l)
         rest)))))

; The lowest of the levels from the position X to the position Y.
(local
 (defun low-between (x y l)
   (if (zp x)
       (low-first y l)
     (low-between (- x 1) (- y 1) (cdr l)))))

(defrulel natp-of-low-first
  (implies (and (nat-listp l)
                (natp n)
                (< n (len l)))
           (natp (low-first n l)))
  :rule-classes (:rewrite :type-prescription)
  :induct (low-first n l)
  :enable (len nat-listp))

(defrulel natp-of-low-between
  (implies (and (nat-listp l)
                (natp x)
                (natp y)
                (<= x y)
                (< y (len l)))
           (natp (low-between x y l)))
  :rule-classes (:rewrite :type-prescription)
  :induct (low-between x y l)
  :enable (len nat-listp))

(defrulel bidi-lowest-level-of-take
  (implies (and (nat-listp l)
                (natp n)
                (< n (len l)))
           (equal (bidi-lowest-level (take (+ 1 n) l))
                  (low-first n l)))
  :induct (low-first n l)
  :enable (len nat-listp bidi-lowest-level take min)
  :expand ((take 1 l)
           (take (+ 1 n) l)))

(defruledl low-between-in-terms-of-nthcdr
  (implies (and (natp x)
                (natp y)
                (<= x y))
           (equal (low-between x y l)
                  (low-first (- y x) (nthcdr x l))))
  :induct (low-between x y l)
  :enable nthcdr)

(defrulel nat-listp-of-nthcdr-local
  (implies (nat-listp l)
           (nat-listp (nthcdr n l)))
  :induct (nthcdr n l)
  :enable (nthcdr nat-listp))

(defrulel bidi-lowest-level-between-is-low-between
  (implies (and (nat-listp levels)
                (natp x)
                (natp y)
                (<= x y)
                (< y (len levels)))
           (equal (bidi-lowest-level-between x y levels)
                  (low-between x y levels)))
  :enable (bidi-lowest-level-between
           low-between-in-terms-of-nthcdr
           nfix)
  :use (:instance bidi-lowest-level-of-take
                  (n (- y x))
                  (l (nthcdr x levels)))
  :disable bidi-lowest-level-of-take)

(defrulel low-between-of-cons
  (implies (and (natp x)
                (natp y)
                (< 0 x))
           (equal (low-between x y (cons c l))
                  (low-between (- x 1) (- y 1) l)))
  :expand ((low-between x y (cons c l))))

(defrulel low-between-of-append-after
  (implies (and (natp x)
                (natp y)
                (<= x y)
                (<= (len p) x))
           (equal (low-between x y (append p l))
                  (low-between (- x (len p)) (- y (len p)) l)))
  :induct (ind x y p)
  :enable (len append)
  :prep-lemmas
  ((defun ind (x y p)
     (if (atom p)
         (list x y)
       (ind (- x 1) (- y 1) (cdr p))))))

(defrulel low-first-of-append-before
  (implies (and (natp n)
                (< n (len l)))
           (equal (low-first n (append l q))
                  (low-first n l)))
  :induct (low-first n l)
  :enable (len append))

(defrulel low-between-of-append-before
  (implies (and (natp x)
                (natp y)
                (<= x y)
                (< y (len l)))
           (equal (low-between x y (append l q))
                  (low-between x y l)))
  :induct (low-between x y l)
  :enable (len append))

(defrulel low-first-upper-bound
  (implies (and (nat-listp l)
                (natp z)
                (natp n)
                (<= z n)
                (< n (len l)))
           (<= (low-first n l) (nth z l)))
  :rule-classes nil
  :induct (ind z n l)
  :enable (len nat-listp nth)
  :prep-lemmas
  ((defun ind (z n l)
     (if (or (zp z) (zp n))
         (list z n l)
       (ind (- z 1) (- n 1) (cdr l))))
   (defrule low-first-at-most-car
     (implies (and (nat-listp l)
                   (natp n)
                   (< n (len l)))
              (<= (low-first n l) (car l)))
     :rule-classes :linear
     :expand ((low-first n l))
     :enable (len nat-listp))))

(defruledl low-between-upper-bound
  (implies (and (nat-listp l)
                (natp x)
                (natp z)
                (natp y)
                (<= x z)
                (<= z y)
                (< y (len l)))
           (<= (low-between x y l) (nth z l)))
  :induct (ind x z y l)
  :enable (len nat-listp nth)
  :hints ('(:use ((:instance low-first-upper-bound (n y)))))
  :prep-lemmas
  ((defun ind (x z y l)
     (if (zp x)
         (list x z y l)
       (ind (- x 1) (- z 1) (- y 1) (cdr l))))))

;;;;;;;;;;;;;;;;;;;; rule L2 on pairs of positions, for a list of naturals

(defrulel before-of-bidi-order-of-levels
  (implies (and (nat-listp levels)
                (natp x)
                (natp y)
                (< x y)
                (< y (len levels)))
           (and (equal (before x y (bidi-order-of-levels levels))
                       (evenp (low-between x y levels)))
                (equal (before y x (bidi-order-of-levels levels))
                       (not (evenp (low-between x y levels))))))
  :use bidi-displayed-before-p-of-bidi-order-of-levels
  :disable bidi-displayed-before-p-of-bidi-order-of-levels)

;;;;;;;;;;;;;;;;;;;; two positions in the same block

; The levels BLK of a block in the line and the levels ALONE
; of the block as a paragraph of its own: each level of BLK is
; the one of ALONE plus D, or both are P.
(local
 (defun rel-p (blk alone p d)
   (if (or (atom blk) (atom alone))
       (and (atom blk) (atom alone))
     (and (natp (car alone))
          (<= p (car alone))
          (or (equal (car blk) (+ d (car alone)))
              (and (equal (car blk) p)
                   (equal (car alone) p)))
          (rel-p (cdr blk) (cdr alone) p d)))))

(local
 (defun low-first-two (n blk alone)
   (if (zp n)
       (list n blk alone)
     (low-first-two (- n 1) (cdr blk) (cdr alone)))))

(defruledl low-first-when-rel-p
  (implies (and (rel-p blk alone p d)
                (natp p)
                (natp d)
                (natp n)
                (< n (len alone)))
           (and (natp (low-first n alone))
                (<= p (low-first n alone))
                (or (equal (low-first n blk)
                           (+ d (low-first n alone)))
                    (and (equal (low-first n blk) p)
                         (equal (low-first n alone) p)))))
  :induct (low-first-two n blk alone)
  :enable len)

(local
 (defun low-between-two (x y blk alone)
   (if (zp x)
       (list x y blk alone)
     (low-between-two (- x 1) (- y 1) (cdr blk) (cdr alone)))))

(defruledl evenp-of-low-between-when-rel-p
  (implies (and (rel-p blk alone p d)
                (natp p)
                (natp d)
                (evenp d)
                (natp x)
                (natp y)
                (<= x y)
                (< y (len alone)))
           (equal (evenp (low-between x y blk))
                  (evenp (low-between x y alone))))
  :induct (low-between-two x y blk alone)
  :enable len
  :hints ('(:use ((:instance low-first-when-rel-p (n y))))))

(defrulel bidi-trailing-flag-is-monotonic
  (implies (bidi-trailing-flag classes flag)
           (bidi-trailing-flag classes t))
  :induct (len classes)
  :enable (len bidi-trailing-flag))

(defrulel bidi-trailing-classes-p-when-flags-differ
  (implies (and (bidi-trailing-flag classes t)
                (not (bidi-trailing-flag classes flag)))
           (bidi-trailing-classes-p classes))
  :induct (len classes)
  :enable (len bidi-trailing-flag bidi-trailing-classes-p
               bidi-trailing-class-p))

(defruledl rel-p-of-bidi-reset-classes
  (implies (and (bidi-trailing-at-level-p cls q p)
                (bidi-levels-at-least-p q p)
                (nat-listp q)
                (equal (len q) (len cls))
                (natp p)
                (natp d)
                (natp pl)
                (or (not (bidi-reset-in-classes-p cls flag))
                    (equal pl p)))
           (rel-p (bidi-reset-classes cls (nat-list-add q d) pl flag)
                  (bidi-reset-classes cls q p t)
                  p
                  d))
  :induct (two-lists cls q)
  :enable (len nat-listp nat-list-add
               bidi-reset-classes
               bidi-trailing-at-level-p
               bidi-levels-at-least-p
               bidi-trailing-classes-p
               bidi-trailing-class-p))

(defrulel len-of-bidi-plain-resolved
  (equal (len (bidi-plain-resolved chars level))
         (len chars))
  :enable bidi-plain-resolved)

(defruledl block-shift-facts
  (implies (natp lout)
           (b* ((e (bidi-block-level lout block))
                (p (bidi-block-paragraph-level block)))
             (and (natp (- e p))
                  (evenp (- e p))
                  (< lout e))))
  :enable (bidi-block-level bidi-block-paragraph-level least-greater-level))

(local (in-theory (disable bidi-block-paragraph-level)))

(defruledl rel-p-of-block
  (implies (and (natp lout)
                (natp pl)
                (or (not (bidi-reset-in-classes-p
                          (bidi-char-list-classes (cdr block))
                          flag))
                    (equal pl (bidi-block-paragraph-level block))))
           (rel-p (bidi-reset-classes (bidi-char-list-classes (cdr block))
                                      (bidi-block-resolved lout block)
                                      pl
                                      flag)
                  (bidi-plain-final (cdr block)
                                    (bidi-block-paragraph-level block))
                  (bidi-block-paragraph-level block)
                  (- (bidi-block-level lout block)
                     (bidi-block-paragraph-level block))))
  :use (block-shift-facts
        (:instance rel-p-of-bidi-reset-classes
                   (cls (bidi-char-list-classes (cdr block)))
                   (q (bidi-plain-resolved
                       (cdr block)
                       (bidi-block-paragraph-level block)))
                   (p (bidi-block-paragraph-level block))
                   (d (- (bidi-block-level lout block)
                         (bidi-block-paragraph-level block))))
        (:instance bidi-plain-resolved-of-+-of-even
                   (chars (cdr block))
                   (level (bidi-block-paragraph-level block))
                   (d (- (bidi-block-level lout block)
                         (bidi-block-paragraph-level block))))
        (:instance bidi-trailing-at-level-p-of-bidi-plain-resolved
                   (chars (cdr block))
                   (level (bidi-block-paragraph-level block)))
        (:instance bidi-levels-at-least-p-of-bidi-plain-resolved
                   (chars (cdr block))
                   (level (bidi-block-paragraph-level block))))
  :enable (bidi-block-resolved bidi-plain-final))

;;;;;;;;;;;;;;;;;;;; two positions in different blocks

; A level that is LOUT or higher,
; or that is PL when PL has the direction of the order of the blocks.
(local
 (defun ok-level (v pl lout rtl)
   (or (and (equal v pl)
            (equal (evenp pl) (not rtl)))
       (<= lout v))))

(local
 (defun all-ok-p (l pl lout rtl)
   (or (atom l)
       (and (ok-level (car l) pl lout rtl)
            (all-ok-p (cdr l) pl lout rtl)))))

(local
 (defun prefix-ok-p (n l pl lout rtl)
   (and (consp l)
        (ok-level (car l) pl lout rtl)
        (or (zp n)
            (prefix-ok-p (- n 1) (cdr l) pl lout rtl)))))

(local
 (defun range-ok-p (x y l pl lout rtl)
   (if (zp x)
       (prefix-ok-p y l pl lout rtl)
     (range-ok-p (- x 1) (- y 1) (cdr l) pl lout rtl))))

(defruledl ok-level-of-low-first
  (implies (prefix-ok-p n l pl lout rtl)
           (ok-level (low-first n l) pl lout rtl))
  :induct (low-first n l)
  :disable ok-level)

(defruledl ok-level-of-low-between
  (implies (range-ok-p x y l pl lout rtl)
           (ok-level (low-between x y l) pl lout rtl))
  :induct (low-between x y l)
  :enable ok-level-of-low-first
  :disable ok-level)

(defruledl range-ok-p-when-prefix-ok-p
  (implies (and (prefix-ok-p y l pl lout rtl)
                (natp x)
                (natp y)
                (<= x y))
           (range-ok-p x y l pl lout rtl))
  :induct (low-between x y l)
  :disable ok-level)

(defrulel prefix-ok-p-of-append-inside
  (implies (and (all-ok-p p pl lout rtl)
                (natp n)
                (< n (len p)))
           (prefix-ok-p n (append p l) pl lout rtl))
  :induct (low-first n p)
  :enable (len append)
  :disable ok-level)

(defrulel prefix-ok-p-of-append-after
  (implies (and (all-ok-p p pl lout rtl)
                (natp n)
                (<= (len p) n)
                (prefix-ok-p (- n (len p)) l pl lout rtl))
           (prefix-ok-p n (append p l) pl lout rtl))
  :induct (low-first n p)
  :enable (len append)
  :disable ok-level)

(defrulel all-ok-p-of-bidi-reset-classes
  (implies (and (bidi-levels-at-least-p r lout)
                (nat-listp r)
                (natp pl)
                (or (not (bidi-reset-in-classes-p cls flag))
                    (equal (evenp pl) (not rtl))))
           (all-ok-p (bidi-reset-classes cls r pl flag) pl lout rtl))
  :induct (two-lists cls r)
  :enable (len nat-listp bidi-reset-classes bidi-levels-at-least-p))

(defrulel bidi-levels-at-least-p-of-bidi-block-resolved
  (implies (natp lout)
           (bidi-levels-at-least-p (bidi-block-resolved lout block) lout))
  :use (block-shift-facts
        (:instance bidi-levels-at-least-p-of-bidi-plain-resolved
                   (chars (cdr block))
                   (level (bidi-block-level lout block)))
        (:instance monotone
                   (l (bidi-plain-resolved (cdr block)
                                           (bidi-block-level lout block)))
                   (e (bidi-block-level lout block))))
  :enable bidi-block-resolved
  :prep-lemmas
  ((defruled monotone
     (implies (and (bidi-levels-at-least-p l e)
                   (<= lout e))
              (bidi-levels-at-least-p l lout))
     :induct (len l)
     :enable (len bidi-levels-at-least-p))))

(defrulel bidi-reset-in-classes-p-when-bidi-trailing-flag
  (implies (and (bidi-trailing-flag cls flag)
                (consp cls))
           (bidi-reset-in-classes-p cls flag))
  :expand ((bidi-trailing-flag cls flag)
           (bidi-reset-in-classes-p cls flag)))

(defrulel bidi-char-list-classes-under-iff
  (iff (bidi-char-list-classes chars)
       (consp chars))
  :expand ((bidi-char-list-classes chars)))

(defrulel consp-of-bidi-char-list-classes
  (equal (consp (bidi-char-list-classes chars))
         (consp chars))
  :expand ((bidi-char-list-classes chars)))

; If everything from the start of the blocks is white space
; up to a separator, then rule L1 changes the level of a character,
; and so the paragraph embedding level has the direction of the order.
(defruledl direction-when-bidi-blocks-trailing-flag
  (implies (and (bidi-blocks-trailing-flag blocks flag)
                (bidi-blocks-agree-p blocks pl rtl flag)
                (natp pl)
                (< 0 (bidi-blocks-count blocks)))
           (equal (evenp pl) (not rtl)))
  :induct (len blocks)
  :enable (len bidi-blocks-trailing-flag)
  :hints ('(:cases ((consp (bidi-char-list-classes (cdar blocks))))
            :expand ((:free (flag)
                      (bidi-trailing-flag
                       (bidi-char-list-classes (cdar blocks))
                       flag))))))

(defrulel bidi-char-list-classes-when-not-consp-local
  (implies (not (consp chars))
           (equal (bidi-char-list-classes chars)
                  nil))
  :enable bidi-char-list-classes)

(defrulel bidi-reset-classes-of-nil
  (equal (bidi-reset-classes nil levels pl flag)
         nil)
  :enable bidi-reset-classes)

(defrulel len-of-bidi-block-resolved
  (equal (len (bidi-block-resolved lout block))
         (len (cdr block)))
  :enable bidi-block-resolved)

(defrulel len-of-bidi-blocks-final
  (equal (len (bidi-blocks-final blocks lout pl flag))
         (segs-len blocks))
  :induct (len blocks)
  :enable (len bidi-blocks-final bidi-block-resolved))

(defrulel prefix-ok-p-of-cons
  (equal (prefix-ok-p n (cons a l) pl lout rtl)
         (and (ok-level a pl lout rtl)
              (or (zp n)
                  (prefix-ok-p (- n 1) l pl lout rtl))))
  :disable ok-level)

(defrulel ok-level-of-lout
  (ok-level lout pl lout rtl))

(defrulel ok-level-of-pl
  (implies (equal (evenp pl) (not rtl))
           (ok-level pl pl lout rtl)))

(defrulel bidi-trailing-flag-when-not-consp
  (implies (not (consp cls))
           (equal (bidi-trailing-flag cls flag)
                  (and flag t)))
  :enable bidi-trailing-flag)

; The levels up to a character of a block are levels as above.
(defruledl prefix-ok-p-of-bidi-blocks-final
  (implies (and (bidi-blocks-agree-p blocks pl rtl flag)
                (natp pl)
                (natp lout)
                (natp b)
                (natp s)
                (<= s b)
                (< b (+ s (bidi-blocks-count blocks))))
           (prefix-ok-p (seg-pos b blocks s)
                        (bidi-blocks-final blocks lout pl flag)
                        pl lout rtl))
  :induct (seg-pos b blocks s)
  :enable (bidi-blocks-final len)
  :disable (ok-level bidi-reset-in-classes-p)
  :hints ('(:use ((:instance direction-when-bidi-blocks-trailing-flag
                             (blocks (cdr blocks))))
            :cases ((consp (cdar blocks))))))

;;;;;;;;;;;;;;;;;;;; the pairs of positions of the blocks

(defrulel not-before-when-not-member
  (implies (not (member-equal b l))
           (not (before a b l)))
  :induct (len l)
  :enable len)

(defrulel nat-listp-of-bidi-plain-final-local
  (nat-listp (bidi-plain-final chars level)))

; Both positions are in the first block.
(defruledl before-in-first-block
  (implies (and (consp blocks)
                (natp a)
                (natp b)
                (natp s)
                (<= s a)
                (< a b)
                (< b (+ s (len (cdar blocks)))))
           (equal (before a b (bidi-blocks-order blocks rtl s))
                  (evenp (low-between
                          (- a s)
                          (- b s)
                          (bidi-plain-final
                           (cdar blocks)
                           (bidi-block-paragraph-level (car blocks)))))))
  :expand ((bidi-blocks-order blocks rtl s)))

(defruledl low-between-in-first-block
  (implies (and (consp blocks)
                (bidi-blocks-agree-p blocks pl rtl flag)
                (natp pl)
                (natp lout)
                (natp a)
                (natp b)
                (natp s)
                (<= s a)
                (< a b)
                (< b (+ s (len (cdar blocks)))))
           (equal (evenp (low-between (seg-pos a blocks s)
                                      (seg-pos b blocks s)
                                      (bidi-blocks-final blocks lout pl flag)))
                  (evenp (low-between
                          (- a s)
                          (- b s)
                          (bidi-plain-final
                           (cdar blocks)
                           (bidi-block-paragraph-level (car blocks)))))))
  :expand ((bidi-blocks-final blocks lout pl flag)
           (bidi-blocks-agree-p blocks pl rtl flag)
           (seg-pos a blocks s)
           (seg-pos b blocks s))
  :disable (bidi-reset-in-classes-p)
  :use ((:instance block-shift-facts (block (car blocks)))
        (:instance rel-p-of-block
                   (block (car blocks))
                   (flag (bidi-blocks-trailing-flag (cdr blocks) flag)))
        (:instance evenp-of-low-between-when-rel-p
                   (blk (bidi-reset-classes
                         (bidi-char-list-classes (cdar blocks))
                         (bidi-block-resolved lout (car blocks))
                         pl
                         (bidi-blocks-trailing-flag (cdr blocks) flag)))
                   (alone (bidi-plain-final
                           (cdar blocks)
                           (bidi-block-paragraph-level (car blocks))))
                   (p (bidi-block-paragraph-level (car blocks)))
                   (d (- (bidi-block-level lout (car blocks))
                         (bidi-block-paragraph-level (car blocks))))
                   (x (- a s))
                   (y (- b s)))))

; The first position is in the first block, and the second is not.
(defruledl before-across-blocks
  (implies (and (consp blocks)
                (natp a)
                (natp b)
                (natp s)
                (<= s a)
                (< a (+ s (len (cdar blocks))))
                (<= (+ s (len (cdar blocks))) b)
                (< b (+ s (bidi-blocks-count blocks))))
           (equal (before a b (bidi-blocks-order blocks rtl s))
                  (not rtl)))
  :expand ((bidi-blocks-order blocks rtl s)
           (bidi-blocks-count blocks)))

(defrulel nth-of-closing-isolate
  (implies (consp blocks)
           (equal (nth (+ 1 (len (cdar blocks)))
                       (bidi-blocks-final blocks lout pl flag))
                  (if (bidi-blocks-trailing-flag (cdr blocks) flag)
                      pl
                    lout)))
  :expand ((bidi-blocks-final blocks lout pl flag)))

(defruledl low-between-across-blocks
  (implies (and (consp blocks)
                (bidi-blocks-agree-p blocks pl rtl flag)
                (natp pl)
                (natp lout)
                (< pl lout)
                (equal (evenp lout) (not rtl))
                (natp a)
                (natp b)
                (natp s)
                (<= s a)
                (< a (+ s (len (cdar blocks))))
                (<= (+ s (len (cdar blocks))) b)
                (< b (+ s (bidi-blocks-count blocks))))
           (equal (evenp (low-between (seg-pos a blocks s)
                                      (seg-pos b blocks s)
                                      (bidi-blocks-final blocks lout pl flag)))
                  (not rtl)))
  :expand ((seg-pos a blocks s)
           (seg-pos b blocks s))
  :disable (bidi-blocks-agree-p bidi-blocks-final)
  :use ((:instance prefix-ok-p-of-bidi-blocks-final)
        (:instance range-ok-p-when-prefix-ok-p
                   (x (seg-pos a blocks s))
                   (y (seg-pos b blocks s))
                   (l (bidi-blocks-final blocks lout pl flag)))
        (:instance ok-level-of-low-between
                   (x (seg-pos a blocks s))
                   (y (seg-pos b blocks s))
                   (l (bidi-blocks-final blocks lout pl flag)))
        (:instance low-between-upper-bound
                   (x (seg-pos a blocks s))
                   (y (seg-pos b blocks s))
                   (z (+ 1 (len (cdar blocks))))
                   (l (bidi-blocks-final blocks lout pl flag)))
        (:instance seg-pos-bound (a b))))

; Both positions are after the first block.
(defruledl before-after-first-block
  (implies (and (consp blocks)
                (natp a)
                (natp b)
                (natp s)
                (<= (+ s (len (cdar blocks))) a)
                (<= (+ s (len (cdar blocks))) b)
                (< a (+ s (bidi-blocks-count blocks)))
                (< b (+ s (bidi-blocks-count blocks))))
           (equal (before a b (bidi-blocks-order blocks rtl s))
                  (before a b
                          (bidi-blocks-order (cdr blocks)
                                             rtl
                                             (+ s (len (cdar blocks)))))))
  :expand ((bidi-blocks-order blocks rtl s)
           (bidi-blocks-count blocks)))

(defruledl low-between-after-first-block
  (implies (and (consp blocks)
                (natp a)
                (natp b)
                (natp s)
                (<= (+ s (len (cdar blocks))) a)
                (< a b)
                (< b (+ s (bidi-blocks-count blocks))))
           (equal (low-between (seg-pos a blocks s)
                               (seg-pos b blocks s)
                               (bidi-blocks-final blocks lout pl flag))
                  (low-between
                   (seg-pos a (cdr blocks) (+ s (len (cdar blocks))))
                   (seg-pos b (cdr blocks) (+ s (len (cdar blocks))))
                   (bidi-blocks-final (cdr blocks) lout pl flag))))
  :expand ((bidi-blocks-final blocks lout pl flag)
           (bidi-blocks-count blocks)
           (seg-pos a blocks s)
           (seg-pos b blocks s))
  :use (:instance seg-pos-is-increasing
                  (blocks (cdr blocks))
                  (s (+ s (len (cdar blocks))))))

(defrulel bidi-blocks-agree-p-of-cdr
  (implies (and (bidi-blocks-agree-p blocks pl rtl flag)
                (consp blocks))
           (bidi-blocks-agree-p (cdr blocks) pl rtl flag)))

(local
 (defun pair-induction (a blocks s)
   (cond ((atom blocks) (list a s))
         ((< a (+ s (len (cdar blocks)))) (list a s))
         (t (pair-induction a (cdr blocks) (+ s (len (cdar blocks))))))))

; Rule L2 on the levels of the blocks gives, for two characters,
; the order that they have in the basic ordering of the blocks.
(defruledl evenp-of-low-between-of-bidi-blocks-final
  (implies (and (bidi-blocks-agree-p blocks pl rtl flag)
                (natp pl)
                (natp lout)
                (< pl lout)
                (equal (evenp lout) (not rtl))
                (natp a)
                (natp b)
                (natp s)
                (<= s a)
                (< a b)
                (< b (+ s (bidi-blocks-count blocks))))
           (equal (evenp (low-between (seg-pos a blocks s)
                                      (seg-pos b blocks s)
                                      (bidi-blocks-final blocks lout pl flag)))
                  (before a b (bidi-blocks-order blocks rtl s))))
  :induct (pair-induction a blocks s)
  :enable (before-in-first-block
           low-between-in-first-block
           before-across-blocks
           low-between-across-blocks
           before-after-first-block
           low-between-after-first-block)
  :disable (bidi-blocks-order bidi-blocks-final seg-pos bidi-blocks-agree-p)
  :expand ((bidi-blocks-count blocks))
  :hints ('(:cases ((< b (+ s (len (cdar blocks))))))))

;;;;;;;;;;;;;;;;;;;; the order of the line

(defrulel before-is-antisymmetric
  (implies (and (no-duplicatesp-equal l)
                (member-equal a l)
                (member-equal b l)
                (not (equal a b)))
           (equal (before b a l)
                  (not (before a b l))))
  :rule-classes nil
  :induct (len l)
  :enable (len no-duplicatesp-equal))

(defrulel nats-below-p-of-bidi-order-of-levels
  (implies (and (nat-listp levels)
                (<= (len levels) k))
           (nats-below-p (bidi-order-of-levels levels) k))
  :use (:instance nats-below-p-by-bad
                  (l (bidi-order-of-levels levels))))

(defrulel member-of-line-origins
  (implies a
           (iff (member-equal a (line-origins blocks))
                (and (natp a)
                     (< a (bidi-blocks-count blocks))))))

(defrulel origins-increasing-p-of-line-origins
  (origins-increasing-p (line-origins blocks) 0)
  :use (:instance origins-increasing-p-of-append-of-bidi-blocks-origins
                  (s 0)
                  (y (list nil)))
  :disable origins-increasing-p-of-append-of-bidi-blocks-origins)

(defrulel len-of-line-origins
  (equal (len (line-origins blocks))
         (+ 2 (segs-len blocks)))
  :enable len)

(defrulel len-of-bidi-line-final
  (equal (len (bidi-line-final blocks lout pl))
         (+ 2 (segs-len blocks)))
  :enable (len bidi-line-final))

(local (in-theory (disable line-origins)))

; The order of the line, without the inserted characters.
(local
 (defun line-order (blocks lout pl)
   (sop (bidi-order-of-levels (bidi-line-final blocks lout pl))
        (line-origins blocks))))

(defrulel no-duplicatesp-equal-of-line-order
  (implies (and (natp lout)
                (natp pl))
           (no-duplicatesp-equal (line-order blocks lout pl)))
  :use (:instance no-duplicatesp-equal-of-sop
                  (origins (line-origins blocks))
                  (lo 0)
                  (l (bidi-order-of-levels
                      (bidi-line-final blocks lout pl))))
  :disable no-duplicatesp-equal-of-sop)

(defrulel member-of-line-order
  (implies (and (natp lout)
                (natp pl))
           (iff (member-equal a (line-order blocks lout pl))
                (and (natp a)
                     (< a (bidi-blocks-count blocks)))))
  :use ((:instance member-of-sop-forward
                   (origins (line-origins blocks))
                   (l (bidi-order-of-levels
                       (bidi-line-final blocks lout pl))))
        (:instance member-of-sop
                   (b a)
                   (origins (line-origins blocks))
                   (lo 0)
                   (l (bidi-order-of-levels
                       (bidi-line-final blocks lout pl))))
        (:instance seg-pos-bound (s 0)))
  :enable origin-position-in-line-origins
  :disable (member-of-sop seg-pos-bound))

(defruledl before-in-line-order
  (implies (and (bidi-blocks-agree-p blocks pl rtl t)
                (natp pl)
                (natp lout)
                (< pl lout)
                (equal (evenp lout) (not rtl))
                (natp a)
                (natp b)
                (< a b)
                (< b (bidi-blocks-count blocks)))
           (and (equal (before a b (line-order blocks lout pl))
                       (before a b (bidi-blocks-order blocks rtl 0)))
                (equal (before b a (line-order blocks lout pl))
                       (not (before a b (bidi-blocks-order blocks rtl 0))))))
  :enable (origin-position-in-line-origins
           bidi-line-final)
  :disable (bidi-blocks-agree-p bidi-blocks-order bidi-blocks-final seg-pos
                                before-of-sop)
  :use ((:instance evenp-of-low-between-of-bidi-blocks-final
                   (s 0)
                   (flag t))
        (:instance before-of-sop
                   (origins (line-origins blocks))
                   (lo 0)
                   (l (bidi-order-of-levels
                       (bidi-line-final blocks lout pl))))
        (:instance before-of-sop
                   (a b)
                   (b a)
                   (origins (line-origins blocks))
                   (lo 0)
                   (l (bidi-order-of-levels
                       (bidi-line-final blocks lout pl))))
        (:instance seg-pos-bound (a b) (s 0))
        (:instance seg-pos-is-increasing (s 0))))

(defrulel true-listp-of-sop
  (true-listp (sop l origins))
  :rule-classes :type-prescription)

(defruledl member-of-bidi-blocks-order-forward
  (implies (and (natp s)
                (member-equal x (bidi-blocks-order blocks rtl s)))
           (and (natp x)
                (<= s x)
                (< x (+ s (bidi-blocks-count blocks)))))
  :use (:instance natp-when-member-of-nat-listp
                  (l (bidi-blocks-order blocks rtl s)))
  :disable (bidi-blocks-order natp-when-member-of-nat-listp))

(defruledl line-order-is-bidi-blocks-order
  (implies (and (bidi-blocks-agree-p blocks pl rtl t)
                (natp pl)
                (natp lout)
                (< pl lout)
                (equal (evenp lout) (not rtl)))
           (equal (line-order blocks lout pl)
                  (bidi-blocks-order blocks rtl 0)))
  :disable (line-order bidi-blocks-agree-p bidi-blocks-order order-diff
                       member-of-bidi-blocks-order
                       natp-when-member-of-nat-listp)
  :use ((:instance member-of-bidi-blocks-order
                   (s 0)
                   (x (car (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0)))))
        (:instance member-of-bidi-blocks-order
                   (s 0)
                   (x (cdr (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0)))))
        (:instance orders-equal-by-pairs
                   (l1 (line-order blocks lout pl))
                   (l2 (bidi-blocks-order blocks rtl 0)))
        (:instance before-in-line-order
                   (a (car (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0))))
                   (b (cdr (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0)))))
        (:instance before-in-line-order
                   (b (car (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0))))
                   (a (cdr (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0)))))
        (:instance before-is-antisymmetric
                   (l (bidi-blocks-order blocks rtl 0))
                   (a (car (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0))))
                   (b (cdr (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0)))))
        (:instance member-of-bidi-blocks-order-forward
                   (s 0)
                   (x (cdr (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0)))))
        (:instance member-of-bidi-blocks-order-forward
                   (s 0)
                   (x (car (order-diff (line-order blocks lout pl)
                                       (bidi-blocks-order blocks rtl 0)))))))

; The theorem of this book.
(defruled bidi-blocks-order-of-line
  (b* ((rtl (equal (bidi-class-kind (bidi-char->class ai))
                   :right-to-left-isolate)))
    (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                                '(:left-to-right-isolate
                                  :right-to-left-isolate))
                  (bidi-blocks-ok-p blocks)
                  (equal (bidi-class-kind (bidi-char->class pdi))
                         :pop-directional-isolate)
                  (bidi-blocks-agree-p blocks
                                       (bidi-line-paragraph-level direction)
                                       rtl
                                       t))
             (equal (source-origins-of-positions
                     (bidi-order-of-chars (bidi-line-chars ai blocks pdi)
                                          direction
                                          0)
                     (cons nil
                           (append (bidi-blocks-origins blocks 0)
                                   (list nil))))
                    (bidi-blocks-order blocks rtl 0))))
  :enable (bidi-order-of-chars-of-line
           bidi-line-outer-level
           least-greater-level
           line-origins)
  :disable (bidi-blocks-agree-p bidi-blocks-order bidi-blocks-origins)
  :use (:instance line-order-is-bidi-blocks-order
                  (pl (bidi-line-paragraph-level direction))
                  (lout (bidi-line-outer-level
                         (bidi-line-paragraph-level direction)
                         ai))
                  (rtl (equal (bidi-class-kind (bidi-char->class ai))
                              :right-to-left-isolate))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The levels.
;
; The characters of a block have, in the line, the levels
; that they have when the block is a paragraph of its own,
; plus an even number, before rule L1.  Rule L1 gives the level
; of the paragraph to the same characters in both, or to a character
; of the line that has the level of the paragraph of its block:
; under the condition BIDI-BLOCKS-AGREE-P the two levels of a character
; are both even or both odd.

; The levels of the characters of the blocks,
; each block being a paragraph of its own.
(define bidi-blocks-levels ((blocks bidi-block-listp))
  :returns (levels nat-listp)
  (if (endp blocks)
      nil
    (append (bidi-plain-final (cdar blocks)
                              (bidi-block-paragraph-level (car blocks)))
            (bidi-blocks-levels (cdr blocks))))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

; The levels of the characters of the blocks in the line.
(local
 (defun blocks-kept (blocks lout pl flag)
   (if (endp blocks)
       nil
     (append (bidi-reset-classes
              (bidi-char-list-classes (cdar blocks))
              (bidi-block-resolved lout (car blocks))
              pl
              (bidi-blocks-trailing-flag (cdr blocks) flag))
             (blocks-kept (cdr blocks) lout pl flag)))))

(defrulel source-levels-of-originals-of-append
  (implies (equal (len levels1) (len origins1))
           (equal (source-levels-of-originals (append levels1 levels2)
                                              (append origins1 origins2))
                  (append (source-levels-of-originals levels1 origins1)
                          (source-levels-of-originals levels2 origins2))))
  :induct (source-levels-of-originals levels1 origins1)
  :enable (source-levels-of-originals len append))

(defruledl source-levels-of-originals-of-source-origins-from-of-len
  (implies (and (nat-listp levels)
                (natp position))
           (equal (source-levels-of-originals
                   levels
                   (source-origins-from (len levels) position))
                  levels))
  :induct (levels-induction levels position)
  :enable (source-levels-of-originals len nat-listp)
  :expand ((:free (n) (source-origins-from n position)))
  :prep-lemmas
  ((defun levels-induction (levels position)
     (if (endp levels)
         position
       (levels-induction (cdr levels) (+ 1 position))))))

(defrulel source-levels-of-originals-of-source-origins-from
  (implies (and (nat-listp levels)
                (natp position)
                (equal n (len levels)))
           (equal (source-levels-of-originals
                   levels
                   (source-origins-from n position))
                  levels))
  :enable source-levels-of-originals-of-source-origins-from-of-len)

(defrulel source-levels-of-originals-of-bidi-blocks-final
  (implies (and (natp lout)
                (natp pl)
                (natp position))
           (equal (source-levels-of-originals
                   (bidi-blocks-final blocks lout pl flag)
                   (bidi-blocks-origins blocks position))
                  (blocks-kept blocks lout pl flag)))
  :induct (bidi-blocks-origins blocks position)
  :enable (bidi-blocks-final
           bidi-blocks-origins
           source-levels-of-originals))

(defrulel source-levels-same-directions-p-of-append
  (implies (and (source-levels-same-directions-p a1 b1)
                (source-levels-same-directions-p a2 b2))
           (source-levels-same-directions-p (append a1 a2)
                                            (append b1 b2)))
  :induct (source-levels-same-directions-p a1 b1)
  :enable (source-levels-same-directions-p append))

(defrulel bidi-trailing-flag-when-flag
  (implies (bidi-trailing-flag classes flag)
           (bidi-trailing-flag classes t))
  :induct (len classes)
  :enable (len bidi-trailing-flag))

(defrulel bidi-trailing-classes-p-when-bidi-trailing-flag
  (implies (and (bidi-trailing-flag classes t)
                (not (bidi-reset-in-classes-p classes flag)))
           (bidi-trailing-classes-p classes))
  :induct (len classes)
  :enable (len
           bidi-trailing-flag
           bidi-reset-in-classes-p
           bidi-trailing-classes-p
           bidi-trailing-class-p))

; Rule L1 in the line and in the block as a paragraph.
(defrulel source-levels-same-directions-p-of-bidi-reset-classes
  (implies (and (natp d)
                (evenp d)
                (natp p)
                (natp pl)
                (nat-listp levels)
                (equal (len levels) (len classes))
                (bidi-trailing-at-level-p classes levels p)
                (or (not (bidi-reset-in-classes-p classes flag))
                    (equal p pl)))
           (source-levels-same-directions-p
            (bidi-reset-classes classes (nat-list-add levels d) pl flag)
            (bidi-reset-classes classes levels p t)))
  :induct (bidi-reset-classes classes levels p t)
  :enable (bidi-reset-classes
           bidi-reset-in-classes-p
           bidi-trailing-at-level-p
           bidi-trailing-classes-p
           bidi-trailing-class-p
           source-levels-same-directions-p
           nat-list-add
           nat-listp
           len))

(defruledl bidi-block-resolved-in-terms-of-paragraph-level
  (implies (natp lout)
           (equal (bidi-block-resolved lout block)
                  (nat-list-add
                   (bidi-plain-resolved (cdr block)
                                        (bidi-block-paragraph-level block))
                   (- (bidi-block-level lout block)
                      (bidi-block-paragraph-level block)))))
  :enable bidi-block-resolved
  :use (block-shift-facts
        (:instance bidi-plain-resolved-of-+-of-even
                   (chars (cdr block))
                   (d (- (bidi-block-level lout block)
                         (bidi-block-paragraph-level block)))
                   (level (bidi-block-paragraph-level block)))))

(defrulel source-levels-same-directions-p-of-block
  (implies (and (natp lout)
                (natp pl)
                (or (not (bidi-reset-in-classes-p
                          (bidi-char-list-classes (cdr block))
                          flag))
                    (equal (bidi-block-paragraph-level block) pl)))
           (source-levels-same-directions-p
            (bidi-reset-classes (bidi-char-list-classes (cdr block))
                                (bidi-block-resolved lout block)
                                pl
                                flag)
            (bidi-plain-final (cdr block)
                              (bidi-block-paragraph-level block))))
  :enable (bidi-block-resolved-in-terms-of-paragraph-level
           bidi-plain-final
           bidi-trailing-at-level-p-of-bidi-plain-resolved)
  :disable (bidi-reset-in-classes-p
            source-levels-same-directions-p-of-bidi-reset-classes)
  :use (block-shift-facts
        (:instance source-levels-same-directions-p-of-bidi-reset-classes
                   (classes (bidi-char-list-classes (cdr block)))
                   (levels (bidi-plain-resolved
                            (cdr block)
                            (bidi-block-paragraph-level block)))
                   (d (- (bidi-block-level lout block)
                         (bidi-block-paragraph-level block)))
                   (p (bidi-block-paragraph-level block)))))

(defrulel source-levels-same-directions-p-of-blocks-kept
  (implies (and (natp lout)
                (natp pl)
                (bidi-blocks-agree-p blocks pl rtl flag))
           (source-levels-same-directions-p (blocks-kept blocks lout pl flag)
                                            (bidi-blocks-levels blocks)))
  :induct (len blocks)
  :enable (len bidi-blocks-agree-p bidi-blocks-levels)
  :disable (bidi-reset-in-classes-p))

(defrulel true-listp-of-blocks-kept
  (true-listp (blocks-kept blocks lout pl flag))
  :rule-classes :type-prescription
  :induct (len blocks)
  :enable len)

; The theorem on the levels.
(defruled bidi-blocks-levels-of-line
  (b* ((rtl (equal (bidi-class-kind (bidi-char->class ai))
                   :right-to-left-isolate)))
    (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                                '(:left-to-right-isolate
                                  :right-to-left-isolate))
                  (bidi-blocks-ok-p blocks)
                  (equal (bidi-class-kind (bidi-char->class pdi))
                         :pop-directional-isolate)
                  (bidi-blocks-agree-p blocks
                                       (bidi-line-paragraph-level direction)
                                       rtl
                                       t))
             (source-levels-same-directions-p
              (source-levels-of-originals
               (bidi-levels-of-chars (bidi-line-chars ai blocks pdi)
                                     direction)
               (cons nil
                     (append (bidi-blocks-origins blocks 0)
                             (list nil))))
              (bidi-blocks-levels blocks))))
  :enable (bidi-levels-of-chars-of-line
           bidi-line-final
           source-levels-of-originals)
  :disable (bidi-blocks-agree-p bidi-blocks-origins bidi-reset-in-classes-p))
