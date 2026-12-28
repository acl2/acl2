; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-rearrangement")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-reordering-pairs
  :parents (bidirectional-algorithm)
  :short "Rule L2 of the Unicode Bidirectional Algorithm for two characters:
          which of the two is displayed first."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rule L2 of the algorithm takes each level
     from the highest one of the line down to the lowest odd one,
     and reverses every run of adjacent characters
     that are at that level or at a higher one [UAX #9, rule L2]
     (see @(tsee bidi-order-of-levels)).
     Two characters of the line are in the same run for a level
     exactly when every character from the one to the other
     is at that level or at a higher one,
     that is, when the level is not above
     the lowest level from the one to the other.
     The reversal of a run exchanges the two characters,
     so the number of times that they are exchanged
     is the number of levels from the lowest odd level of the line
     to that lowest level between them.
     That number is odd exactly when the lowest level between them is odd.")
   (xdoc::p
    "So the rule can be stated for two characters at a time:
     the one that is first in the text is displayed
     before the other one, that is, to its left,
     exactly when the lowest level from the one to the other is even.
     The theorem of this book proves this statement
     from the definition of the rule
     (see @(tsee bidi-reordering-pairs-theorem)).
     The characters that rule X9 removed have no level
     and no place in the display:
     they do not count for the lowest level,
     and the theorem is about two characters that have a level.")
   (xdoc::p
    "The proof of the theorem about the display of source code
     with isolates uses this statement of the rule
     (see @(tsee isolate-insertion-theorem))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-lowest-level ((levels bidi-level-option-listp))
  :returns (level? acl2::maybe-natp)
  :short "The lowest of the levels of a list of characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character that rule X9 of the Unicode Bidirectional Algorithm
     removed has no level, and @('nil') in the list.
     Such characters do not count.
     The result is @('nil') when no character of the list has a level."))
  (b* (((when (endp levels)) nil)
       (level? (acl2::maybe-natp-fix (car levels)))
       (rest? (bidi-lowest-level (cdr levels)))
       ((unless level?) rest?)
       ((unless rest?) level?))
    (min level? rest?))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-lowest-level-between ((x natp)
                                   (y natp)
                                   (levels bidi-level-option-listp))
  :returns (level? acl2::maybe-natp)
  :short "The lowest level of the characters of a line
          from a position to another one."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position of a character is the number of characters before it.
     The characters at the two positions count,
     and the characters without a level do not
     (see @(tsee bidi-lowest-level)).
     The result is @('nil') when no character from the position @('x')
     to the position @('y') has a level;
     this is so when @('y') is less than @('x')."))
  (b* ((x (lnfix x))
       (y (lnfix y)))
    (bidi-lowest-level
     (take (nfix (- (+ 1 y) x))
           (nthcdr x (bidi-level-option-list-fix levels)))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-displayed-before-p ((x natp) (y natp) (order nat-listp))
  :returns (yes/no booleanp)
  :short "Check that a position comes before another one
          in an order of display."
  :long
  (xdoc::topstring
   (xdoc::p
    "An order of display is a list of positions of characters,
     from left to right (see @(tsee bidi-order-of-levels)).
     The check succeeds when @('x') is in the list
     and @('y') is in the list after the first @('x')."))
  (cond ((endp order) nil)
        ((equal (lnfix (car order)) (lnfix x))
         (and (member-equal (lnfix y) (nat-list-fix (cdr order)))
              t))
        (t (bidi-displayed-before-p x y (cdr order))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The proof of the theorem.
;
; Rule L2 is first taken on the list of the items of a line,
; an item being a character with its position and its level.
; Around an item of the lowest level M of the list,
; one step of the rule at a higher level leaves the item in place
; and works on the two sides separately,
; and one step at the level M or lower reverses the whole list.
; So the result of the rule is the result on each side,
; with the item between them, in the order of the text if M is even
; and in the opposite order if M is odd.
; Induction on the length of the list then gives the statement
; for two items: the cut puts both on the same side,
; or one on each side, or one of them is the item of the cut.

;;;;;;;;;;;;;;;;;;;; one step of rule L2 around a low item

(local
 (define items-at-least ((m natp) (items bidi-display-item-listp))
   :returns (yes/no booleanp)
   (or (endp items)
       (and (>= (bidi-display-item->level (car items)) (lnfix m))
            (items-at-least m (cdr items))))
   :hooks nil
   ///
   (defrule items-at-least-of-append
     (equal (items-at-least m (append x y))
            (and (items-at-least m x)
                 (items-at-least m y)))
     :induct (len x)
     :enable (append len))
   (defrule items-at-least-of-cons
     (equal (items-at-least m (cons a x))
            (and (>= (bidi-display-item->level a) (nfix m))
                 (items-at-least m x))))
   (defrule items-at-least-of-nil
     (items-at-least m nil))
   (defrule items-at-least-of-bidi-display-item-list-fix
     (equal (items-at-least m (bidi-display-item-list-fix x))
            (items-at-least m x))
     :induct (len x)
     :enable (len bidi-display-item-list-fix))
   (defrule items-at-least-of-rev
     (equal (items-at-least m (rev x))
            (items-at-least m x))
     :induct (len x)
     :enable (len rev))
   (defruled items-at-least-when-lower
     (implies (and (items-at-least m x)
                   (<= (nfix k) (nfix m)))
              (items-at-least k x))
     :induct (len x)
     :enable len)))

(defrulel bidi-reverse-runs-when-not-consp
  (implies (not (consp items))
           (equal (bidi-reverse-runs items level run)
                  (bidi-display-item-list-fix run)))
  :enable bidi-reverse-runs)

(defrulel bidi-reverse-runs-around-low-item
  (implies (< (bidi-display-item->level b) (nfix level))
           (equal (bidi-reverse-runs (append x (cons b y)) level run)
                  (append (bidi-reverse-runs x level run)
                          (cons (bidi-display-item-fix b)
                                (bidi-reverse-runs y level nil)))))
  :induct (bidi-reverse-runs x level run)
  :enable (bidi-reverse-runs append)
  :expand ((bidi-reverse-runs (cons b y) level run)))

(defrulel bidi-reverse-runs-when-items-at-least
  (implies (items-at-least level x)
           (equal (bidi-reverse-runs x level run)
                  (append (rev (bidi-display-item-list-fix x))
                          (bidi-display-item-list-fix run))))
  :induct (bidi-reverse-runs x level run)
  :enable (bidi-reverse-runs items-at-least rev bidi-display-item-list-fix))

(defrulel items-at-least-of-bidi-reverse-runs
  (implies (and (items-at-least m x)
                (items-at-least m run))
           (items-at-least m (bidi-reverse-runs x level run)))
  :induct (bidi-reverse-runs x level run)
  :enable (bidi-reverse-runs items-at-least))

(defrulel items-at-least-of-bidi-reorder-items
  (implies (items-at-least m x)
           (items-at-least m (bidi-reorder-items x level lowest)))
  :induct (bidi-reorder-items x level lowest)
  :enable bidi-reorder-items)

;;;;;;;;;;;;;;;;;;;; rule L2 around an item of the lowest level

(local
 (defun reorder-around-induction (x y level lowest)
   (declare (xargs :measure (nfix level)
                   :hints (("Goal"
                            :in-theory (enable nfix fix natp o-p o-finp o<)))))
   (if (or (zp level)
           (< level (nfix lowest)))
       (list x y)
     (reorder-around-induction (bidi-reverse-runs x level nil)
                               (bidi-reverse-runs y level nil)
                               (- level 1)
                               lowest))))

(defrulel bidi-reorder-items-when-not-consp
  (implies (not (consp items))
           (equal (bidi-reorder-items items level lowest)
                  nil))
  :induct (bidi-reorder-items items level lowest)
  :enable bidi-reorder-items)

(defrulel bidi-reorder-items-of-bidi-display-item-list-fix
  (equal (bidi-reorder-items (bidi-display-item-list-fix x) level lowest)
         (bidi-reorder-items x level lowest)))

; The stages above the level of an item leave it where it is.
(defrulel bidi-reorder-items-around-low-item
  (implies (< (bidi-display-item->level b) (nfix lowest))
           (equal (bidi-reorder-items (append x (cons b y)) level lowest)
                  (append (bidi-reorder-items x level lowest)
                          (cons (bidi-display-item-fix b)
                                (bidi-reorder-items y level lowest)))))
  :induct (reorder-around-induction x y level lowest)
  :enable (bidi-reorder-items nfix natp)
  :expand ((:free (items) (bidi-reorder-items items level lowest))))

; Whether the number of stages from a level down to the lowest one is odd.
(local
 (defun stages-odd-p (level lowest)
   (if (or (zp level)
           (< level (nfix lowest)))
       nil
     (not (stages-odd-p (- level 1) lowest)))))

(defrulel bidi-reorder-items-when-items-at-least
  (implies (items-at-least level x)
           (equal (bidi-reorder-items x level lowest)
                  (if (stages-odd-p level lowest)
                      (rev (bidi-display-item-list-fix x))
                    (bidi-display-item-list-fix x))))
  :induct (bidi-reorder-items x level lowest)
  :enable (bidi-reorder-items items-at-least-when-lower nfix natp)
  :expand ((stages-odd-p level lowest)))

(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(defrulel evenp-of-+-of--1-when-integerp
  (implies (integerp x)
           (equal (evenp (+ -1 x))
                  (not (evenp x)))))

(defruledl stages-odd-p-when-above
  (implies (and (natp level)
                (posp lowest)
                (not (evenp lowest))
                (<= lowest level))
           (equal (stages-odd-p level lowest)
                  (not (evenp level))))
  :induct (stages-odd-p level lowest)
  :enable (nfix natp posp))

; Rule L2 in two parts: the stages above a level, then the others.
(defruledl bidi-reorder-items-in-two-parts
  (implies (and (natp m)
                (natp level)
                (<= m level)
                (<= (nfix lowest) (+ 1 m)))
           (equal (bidi-reorder-items x level lowest)
                  (bidi-reorder-items (bidi-reorder-items x level (+ 1 m))
                                      m
                                      lowest)))
  :induct (bidi-reorder-items x level lowest)
  :enable (bidi-reorder-items nfix natp)
  :expand ((bidi-reorder-items x level (+ 1 m))))

;;;;;;;;;;;;;;;;;;;; the split at an item of the lowest level

(local
 (define items-miss-odd-below ((lowest natp) (items bidi-display-item-listp))
   :returns (yes/no booleanp)
   (or (endp items)
       (and (or (evenp (bidi-display-item->level (car items)))
                (>= (bidi-display-item->level (car items)) (lnfix lowest)))
            (items-miss-odd-below lowest (cdr items))))
   :hooks nil
   ///
   (defrule items-miss-odd-below-of-append
     (equal (items-miss-odd-below lowest (append x y))
            (and (items-miss-odd-below lowest x)
                 (items-miss-odd-below lowest y)))
     :induct (len x)
     :enable (append len))
   (defrule items-miss-odd-below-of-cons
     (equal (items-miss-odd-below lowest (cons a x))
            (and (or (evenp (bidi-display-item->level a))
                     (>= (bidi-display-item->level a) (nfix lowest)))
                 (items-miss-odd-below lowest x))))))

(defrulel rev-of-bidi-display-item-list-fix
  (equal (rev (bidi-display-item-list-fix x))
         (bidi-display-item-list-fix (rev x)))
  :induct (len x)
  :enable (len rev bidi-display-item-list-fix))

(defrulel bidi-display-item-list-fix-of-bidi-reorder-items
  (equal (bidi-display-item-list-fix (bidi-reorder-items x level lowest))
         (bidi-reorder-items x level lowest)))

; Rule L2 on a list with an item B of the lowest level:
; the parts before and after B are reordered separately,
; and they change places if the level of B is odd.
(defruledl bidi-reorder-items-split
  (implies (and (items-at-least (bidi-display-item->level b) x)
                (items-at-least (bidi-display-item->level b) y)
                (or (evenp (bidi-display-item->level b))
                    (>= (bidi-display-item->level b) lowest))
                (natp level)
                (<= (bidi-display-item->level b) level)
                (posp lowest)
                (not (evenp lowest)))
           (equal (bidi-reorder-items (append x (cons b y)) level lowest)
                  (if (evenp (bidi-display-item->level b))
                      (append (bidi-reorder-items x level lowest)
                              (cons (bidi-display-item-fix b)
                                    (bidi-reorder-items y level lowest)))
                    (append (bidi-reorder-items y level lowest)
                            (cons (bidi-display-item-fix b)
                                  (bidi-reorder-items x level lowest))))))
  :cases ((< (bidi-display-item->level b) lowest))
  :use ((:instance bidi-reorder-items-in-two-parts
                   (x (append x (cons b y)))
                   (m (bidi-display-item->level b)))
        (:instance bidi-reorder-items-in-two-parts
                   (m (bidi-display-item->level b)))
        (:instance bidi-reorder-items-in-two-parts
                   (x y)
                   (m (bidi-display-item->level b))))
  :enable (stages-odd-p-when-above posp natp nfix))

;;;;;;;;;;;;;;;;;;;; a list of items, cut at its first item of the lowest level

(local
 (defun min-level (items)
   (cond ((endp items) 0)
         ((endp (cdr items)) (bidi-display-item->level (car items)))
         ((< (bidi-display-item->level (car items))
             (min-level (cdr items)))
          (bidi-display-item->level (car items)))
         (t (min-level (cdr items))))))

(local
 (defun before-min (items)
   (cond ((endp items) nil)
         ((equal (bidi-display-item->level (car items)) (min-level items))
          nil)
         (t (cons (car items) (before-min (cdr items)))))))

(local
 (defun min-item (items)
   (cond ((endp items) nil)
         ((equal (bidi-display-item->level (car items)) (min-level items))
          (car items))
         (t (min-item (cdr items))))))

(local
 (defun after-min (items)
   (cond ((endp items) nil)
         ((equal (bidi-display-item->level (car items)) (min-level items))
          (cdr items))
         (t (after-min (cdr items))))))

(defruledl min-level-of-cdr-when-not-first
  (implies (and (consp items)
                (not (equal (bidi-display-item->level (car items))
                            (min-level items))))
           (and (consp (cdr items))
                (equal (min-level (cdr items))
                       (min-level items))))
  :enable min-level)

(defruledl items-in-three-parts
  (implies (and (consp items)
                (true-listp items))
           (equal (append (before-min items)
                          (cons (min-item items)
                                (after-min items)))
                  items))
  :induct (len items)
  :enable (len min-level-of-cdr-when-not-first))

(defrulel level-of-min-item
  (implies (consp items)
           (equal (bidi-display-item->level (min-item items))
                  (min-level items)))
  :induct (len items)
  :enable (len min-level-of-cdr-when-not-first))

(defrulel bidi-display-item-p-of-min-item
  (implies (and (consp items)
                (bidi-display-item-listp items))
           (bidi-display-item-p (min-item items)))
  :induct (len items)
  :enable len)

(defrulel bidi-display-item-listp-of-before-min
  (implies (bidi-display-item-listp items)
           (bidi-display-item-listp (before-min items)))
  :induct (len items)
  :enable len)

(defrulel bidi-display-item-listp-of-after-min
  (implies (bidi-display-item-listp items)
           (bidi-display-item-listp (after-min items)))
  :induct (len items)
  :enable len)

(defrulel items-at-least-of-min-level
  (items-at-least (min-level items) items)
  :induct (len items)
  :enable (len items-at-least items-at-least-when-lower nfix))

(defrulel items-at-least-of-parts
  (implies (items-at-least m items)
           (and (items-at-least m (before-min items))
                (items-at-least m (after-min items))))
  :induct (len items)
  :enable (len items-at-least))

(defrulel len-of-before-min
  (implies (consp items)
           (< (len (before-min items)) (len items)))
  :rule-classes :linear
  :induct (len items)
  :enable len)

(defrulel len-of-after-min
  (implies (consp items)
           (< (len (after-min items)) (len items)))
  :rule-classes :linear
  :induct (len items)
  :enable len)

;;;;;;;;;;;;;;;;;;;; positions

(local
 (defun positions-below (p items)
   (or (endp items)
       (and (< (bidi-display-item->position (car items)) p)
            (positions-below p (cdr items))))))

(local
 (defun positions-above (p items)
   (or (endp items)
       (and (> (bidi-display-item->position (car items)) p)
            (positions-above p (cdr items))))))

(local
 (defun items-increasing-p (items)
   (or (endp items)
       (and (positions-above (bidi-display-item->position (car items))
                             (cdr items))
            (items-increasing-p (cdr items))))))

(defrulel positions-above-of-parts
  (implies (positions-above p items)
           (and (positions-above p (before-min items))
                (positions-above p (after-min items))))
  :induct (len items)
  :enable len)

(defrulel items-increasing-p-of-parts
  (implies (items-increasing-p items)
           (and (items-increasing-p (before-min items))
                (items-increasing-p (after-min items))))
  :induct (len items)
  :enable len)

(defrulel positions-above-when-lower
  (implies (and (positions-above q items)
                (<= p q))
           (positions-above p items))
  :induct (len items)
  :enable len)

(defrulel position-of-min-item-when-positions-above
  (implies (and (positions-above p items)
                (consp items))
           (< p (bidi-display-item->position (min-item items))))
  :rule-classes (:rewrite :linear)
  :induct (len items)
  :enable len)

(defrulel positions-around-min-item
  (implies (and (consp items)
                (items-increasing-p items))
           (and (positions-below (bidi-display-item->position
                                  (min-item items))
                                 (before-min items))
                (positions-above (bidi-display-item->position
                                  (min-item items))
                                 (after-min items))))
  :induct (len items)
  :enable len)

(defrulel bidi-display-item-list-positions-of-append
  (equal (bidi-display-item-list-positions (append x y))
         (append (bidi-display-item-list-positions x)
                 (bidi-display-item-list-positions y)))
  :induct (len x)
  :enable (len append bidi-display-item-list-positions))

(defrulel bidi-display-item-list-positions-of-cons
  (equal (bidi-display-item-list-positions (cons a x))
         (cons (bidi-display-item->position a)
               (bidi-display-item-list-positions x)))
  :enable bidi-display-item-list-positions)

(defrulel not-member-of-positions-when-positions-below
  (implies (and (positions-below q items)
                (<= q p))
           (not (member-equal p (bidi-display-item-list-positions items))))
  :induct (len items)
  :enable (len bidi-display-item-list-positions))

(defrulel not-member-of-positions-when-positions-above
  (implies (and (positions-above q items)
                (<= p q))
           (not (member-equal p (bidi-display-item-list-positions items))))
  :induct (len items)
  :enable (len bidi-display-item-list-positions))

(defrulel member-of-positions-of-bidi-reorder-items
  (iff (member-equal p (bidi-display-item-list-positions
                        (bidi-reorder-items items level lowest)))
       (member-equal p (bidi-display-item-list-positions items))))

;;;;;;;;;;;;;;;;;;;; the lowest level in a range of positions

(local
 (defun range-min (lo hi items)
   (b* (((when (endp items)) nil)
        (rest (range-min lo hi (cdr items)))
        (level (bidi-display-item->level (car items)))
        (position (bidi-display-item->position (car items)))
        ((unless (and (<= lo position) (<= position hi))) rest))
     (if (and rest (< rest level))
         rest
       level))))

(local
 (defun opt-min (a b)
   (cond ((not a) b)
         ((not b) a)
         ((< b a) b)
         (t a))))

(defrulel range-min-of-append
  (equal (range-min lo hi (append x y))
         (opt-min (range-min lo hi x) (range-min lo hi y)))
  :induct (len x)
  :enable (len append))

(defrulel range-min-when-positions-below
  (implies (and (positions-below q items)
                (<= q lo))
           (equal (range-min lo hi items) nil))
  :induct (len items)
  :enable len)

(defrulel range-min-when-positions-above
  (implies (and (positions-above q items)
                (<= hi q))
           (equal (range-min lo hi items) nil))
  :induct (len items)
  :enable len)

(defrulel range-min-lower-bound
  (implies (and (items-at-least m items)
                (range-min lo hi items))
           (<= (nfix m) (range-min lo hi items)))
  :rule-classes (:rewrite :linear)
  :induct (len items)
  :enable (len items-at-least))

(defrulel natp-of-range-min
  (implies (range-min lo hi items)
           (natp (range-min lo hi items)))
  :induct (len items)
  :enable len)

; The lowest level in a range, for a list of items around an item B
; of the lowest level.
(defruledl range-min-around-low-item
  (implies (and (positions-below (bidi-display-item->position b) x)
                (positions-above (bidi-display-item->position b) y)
                (items-at-least (bidi-display-item->level b) x)
                (items-at-least (bidi-display-item->level b) y))
           (equal (range-min lo hi (append x (cons b y)))
                  (cond ((< hi (bidi-display-item->position b))
                         (range-min lo hi x))
                        ((< (bidi-display-item->position b) lo)
                         (range-min lo hi y))
                        (t (bidi-display-item->level b)))))
  :enable nfix
  :use ((:instance range-min-lower-bound
                   (m (bidi-display-item->level b))
                   (items x))
        (:instance range-min-lower-bound
                   (m (bidi-display-item->level b))
                   (items y)))
  :disable range-min-lower-bound)

;;;;;;;;;;;;;;;;;;;; one position before another in a list

(local
 (defun before-p (a b list)
   (cond ((endp list) nil)
         ((equal (car list) a) (and (member-equal b (cdr list)) t))
         (t (before-p a b (cdr list))))))

(defrulel before-p-of-append
  (equal (before-p a b (append x y))
         (if (member-equal a x)
             (or (before-p a b x)
                 (and (member-equal b y) t))
           (before-p a b y)))
  :induct (len x)
  :enable (len append))

(defrulel before-p-of-cons
  (equal (before-p a b (cons c x))
         (if (equal c a)
             (and (member-equal b x) t)
           (before-p a b x))))

(defrulel not-before-p-when-not-member
  (implies (or (not (member-equal a list))
               (not (member-equal b list)))
           (not (before-p a b list)))
  :induct (len list)
  :enable len)

;;;;;;;;;;;;;;;;;;;; rule L2 by pairs of items

(local
 (defun items-at-most (m items)
   (or (endp items)
       (and (<= (bidi-display-item->level (car items)) m)
            (items-at-most m (cdr items))))))

(defrulel items-at-most-of-parts
  (implies (items-at-most m items)
           (and (items-at-most m (before-min items))
                (items-at-most m (after-min items))))
  :induct (len items)
  :enable len)

(defrulel min-level-when-items-at-most
  (implies (and (consp items)
                (items-at-most m items))
           (<= (min-level items) m))
  :rule-classes (:rewrite :linear)
  :induct (len items)
  :enable len)

(defrulel items-miss-odd-below-of-parts
  (implies (items-miss-odd-below lowest items)
           (and (items-miss-odd-below lowest (before-min items))
                (items-miss-odd-below lowest (after-min items))))
  :induct (len items)
  :enable (len items-miss-odd-below))

(defrulel min-level-when-items-miss-odd-below
  (implies (and (consp items)
                (items-miss-odd-below lowest items)
                (not (evenp (min-level items))))
           (<= (nfix lowest) (min-level items)))
  :induct (len items)
  :enable (len items-miss-odd-below))

(defruledl positions-of-bidi-reorder-items-at-min
  (implies (and (syntaxp (acl2::variablep items))
                (consp items)
                (bidi-display-item-listp items)
                (items-miss-odd-below lowest items)
                (items-at-most level items)
                (natp level)
                (posp lowest)
                (not (evenp lowest)))
           (equal (bidi-display-item-list-positions
                   (bidi-reorder-items items level lowest))
                  (if (evenp (min-level items))
                      (append (bidi-display-item-list-positions
                               (bidi-reorder-items (before-min items)
                                                   level
                                                   lowest))
                              (cons (bidi-display-item->position
                                     (min-item items))
                                    (bidi-display-item-list-positions
                                     (bidi-reorder-items (after-min items)
                                                         level
                                                         lowest))))
                    (append (bidi-display-item-list-positions
                             (bidi-reorder-items (after-min items)
                                                 level
                                                 lowest))
                            (cons (bidi-display-item->position
                                   (min-item items))
                                  (bidi-display-item-list-positions
                                   (bidi-reorder-items (before-min items)
                                                       level
                                                       lowest)))))))
  :use (items-in-three-parts
        (:instance bidi-reorder-items-split
                   (x (before-min items))
                   (b (min-item items))
                   (y (after-min items))))
  :enable (nfix posp)
  :disable (min-level before-min after-min min-item))

(defruledl positions-in-three-parts
  (implies (consp items)
           (equal (append (bidi-display-item-list-positions
                           (before-min items))
                          (cons (bidi-display-item->position (min-item items))
                                (bidi-display-item-list-positions
                                 (after-min items))))
                  (bidi-display-item-list-positions items)))
  :induct (len items)
  :enable (len min-level-of-cdr-when-not-first
               bidi-display-item-list-positions))

(defruledl member-of-positions-around-item
  (implies (and (positions-below q x)
                (positions-above q y))
           (iff (member-equal p (append (bidi-display-item-list-positions x)
                                        (cons q
                                              (bidi-display-item-list-positions
                                               y))))
                (or (and (< p q)
                         (member-equal p (bidi-display-item-list-positions
                                          x)))
                    (equal p q)
                    (and (> p q)
                         (member-equal p (bidi-display-item-list-positions
                                          y)))))))

(defruledl member-of-positions-at-min
  (implies (and (syntaxp (acl2::variablep items))
                (consp items)
                (items-increasing-p items))
           (iff (member-equal p (bidi-display-item-list-positions items))
                (or (and (< p (bidi-display-item->position (min-item items)))
                         (member-equal p (bidi-display-item-list-positions
                                          (before-min items))))
                    (equal p (bidi-display-item->position (min-item items)))
                    (and (> p (bidi-display-item->position (min-item items)))
                         (member-equal p (bidi-display-item-list-positions
                                          (after-min items)))))))
  :use (positions-in-three-parts
        (:instance member-of-positions-around-item
                   (x (before-min items))
                   (q (bidi-display-item->position (min-item items)))
                   (y (after-min items))))
  :disable (min-level before-min after-min min-item))

(defruledl range-min-at-min
  (implies (and (syntaxp (acl2::variablep items))
                (consp items)
                (true-listp items)
                (items-increasing-p items))
           (equal (range-min lo hi items)
                  (cond ((< hi (bidi-display-item->position (min-item items)))
                         (range-min lo hi (before-min items)))
                        ((< (bidi-display-item->position (min-item items)) lo)
                         (range-min lo hi (after-min items)))
                        (t (min-level items)))))
  :use (items-in-three-parts
        (:instance range-min-around-low-item
                   (x (before-min items))
                   (b (min-item items))
                   (y (after-min items))))
  :disable (min-level before-min after-min min-item range-min
                      range-min-of-append))

(defrulel not-member-of-positions-of-after-min
  (implies (and (consp items)
                (items-increasing-p items)
                (<= p (bidi-display-item->position (min-item items))))
           (not (member-equal p (bidi-display-item-list-positions
                                 (after-min items)))))
  :use (:instance not-member-of-positions-when-positions-above
                  (q (bidi-display-item->position (min-item items)))
                  (items (after-min items)))
  :disable (not-member-of-positions-when-positions-above
            min-level before-min after-min min-item))

(defrulel not-member-of-positions-of-before-min
  (implies (and (consp items)
                (items-increasing-p items)
                (<= (bidi-display-item->position (min-item items)) p))
           (not (member-equal p (bidi-display-item-list-positions
                                 (before-min items)))))
  :use (:instance not-member-of-positions-when-positions-below
                  (q (bidi-display-item->position (min-item items)))
                  (items (before-min items)))
  :disable (not-member-of-positions-when-positions-below
            min-level before-min after-min min-item))

(local
 (defun pairs-induction (items)
   (declare (xargs :measure (len items)
                   :hints (("Goal"
                            :in-theory (enable o-p o-finp o< natp)))))
   (if (consp items)
       (list (pairs-induction (before-min items))
             (pairs-induction (after-min items)))
     nil)))

(defruledl bidi-reorder-items-by-pairs
  (implies (and (bidi-display-item-listp items)
                (items-increasing-p items)
                (items-miss-odd-below lowest items)
                (items-at-most level items)
                (natp level)
                (posp lowest)
                (not (evenp lowest))
                (member-equal x (bidi-display-item-list-positions items))
                (member-equal y (bidi-display-item-list-positions items))
                (< x y))
           (and (equal (before-p x
                                 y
                                 (bidi-display-item-list-positions
                                  (bidi-reorder-items items level lowest)))
                       (evenp (range-min x y items)))
                (equal (before-p y
                                 x
                                 (bidi-display-item-list-positions
                                  (bidi-reorder-items items level lowest)))
                       (not (evenp (range-min x y items))))))
  :induct (pairs-induction items)
  :enable (positions-of-bidi-reorder-items-at-min
           member-of-positions-at-min
           range-min-at-min)
  :disable (min-level before-min after-min min-item range-min before-p
                      items-increasing-p items-at-most))

;;;;;;;;;;;;;;;;;;;; from items to levels

(defrulel bidi-displayed-before-p-in-terms-of-before-p
  (implies (and (natp x)
                (natp y)
                (nat-listp order))
           (equal (bidi-displayed-before-p x y order)
                  (before-p x y order)))
  :induct (len order)
  :enable (len bidi-displayed-before-p before-p nfix))

(defrulel positions-above-of-bidi-display-items
  (implies (and (natp q)
                (< p q))
           (positions-above p (bidi-display-items levels q)))
  :induct (bidi-display-items levels q)
  :enable (bidi-display-items nfix natp))

(defrulel items-increasing-p-of-bidi-display-items
  (implies (natp q)
           (items-increasing-p (bidi-display-items levels q)))
  :induct (bidi-display-items levels q)
  :enable (bidi-display-items nfix natp))

(defrulel member-of-positions-of-bidi-display-items
  (implies (and (natp q)
                (natp x))
           (iff (member-equal x (bidi-display-item-list-positions
                                 (bidi-display-items levels q)))
                (and (<= q x)
                     (acl2::maybe-natp-fix (nth (- x q) levels)))))
  :induct (bidi-display-items levels q)
  :enable (bidi-display-items nth nfix natp))

(defrulel items-at-most-of-bidi-highest-level
  (implies (<= (bidi-highest-level items) m)
           (items-at-most m items))
  :induct (len items)
  :enable (len bidi-highest-level max))

(defrulel items-miss-odd-below-when-no-odd-level
  (implies (not (bidi-lowest-odd-level items))
           (items-miss-odd-below lowest items))
  :induct (len items)
  :enable (len bidi-lowest-odd-level items-miss-odd-below))

(defrulel items-miss-odd-below-of-bidi-lowest-odd-level
  (implies (and (bidi-lowest-odd-level items)
                (<= lowest (bidi-lowest-odd-level items)))
           (items-miss-odd-below lowest items))
  :induct (len items)
  :enable (len bidi-lowest-odd-level items-miss-odd-below min nfix))

(defrulel oddp-of-bidi-lowest-odd-level
  (implies (bidi-lowest-odd-level items)
           (and (not (evenp (bidi-lowest-odd-level items)))
                (posp (bidi-lowest-odd-level items))))
  :induct (len items)
  :enable (len bidi-lowest-odd-level min posp))

(defrulel evenp-of-range-min-when-no-odd-level
  (implies (and (not (bidi-lowest-odd-level items))
                (range-min lo hi items))
           (evenp (range-min lo hi items)))
  :induct (len items)
  :enable (len bidi-lowest-odd-level))

(defrulel before-p-when-items-increasing-p
  (implies (and (items-increasing-p items)
                (member-equal x (bidi-display-item-list-positions items))
                (member-equal y (bidi-display-item-list-positions items))
                (< x y))
           (and (before-p x y (bidi-display-item-list-positions items))
                (not (before-p y x (bidi-display-item-list-positions items)))))
  :induct (len items)
  :enable (len bidi-display-item-list-positions))

(defrulel bidi-lowest-level-of-repeat-of-nil
  (equal (bidi-lowest-level (repeat n nil))
         nil)
  :induct (repeat n nil)
  :enable (repeat bidi-lowest-level))

(defrulel range-min-of-bidi-display-items-from-start
  (implies (and (natp q)
                (natp hi)
                (<= lo q))
           (equal (range-min lo hi (bidi-display-items levels q))
                  (bidi-lowest-level (take (nfix (- (+ 1 hi) q)) levels))))
  :induct (bidi-display-items levels q)
  :enable (bidi-display-items bidi-lowest-level take nfix natp min fix
                              acl2::maybe-natp-fix))

(defrulel range-min-of-bidi-display-items-before-range
  (implies (and (natp q)
                (< q lo)
                (consp levels))
           (equal (range-min lo hi (bidi-display-items levels q))
                  (range-min lo hi (bidi-display-items (cdr levels)
                                                       (+ 1 q)))))
  :enable (bidi-display-items nfix natp))

(defrulel bidi-display-items-when-not-consp
  (implies (not (consp levels))
           (equal (bidi-display-items levels q)
                  nil))
  :enable bidi-display-items)

(local
 (defun range-induction (levels q lo)
   (if (or (endp levels)
           (not (natp q))
           (not (natp lo))
           (>= q lo))
       nil
     (range-induction (cdr levels) (+ 1 q) lo))))

(defrulel range-min-of-bidi-display-items
  (implies (and (natp q)
                (natp lo)
                (natp hi)
                (<= q lo)
                (<= lo hi))
           (equal (range-min lo hi (bidi-display-items levels q))
                  (bidi-lowest-level (take (nfix (- (+ 1 hi) lo))
                                           (nthcdr (- lo q) levels)))))
  :induct (range-induction levels q lo)
  :enable (nthcdr nfix natp fix))

(defruledl bidi-lowest-level-between-in-terms-of-range-min
  (implies (and (natp x)
                (natp y)
                (<= x y))
           (equal (bidi-lowest-level-between x y levels)
                  (range-min x y (bidi-display-items levels 0))))
  :enable (bidi-lowest-level-between nfix natp fix)
  :use (:instance range-min-of-bidi-display-items
                  (q 0)
                  (lo x)
                  (hi y)
                  (levels (bidi-level-option-list-fix levels)))
  :disable range-min-of-bidi-display-items)

(defrulel range-min-when-member
  (implies (and (member-equal p (bidi-display-item-list-positions items))
                (<= lo p)
                (<= p hi))
           (range-min lo hi items))
  :induct (len items)
  :enable (len bidi-display-item-list-positions))

(defrulel natp-when-member-of-bidi-positions-with-level
  (implies (member-equal x (bidi-positions-with-level levels q))
           (natp x))
  :rule-classes :forward-chaining
  :induct (bidi-positions-with-level levels q)
  :enable bidi-positions-with-level)

(defruledl bidi-order-of-levels-by-pairs
  (implies (and (member-equal x (bidi-display-item-list-positions
                                 (bidi-display-items levels 0)))
                (member-equal y (bidi-display-item-list-positions
                                 (bidi-display-items levels 0)))
                (< x y))
           (and (equal (before-p x y (bidi-order-of-levels levels))
                       (evenp (range-min x y (bidi-display-items levels 0))))
                (equal (before-p y x (bidi-order-of-levels levels))
                       (not (evenp (range-min x
                                              y
                                              (bidi-display-items levels
                                                                  0)))))))
  :enable bidi-order-of-levels
  :use (:instance bidi-reorder-items-by-pairs
                  (items (bidi-display-items levels 0))
                  (level (bidi-highest-level (bidi-display-items levels 0)))
                  (lowest (bidi-lowest-odd-level
                           (bidi-display-items levels 0))))
  :disable (member-of-positions-of-bidi-display-items
            range-min-of-bidi-display-items
            range-min-of-bidi-display-items-from-start))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-reordering-pairs-theorem
  :short "Rule L2 displays the first of two characters before the second
          exactly when the lowest level from the one to the other is even."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two characters are given by their positions in the line,
     @('x') before @('y'), and both have a level:
     their positions are among those of
     @(tsee bidi-positions-with-level).
     The theorem says which of the two comes first in the order of display
     (see @(tsee bidi-order-of-levels)):
     @('x') if the lowest level from @('x') to @('y') is even
     (see @(tsee bidi-lowest-level-between)),
     and @('y') if it is odd."))

  (defrule bidi-displayed-before-p-of-bidi-order-of-levels
    (implies (and (member-equal x (bidi-positions-with-level levels 0))
                  (member-equal y (bidi-positions-with-level levels 0))
                  (< x y))
             (and (equal (bidi-displayed-before-p
                          x y (bidi-order-of-levels levels))
                         (evenp (bidi-lowest-level-between x y levels)))
                  (equal (bidi-displayed-before-p
                          y x (bidi-order-of-levels levels))
                         (not (evenp (bidi-lowest-level-between x y levels))))))
    :enable (bidi-lowest-level-between-in-terms-of-range-min
             bidi-display-item-list-positions-of-bidi-display-items)
    :use bidi-order-of-levels-by-pairs
    :disable (member-of-positions-of-bidi-display-items
              range-min-of-bidi-display-items
              range-min-of-bidi-display-items-from-start)))
