; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-reordering")
(include-book "bidi-closed-classes")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))
(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems
; of the book source-code-ordering-theorem.lisp.
; See that book for the outline of the proof.
;
; A list of classes is closed at a paragraph embedding level
; (function BIDI-CLOSED-CLASSES-P of the book bidi-closed-classes.lisp,
; which has its documentation) if rules X1 to X8
; of the Unicode Bidirectional Algorithm, on the list as a paragraph,
; find no class B, find every embedding initiator, override initiator
; and isolate initiator at the level 119 or lower, find for every PDI
; an isolate initiator that it closes, and leave no isolate open at the end.
; So no explicit level of the list is higher than 121,
; and the levels can be 4 higher without an overflow [UAX #9, BD2].
;
; This book proves what rules X1 to X8 do with a closed list
; inside an isolate, where the level is higher by an even number D
; of at most 4 than the paragraph embedding level of the list
; (theorem BIDI-EXPLICIT-LEVELS-FROM-OF-CLOSED-AND-PDI):
; each character has its explicit level in the list alone plus D,
; and its class after the overrides is the same;
; the PDI after the list closes the isolate.
;
; The proof follows the two runs of the rules step by step.
; The state of the run inside the isolate is the state of the run
; on the list alone with each level of the stack higher by D,
; with the last entry of the stack marked as the entry of an isolate,
; and with the entries of the surrounding text under it
; (function LIFT-STATE).  No step overflows, in either run.
; An isolate initiator of class FSI looks ahead to its matching PDI
; [UAX #9, rule X5c], which is in the list in both runs.
;
; The book also proves that the isolates of a closed list are matched
; (function BIDI-CLASSES-MATCHED-P), what rules P2 and P3 find
; in a list with matched isolates, that no explicit level
; is lower than the paragraph embedding level, that no override
; changes the class of a character at the paragraph embedding level,
; and that a PDI of a closed list has the explicit level
; of the isolate initiator that it closes
; (function BIDI-CLASSES-KEEP-LEVEL-P).

(local (in-theory (enable fix)))

(defrulel nfix-when-natp-local
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;; the conditions

; Whether every PDI of a list of classes closes an isolate initiator
; of the list or one of DEPTH isolate initiators before the list,
; and closes all of these.
(define bidi-classes-matched-p ((classes bidi-class-listp) (depth natp))
  :returns (yes/no booleanp)
  (b* ((depth (lnfix depth))
       ((when (endp classes)) (equal depth 0))
       (class (car classes)))
    (cond ((bidi-class-isolate-initiator-p class)
           (bidi-classes-matched-p (cdr classes) (+ 1 depth)))
          ((equal (bidi-class-kind class) :pop-directional-isolate)
           (and (< 0 depth)
                (bidi-classes-matched-p (cdr classes) (- depth 1))))
          (t (bidi-classes-matched-p (cdr classes) depth))))
  :hooks nil)

; Whether no level of a list is lower than a level.
(define bidi-levels-at-least-p ((levels nat-listp) (level natp))
  :returns (yes/no booleanp)
  (or (endp levels)
      (and (<= level (car levels))
           (bidi-levels-at-least-p (cdr levels) level)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;; the state of the line from the state of the list alone

; The paragraph embedding level does not matter without class B.
(defruledl bidi-explicit-step-of-paragraph-level
  (implies (and (syntaxp (not (equal paragraph-level ''0)))
                (not (equal (bidi-class-kind class) :paragraph-separator)))
           (equal (bidi-explicit-step class rest st paragraph-level)
                  (bidi-explicit-step class rest st 0)))
  :enable bidi-explicit-step)

; An entry of the stack in the line: D levels higher,
; and the last entry is the one of an isolate.
(local
 (defun lift-top (top below d)
   (make-directional-status
    :level (+ d (directional-status->level top))
    :override (directional-status->override top)
    :isolate (or (directional-status->isolate top)
                 (atom below)))))

(local
 (defun lift-below (below d)
   (if (atom below)
       nil
     (cons (lift-top (car below) (cdr below) d)
           (lift-below (cdr below) d)))))

; The number of the entries of isolates above the last entry.
(local
 (defun count-above (top below)
   (if (atom below)
       0
     (+ (if (directional-status->isolate top) 1 0)
        (count-above (car below) (cdr below))))))

(local
 (defun lift-state (st d outer k)
   (make-explicit-state
    :top (lift-top (explicit-state->top st) (explicit-state->below st) d)
    :below (append (lift-below (explicit-state->below st) d) outer)
    :overflow-isolates (explicit-state->overflow-isolates st)
    :overflow-embeddings (explicit-state->overflow-embeddings st)
    :valid-isolates (+ k (explicit-state->valid-isolates st)))))

(local
 (defun ok-p (st)
   (and (equal (explicit-state->overflow-isolates st) 0)
        (equal (explicit-state->overflow-embeddings st) 0)
        (equal (explicit-state->valid-isolates st)
               (count-above (explicit-state->top st)
                            (explicit-state->below st))))))

(defrulel directional-status-listp-of-lift-below
  (directional-status-listp (lift-below below d))
  :induct (lift-below below d))

(defrulel pop-to-isolate-of-lift
  (implies (and (directional-status-p top)
                (directional-status-listp below)
                (directional-status-listp outer)
                (< 0 (count-above top below)))
           (b* (((mv top1 below1)
                 (directional-status-pop-to-isolate top below)))
             (and (equal (mv-nth 0 (directional-status-pop-to-isolate
                                    (lift-top top below d)
                                    (append (lift-below below d) outer)))
                         (lift-top top1 below1 d))
                  (equal (mv-nth 1 (directional-status-pop-to-isolate
                                    (lift-top top below d)
                                    (append (lift-below below d) outer)))
                         (append (lift-below below1 d) outer)))))
  :induct (directional-status-pop-to-isolate top below)
  :enable (directional-status-pop-to-isolate append))

(defrulel pop-to-isolate-when-isolate-above
  (implies (and (directional-status-p top)
                (directional-status-listp below)
                (< 0 (count-above top below)))
           (b* (((mv top1 below1)
                 (directional-status-pop-to-isolate top below)))
             (and (consp below1)
                  (directional-status->isolate top1)
                  (equal (count-above (car below1) (cdr below1))
                         (- (count-above top below) 1)))))
  :induct (directional-status-pop-to-isolate top below)
  :enable directional-status-pop-to-isolate)

(defrulel pop-to-isolate-of-lift-when-none-above
  (implies (and (directional-status-p top)
                (directional-status-listp below)
                (directional-status-listp outer)
                (equal (count-above top below) 0))
           (equal (mv-nth 1 (directional-status-pop-to-isolate
                             (lift-top top below d)
                             (append (lift-below below d) outer)))
                  outer))
  :induct (directional-status-pop-to-isolate top below)
  :enable (directional-status-pop-to-isolate append)
  :expand ((count-above top below)
           (lift-below below d)))

;;;;;;;;;;;;;;;;;;;; one step

(defrulel least-greater-level-of-+-of-even
  (implies (and (natp level)
                (natp d)
                (evenp d))
           (equal (least-greater-level (+ d level) odd)
                  (+ d (least-greater-level level odd))))
  :enable least-greater-level)

(defrulel least-greater-level-upper-bound
  (implies (natp level)
           (<= (least-greater-level level odd) (+ 2 level)))
  :rule-classes :linear
  :enable least-greater-level)

; What a step does to the state of the list alone.
(defruledl ok-p-of-bidi-explicit-step
  (implies (and (ok-p st)
                (explicit-state-p st)
                (not (equal (bidi-class-kind class) :paragraph-separator))
                (or (not (bidi-class-initiator-p class))
                    (<= (directional-status->level (explicit-state->top st))
                        119))
                (or (not (equal (bidi-class-kind class)
                                :pop-directional-isolate))
                    (< 0 (explicit-state->valid-isolates st))))
           (b* ((new-st (mv-nth 2 (bidi-explicit-step class rest st 0))))
             (and (ok-p new-st)
                  (equal (explicit-state->valid-isolates new-st)
                         (cond ((bidi-class-isolate-initiator-p class)
                                (+ 1 (explicit-state->valid-isolates st)))
                               ((equal (bidi-class-kind class)
                                       :pop-directional-isolate)
                                (- (explicit-state->valid-isolates st) 1))
                               (t (explicit-state->valid-isolates st)))))))
  :enable (bidi-explicit-step
           bidi-class-initiator-p
           bidi-class-isolate-initiator-p
           explicit-state-enter-embedding
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           explicit-state-leave-embedding
           bidi-max-depth))

;;;;;;;;;;;;;;;;;;;; the isolates of a closed list are matched

(local
 (defun state-after-step (class rest st)
   (b* (((mv & & new-st) (bidi-explicit-step class rest st 0)))
     new-st)))

(local
 (defun closed-induction (classes st depth)
   (if (endp classes)
       (list st depth)
     (closed-induction
      (cdr classes)
      (state-after-step (car classes) (cdr classes) st)
      (cond ((bidi-class-isolate-initiator-p (car classes))
             (+ 1 depth))
            ((equal (bidi-class-kind (car classes)) :pop-directional-isolate)
             (- depth 1))
            (t depth))))))

(defruledl bidi-classes-matched-p-when-bidi-explicit-closed-p
  (implies (and (bidi-explicit-closed-p classes st)
                (ok-p st)
                (explicit-state-p st)
                (equal depth (explicit-state->valid-isolates st)))
           (bidi-classes-matched-p classes depth))
  :induct (closed-induction classes st depth)
  :expand ((bidi-explicit-closed-p classes st)
           (:free (depth) (bidi-classes-matched-p classes depth)))
  :disable ok-p
  :hints ('(:use ((:instance ok-p-of-bidi-explicit-step
                             (class (car classes))
                             (rest (cdr classes)))))))

; Whether a list has a PDI after which DEPTH isolates and one more are closed.
(local
 (defun unmatched-pdi-p (classes depth)
   (cond ((endp classes) nil)
         ((bidi-class-isolate-initiator-p (car classes))
          (unmatched-pdi-p (cdr classes) (+ 1 (nfix depth))))
         ((equal (bidi-class-kind (car classes)) :pop-directional-isolate)
          (or (zp depth)
              (unmatched-pdi-p (cdr classes) (- depth 1))))
         (t (unmatched-pdi-p (cdr classes) depth)))))

(local
 (defun two-depths (classes v depth)
   (cond ((endp classes) (list v depth))
         ((bidi-class-isolate-initiator-p (car classes))
          (two-depths (cdr classes) (+ 1 v) (+ 1 depth)))
         ((equal (bidi-class-kind (car classes)) :pop-directional-isolate)
          (two-depths (cdr classes) (- v 1) (- depth 1)))
         (t (two-depths (cdr classes) v depth)))))

(defrulel unmatched-pdi-p-when-bidi-classes-matched-p
  (implies (and (bidi-classes-matched-p classes v)
                (natp v)
                (natp depth)
                (< depth v))
           (unmatched-pdi-p classes depth))
  :induct (two-depths classes v depth)
  :enable bidi-classes-matched-p)

(defrulel bidi-first-strong-of-append-when-unmatched-pdi-p
  (implies (and (unmatched-pdi-p x depth)
                (natp depth))
           (equal (bidi-first-strong (append x y) depth t)
                  (bidi-first-strong x depth t)))
  :induct (unmatched-pdi-p x depth)
  :enable (bidi-first-strong append))

;;;;;;;;;;;;;;;;;;;; one step in the line

(defrulel directional-status-p-of-lift-top
  (directional-status-p (lift-top top below d)))

(defrulel fields-of-lift-top
  (implies (natp d)
           (and (equal (directional-status->level (lift-top top below d))
                       (+ d (directional-status->level top)))
                (equal (directional-status->override (lift-top top below d))
                       (directional-status->override top))
                (equal (directional-status->isolate (lift-top top below d))
                       (or (directional-status->isolate top)
                           (atom below))))))

(defrulel lift-top-of-directional-status
  (equal (lift-top (directional-status level override isolate) below d)
         (directional-status (+ d (nfix level))
                             override
                             (or (acl2::bool-fix isolate)
                                 (atom below)))))

(defrulel lift-below-of-cons
  (equal (lift-below (cons a x) d)
         (cons (lift-top a x d)
               (lift-below x d))))

(defrulel car-of-lift-below
  (implies (consp below)
           (equal (car (lift-below below d))
                  (lift-top (car below) (cdr below) d)))
  :expand ((lift-below below d)))

(defrulel cdr-of-lift-below
  (equal (cdr (lift-below below d))
         (lift-below (cdr below) d))
  :expand ((lift-below below d)
           (lift-below (cdr below) d)))

(defrulel consp-of-lift-below
  (equal (consp (lift-below below d))
         (consp below))
  :expand ((lift-below below d)))

(defrulel car-of-append-local
  (equal (car (append x y))
         (if (consp x) (car x) (car y)))
  :enable append)

(defrulel cdr-of-append-local
  (equal (cdr (append x y))
         (if (consp x) (append (cdr x) y) (cdr y)))
  :enable append)

(defrulel consp-of-append-local
  (equal (consp (append x y))
         (or (consp x) (consp y)))
  :enable append)

(local (in-theory (disable lift-top lift-below)))

(defruledl bidi-explicit-step-of-lift-state
  (implies (and (ok-p st)
                (explicit-state-p st)
                (not (equal (bidi-class-kind class) :paragraph-separator))
                (or (not (bidi-class-initiator-p class))
                    (<= (directional-status->level (explicit-state->top st))
                        119))
                (or (not (equal (bidi-class-kind class)
                                :pop-directional-isolate))
                    (< 0 (explicit-state->valid-isolates st)))
                (or (not (bidi-class-isolate-initiator-p class))
                    (unmatched-pdi-p rest 0))
                (natp d)
                (evenp d)
                (<= d 4)
                (natp k)
                (directional-status-listp outer))
           (b* (((mv level new-class new-st)
                 (bidi-explicit-step class rest st 0)))
             (equal (bidi-explicit-step class
                                        (append rest y)
                                        (lift-state st d outer k)
                                        paragraph-level)
                    (mv (+ d level)
                        new-class
                        (lift-state new-st d outer k)))))
  :enable (bidi-explicit-step
           bidi-class-initiator-p
           bidi-class-isolate-initiator-p
           explicit-state-enter-embedding
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           explicit-state-leave-embedding
           apply-directional-override
           bidi-first-strong-level
           bidi-max-depth))

;;;;;;;;;;;;;;;;;;;; a closed list in the line

(local
 (defun state-after (classes st)
   (if (endp classes)
       (explicit-state-fix st)
     (state-after (cdr classes)
                  (state-after-step (car classes) (cdr classes) st)))))

(local (in-theory (disable lift-state ok-p)))

(defrulel explicit-state-p-of-state-after
  (explicit-state-p (state-after classes st))
  :induct (state-after classes st))

(defruledl state-after-when-closed
  (implies (and (bidi-explicit-closed-p x st)
                (ok-p st)
                (explicit-state-p st))
           (and (ok-p (state-after x st))
                (equal (explicit-state->valid-isolates (state-after x st))
                       0)))
  :induct (state-after x st)
  :expand ((bidi-explicit-closed-p x st))
  :hints ('(:use ((:instance ok-p-of-bidi-explicit-step
                             (class (car x))
                             (rest (cdr x)))))))

(defrulel nat-list-add-of-cons
  (equal (nat-list-add (cons a x) d)
         (cons (+ (nfix a) (nfix d))
               (nat-list-add x d)))
  :enable nat-list-add)

(defrulel nat-list-add-of-nil
  (equal (nat-list-add nil d)
         nil)
  :enable nat-list-add)

(defruledl bidi-explicit-levels-from-of-lift-state
  (implies (and (bidi-explicit-closed-p x st)
                (ok-p st)
                (explicit-state-p st)
                (natp d)
                (evenp d)
                (<= d 4)
                (natp k)
                (directional-status-listp outer))
           (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                  (append x y)
                                  (lift-state st d outer k)
                                  paragraph-level))
                       (append (nat-list-add
                                (mv-nth 0 (bidi-explicit-levels-from x st 0))
                                d)
                               (mv-nth 0 (bidi-explicit-levels-from
                                          y
                                          (lift-state (state-after x st)
                                                      d outer k)
                                          paragraph-level))))
                (equal (mv-nth 1 (bidi-explicit-levels-from
                                  (append x y)
                                  (lift-state st d outer k)
                                  paragraph-level))
                       (append (mv-nth 1 (bidi-explicit-levels-from x st 0))
                               (mv-nth 1 (bidi-explicit-levels-from
                                          y
                                          (lift-state (state-after x st)
                                                      d outer k)
                                          paragraph-level))))))
  :induct (state-after x st)
  :enable (append bidi-explicit-step-of-lift-state)
  :expand ((bidi-explicit-closed-p x st)
           (bidi-explicit-levels-from x st 0)
           (:free (a b st)
            (bidi-explicit-levels-from (cons a b) st paragraph-level)))
  :hints ('(:use ((:instance ok-p-of-bidi-explicit-step
                             (class (car x))
                             (rest (cdr x)))
                  (:instance bidi-classes-matched-p-when-bidi-explicit-closed-p
                             (classes (cdr x))
                             (st (state-after-step (car x) (cdr x) st))
                             (depth (explicit-state->valid-isolates
                                     (state-after-step (car x) (cdr x) st))))
                  (:instance unmatched-pdi-p-when-bidi-classes-matched-p
                             (classes (cdr x))
                             (v (explicit-state->valid-isolates
                                 (state-after-step (car x) (cdr x) st)))
                             (depth 0))))))

; The PDI after the list.
(defruledl bidi-explicit-step-of-pdi-and-lift-state
  (implies (and (ok-p st)
                (explicit-state-p st)
                (equal (explicit-state->valid-isolates st) 0)
                (equal (bidi-class-kind pdi) :pop-directional-isolate)
                (natp d)
                (posp k)
                (directional-status-listp outer)
                (consp outer))
           (equal (bidi-explicit-step pdi
                                      rest
                                      (lift-state st d outer k)
                                      paragraph-level)
                  (mv (directional-status->level (car outer))
                      (apply-directional-override
                       pdi
                       (directional-status->override (car outer)))
                      (make-explicit-state :top (car outer)
                                           :below (cdr outer)
                                           :overflow-isolates 0
                                           :overflow-embeddings 0
                                           :valid-isolates (- k 1)))))
  :enable (bidi-explicit-step
           explicit-state-leave-isolate
           apply-directional-override
           lift-state
           ok-p))

(defruledl bidi-explicit-levels-from-of-closed-and-pdi-lemma
  (implies (and (bidi-explicit-closed-p x st)
                (ok-p st)
                (explicit-state-p st)
                (natp d)
                (evenp d)
                (<= d 4)
                (posp k)
                (directional-status-listp outer)
                (consp outer)
                (equal (bidi-class-kind pdi) :pop-directional-isolate))
           (b* ((new-st (make-explicit-state :top (car outer)
                                             :below (cdr outer)
                                             :overflow-isolates 0
                                             :overflow-embeddings 0
                                             :valid-isolates (- k 1))))
             (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                    (append x (cons pdi rest))
                                    (lift-state st d outer k)
                                    paragraph-level))
                         (append (nat-list-add
                                  (mv-nth 0 (bidi-explicit-levels-from x st 0))
                                  d)
                                 (cons (directional-status->level (car outer))
                                       (mv-nth 0 (bidi-explicit-levels-from
                                                  rest
                                                  new-st
                                                  paragraph-level)))))
                  (equal (mv-nth 1 (bidi-explicit-levels-from
                                    (append x (cons pdi rest))
                                    (lift-state st d outer k)
                                    paragraph-level))
                         (append (mv-nth 1 (bidi-explicit-levels-from x st 0))
                                 (cons (apply-directional-override
                                        pdi
                                        (directional-status->override
                                         (car outer)))
                                       (mv-nth 1 (bidi-explicit-levels-from
                                                  rest
                                                  new-st
                                                  paragraph-level))))))))
  :enable (bidi-explicit-levels-from-of-lift-state
           bidi-explicit-step-of-pdi-and-lift-state)
  :use state-after-when-closed
  :expand ((:free (st)
            (bidi-explicit-levels-from (cons pdi rest) st paragraph-level))))

(defruledl bidi-explicit-levels-from-of-paragraph-level-when-closed
  (implies (and (syntaxp (not (equal paragraph-level ''0)))
                (bidi-explicit-closed-p x st))
           (equal (bidi-explicit-levels-from x st paragraph-level)
                  (bidi-explicit-levels-from x st 0)))
  :induct (state-after x st)
  :enable bidi-explicit-step-of-paragraph-level
  :expand ((bidi-explicit-closed-p x st)
           (:free (paragraph-level)
            (bidi-explicit-levels-from x st paragraph-level))))

;;;;;;;;;;;;;;;;;;;; the theorems of this book

; The explicit levels of an isolate of the line whose content is closed:
; the content has its explicit levels as a paragraph of its own, plus D,
; and the PDI after it has the level of the state before the isolate.
(defruled bidi-explicit-levels-from-of-closed-and-pdi
  (implies (and (bidi-closed-classes-p x p)
                (natp p)
                (natp d)
                (evenp d)
                (<= d 4)
                (posp k)
                (directional-status-listp outer)
                (consp outer)
                (equal (bidi-class-kind pdi) :pop-directional-isolate))
           (b* ((st (make-explicit-state
                     :top (make-directional-status
                           :level (+ p d)
                           :override (directional-override-neutral)
                           :isolate t)
                     :below outer
                     :overflow-isolates 0
                     :overflow-embeddings 0
                     :valid-isolates k))
                (new-st (make-explicit-state :top (car outer)
                                             :below (cdr outer)
                                             :overflow-isolates 0
                                             :overflow-embeddings 0
                                             :valid-isolates (- k 1))))
             (and (equal (mv-nth 0 (bidi-explicit-levels-from
                                    (append x (cons pdi rest))
                                    st
                                    paragraph-level))
                         (append (nat-list-add
                                  (mv-nth 0 (bidi-explicit-levels x p))
                                  d)
                                 (cons (directional-status->level (car outer))
                                       (mv-nth 0 (bidi-explicit-levels-from
                                                  rest
                                                  new-st
                                                  paragraph-level)))))
                  (equal (mv-nth 1 (bidi-explicit-levels-from
                                    (append x (cons pdi rest))
                                    st
                                    paragraph-level))
                         (append (mv-nth 1 (bidi-explicit-levels x p))
                                 (cons (apply-directional-override
                                        pdi
                                        (directional-status->override
                                         (car outer)))
                                       (mv-nth 1 (bidi-explicit-levels-from
                                                  rest
                                                  new-st
                                                  paragraph-level))))))))
  :enable (bidi-closed-classes-p
           bidi-explicit-levels
           bidi-explicit-levels-from-of-paragraph-level-when-closed
           lift-state
           lift-top
           ok-p)
  :expand ((lift-below nil d))
  :use ((:instance bidi-explicit-levels-from-of-closed-and-pdi-lemma
                   (st (make-explicit-state
                        :top (make-directional-status
                              :level p
                              :override (directional-override-neutral)
                              :isolate nil)
                        :below nil
                        :overflow-isolates 0
                        :overflow-embeddings 0
                        :valid-isolates 0)))))

(defruled bidi-classes-matched-p-when-bidi-closed-classes-p
  (implies (bidi-closed-classes-p x p)
           (bidi-classes-matched-p x 0))
  :enable (bidi-closed-classes-p ok-p)
  :use ((:instance bidi-classes-matched-p-when-bidi-explicit-closed-p
                   (classes x)
                   (st (make-explicit-state
                        :top (make-directional-status
                              :level p
                              :override (directional-override-neutral)
                              :isolate nil)
                        :below nil
                        :overflow-isolates 0
                        :overflow-embeddings 0
                        :valid-isolates 0))
                   (depth 0))))

(define bidi-classes-without-separator-p ((classes bidi-class-listp))
  :returns (yes/no booleanp)
  (or (endp classes)
      (and (not (equal (bidi-class-kind (car classes)) :paragraph-separator))
           (bidi-classes-without-separator-p (cdr classes))))
  :hooks nil)

(defruledl bidi-classes-without-separator-p-when-bidi-explicit-closed-p
  (implies (bidi-explicit-closed-p x st)
           (bidi-classes-without-separator-p x))
  :induct (state-after x st)
  :enable bidi-classes-without-separator-p
  :expand ((bidi-explicit-closed-p x st)))

(defruled bidi-classes-without-separator-p-when-bidi-closed-classes-p
  (implies (bidi-closed-classes-p x p)
           (bidi-classes-without-separator-p x))
  :enable (bidi-closed-classes-p
           bidi-classes-without-separator-p-when-bidi-explicit-closed-p))

;;;;;;;;;;;;;;;;;;;; rules P2 and P3 on lists with matched isolates

(defruled bidi-first-strong-of-append-of-matched-and-pdi
  (implies (and (bidi-classes-matched-p x depth)
                (natp depth)
                (equal (bidi-class-kind pdi) :pop-directional-isolate))
           (equal (bidi-first-strong (append x (cons pdi rest)) depth t)
                  (bidi-first-strong x depth nil)))
  :induct (bidi-classes-matched-p x depth)
  :enable (bidi-classes-matched-p bidi-first-strong append)
  :expand ((:free (a b in) (bidi-first-strong (cons a b) depth in))))

(defruledl bidi-first-strong-of-append-of-matched-inside-lemma
  (implies (and (bidi-classes-matched-p x j)
                (natp j)
                (natp q)
                (< j q))
           (equal (bidi-first-strong (append x y) q in-isolate)
                  (bidi-first-strong y (- q j) in-isolate)))
  :induct (two-depths x j q)
  :enable (bidi-classes-matched-p bidi-first-strong append))

(defruled bidi-first-strong-of-append-of-matched-inside
  (implies (and (bidi-classes-matched-p x 0)
                (posp depth))
           (equal (bidi-first-strong (append x y) depth in-isolate)
                  (bidi-first-strong y depth in-isolate)))
  :use (:instance bidi-first-strong-of-append-of-matched-inside-lemma
                  (j 0)
                  (q depth)))

;;;;;;;;;;;;;;;;;;;; no explicit level is under the paragraph embedding level

(local
 (defun all-ge-p (stack p)
   (or (atom stack)
       (and (<= p (directional-status->level (car stack)))
            (all-ge-p (cdr stack) p)))))

(local
 (defun st-ge-p (st p)
   (and (<= p (directional-status->level (explicit-state->top st)))
        (all-ge-p (explicit-state->below st) p))))

(defrulel all-ge-p-when-consp
  (implies (and (all-ge-p x p)
                (consp x))
           (and (<= p (directional-status->level (car x)))
                (all-ge-p (cdr x) p))))

(defrulel pop-to-isolate-when-all-ge-p
  (implies (and (<= p (directional-status->level top))
                (all-ge-p below p)
                (directional-status-p top)
                (directional-status-listp below))
           (and (<= p (directional-status->level
                       (mv-nth 0 (directional-status-pop-to-isolate top
                                                                    below))))
                (all-ge-p (mv-nth 1 (directional-status-pop-to-isolate top
                                                                       below))
                          p)))
  :induct (directional-status-pop-to-isolate top below)
  :enable directional-status-pop-to-isolate)

(defruledl st-ge-p-of-bidi-explicit-step
  (implies (and (st-ge-p st p)
                (explicit-state-p st)
                (natp p))
           (and (<= p (mv-nth 0 (bidi-explicit-step class rest st p)))
                (st-ge-p (mv-nth 2 (bidi-explicit-step class rest st p)) p)))
  :enable (bidi-explicit-step
           explicit-state-enter-embedding
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           explicit-state-leave-embedding
           least-greater-level))

(defruledl levels-at-least-p-of-bidi-explicit-levels-from
  (implies (and (st-ge-p st p)
                (explicit-state-p st)
                (natp p))
           (bidi-levels-at-least-p
            (mv-nth 0 (bidi-explicit-levels-from classes st p))
            p))
  :induct (bidi-explicit-levels-from classes st p)
  :enable (bidi-explicit-levels-from
           bidi-levels-at-least-p
           st-ge-p-of-bidi-explicit-step)
  :disable st-ge-p)

(defruled bidi-levels-at-least-p-of-bidi-explicit-levels
  (implies (natp p)
           (bidi-levels-at-least-p (mv-nth 0 (bidi-explicit-levels classes p))
                                   p))
  :enable (bidi-explicit-levels
           levels-at-least-p-of-bidi-explicit-levels-from))

;;;;;;;;;;;;;;;;;;;; no override at the paragraph embedding level

; Whether each class of a list at whose position a list of levels
; has a level is the same in another list of classes.
(define bidi-classes-same-at-level-p ((classes bidi-class-listp)
                                      (levels nat-listp)
                                      (new-classes bidi-class-listp)
                                      (level natp))
  :returns (yes/no booleanp)
  (or (endp classes)
      (endp levels)
      (endp new-classes)
      (and (or (not (equal (car levels) level))
               (equal (car new-classes) (car classes)))
           (bidi-classes-same-at-level-p (cdr classes)
                                         (cdr levels)
                                         (cdr new-classes)
                                         level)))
  :hooks nil)

; An entry of the stack whose level is P or higher,
; and that has no override if its level is P.
(local
 (defun entry-ok-p (entry p)
   (and (<= p (directional-status->level entry))
        (or (not (equal (directional-status->level entry) p))
            (equal (directional-override-kind
                    (directional-status->override entry))
                   :neutral)))))

(local
 (defun entries-ok-p (entries p)
   (or (atom entries)
       (and (entry-ok-p (car entries) p)
            (entries-ok-p (cdr entries) p)))))

(defrulel level-when-entry-ok-p
  (implies (entry-ok-p entry p)
           (<= p (directional-status->level entry)))
  :rule-classes :linear)

(defrulel entry-ok-p-of-directional-status
  (implies (and (natp level)
                (< p level))
           (entry-ok-p (directional-status level override isolate) p)))

(local (in-theory (disable entry-ok-p)))

(defrulel entries-ok-p-when-consp
  (implies (and (entries-ok-p x p)
                (consp x))
           (and (entry-ok-p (car x) p)
                (entries-ok-p (cdr x) p))))

(defrulel entries-ok-p-of-cons
  (equal (entries-ok-p (cons a x) p)
         (and (entry-ok-p a p)
              (entries-ok-p x p))))

(defrulel pop-to-isolate-when-entries-ok-p
  (implies (and (entry-ok-p top p)
                (entries-ok-p below p)
                (directional-status-p top)
                (directional-status-listp below))
           (and (entry-ok-p
                 (mv-nth 0 (directional-status-pop-to-isolate top below))
                 p)
                (entries-ok-p
                 (mv-nth 1 (directional-status-pop-to-isolate top below))
                 p)))
  :induct (directional-status-pop-to-isolate top below)
  :enable directional-status-pop-to-isolate)

(defrulel least-greater-level-lower-bound
  (implies (natp level)
           (< level (least-greater-level level odd)))
  :rule-classes :linear
  :enable least-greater-level)

(defruledl entries-ok-p-of-bidi-explicit-step
  (implies (and (entry-ok-p (explicit-state->top st) p)
                (entries-ok-p (explicit-state->below st) p)
                (explicit-state-p st)
                (natp p))
           (b* (((mv & & new-st)
                 (bidi-explicit-step class rest st p)))
             (and (entry-ok-p (explicit-state->top new-st) p)
                  (entries-ok-p (explicit-state->below new-st) p))))
  :enable (bidi-explicit-step
           explicit-state-enter-embedding
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           explicit-state-leave-embedding))

(defruledl class-of-bidi-explicit-step-at-level
  (implies (and (entry-ok-p (explicit-state->top st) p)
                (entries-ok-p (explicit-state->below st) p)
                (explicit-state-p st)
                (natp p))
           (b* (((mv level new-class &)
                 (bidi-explicit-step class rest st p)))
             (implies (equal level p)
                      (equal new-class (bidi-class-fix class)))))
  :enable (bidi-explicit-step
           explicit-state-enter-embedding
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           explicit-state-leave-embedding
           apply-directional-override
           entry-ok-p)
  :disable (pop-to-isolate-when-entries-ok-p
            entries-ok-p-when-consp
            entry-ok-p-of-directional-status)
  :use entries-ok-p-of-bidi-explicit-step)

(defruledl bidi-classes-same-at-level-p-of-bidi-explicit-levels-from
  (implies (and (entry-ok-p (explicit-state->top st) p)
                (entries-ok-p (explicit-state->below st) p)
                (explicit-state-p st)
                (bidi-class-listp classes)
                (natp p))
           (bidi-classes-same-at-level-p
            classes
            (mv-nth 0 (bidi-explicit-levels-from classes st p))
            (mv-nth 1 (bidi-explicit-levels-from classes st p))
            p))
  :induct (bidi-explicit-levels-from classes st p)
  :enable (bidi-explicit-levels-from
           bidi-classes-same-at-level-p
           entries-ok-p-of-bidi-explicit-step)
  :hints ('(:use ((:instance class-of-bidi-explicit-step-at-level
                             (class (car classes))
                             (rest (cdr classes)))))))

; No class is changed at the paragraph embedding level.
(defruled bidi-classes-same-at-level-p-of-bidi-explicit-levels
  (implies (and (bidi-class-listp classes)
                (natp p))
           (bidi-classes-same-at-level-p
            classes
            (mv-nth 0 (bidi-explicit-levels classes p))
            (mv-nth 1 (bidi-explicit-levels classes p))
            p))
  :enable (bidi-explicit-levels
           bidi-classes-same-at-level-p-of-bidi-explicit-levels-from
           entry-ok-p))

;;;;;;;;;;;;;;;;;;;; a PDI has the level of the isolate initiator that it closes

; The level of the first PDI of a list that closes
; an isolate initiator before the list, after DEPTH others, if there is one.
(define bidi-closing-pdi-level ((classes bidi-class-listp)
                                (levels nat-listp)
                                (depth natp))
  :returns (level? acl2::maybe-natp)
  (b* ((depth (lnfix depth))
       ((when (or (endp classes)
                  (endp levels)))
        nil)
       (class (car classes)))
    (cond ((bidi-class-isolate-initiator-p class)
           (bidi-closing-pdi-level (cdr classes) (cdr levels) (+ 1 depth)))
          ((equal (bidi-class-kind class) :pop-directional-isolate)
           (if (equal depth 0)
               (lnfix (car levels))
             (bidi-closing-pdi-level (cdr classes) (cdr levels) (- depth 1))))
          (t (bidi-closing-pdi-level (cdr classes) (cdr levels) depth))))
  :hooks nil)

; Whether each PDI of a list that closes an isolate initiator of the list
; has the level of the isolate initiator.
(define bidi-classes-keep-level-p ((classes bidi-class-listp)
                                   (levels nat-listp))
  :returns (yes/no booleanp)
  (or (endp classes)
      (endp levels)
      (and (b* ((level? (bidi-closing-pdi-level (cdr classes)
                                                (cdr levels)
                                                0)))
             (or (not (bidi-class-isolate-initiator-p (car classes)))
                 (not level?)
                 (equal level? (car levels))))
           (bidi-classes-keep-level-p (cdr classes) (cdr levels))))
  :hooks nil)

; The level of the entry of the stack under the entry
; of the isolate that a PDI closes after it has closed J others.
(local
 (defun floor-level (top below j)
   (cond ((atom below) (directional-status->level top))
         ((directional-status->isolate top)
          (if (zp j)
              (directional-status->level (car below))
            (floor-level (car below) (cdr below) (- j 1))))
         (t (floor-level (car below) (cdr below) j)))))

(defrulel floor-level-of-cons
  (equal (floor-level top (cons a x) j)
         (if (directional-status->isolate top)
             (if (zp j)
                 (directional-status->level a)
               (floor-level a x (- j 1)))
           (floor-level a x j)))
  :expand ((floor-level top (cons a x) j)))

(defruledl floor-level-in-terms-of-pop-to-isolate
  (implies (and (directional-status-p top)
                (directional-status-listp below)
                (natp j)
                (< j (count-above top below)))
           (b* (((mv & below1)
                 (directional-status-pop-to-isolate top below)))
             (equal (floor-level top below j)
                    (if (equal j 0)
                        (directional-status->level (car below1))
                      (floor-level (car below1) (cdr below1) (- j 1))))))
  :induct (directional-status-pop-to-isolate top below)
  :enable directional-status-pop-to-isolate
  :expand ((floor-level top below j)
           (count-above top below)))

(defruledl floor-level-of-bidi-explicit-step
  (implies (and (ok-p st)
                (explicit-state-p st)
                (not (equal (bidi-class-kind class) :paragraph-separator))
                (or (not (bidi-class-initiator-p class))
                    (<= (directional-status->level (explicit-state->top st))
                        119))
                (natp j)
                (< j (explicit-state->valid-isolates st)))
           (b* (((mv level & new-st) (bidi-explicit-step class rest st 0))
                (new-top (explicit-state->top new-st))
                (new-below (explicit-state->below new-st))
                (old (floor-level (explicit-state->top st)
                                  (explicit-state->below st)
                                  j)))
             (cond ((bidi-class-isolate-initiator-p class)
                    (equal (floor-level new-top new-below (+ 1 j)) old))
                   ((equal (bidi-class-kind class) :pop-directional-isolate)
                    (if (equal j 0)
                        (equal level old)
                      (equal (floor-level new-top new-below (- j 1)) old)))
                   (t (equal (floor-level new-top new-below j) old)))))
  :enable (bidi-explicit-step
           bidi-class-initiator-p
           bidi-class-isolate-initiator-p
           explicit-state-enter-embedding
           explicit-state-enter-isolate
           explicit-state-leave-isolate
           explicit-state-leave-embedding
           bidi-max-depth
           ok-p)
  :use ((:instance floor-level-in-terms-of-pop-to-isolate
                   (top (explicit-state->top st))
                   (below (explicit-state->below st))))
  :expand ((floor-level (explicit-state->top st)
                        (explicit-state->below st)
                        j)))

(defruledl bidi-closing-pdi-level-of-bidi-explicit-levels-from
  (implies (and (bidi-explicit-closed-p y st)
                (ok-p st)
                (explicit-state-p st)
                (natp j)
                (< j (explicit-state->valid-isolates st)))
           (equal (bidi-closing-pdi-level
                   y
                   (mv-nth 0 (bidi-explicit-levels-from y st 0))
                   j)
                  (floor-level (explicit-state->top st)
                               (explicit-state->below st)
                               j)))
  :induct (closed-induction y st j)
  :expand ((bidi-explicit-closed-p y st)
           (bidi-explicit-levels-from y st 0)
           (:free (levels j) (bidi-closing-pdi-level y levels j)))
  :hints ('(:use ((:instance ok-p-of-bidi-explicit-step
                             (class (car y))
                             (rest (cdr y)))
                  (:instance floor-level-of-bidi-explicit-step
                             (class (car y))
                             (rest (cdr y)))))))

(defruledl floor-level-after-isolate-initiator
  (implies (and (ok-p st)
                (explicit-state-p st)
                (bidi-class-isolate-initiator-p class)
                (<= (directional-status->level (explicit-state->top st)) 119))
           (b* (((mv level & new-st) (bidi-explicit-step class rest st 0)))
             (equal (floor-level (explicit-state->top new-st)
                                 (explicit-state->below new-st)
                                 0)
                    level)))
  :enable (bidi-explicit-step
           bidi-class-isolate-initiator-p
           explicit-state-enter-isolate
           bidi-max-depth
           ok-p))

(defruledl bidi-classes-keep-level-p-of-bidi-explicit-levels-from
  (implies (and (bidi-explicit-closed-p x st)
                (ok-p st)
                (explicit-state-p st))
           (bidi-classes-keep-level-p
            x
            (mv-nth 0 (bidi-explicit-levels-from x st 0))))
  :induct (state-after x st)
  :expand ((bidi-explicit-closed-p x st)
           (bidi-explicit-levels-from x st 0)
           (:free (levels) (bidi-classes-keep-level-p x levels)))
  :enable bidi-class-initiator-p-when-isolate-initiator
  :hints ('(:use ((:instance ok-p-of-bidi-explicit-step
                             (class (car x))
                             (rest (cdr x)))
                  (:instance floor-level-after-isolate-initiator
                             (class (car x))
                             (rest (cdr x)))
                  (:instance
                   bidi-closing-pdi-level-of-bidi-explicit-levels-from
                   (y (cdr x))
                   (st (state-after-step (car x) (cdr x) st))
                   (j 0)))))
  :prep-lemmas
  ((defruled bidi-class-initiator-p-when-isolate-initiator
     (implies (bidi-class-isolate-initiator-p class)
              (bidi-class-initiator-p class))
     :enable (bidi-class-initiator-p bidi-class-isolate-initiator-p))))

; The theorem of this part.
(defruled bidi-classes-keep-level-p-of-bidi-explicit-levels
  (implies (bidi-closed-classes-p x p)
           (bidi-classes-keep-level-p x (mv-nth 0 (bidi-explicit-levels x p))))
  :enable (bidi-closed-classes-p
           bidi-explicit-levels
           bidi-explicit-levels-from-of-paragraph-level-when-closed
           ok-p)
  :use ((:instance bidi-classes-keep-level-p-of-bidi-explicit-levels-from
                   (st (make-explicit-state
                        :top (make-directional-status
                              :level p
                              :override (directional-override-neutral)
                              :isolate nil)
                        :below nil
                        :overflow-isolates 0
                        :overflow-embeddings 0
                        :valid-isolates 0)))))
