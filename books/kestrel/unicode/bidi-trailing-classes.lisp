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

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems
; of the book source-code-ordering-theorem.lisp,
; which includes it locally through other books.
; See that book for the outline of the proof.
;
; A class is trailing here if it is WS (White Space)
; or the class of an isolate formatting character.
; This book proves three facts about the levels that the rules W1 to I2
; of the Unicode Bidirectional Algorithm give to one isolating run sequence
; (function BIDI-RESOLVE-SEQUENCE):
;
; - If the classes of the sequence end with trailing classes,
;   the rules for the weak types change nothing in that end
;   (theorem BIDI-RESOLVE-WEAK-TYPES-OF-APPEND-OF-TRAILING).
;
; - If moreover eos has the direction of the embedding level,
;   the characters of that end get the embedding level
;   (theorem NTHCDR-OF-BIDI-RESOLVE-SEQUENCE-OF-APPEND-OF-TRAILING):
;   rules N1 and N2 give them the embedding direction,
;   and rules I1 and I2 leave the level of such a character.
;
; - Adding an even number to the embedding level,
;   with the same sos and eos, adds that number to every level
;   (theorem BIDI-RESOLVE-SEQUENCE-OF-+-OF-EVEN).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable fix)))

; A class that rules W1 to W7 and N0 leave as it is and that rules N1 and N2
; treat as neutral: white space or an isolate formatting character.
(define bidi-trailing-class-p ((class bidi-class-p))
  :returns (yes/no booleanp)
  (or (equal (bidi-class-kind class) :white-space)
      (bidi-class-isolate-formatting-p class))
  :hooks (:fix))

(define bidi-trailing-classes-p ((classes bidi-class-listp))
  :returns (yes/no booleanp)
  (or (endp classes)
      (and (bidi-trailing-class-p (car classes))
           (bidi-trailing-classes-p (cdr classes))))
  :hooks nil)

(defrulel trailing-class-facts
  (implies (bidi-trailing-class-p class)
           (and (not (equal (bidi-class-kind class) :nonspacing-mark))
                (not (equal (bidi-class-kind class) :european-number))
                (not (equal (bidi-class-kind class) :arabic-number))
                (not (equal (bidi-class-kind class) :arabic-letter))
                (not (equal (bidi-class-kind class) :european-separator))
                (not (equal (bidi-class-kind class) :european-terminator))
                (not (equal (bidi-class-kind class) :common-separator))
                (not (equal (bidi-class-kind class) :left-to-right))
                (not (equal (bidi-class-kind class) :right-to-left))
                (not (equal (bidi-class-kind class) :other-neutral))
                (not (bidi-class-strong-p class))
                (bidi-class-neutral-or-isolate-p class)))
  :enable (bidi-trailing-class-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p
           bidi-class-strong-p
           bidi-class-neutral-or-isolate-p
           bidi-class-neutral-p))

;;;;;;;;;;;;;;;;;;;; rules W1 to W7

(defrulel bidi-w1-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-w1 x previous)
                  (bidi-class-list-fix x)))
  :induct (bidi-w1 x previous)
  :enable (bidi-w1 bidi-trailing-classes-p))

(defrulel bidi-w1-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w1 (append x y) previous)
                  (append (bidi-w1 x previous)
                          (bidi-class-list-fix y))))
  :induct (bidi-w1 x previous)
  :enable (bidi-w1 append))

(defrulel bidi-w2-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-w2 x strong)
                  (bidi-class-list-fix x)))
  :induct (bidi-w2 x strong)
  :enable (bidi-w2 bidi-trailing-classes-p))

(defrulel bidi-w2-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w2 (append x y) strong)
                  (append (bidi-w2 x strong)
                          (bidi-class-list-fix y))))
  :induct (bidi-w2 x strong)
  :enable (bidi-w2 append))

(defrulel bidi-w3-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-w3 x)
                  (bidi-class-list-fix x)))
  :induct (bidi-w3 x)
  :enable (bidi-w3 bidi-trailing-classes-p))

(defrulel bidi-w3-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w3 (append x y))
                  (append (bidi-w3 x)
                          (bidi-class-list-fix y))))
  :induct (bidi-w3 x)
  :enable (bidi-w3 append))

(defrulel bidi-w4-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-w4 x previous)
                  (bidi-class-list-fix x)))
  :induct (bidi-w4 x previous)
  :enable (bidi-w4 bidi-trailing-classes-p))

(defrulel bidi-w4-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w4 (append x y) previous)
                  (append (bidi-w4 x previous)
                          (bidi-class-list-fix y))))
  :induct (bidi-w4 x previous)
  :enable (bidi-w4 append bidi-trailing-classes-p)
  :disable (bidi-class-fix-when-european-separator
            bidi-class-fix-when-common-separator
            bidi-class-fix-when-european-number
            bidi-class-fix-when-arabic-number))

(defrulel bidi-w5-forward-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-w5-forward x after-number)
                  (bidi-class-list-fix x)))
  :induct (bidi-w5-forward x after-number)
  :enable (bidi-w5-forward bidi-trailing-classes-p))

(defrulel bidi-w5-forward-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w5-forward (append x y) after-number)
                  (append (bidi-w5-forward x after-number)
                          (bidi-class-list-fix y))))
  :induct (bidi-w5-forward x after-number)
  :enable (bidi-w5-forward append))

; After a class that is not a European number or terminator,
; the first half of rule W5 goes on as from the start.
(defrulel bidi-w5-forward-of-append-of-trailing-first
  (implies (and (bidi-trailing-classes-p x)
                (consp x))
           (equal (bidi-w5-forward (append x y) after-number)
                  (append (bidi-class-list-fix x)
                          (bidi-w5-forward y nil))))
  :induct (bidi-w5-forward x after-number)
  :enable (bidi-w5-forward append bidi-trailing-classes-p))

(defrulel bidi-trailing-classes-p-of-append
  (equal (bidi-trailing-classes-p (append x y))
         (and (bidi-trailing-classes-p x)
              (bidi-trailing-classes-p y)))
  :induct (len x)
  :enable (len append bidi-trailing-classes-p))

(defrulel bidi-trailing-classes-p-of-rev
  (equal (bidi-trailing-classes-p (rev x))
         (bidi-trailing-classes-p x))
  :induct (len x)
  :enable (len rev bidi-trailing-classes-p))

(defrulel bidi-trailing-classes-p-of-bidi-class-list-fix
  (equal (bidi-trailing-classes-p (bidi-class-list-fix x))
         (bidi-trailing-classes-p x))
  :induct (len x)
  :enable (len bidi-class-list-fix bidi-trailing-classes-p))

(defrulel rev-of-bidi-class-list-fix
  (equal (rev (bidi-class-list-fix x))
         (bidi-class-list-fix (rev x)))
  :induct (len x)
  :enable (len rev bidi-class-list-fix))

(defrulel bidi-class-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (bidi-class-list-fix x)
                  nil))
  :enable bidi-class-list-fix)

(defrulel bidi-w5-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w5 (append x y))
                  (append (bidi-w5 x)
                          (bidi-class-list-fix y))))
  :enable bidi-w5
  :cases ((consp y)))

(defrulel bidi-w6-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-w6 x)
                  (bidi-class-list-fix x)))
  :induct (bidi-w6 x)
  :enable (bidi-w6 bidi-trailing-classes-p))

(defrulel bidi-w6-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w6 (append x y))
                  (append (bidi-w6 x)
                          (bidi-class-list-fix y))))
  :induct (bidi-w6 x)
  :enable (bidi-w6 append))

(defrulel bidi-w7-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-w7 x strong)
                  (bidi-class-list-fix x)))
  :induct (bidi-w7 x strong)
  :enable (bidi-w7 bidi-trailing-classes-p))

(defrulel bidi-w7-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-w7 (append x y) strong)
                  (append (bidi-w7 x strong)
                          (bidi-class-list-fix y))))
  :induct (bidi-w7 x strong)
  :enable (bidi-w7 append)
  :disable (bidi-class-fix-when-left-to-right
            bidi-class-fix-when-right-to-left))

(defruled bidi-resolve-weak-types-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (equal (bidi-resolve-weak-types (append x y) sos)
                  (append (bidi-resolve-weak-types x sos)
                          (bidi-class-list-fix y))))
  :enable bidi-resolve-weak-types)

;;;;;;;;;;;;;;;;;;;; rule N0: the bracket pairs lie before the trailing classes

(local
 (defun roles-none-from-p (k roles position)
   (or (endp roles)
       (and (or (< position k)
                (equal (bidi-bracket-role-kind (car roles)) :none))
            (roles-none-from-p k (cdr roles) (+ 1 position))))))

(local
 (defun stack-below-p (k stack)
   (or (endp stack)
       (and (< (open-bracket->position (car stack)) k)
            (stack-below-p k (cdr stack))))))

(local
 (defun pairs-below-p (k pairs)
   (or (endp pairs)
       (and (< (bracket-pair->open (car pairs)) k)
            (< (bracket-pair->close (car pairs)) k)
            (pairs-below-p k (cdr pairs))))))

(defrulel stack-below-p-of-open-bracket-list-fix
  (equal (stack-below-p k (open-bracket-list-fix stack))
         (stack-below-p k stack))
  :induct (len stack)
  :enable (len open-bracket-list-fix))

(defrulel open-bracket-stack-find-when-stack-below-p
  (implies (stack-below-p k stack)
           (and (implies (mv-nth 0 (open-bracket-stack-find stack id))
                         (< (mv-nth 1 (open-bracket-stack-find stack id)) k))
                (stack-below-p k (mv-nth 2 (open-bracket-stack-find stack
                                                                    id)))))
  :induct (open-bracket-stack-find stack id)
  :enable open-bracket-stack-find)

(defrulel pairs-below-p-of-bidi-bracket-pairs-from
  (implies (and (roles-none-from-p k roles position)
                (stack-below-p k stack)
                (natp position))
           (pairs-below-p k (mv-nth 1 (bidi-bracket-pairs-from roles
                                                               position
                                                               stack))))
  :induct (bidi-bracket-pairs-from roles position stack)
  :enable (bidi-bracket-pairs-from nfix natp))

(defrulel pairs-below-p-of-bracket-pair-list-fix
  (equal (pairs-below-p k (bracket-pair-list-fix pairs))
         (pairs-below-p k pairs))
  :induct (len pairs)
  :enable (len bracket-pair-list-fix))

(defrulel pairs-below-p-of-bracket-pair-insert
  (implies (and (pairs-below-p k pairs)
                (< (bracket-pair->open pair) k)
                (< (bracket-pair->close pair) k))
           (pairs-below-p k (bracket-pair-insert pair pairs)))
  :induct (bracket-pair-insert pair pairs)
  :enable bracket-pair-insert)

(defrulel pairs-below-p-of-bracket-pairs-sort
  (implies (pairs-below-p k pairs)
           (pairs-below-p k (bracket-pairs-sort pairs)))
  :induct (bracket-pairs-sort pairs)
  :enable bracket-pairs-sort)

(local
 (defun roles-induction (classes roles position)
   (if (or (endp classes)
           (endp roles))
       position
     (roles-induction (cdr classes) (cdr roles) (+ 1 position)))))

(defrulel roles-none-from-p-of-roles-of-trailing
  (implies (and (bidi-trailing-classes-p y)
                (<= k position))
           (roles-none-from-p k
                              (bidi-current-bracket-roles y roles)
                              position))
  :induct (roles-induction y roles position)
  :enable (bidi-current-bracket-roles bidi-trailing-classes-p))

(defrulel roles-none-from-p-of-roles-of-append-of-trailing
  (implies (and (bidi-trailing-classes-p y)
                (natp position))
           (roles-none-from-p (+ position (len x))
                              (bidi-current-bracket-roles (append x y) roles)
                              position))
  :induct (roles-induction x roles position)
  :enable (bidi-current-bracket-roles len append fix natp))

(defrulel pairs-below-p-of-bidi-bracket-pairs-of-append-of-trailing
  (implies (bidi-trailing-classes-p y)
           (pairs-below-p (len x)
                          (bidi-bracket-pairs (append x y) roles)))
  :enable (bidi-bracket-pairs fix)
  :use (:instance roles-none-from-p-of-roles-of-append-of-trailing
                  (position 0))
  :disable roles-none-from-p-of-roles-of-append-of-trailing)

;;;;;;;;;;;;;;;;;;;; rule N0 keeps what comes after the bracket pairs

(defrulel bidi-n0-set-pair-when-past-the-pair
  (implies (and (< (bracket-pair->open pair) position)
                (< (bracket-pair->close pair) position)
                (natp position)
                (not (and after-bracket
                          (bidi-starts-with-mark-p originals))))
           (equal (bidi-n0-set-pair classes
                                    originals
                                    position
                                    pair
                                    direction
                                    after-bracket)
                  (bidi-class-list-fix classes)))
  :induct (bidi-n0-set-pair classes
                            originals
                            position
                            pair
                            direction
                            after-bracket)
  :enable (bidi-n0-set-pair bidi-starts-with-mark-p nfix natp default-cdr))

(defrulel not-bidi-starts-with-mark-p-when-not-consp
  (implies (not (consp x))
           (not (bidi-starts-with-mark-p x)))
  :enable bidi-starts-with-mark-p)

(local
 (defun set-pair-induction (j classes originals position after-bracket pair)
   (if (or (zp j)
           (endp classes))
       (list originals position after-bracket)
     (set-pair-induction
      (- j 1)
      (cdr classes)
      (cdr originals)
      (+ 1 (nfix position))
      (or (equal (nfix position) (bracket-pair->open pair))
          (equal (nfix position) (bracket-pair->close pair))
          (and after-bracket
               (bidi-starts-with-mark-p (bidi-class-list-fix originals))))
      pair))))

(defrulel nthcdr-of-bidi-n0-set-pair-when-past-the-pair
  (implies (and (< (bracket-pair->open pair) (+ position j))
                (< (bracket-pair->close pair) (+ position j))
                (natp position)
                (natp j)
                (not (bidi-starts-with-mark-p (nthcdr j originals))))
           (equal (nthcdr j (bidi-n0-set-pair classes
                                              originals
                                              position
                                              pair
                                              direction
                                              after-bracket))
                  (nthcdr j (bidi-class-list-fix classes))))
  :induct (set-pair-induction j classes originals position after-bracket pair)
  :enable (nthcdr nfix natp fix bidi-class-list-fix default-cdr)
  :expand ((:free (after)
            (bidi-n0-set-pair classes originals position pair direction
                              after))))

(defrulel nthcdr-of-bidi-n0-set-pair-from-0-when-past-the-pair
  (implies (and (< (bracket-pair->open pair) j)
                (< (bracket-pair->close pair) j)
                (natp j)
                (not (bidi-starts-with-mark-p (nthcdr j originals))))
           (equal (nthcdr j (bidi-n0-set-pair classes
                                              originals
                                              0
                                              pair
                                              direction
                                              after-bracket))
                  (nthcdr j (bidi-class-list-fix classes))))
  :use (:instance nthcdr-of-bidi-n0-set-pair-when-past-the-pair
                  (position 0))
  :disable nthcdr-of-bidi-n0-set-pair-when-past-the-pair
  :enable (fix natp))

(defrulel nthcdr-of-bidi-n0-pair-when-past-the-pair
  (implies (and (< (bracket-pair->open pair) j)
                (< (bracket-pair->close pair) j)
                (natp j)
                (not (bidi-starts-with-mark-p (nthcdr j originals))))
           (equal (nthcdr j (bidi-n0-pair classes originals pair sos embedding))
                  (nthcdr j (bidi-class-list-fix classes))))
  :enable bidi-n0-pair)

(defrulel nthcdr-of-bidi-n0-pairs-when-past-the-pairs
  (implies (and (pairs-below-p j pairs)
                (natp j)
                (not (bidi-starts-with-mark-p (nthcdr j originals))))
           (equal (nthcdr j (bidi-n0-pairs classes
                                           originals
                                           pairs
                                           sos
                                           embedding))
                  (nthcdr j (bidi-class-list-fix classes))))
  :induct (bidi-n0-pairs classes originals pairs sos embedding)
  :enable bidi-n0-pairs)

(defrulel nthcdr-of-len-of-append-of-bidi-class-list-fix
  (equal (nthcdr (len w) (append (bidi-class-list-fix w) z))
         z)
  :induct (len w)
  :enable (len nthcdr append bidi-class-list-fix fix))

(defrulel nthcdr-of-len-of-append
  (equal (nthcdr (len w) (append w z))
         z)
  :induct (len w)
  :enable (len nthcdr append fix))

(defrulel nthcdr-of-bidi-n0-of-append-of-trailing
  (implies (and (bidi-trailing-classes-p y)
                (not (bidi-starts-with-mark-p (nthcdr (len w) originals))))
           (equal (nthcdr (len w)
                          (bidi-n0 (append w y) originals roles sos embedding))
                  (bidi-class-list-fix y)))
  :enable bidi-n0)

;;;;;;;;;;;;;;;;;;;; rules N1 and N2

(defrulel bidi-neutral-run-end-when-trailing
  (implies (bidi-trailing-classes-p x)
           (equal (bidi-neutral-run-end x eos)
                  (bidi-class-fix eos)))
  :induct (bidi-neutral-run-end x eos)
  :enable (bidi-neutral-run-end bidi-trailing-classes-p))

(defrulel bidi-n1-n2-when-trailing
  (implies (and (bidi-trailing-classes-p x)
                (equal (bidi-class-fix eos) (bidi-class-fix embedding)))
           (equal (bidi-n1-n2 x previous? eos embedding)
                  (repeat (len x) (bidi-class-fix embedding))))
  :induct (bidi-n1-n2 x previous? eos embedding)
  :enable (bidi-n1-n2 bidi-trailing-classes-p repeat len)
  :expand ((:free (eos) (bidi-n1-n2 x previous? eos embedding))
           (:free (a) (repeat (+ 1 (len (cdr x))) a))))

; The direction before the characters from a position on,
; for rules N1 and N2.
(local
 (defun n1-previous (j classes previous?)
   (cond ((zp j) previous?)
         ((endp classes) previous?)
         ((bidi-class-neutral-or-isolate-p (car classes))
          (n1-previous (- j 1) (cdr classes) previous?))
         (t (n1-previous (- j 1)
                         (cdr classes)
                         (bidi-class-direction (car classes)))))))

(defrulel nthcdr-of-bidi-n1-n2
  (equal (nthcdr j (bidi-n1-n2 classes previous? eos embedding))
         (bidi-n1-n2 (nthcdr j classes)
                     (n1-previous j classes previous?)
                     eos
                     embedding))
  :induct (n1-previous j classes previous?)
  :enable (nthcdr)
  :expand ((bidi-n1-n2 classes previous? eos embedding)
           (bidi-n1-n2 nil previous? eos embedding)))

;;;;;;;;;;;;;;;;;;;; rules I1 and I2

(defrulel nthcdr-of-bidi-implicit-levels
  (equal (nthcdr j (bidi-implicit-levels classes level))
         (bidi-implicit-levels (nthcdr j classes) level))
  :induct (nthcdr j classes)
  :enable (nthcdr bidi-implicit-levels))

(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(defrulel bidi-implicit-level-of-bidi-level-direction
  (equal (bidi-implicit-level (bidi-level-direction level) level)
         (nfix level))
  :enable (bidi-implicit-level bidi-level-direction))

(defrulel bidi-implicit-levels-of-repeat-of-bidi-level-direction
  (equal (bidi-implicit-levels (repeat n (bidi-level-direction level)) level)
         (repeat n (nfix level)))
  :induct (repeat n level)
  :enable (repeat bidi-implicit-levels))

(defrulel not-bidi-starts-with-mark-p-when-trailing
  (implies (bidi-trailing-classes-p y)
           (not (bidi-starts-with-mark-p y)))
  :enable (bidi-starts-with-mark-p bidi-trailing-classes-p))

;;;;;;;;;;;;;;;;;;;; the theorem of this book

(defruled nthcdr-of-bidi-resolve-sequence-of-append-of-trailing
  (implies (and (bidi-trailing-classes-p y)
                (equal (bidi-class-fix eos) (bidi-level-direction level)))
           (equal (nthcdr (len x)
                          (bidi-resolve-sequence (append x y)
                                                 roles
                                                 sos
                                                 eos
                                                 level))
                  (repeat (len y) (nfix level))))
  :enable (bidi-resolve-sequence
           bidi-resolve-neutral-types
           bidi-resolve-weak-types-of-append-of-trailing)
  :use (:instance nthcdr-of-bidi-n0-of-append-of-trailing
                  (w (bidi-resolve-weak-types x sos))
                  (originals (append x y))
                  (embedding (bidi-level-direction level)))
  :disable nthcdr-of-bidi-n0-of-append-of-trailing)

;;;;;;;;;;;;;;;;;;;; the level of a sequence, plus an even number

(defrulel bidi-level-direction-of-+-of-even
  (implies (and (natp d)
                (evenp d)
                (natp level))
           (equal (bidi-level-direction (+ d level))
                  (bidi-level-direction level)))
  :enable (bidi-level-direction nfix natp))

(defrulel bidi-implicit-level-of-+-of-even
  (implies (and (natp d)
                (evenp d)
                (natp level))
           (equal (bidi-implicit-level class (+ d level))
                  (+ d (bidi-implicit-level class level))))
  :enable (bidi-implicit-level nfix natp))

(defrulel bidi-implicit-levels-of-+-of-even
  (implies (and (natp d)
                (evenp d)
                (natp level))
           (equal (bidi-implicit-levels classes (+ d level))
                  (nat-list-add (bidi-implicit-levels classes level) d)))
  :induct (len classes)
  :enable (len bidi-implicit-levels nat-list-add nfix natp))

(defruled bidi-resolve-sequence-of-+-of-even
  (implies (and (natp d)
                (evenp d)
                (natp level))
           (equal (bidi-resolve-sequence classes roles sos eos (+ d level))
                  (nat-list-add (bidi-resolve-sequence classes
                                                       roles
                                                       sos
                                                       eos
                                                       level)
                                d)))
  :enable bidi-resolve-sequence)
