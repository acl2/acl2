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
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable fix nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems of the book
; bidi-insertion-theorem.lisp, which includes it locally.
;
; It proves that, in one isolating run sequence,
; a character inserted right after a character of the sequence
; gets the level of that character and changes no other level,
; when the inserted character has the class NSM or the class of
; the character before it, and the character before it has one of
; the classes L, R, AL, ON and NSM and is not a bracket
; (see bidi-resolve-sequence-of-insert-after-nth at the end).
;
; Rule W1 gives the inserted character the class of the character
; before it.  So after rule W1 the list of classes is the list
; with the class at one position repeated (see dup-nth),
; and each of the rules that follow gives the repeated position
; what it gives the position before.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists.

(defrulel bidi-class-listp-of-insert-after-nth
  (implies (and (bidi-class-listp x)
                (bidi-class-p elem))
           (bidi-class-listp (insert-after-nth n elem x)))
  :induct t
  :enable insert-after-nth)

(defrulel bidi-class-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (bidi-class-list-fix x)
                  nil))
  :enable bidi-class-list-fix)

(defrulel bidi-class-list-fix-of-dup-nth
  (equal (bidi-class-list-fix (dup-nth n x))
         (dup-nth n (bidi-class-list-fix x)))
  :induct (dup-nth n x)
  :enable dup-nth)

(defrulel nat-listp-of-dup-nth
  (implies (nat-listp x)
           (nat-listp (dup-nth n x)))
  :induct t
  :enable dup-nth)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule W1.

(local
 (defun w1-induct (n classes previous)
   (b* (((when (or (zp n) (endp classes))) (list n classes previous))
        (class (bidi-class-fix (car classes)))
        (new-class
         (cond ((not (equal (bidi-class-kind class) :nonspacing-mark))
                class)
               ((bidi-class-isolate-formatting-p previous)
                (bidi-class-other-neutral))
               (t (bidi-class-fix previous)))))
     (w1-induct (- n 1) (cdr classes) new-class))))

(defrulel bidi-w1-of-insert-after-nth
  (implies (and (< (nfix n) (len classes))
                (not (bidi-class-isolate-formatting-p (nth n classes)))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-fix mark)
                           (bidi-class-fix (nth n classes)))))
           (equal (bidi-w1 (insert-after-nth n mark classes) previous)
                  (dup-nth n (bidi-w1 classes previous))))
  :induct (w1-induct n classes previous)
  :enable (insert-after-nth dup-nth nth len nfix
                            bidi-class-isolate-formatting-p
                            bidi-class-isolate-initiator-p)
  :expand ((bidi-w1 classes previous)
           (:free (a b) (bidi-w1 (cons a b) previous))
           (:free (a b c) (bidi-w1 (cons a b) c))))

;;;;;;;;;;;;;;;;;;;;

; Rule W2.

(local
 (defun w2-next-strong (class strong)
   (b* ((class (bidi-class-fix class)))
     (bidi-class-case class
                      :left-to-right (bidi-class-left-to-right)
                      :right-to-left (bidi-class-right-to-left)
                      :arabic-letter (bidi-class-arabic-letter)
                      :otherwise (bidi-class-fix strong)))))

(local
 (defun w2-induct (n classes strong)
   (b* (((when (or (zp n) (endp classes))) (list n classes strong)))
     (w2-induct (- n 1) (cdr classes) (w2-next-strong (car classes) strong)))))

(local (in-theory (disable w2-next-strong)))

(defrulel bidi-w2-of-dup-nth
  (equal (bidi-w2 (dup-nth n classes) strong)
         (dup-nth n (bidi-w2 classes strong)))
  :induct (w2-induct n classes strong)
  :enable (dup-nth w2-next-strong bidi-class-strong-p)
  :expand ((bidi-w2 classes strong)
           (:free (a b c) (bidi-w2 (cons a b) c))
           (:free (c) (bidi-w2 nil c))))

;;;;;;;;;;;;;;;;;;;;

; Rule W3.

(defrulel bidi-w3-of-dup-nth
  (equal (bidi-w3 (dup-nth n classes))
         (dup-nth n (bidi-w3 classes)))
  :induct (dup-nth n classes)
  :enable (dup-nth)
  :expand ((bidi-w3 classes)
           (:free (a b) (bidi-w3 (cons a b)))
           (bidi-w3 nil)))

;;;;;;;;;;;;;;;;;;;;

; Rule W4.  A single separator between two numbers changes;
; repeating a separator would make it not single.
; So the position repeated must not be a separator,
; or must have the class of the position before it
; (or of PREVIOUS, at the start),
; in which case it is not single anyway.

(local
 (define w4-dup-ok ((n natp) (classes bidi-class-listp)
                    (previous bidi-class-p))
   :returns (yes/no booleanp)
   (b* ((class (bidi-class-fix (nth n classes)))
        (before (if (zp n)
                    (bidi-class-fix previous)
                  (bidi-class-fix (nth (- n 1) classes)))))
     (or (not (member-eq (bidi-class-kind class)
                         '(:european-separator :common-separator)))
         (equal before class)))
   :verify-guards nil
   :hooks nil))

(local
 (defun w4-induct (n classes previous)
   (b* (((when (or (zp n) (endp classes))) (list n classes previous)))
     (w4-induct (- n 1) (cdr classes) (bidi-class-fix (car classes))))))

(defrulel bidi-w4-of-dup-nth
  (implies (and (< (nfix n) (len classes))
                (w4-dup-ok n classes previous))
           (equal (bidi-w4 (dup-nth n classes) previous)
                  (dup-nth n (bidi-w4 classes previous))))
  :induct (w4-induct n classes previous)
  :enable (dup-nth w4-dup-ok nth len nfix)
  :expand ((bidi-w4 classes previous)
           (:free (a b c) (bidi-w4 (cons a b) c))
           (:free (c) (bidi-w4 nil c))))

;;;;;;;;;;;;;;;;;;;;

; Rule W5.

(local
 (defun w5-induct (n classes after-number)
   (b* (((when (or (zp n) (endp classes))) (list n classes after-number))
        (class (bidi-class-fix (car classes)))
        (new-class
         (if (and after-number
                  (equal (bidi-class-kind class) :european-terminator))
             (bidi-class-european-number)
           class)))
     (w5-induct (- n 1)
                (cdr classes)
                (equal (bidi-class-kind new-class) :european-number)))))

(defrulel bidi-w5-forward-of-dup-nth
  (equal (bidi-w5-forward (dup-nth n classes) after-number)
         (dup-nth n (bidi-w5-forward classes after-number)))
  :induct (w5-induct n classes after-number)
  :enable (dup-nth)
  :expand ((bidi-w5-forward classes after-number)
           (:free (a b c) (bidi-w5-forward (cons a b) c))
           (:free (c) (bidi-w5-forward nil c))))

(defrulel bidi-w5-of-dup-nth
  (implies (< (nfix n) (len classes))
           (equal (bidi-w5 (dup-nth n classes))
                  (dup-nth n (bidi-w5 classes))))
  :enable (bidi-w5 nfix))

;;;;;;;;;;;;;;;;;;;;

; Rule W6.

(defrulel bidi-w6-of-dup-nth
  (equal (bidi-w6 (dup-nth n classes))
         (dup-nth n (bidi-w6 classes)))
  :induct (dup-nth n classes)
  :enable (dup-nth)
  :expand ((bidi-w6 classes)
           (:free (a b) (bidi-w6 (cons a b)))
           (bidi-w6 nil)))

;;;;;;;;;;;;;;;;;;;;

; Rule W7.

(local
 (defun w7-induct (n classes strong)
   (b* (((when (or (zp n) (endp classes))) (list n classes strong))
        (class (bidi-class-fix (car classes)))
        (strong (bidi-class-case class
                                 :left-to-right (bidi-class-left-to-right)
                                 :right-to-left (bidi-class-right-to-left)
                                 :otherwise (bidi-class-fix strong))))
     (w7-induct (- n 1) (cdr classes) strong))))

(defrulel bidi-w7-of-dup-nth
  (equal (bidi-w7 (dup-nth n classes) strong)
         (dup-nth n (bidi-w7 classes strong)))
  :induct (w7-induct n classes strong)
  :enable (dup-nth)
  :expand ((bidi-w7 classes strong)
           (:free (a b c) (bidi-w7 (cons a b) c))
           (:free (c) (bidi-w7 nil c))))

;;;;;;;;;;;;;;;;;;;;

; The condition of rule W4 holds after rules W1 to W3
; at a position of class L, R, AL, ON or NSM.
; A position of class L, R, AL or ON is not a separator after them.
; A position of class NSM has, after rule W1, the class ON
; or the class of the position before it (or PREVIOUS, at the start),
; and rules W2 and W3 do not change a separator.

(local
 (defun w2-strong-before (n classes strong)
   (b* (((when (or (zp n) (endp classes))) (bidi-class-fix strong)))
     (w2-strong-before (- n 1)
                       (cdr classes)
                       (w2-next-strong (car classes) strong)))))

(local (in-theory (disable w2-strong-before)))

(defrulel nth-of-bidi-w2
  (implies (< (nfix n) (len classes))
           (equal (nth n (bidi-w2 classes strong))
                  (b* ((class (bidi-class-fix (nth n classes))))
                    (if (and (equal (bidi-class-kind class)
                                    :european-number)
                             (equal (bidi-class-kind
                                     (w2-strong-before n classes strong))
                                    :arabic-letter))
                        (bidi-class-arabic-number)
                      class))))
  :induct (w2-induct n classes strong)
  :enable (nth len bidi-class-strong-p w2-next-strong w2-strong-before)
  :expand ((bidi-w2 classes strong)
           (:free (c) (bidi-w2 nil c))))

(defrulel nth-of-bidi-w3
  (implies (< (nfix n) (len classes))
           (equal (nth n (bidi-w3 classes))
                  (if (equal (bidi-class-kind (nth n classes))
                             :arabic-letter)
                      (bidi-class-right-to-left)
                    (bidi-class-fix (nth n classes)))))
  :induct (nth n classes)
  :enable (nth len)
  :expand ((bidi-w3 classes)
           (bidi-w3 nil)))

(defrulel car-of-bidi-w1
  (implies (consp classes)
           (equal (car (bidi-w1 classes previous))
                  (b* ((class (bidi-class-fix (car classes))))
                    (cond ((not (equal (bidi-class-kind class)
                                       :nonspacing-mark))
                           class)
                          ((bidi-class-isolate-formatting-p previous)
                           (bidi-class-other-neutral))
                          (t (bidi-class-fix previous))))))
  :expand (bidi-w1 classes previous))

(defrulel car-of-bidi-w2
  (implies (consp classes)
           (equal (car (bidi-w2 classes strong))
                  (b* ((class (bidi-class-fix (car classes))))
                    (if (and (equal (bidi-class-kind class)
                                    :european-number)
                             (equal (bidi-class-kind strong)
                                    :arabic-letter))
                        (bidi-class-arabic-number)
                      class))))
  :enable bidi-class-strong-p
  :expand (bidi-w2 classes strong))

(defrulel car-of-bidi-w3
  (implies (consp classes)
           (equal (car (bidi-w3 classes))
                  (if (equal (bidi-class-kind (car classes))
                             :arabic-letter)
                      (bidi-class-right-to-left)
                    (bidi-class-fix (car classes)))))
  :expand (bidi-w3 classes))

(defrulel bidi-class-kind-of-bidi-class-fix-of-nth-when-bidi-class-listp
  (implies (and (bidi-class-listp x)
                (< (nfix n) (len x)))
           (equal (bidi-class-fix (nth n x))
                  (nth n x))))

(defrulel w4-dup-ok-when-zp
  (implies (zp n)
           (equal (w4-dup-ok n x previous)
                  (b* ((class (bidi-class-fix (car x))))
                    (or (not (member-eq (bidi-class-kind class)
                                        '(:european-separator
                                          :common-separator)))
                        (equal (bidi-class-fix previous) class)))))
  :enable w4-dup-ok)

(defrulel w4-dup-ok-of-cons
  (implies (posp n)
           (equal (w4-dup-ok n (cons a x) previous)
                  (w4-dup-ok (- n 1) x a)))
  :enable (w4-dup-ok nth))

(defrulel w4-dup-ok-of-bidi-w1
  (implies (and (< (nfix n) (len classes))
                (bidi-mark-base-class-p (nth n classes)))
           (w4-dup-ok n (bidi-w1 classes previous) previous))
  :induct (w1-induct n classes previous)
  :enable (bidi-mark-base-class-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p
           nth len)
  :expand ((bidi-w1 classes previous)))

(defrulel w4-dup-ok-of-bidi-w2
  (implies (and (< (nfix n) (len classes))
                (w4-dup-ok n classes previous))
           (w4-dup-ok n (bidi-w2 classes strong) previous))
  :enable (w4-dup-ok nfix))

(defrulel w4-dup-ok-of-bidi-w3
  (implies (and (< (nfix n) (len classes))
                (w4-dup-ok n classes previous))
           (w4-dup-ok n (bidi-w3 classes) previous))
  :enable (w4-dup-ok nfix))

;;;;;;;;;;;;;;;;;;;;

; The rules W1 to W7.

(defrulel bidi-resolve-weak-types-of-insert-after-nth
  (implies (and (< (nfix n) (len classes))
                (bidi-mark-base-class-p (nth n classes))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-fix mark)
                           (bidi-class-fix (nth n classes)))))
           (equal (bidi-resolve-weak-types (insert-after-nth n mark classes)
                                           sos)
                  (dup-nth n (bidi-resolve-weak-types classes sos))))
  :enable (bidi-resolve-weak-types
           bidi-mark-base-class-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rules N1 and N2.

(defrulel bidi-neutral-run-end-of-dup-nth
  (equal (bidi-neutral-run-end (dup-nth n classes) eos)
         (bidi-neutral-run-end classes eos))
  :induct (dup-nth n classes)
  :enable dup-nth
  :expand ((bidi-neutral-run-end classes eos)
           (:free (a b) (bidi-neutral-run-end (cons a b) eos))
           (bidi-neutral-run-end nil eos)))

(local
 (defun n1-n2-induct (n classes previous?)
   (b* (((when (or (zp n) (endp classes))) (list n classes previous?))
        (class (bidi-class-fix (car classes)))
        (previous? (bidi-class-option-fix previous?)))
     (if (bidi-class-neutral-or-isolate-p class)
         (n1-n2-induct (- n 1) (cdr classes) previous?)
       (n1-n2-induct (- n 1) (cdr classes) (bidi-class-direction class))))))

(defrulel bidi-n1-n2-of-dup-nth
  (equal (bidi-n1-n2 (dup-nth n classes) previous? eos embedding)
         (dup-nth n (bidi-n1-n2 classes previous? eos embedding)))
  :induct (n1-n2-induct n classes previous?)
  :enable dup-nth
  :expand ((bidi-n1-n2 classes previous? eos embedding)
           (:free (a b c) (bidi-n1-n2 (cons a b) c eos embedding))
           (:free (c) (bidi-n1-n2 nil c eos embedding))
           (:free (a b) (bidi-neutral-run-end (cons a b) eos))))

;;;;;;;;;;;;;;;;;;;;

; Rules I1 and I2.

(defrulel bidi-implicit-levels-of-dup-nth
  (equal (bidi-implicit-levels (dup-nth n classes) level)
         (dup-nth n (bidi-implicit-levels classes level)))
  :induct (dup-nth n classes)
  :enable dup-nth
  :expand ((bidi-implicit-levels classes level)
           (:free (a b) (bidi-implicit-levels (cons a b) level))
           (bidi-implicit-levels nil level)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule N0.  The bracket pairs are given by positions.
; A position after the inserted one moves up by one;
; the others stay (see shift-position).
; The position repeated is not a bracket of a pair,
; because it has no role in a bracket pair.

(local
 (define shift-position ((p natp) (threshold natp))
   :returns (new-p natp :rule-classes (:rewrite :type-prescription))
   (if (<= (nfix p) (nfix threshold))
       (nfix p)
     (+ 1 (nfix p)))
   :hooks nil))

(local
 (define bracket-pair-shift ((pair bracket-pair-p) (threshold natp))
   :returns (new-pair bracket-pair-p)
   (make-bracket-pair
    :open (shift-position (bracket-pair->open pair) threshold)
    :close (shift-position (bracket-pair->close pair) threshold))
   :hooks nil))

(local
 (define bracket-pair-list-shift ((pairs bracket-pair-listp)
                                  (threshold natp))
   :returns (new-pairs bracket-pair-listp)
   (if (endp pairs)
       nil
     (cons (bracket-pair-shift (car pairs) threshold)
           (bracket-pair-list-shift (cdr pairs) threshold)))
   :hooks nil))

(local
 (define open-bracket-list-shift ((stack open-bracket-listp)
                                  (threshold natp))
   :returns (new-stack open-bracket-listp)
   (if (endp stack)
       nil
     (cons (change-open-bracket
            (car stack)
            :position (shift-position (open-bracket->position (car stack))
                                      threshold))
           (open-bracket-list-shift (cdr stack) threshold)))
   :hooks nil))

; Every opening bracket of a stack is at a position below a bound.

(local
 (define open-brackets-below-p ((stack open-bracket-listp) (bound natp))
   :returns (yes/no booleanp)
   (or (endp stack)
       (and (< (open-bracket->position (car stack)) (nfix bound))
            (open-brackets-below-p (cdr stack) bound)))
   :hooks nil))

; No bracket pair of a list has a bracket at a position.

(local
 (define bracket-pairs-avoid-p ((pairs bracket-pair-listp) (p natp))
   :returns (yes/no booleanp)
   (or (endp pairs)
       (and (not (equal (bracket-pair->open (car pairs)) (nfix p)))
            (not (equal (bracket-pair->close (car pairs)) (nfix p)))
            (bracket-pairs-avoid-p (cdr pairs) p)))
   :hooks nil))

;;;;;;;;;;;;;;;;;;;;

; The roles that the characters have for rule N0.

(local
 (defun cdr2-induct (n x y)
   (if (or (zp n) (endp x))
       (list n x y)
     (cdr2-induct (- n 1) (cdr x) (cdr y)))))

(defrulel bidi-current-bracket-roles-of-dup-nth
  (implies (and (< (nfix n) (len classes))
                (equal (len roles) (len classes)))
           (equal (bidi-current-bracket-roles
                   (dup-nth n classes)
                   (insert-after-nth n '(:none) roles))
                  (insert-after-nth n
                                    '(:none)
                                    (bidi-current-bracket-roles classes
                                                                roles))))
  :induct (cdr2-induct n classes roles)
  :enable (dup-nth insert-after-nth len)
  :expand ((bidi-current-bracket-roles classes roles)
           (:free (a b c d) (bidi-current-bracket-roles (cons a b) (cons c d)))
           (:free (x) (bidi-current-bracket-roles x nil))))

(defrulel nth-of-bidi-current-bracket-roles
  (implies (and (equal (bidi-bracket-role-kind (nth n roles)) :none)
                (< (nfix n) (len roles))
                (equal (len roles) (len classes)))
           (equal (bidi-bracket-role-kind
                   (nth n (bidi-current-bracket-roles classes roles)))
                  :none))
  :induct (cdr2-induct n classes roles)
  :enable (nth len)
  :expand ((bidi-current-bracket-roles classes roles)))

(defrulel len-of-bidi-current-bracket-roles
  (implies (equal (len roles) (len classes))
           (equal (len (bidi-current-bracket-roles classes roles))
                  (len classes)))
  :induct (bidi-current-bracket-roles classes roles)
  :enable (bidi-current-bracket-roles len))

;;;;;;;;;;;;;;;;;;;;

; The search for the bracket pairs.

(defrulel open-bracket-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (open-bracket-list-fix x)
                  nil))
  :enable open-bracket-list-fix)

(defrulel open-bracket-list-shift-of-open-bracket-list-fix
  (equal (open-bracket-list-shift (open-bracket-list-fix stack) threshold)
         (open-bracket-list-shift stack threshold))
  :induct (len stack)
  :enable (len open-bracket-list-shift))

(defrulel open-bracket-stack-find-of-open-bracket-list-shift
  (b* (((mv found position rest) (open-bracket-stack-find stack id)))
    (and (equal (mv-nth 0 (open-bracket-stack-find
                           (open-bracket-list-shift stack threshold)
                           id))
                found)
         (equal (mv-nth 1 (open-bracket-stack-find
                           (open-bracket-list-shift stack threshold)
                           id))
                (if found (shift-position position threshold) 0))
         (equal (mv-nth 2 (open-bracket-stack-find
                           (open-bracket-list-shift stack threshold)
                           id))
                (open-bracket-list-shift rest threshold))))
  :induct (open-bracket-stack-find stack id)
  :enable (open-bracket-stack-find open-bracket-list-shift shift-position))

(defrulel len-of-open-bracket-list-shift
  (equal (len (open-bracket-list-shift stack threshold))
         (len stack))
  :induct t
  :enable (open-bracket-list-shift len))

(defrulel bidi-bracket-pairs-from-of-shift
  (implies (< (nfix threshold) (nfix position))
           (b* (((mv overflow pairs)
                 (bidi-bracket-pairs-from roles position stack)))
             (and (equal (mv-nth 0 (bidi-bracket-pairs-from
                                    roles
                                    (+ 1 (nfix position))
                                    (open-bracket-list-shift stack
                                                             threshold)))
                         overflow)
                  (equal (mv-nth 1 (bidi-bracket-pairs-from
                                    roles
                                    (+ 1 (nfix position))
                                    (open-bracket-list-shift stack
                                                             threshold)))
                         (bracket-pair-list-shift pairs threshold)))))
  :induct (bidi-bracket-pairs-from roles position stack)
  :enable (bracket-pair-list-shift
           bracket-pair-shift
           open-bracket-list-shift
           shift-position
           (:induction bidi-bracket-pairs-from))
  :expand ((:free (p st) (bidi-bracket-pairs-from roles p st))))

(defrulel open-bracket-list-shift-when-below
  (implies (open-brackets-below-p stack (+ 1 (nfix threshold)))
           (equal (open-bracket-list-shift stack threshold)
                  (open-bracket-list-fix stack)))
  :induct (len stack)
  :enable (open-bracket-list-shift open-brackets-below-p shift-position len))

(local
 (defun pairs-insert-induct (n roles position stack)
   (b* (((when (or (zp n) (endp roles))) (list n roles position stack))
        (position (lnfix position))
        (role (bidi-bracket-role-fix (car roles))))
     (case (bidi-bracket-role-kind role)
       (:none (pairs-insert-induct (- n 1) (cdr roles) (+ 1 position) stack))
       (:open (pairs-insert-induct
               (- n 1)
               (cdr roles)
               (+ 1 position)
               (cons (make-open-bracket :id (bidi-bracket-role-open->id role)
                                        :position position)
                     (open-bracket-list-fix stack))))
       (t (b* (((mv found & rest)
                (open-bracket-stack-find stack
                                         (bidi-bracket-role-close->id role))))
            (pairs-insert-induct (- n 1)
                                 (cdr roles)
                                 (+ 1 position)
                                 (if found rest stack))))))))

(defrulel open-brackets-below-p-of-open-bracket-list-fix
  (equal (open-brackets-below-p (open-bracket-list-fix stack) bound)
         (open-brackets-below-p stack bound))
  :induct (len stack)
  :enable (open-brackets-below-p len))

(defrulel open-brackets-below-p-when-lower
  (implies (and (open-brackets-below-p stack bound)
                (<= (nfix bound) (nfix bound1)))
           (open-brackets-below-p stack bound1))
  :induct (len stack)
  :enable (open-brackets-below-p len))

(defrulel open-brackets-below-p-of-rest-of-open-bracket-stack-find
  (implies (open-brackets-below-p stack bound)
           (open-brackets-below-p (mv-nth 2 (open-bracket-stack-find stack id))
                                  bound))
  :induct (open-bracket-stack-find stack id)
  :enable (open-bracket-stack-find open-brackets-below-p))

(defrulel position-of-open-bracket-stack-find-when-below
  (implies (and (open-brackets-below-p stack bound)
                (mv-nth 0 (open-bracket-stack-find stack id)))
           (< (mv-nth 1 (open-bracket-stack-find stack id))
              (nfix bound)))
  :rule-classes :linear
  :induct (open-bracket-stack-find stack id)
  :enable (open-bracket-stack-find open-brackets-below-p))

; The search for the bracket pairs after the inserted position,
; from the general case above.

(defrulel bidi-bracket-pairs-from-after-insertion
  (implies (and (natp position)
                (open-brackets-below-p stack (+ 1 position)))
           (b* (((mv overflow pairs)
                 (bidi-bracket-pairs-from roles (+ 1 position) stack)))
             (and (equal (mv-nth 0 (bidi-bracket-pairs-from
                                    roles (+ 2 position) stack))
                         overflow)
                  (equal (mv-nth 1 (bidi-bracket-pairs-from
                                    roles (+ 2 position) stack))
                         (bracket-pair-list-shift pairs position)))))
  :use (:instance bidi-bracket-pairs-from-of-shift
                  (position (+ 1 position))
                  (threshold position))
  :disable bidi-bracket-pairs-from-of-shift)

(defrulel bidi-bracket-pairs-from-of-insert-after-nth
  (implies (and (natp position)
                (< (nfix n) (len roles))
                (open-brackets-below-p stack position))
           (b* (((mv overflow pairs)
                 (bidi-bracket-pairs-from roles position stack)))
             (and (equal (mv-nth 0 (bidi-bracket-pairs-from
                                    (insert-after-nth n
                                                      '(:none)
                                                      roles)
                                    position
                                    stack))
                         overflow)
                  (equal (mv-nth 1 (bidi-bracket-pairs-from
                                    (insert-after-nth n
                                                      '(:none)
                                                      roles)
                                    position
                                    stack))
                         (bracket-pair-list-shift pairs
                                                  (+ position (nfix n)))))))
  :induct (pairs-insert-induct n roles position stack)
  :enable (insert-after-nth
           open-brackets-below-p
           bracket-pair-list-shift
           bracket-pair-shift
           shift-position
           len)
  :expand ((:free (p st) (bidi-bracket-pairs-from roles p st))
           (:free (a b p st) (bidi-bracket-pairs-from (cons a b) p st))))

;;;;;;;;;;;;;;;;;;;;

; No bracket pair has a bracket at a position without a role.

(local
 (define open-brackets-avoid-p ((stack open-bracket-listp) (p natp))
   :returns (yes/no booleanp)
   (or (endp stack)
       (and (not (equal (open-bracket->position (car stack)) (nfix p)))
            (open-brackets-avoid-p (cdr stack) p)))
   :hooks nil))

(defrulel open-brackets-avoid-p-of-open-bracket-list-fix
  (equal (open-brackets-avoid-p (open-bracket-list-fix stack) p)
         (open-brackets-avoid-p stack p))
  :induct (len stack)
  :enable (open-brackets-avoid-p len))

(defrulel open-bracket-stack-find-when-avoid
  (implies (open-brackets-avoid-p stack p)
           (and (open-brackets-avoid-p
                 (mv-nth 2 (open-bracket-stack-find stack id))
                 p)
                (implies (mv-nth 0 (open-bracket-stack-find stack id))
                         (not (equal (mv-nth 1 (open-bracket-stack-find
                                                stack id))
                                     (nfix p))))))
  :induct (open-bracket-stack-find stack id)
  :enable (open-bracket-stack-find open-brackets-avoid-p))

(defrulel open-brackets-avoid-p-of-found-position
  (implies (mv-nth 0 (open-bracket-stack-find stack id))
           (not (open-brackets-avoid-p
                 stack
                 (mv-nth 1 (open-bracket-stack-find stack id)))))
  :induct (open-bracket-stack-find stack id)
  :enable (open-bracket-stack-find open-brackets-avoid-p))

(defrulel bracket-pair-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (bracket-pair-list-fix x)
                  nil))
  :enable bracket-pair-list-fix)

(defrulel bracket-pairs-avoid-p-of-bracket-pair-list-fix
  (equal (bracket-pairs-avoid-p (bracket-pair-list-fix pairs) p)
         (bracket-pairs-avoid-p pairs p))
  :induct (len pairs)
  :enable (bracket-pairs-avoid-p len))

(defrulel bracket-pairs-avoid-p-of-bidi-bracket-pairs-from
  (implies (and (natp p)
                (natp position)
                (open-brackets-avoid-p stack p)
                (or (< p position)
                    (equal (bidi-bracket-role-kind (nth (- p position) roles))
                           :none)))
           (bracket-pairs-avoid-p
            (mv-nth 1 (bidi-bracket-pairs-from roles position stack))
            p))
  :induct (bidi-bracket-pairs-from roles position stack)
  :enable (bidi-bracket-pairs-from
           bracket-pairs-avoid-p
           open-brackets-avoid-p
           nth))

(defrulel bracket-pairs-avoid-p-of-bracket-pair-insert
  (implies (and (bracket-pairs-avoid-p pairs p)
                (not (equal (bracket-pair->open pair) (nfix p)))
                (not (equal (bracket-pair->close pair) (nfix p))))
           (bracket-pairs-avoid-p (bracket-pair-insert pair pairs) p))
  :induct (bracket-pair-insert pair pairs)
  :enable (bracket-pair-insert bracket-pairs-avoid-p))

(defrulel bracket-pairs-avoid-p-of-bracket-pairs-sort
  (implies (bracket-pairs-avoid-p pairs p)
           (bracket-pairs-avoid-p (bracket-pairs-sort pairs) p))
  :induct (bracket-pairs-sort pairs)
  :enable (bracket-pairs-sort bracket-pairs-avoid-p))

;;;;;;;;;;;;;;;;;;;;

; Sorting the bracket pairs.  Moving the positions above a threshold up
; by one keeps their order.

(defrulel bracket-pair-shift-of-bracket-pair-fix
  (equal (bracket-pair-shift (bracket-pair-fix pair) threshold)
         (bracket-pair-shift pair threshold))
  :enable bracket-pair-shift)

(defrulel bracket-pair->open-of-bracket-pair-shift
  (equal (bracket-pair->open (bracket-pair-shift pair threshold))
         (shift-position (bracket-pair->open pair) threshold))
  :enable bracket-pair-shift)

(defrulel bracket-pair->close-of-bracket-pair-shift
  (equal (bracket-pair->close (bracket-pair-shift pair threshold))
         (shift-position (bracket-pair->close pair) threshold))
  :enable bracket-pair-shift)

(defrulel shift-position-strictly-monotonic
  (iff (< (shift-position a threshold) (shift-position b threshold))
       (< (nfix a) (nfix b)))
  :enable shift-position)

(defrulel bracket-pair-list-shift-of-bracket-pair-list-fix
  (equal (bracket-pair-list-shift (bracket-pair-list-fix pairs) threshold)
         (bracket-pair-list-shift pairs threshold))
  :induct (len pairs)
  :enable (bracket-pair-list-shift len))

(defrulel car-of-bracket-pair-list-shift
  (implies (consp pairs)
           (equal (car (bracket-pair-list-shift pairs threshold))
                  (bracket-pair-shift (car pairs) threshold)))
  :enable bracket-pair-list-shift)

(defrulel consp-of-bracket-pair-list-shift
  (equal (consp (bracket-pair-list-shift pairs threshold))
         (consp pairs))
  :expand (bracket-pair-list-shift pairs threshold))

(defrulel bracket-pair-insert-of-bracket-pair-shift
  (equal (bracket-pair-insert (bracket-pair-shift pair threshold)
                              (bracket-pair-list-shift pairs threshold))
         (bracket-pair-list-shift (bracket-pair-insert pair pairs) threshold))
  :induct (bracket-pair-insert pair pairs)
  :enable (bracket-pair-insert bracket-pair-list-shift)
  :expand ((bracket-pair-insert (bracket-pair-shift pair threshold)
                                (bracket-pair-list-shift pairs threshold))))

(defrulel bracket-pairs-sort-of-bracket-pair-list-shift
  (equal (bracket-pairs-sort (bracket-pair-list-shift pairs threshold))
         (bracket-pair-list-shift (bracket-pairs-sort pairs) threshold))
  :induct (bracket-pairs-sort pairs)
  :enable (bracket-pairs-sort bracket-pair-list-shift))

;;;;;;;;;;;;;;;;;;;;

; The bracket pairs of a sequence.

(defrulel bidi-bracket-pairs-of-dup-nth
  (implies (and (natp n)
                (< n (len classes))
                (equal (len roles) (len classes)))
           (equal (bidi-bracket-pairs
                   (dup-nth n classes)
                   (insert-after-nth n '(:none) roles))
                  (bracket-pair-list-shift (bidi-bracket-pairs classes roles)
                                           n)))
  :enable (bidi-bracket-pairs bracket-pair-list-shift open-brackets-below-p))

(defrulel bracket-pairs-avoid-p-of-bidi-bracket-pairs
  (implies (and (natp n)
                (< n (len classes))
                (equal (len roles) (len classes))
                (equal (bidi-bracket-role-kind (nth n roles)) :none))
           (bracket-pairs-avoid-p (bidi-bracket-pairs classes roles) n))
  :enable (bidi-bracket-pairs bracket-pairs-avoid-p open-brackets-avoid-p))

;;;;;;;;;;;;;;;;;;;;

; Rule N0 for one bracket pair.

(local
 (defun cdr-pos-induct (n x position)
   (if (or (zp n) (endp x))
       (list n x position)
     (cdr-pos-induct (- n 1) (cdr x) (+ 1 (nfix position))))))

(local
 (defun cdr2-pos-induct (n x y position)
   (if (or (zp n) (endp x))
       (list n x y position)
     (cdr2-pos-induct (- n 1) (cdr x) (cdr y) (+ 1 (nfix position))))))

(defrulel bidi-n0-strong-inside-p-of-shift
  (implies (< (nfix threshold) (nfix position))
           (equal (bidi-n0-strong-inside-p classes
                                            (+ 1 (nfix position))
                                            (bracket-pair-shift pair threshold)
                                            direction)
                  (bidi-n0-strong-inside-p classes position pair direction)))
  :induct (bidi-n0-strong-inside-p classes position pair direction)
  :enable (shift-position (:induction bidi-n0-strong-inside-p))
  :expand ((bidi-n0-strong-inside-p classes position pair direction)
           (:free (p) (bidi-n0-strong-inside-p
                       classes
                       p
                       (bracket-pair-shift pair threshold)
                       direction))))

(defrulel bidi-n0-strong-inside-p-after-insertion
  (implies (natp position)
           (equal (bidi-n0-strong-inside-p classes
                                            (+ 2 position)
                                            (bracket-pair-shift pair position)
                                            direction)
                  (bidi-n0-strong-inside-p classes
                                           (+ 1 position)
                                           pair
                                           direction)))
  :use (:instance bidi-n0-strong-inside-p-of-shift
                  (position (+ 1 position))
                  (threshold position))
  :disable bidi-n0-strong-inside-p-of-shift)

(defrulel bidi-n0-strong-inside-p-of-dup-nth
  (implies (and (natp position)
                (< (nfix n) (len classes))
                (equal threshold (+ position (nfix n)))
                (not (equal (bracket-pair->open pair) threshold))
                (not (equal (bracket-pair->close pair) threshold)))
           (equal (bidi-n0-strong-inside-p (dup-nth n classes)
                                            position
                                            (bracket-pair-shift pair threshold)
                                            direction)
                  (bidi-n0-strong-inside-p classes position pair direction)))
  :induct (cdr-pos-induct n classes position)
  :enable (dup-nth shift-position len)
  :expand ((bidi-n0-strong-inside-p classes position pair direction)
           (:free (a b p q)
                  (bidi-n0-strong-inside-p (cons a b) p q direction))))

(local
 (defun n0-context-induct (n classes count direction)
   (if (or (zp n) (endp classes) (zp count))
       (list n classes count direction)
     (n0-context-induct (- n 1)
                        (cdr classes)
                        (- count 1)
                        (or (bidi-class-direction (car classes))
                            direction)))))

(defrulel bidi-n0-context-when-zp
  (implies (zp count)
           (equal (bidi-n0-context classes count direction)
                  (bidi-class-fix direction)))
  :expand (bidi-n0-context classes count direction))

(defrulel bidi-n0-context-of-dup-nth
  (implies (and (< (nfix n) (len classes))
                (not (equal (nfix count) (nfix n))))
           (equal (bidi-n0-context (dup-nth n classes)
                                   (shift-position count n)
                                   direction)
                  (bidi-n0-context classes count direction)))
  :induct (n0-context-induct n classes count direction)
  :enable (dup-nth shift-position len)
  :expand ((bidi-n0-context classes count direction)
           (:free (a b c d) (bidi-n0-context (cons a b) c d))))

(defrulel bidi-n0-set-pair-of-shift
  (implies (< (nfix threshold) (nfix position))
           (equal (bidi-n0-set-pair classes
                                    originals
                                    (+ 1 (nfix position))
                                    (bracket-pair-shift pair threshold)
                                    direction
                                    after-bracket)
                  (bidi-n0-set-pair classes
                                    originals
                                    position
                                    pair
                                    direction
                                    after-bracket)))
  :induct (bidi-n0-set-pair classes
                            originals
                            position
                            pair
                            direction
                            after-bracket)
  :enable (shift-position (:induction bidi-n0-set-pair))
  :expand ((:free (ab) (bidi-n0-set-pair classes
                                         originals
                                         position
                                         pair
                                         direction
                                         ab))
           (:free (p ab) (bidi-n0-set-pair classes
                                           originals
                                           p
                                           (bracket-pair-shift pair threshold)
                                           direction
                                           ab))))

(defrulel bidi-n0-set-pair-after-insertion
  (implies (natp position)
           (equal (bidi-n0-set-pair classes
                                    originals
                                    (+ 2 position)
                                    (bracket-pair-shift pair position)
                                    direction
                                    after-bracket)
                  (bidi-n0-set-pair classes
                                    originals
                                    (+ 1 position)
                                    pair
                                    direction
                                    after-bracket)))
  :use (:instance bidi-n0-set-pair-of-shift
                  (position (+ 1 position))
                  (threshold position))
  :disable bidi-n0-set-pair-of-shift)

(local
 (defun set-pair-induct (n classes originals position pair after-bracket)
   (b* (((when (or (zp n) (endp classes)))
         (list n classes originals position pair after-bracket))
        (position (lnfix position))
        ((bracket-pair pair))
        (bracket (or (equal position pair.open)
                     (equal position pair.close)))
        (mark (and after-bracket
                   (bidi-starts-with-mark-p
                    (bidi-class-list-fix originals)))))
     (set-pair-induct (- n 1)
                      (cdr classes)
                      (cdr originals)
                      (+ 1 position)
                      pair
                      (or bracket mark)))))

(defrulel bidi-n0-set-pair-of-dup-nth
  (implies (and (natp position)
                (< (nfix n) (len classes))
                (<= (len classes) (len originals))
                (equal threshold (+ position (nfix n)))
                (not (equal (bracket-pair->open pair) threshold))
                (not (equal (bracket-pair->close pair) threshold))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-kind mark)
                           (bidi-class-kind (nth n originals)))))
           (equal (bidi-n0-set-pair (dup-nth n classes)
                                    (insert-after-nth n mark originals)
                                    position
                                    (bracket-pair-shift pair threshold)
                                    direction
                                    after-bracket)
                  (dup-nth n (bidi-n0-set-pair classes
                                               originals
                                               position
                                               pair
                                               direction
                                               after-bracket))))
  :induct (set-pair-induct n classes originals position pair after-bracket)
  :enable (dup-nth insert-after-nth shift-position len nth
                   bidi-starts-with-mark-p)
  :expand ((bidi-n0-set-pair classes
                             originals
                             position
                             pair
                             direction
                             after-bracket)
           (:free (a b o p q ab)
                  (bidi-n0-set-pair (cons a b) o p q direction ab))))

(defrulel bidi-n0-pair-of-dup-nth
  (implies (and (natp n)
                (< n (len classes))
                (equal (len originals) (len classes))
                (not (equal (bracket-pair->open pair) n))
                (not (equal (bracket-pair->close pair) n))
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-kind mark)
                           (bidi-class-kind (nth n originals)))))
           (equal (bidi-n0-pair (dup-nth n classes)
                                (insert-after-nth n mark originals)
                                (bracket-pair-shift pair n)
                                sos
                                embedding)
                  (dup-nth n (bidi-n0-pair classes
                                           originals
                                           pair
                                           sos
                                           embedding))))
  :enable (bidi-n0-pair bracket-pair->open-of-bracket-pair-shift))

;;;;;;;;;;;;;;;;;;;;

; Rule N0 for all the bracket pairs, one after the other.

(local
 (define bracket-pair-list-avoid-induct ((pairs bracket-pair-listp) classes)
   :verify-guards nil
   (if (endp pairs)
       classes
     (bracket-pair-list-avoid-induct (cdr pairs) classes))
   :hooks nil))

(defrulel bidi-n0-pairs-of-dup-nth
  (implies (and (natp n)
                (< n (len classes))
                (equal (len originals) (len classes))
                (bracket-pairs-avoid-p pairs n)
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-kind mark)
                           (bidi-class-kind (nth n originals)))))
           (equal (bidi-n0-pairs (dup-nth n classes)
                                 (insert-after-nth n mark originals)
                                 (bracket-pair-list-shift pairs n)
                                 sos
                                 embedding)
                  (dup-nth n (bidi-n0-pairs classes
                                            originals
                                            pairs
                                            sos
                                            embedding))))
  :induct (bidi-n0-pairs classes originals pairs sos embedding)
  :enable (bidi-n0-pairs bracket-pairs-avoid-p bracket-pair-list-shift))

(defrulel bidi-n0-of-dup-nth
  (implies (and (natp n)
                (< n (len classes))
                (equal (len originals) (len classes))
                (equal (len roles) (len classes))
                (equal (bidi-bracket-role-kind (nth n roles)) :none)
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-kind mark)
                           (bidi-class-kind (nth n originals)))))
           (equal (bidi-n0 (dup-nth n classes)
                           (insert-after-nth n mark originals)
                           (insert-after-nth n '(:none) roles)
                           sos
                           embedding)
                  (dup-nth n (bidi-n0 classes
                                      originals
                                      roles
                                      sos
                                      embedding))))
  :enable bidi-n0)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The whole sequence.

(defrulel bidi-resolve-neutral-types-of-dup-nth
  (implies (and (natp n)
                (< n (len classes))
                (equal (len originals) (len classes))
                (equal (len roles) (len classes))
                (equal (bidi-bracket-role-kind (nth n roles)) :none)
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-kind mark)
                           (bidi-class-kind (nth n originals)))))
           (equal (bidi-resolve-neutral-types
                   (dup-nth n classes)
                   (insert-after-nth n mark originals)
                   (insert-after-nth n '(:none) roles)
                   sos
                   eos
                   embedding)
                  (dup-nth n (bidi-resolve-neutral-types classes
                                                         originals
                                                         roles
                                                         sos
                                                         eos
                                                         embedding))))
  :enable bidi-resolve-neutral-types)

(defruled bidi-resolve-sequence-of-insert-after-nth
  (implies (and (natp n)
                (< n (len classes))
                (equal (len roles) (len classes))
                (bidi-mark-base-class-p (nth n classes))
                (equal (bidi-bracket-role-kind (nth n roles)) :none)
                (or (equal (bidi-class-kind mark) :nonspacing-mark)
                    (equal (bidi-class-fix mark)
                           (bidi-class-fix (nth n classes)))))
           (equal (bidi-resolve-sequence (insert-after-nth n mark classes)
                                         (insert-after-nth n '(:none) roles)
                                         sos
                                         eos
                                         level)
                  (dup-nth n (bidi-resolve-sequence classes
                                                    roles
                                                    sos
                                                    eos
                                                    level))))
  :enable bidi-resolve-sequence)
