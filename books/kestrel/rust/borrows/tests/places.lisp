; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../places")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of when places overlap, and of the other relations between them.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A place is written as the name of a local and a list of steps:
; :deref for a dereference, :index for an element with an index expression,
; a number for a field, (:element I) and (:elements START LENGTH)
; for what the pattern of an array gives,
; and (:variant-field NAME I) for a field of a variant.

(defun test-step (step)
  (cond ((eq step :deref) (static-step-dereference))
        ((eq step :index) (static-step-any-element))
        ((natp step) (static-step-part (pointer-step-field step)))
        ((eq (car step) :element)
         (static-step-part (pointer-step-element (cadr step))))
        ((eq (car step) :elements)
         (static-step-part (make-pointer-step-elements :start (cadr step)
                                                       :length (caddr step))))
        (t (static-step-part
            (make-pointer-step-variant-field :variant (cadr step)
                                             :index (caddr step))))))

(defun test-steps (steps)
  (if (endp steps)
      nil
    (cons (test-step (car steps))
          (test-steps (cdr steps)))))

(defun test-place (name steps)
  (make-static-place :variable (make-stack-variable-local :name name :node nil)
                     :steps (test-steps steps)))

; The checks are made in both orders.

(defun overlap-p (steps1 steps2)
  (b* ((place1 (test-place "a" steps1))
       (place2 (test-place "a" steps2)))
    (and (static-place-overlap-p place1 place2)
         (static-place-overlap-p place2 place1))))

(defun apart-p (steps1 steps2)
  (b* ((place1 (test-place "a" steps1))
       (place2 (test-place "a" steps2)))
    (not (or (static-place-overlap-p place1 place2)
             (static-place-overlap-p place2 place1)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Making places.

(assert! (equal (static-place-of-variable
                 (make-stack-variable-local :name "a" :node nil))
                (test-place "a" nil)))

(assert! (equal (static-place-extend (static-step-dereference)
                                     (test-place "a" '(0)))
                (test-place "a" '(0 :deref))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Overlap.
; The answers are those of rustc 1.87.0 and 1.100.0
; for two mutable borrows of which the first is used after the second.
; The one for two different variants is from the source of rustc:
; a program that borrows a field of each also reads which variant it is,
; and that conflicts with the first borrow.

; A place, its parts, and what is behind it.
(assert! (overlap-p nil nil))
(assert! (overlap-p nil '(0)))
(assert! (overlap-p nil '(0 :deref 1)))
(assert! (overlap-p '(0) '(0 1)))
(assert! (overlap-p '(:deref) '(:deref)))
(assert! (overlap-p '(:deref) '(:deref 1)))

; Different fields, also after a dereference.
(assert! (apart-p '(0) '(1)))
(assert! (apart-p '(0) '(1 0)))
(assert! (apart-p '(:deref 0) '(:deref 1)))
(assert! (apart-p '(0 :deref) '(1 :deref)))

; Different variables, also of the same name.
(assert! (not (static-place-overlap-p (test-place "a" nil)
                                      (test-place "b" nil))))
(assert! (not (static-place-overlap-p
               (static-place-of-variable
                (make-stack-variable-local :name "a" :node '(0)))
               (static-place-of-variable
                (make-stack-variable-local :name "a" :node '(1))))))
(assert! (not (static-place-overlap-p
               (static-place-of-variable (stack-variable-temporary '(0)))
               (static-place-of-variable
                (make-stack-variable-local :name "a" :node '(0))))))

; Fields of variants.
(assert! (overlap-p '((:variant-field "A" 0)) '((:variant-field "A" 0))))
(assert! (apart-p '((:variant-field "A" 0)) '((:variant-field "A" 1))))
(assert! (apart-p '((:variant-field "A" 0)) '((:variant-field "B" 0))))
(assert! (overlap-p nil '((:variant-field "A" 0))))

; Elements: a[i] and a[j], and [x, _] and [_, y].
(assert! (overlap-p '(:index) '(:index)))
(assert! (overlap-p '(:index) '((:element 1))))
(assert! (overlap-p '(:index) '((:elements 1 2))))
(assert! (overlap-p '((:element 1)) '((:element 1))))
(assert! (apart-p '((:element 0)) '((:element 1))))
(assert! (apart-p '(:index 0) '(:index 1)))

; Ranges of an array of three elements: [x, ..] and [_, r @ ..];
; [_, x, _] and [_, r @ ..]; [.., x] and [_, r @ ..].
(assert! (apart-p '((:element 0)) '((:elements 1 2))))
(assert! (overlap-p '((:element 1)) '((:elements 1 2))))
(assert! (overlap-p '((:element 2)) '((:elements 1 2))))

; [_, _, x @ ..] and [r @ .., _]; [_, x @ ..] and [r @ .., _].
(assert! (apart-p '((:elements 2 1)) '((:elements 0 2))))
(assert! (overlap-p '((:elements 1 2)) '((:elements 0 2))))

; Ranges without elements: [_, x @ .., _, _] and [r @ ..];
; [_, _, _, x @ ..] and [r @ ..].
(assert! (overlap-p '((:elements 1 0)) '((:elements 0 3))))
(assert! (apart-p '((:elements 3 0)) '((:elements 0 3))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places that go through others.

(defun within-p (steps outer)
  (static-place-within-p (test-place "a" steps) (test-place "a" outer)))

(assert! (within-p nil nil))
(assert! (within-p '(0) nil))
(assert! (within-p '(:index) nil))
(assert! (within-p '(0 :deref) '(0)))
(assert! (within-p '(0 :deref 1) '(0 :deref)))
(assert! (within-p '((:element 1) 0) '((:element 1))))
(assert! (not (within-p nil '(0))))
(assert! (not (within-p '(1 :deref) '(0))))
(assert! (not (static-place-within-p (test-place "a" '(0))
                                     (test-place "b" nil))))

; The two indexes may be different.
(assert! (not (within-p '(:index :deref) '(:index))))
(assert! (not (within-p '((:element 1) :deref) '(:index))))

(assert! (not (static-place-indirect-p (test-place "a" '(0 :index)))))
(assert! (static-place-indirect-p (test-place "a" '(0 :deref 1))))

(defun behind-p (steps outer)
  (static-place-behind-p (test-place "a" steps) (test-place "a" outer)))

(assert! (behind-p '(:deref) nil))
(assert! (behind-p '(0 :deref) '(0)))
(assert! (behind-p '(:deref 0 :deref) '(:deref)))
(assert! (not (behind-p nil nil)))
(assert! (not (behind-p '(0) nil)))
(assert! (not (behind-p '(:deref 0) '(:deref))))
(assert! (not (behind-p '(:deref) '(:deref 0))))

(defun deeper-p (steps outer)
  (static-place-deeper-p (test-place "a" steps) (test-place "a" outer)))

(assert! (deeper-p '(0) nil))
(assert! (not (deeper-p nil nil)))
(assert! (not (deeper-p nil '(0))))
