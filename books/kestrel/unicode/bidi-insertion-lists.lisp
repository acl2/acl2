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

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable fix nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proofs of the theorems of the book
; bidi-insertion-theorem.lisp; the books of those proofs include it
; locally.  It has theorems about the two functions on lists of the book
; bidi-insertion.lisp, which insert an element in a list.

(defrule consp-of-insert-after-nth
  (equal (consp (insert-after-nth n elem x))
         (consp x))
  :expand (insert-after-nth n elem x))

(defrule consp-of-dup-nth
  (equal (consp (dup-nth n x))
         (consp x))
  :expand (dup-nth n x))

(defrule dup-nth-when-not-natp
  (implies (not (natp n))
           (equal (dup-nth n x)
                  (dup-nth 0 x)))
  :expand ((dup-nth n x)
           (dup-nth 0 x)))

(defrule insert-after-nth-when-not-natp
  (implies (not (natp n))
           (equal (insert-after-nth n elem x)
                  (insert-after-nth 0 elem x)))
  :expand ((insert-after-nth n elem x)
           (insert-after-nth 0 elem x)))

(defrule car-of-dup-nth
  (equal (car (dup-nth n x))
         (car x))
  :expand (dup-nth n x))

(defrule dup-nth-when-too-far
  (implies (<= (len x) (nfix n))
           (equal (dup-nth n x)
                  (true-list-fix x)))
  :induct (dup-nth n x)
  :enable (dup-nth len nfix))

(local
 (defun nth-dup-induct (i n x)
   (if (or (endp x) (zp n) (zp i))
       (list i n x)
     (nth-dup-induct (- i 1) (- n 1) (cdr x)))))

(defrule nth-of-dup-nth
  (equal (nth i (dup-nth n x))
         (cond ((<= (nfix i) (nfix n)) (nth i x))
               ((< (nfix n) (len x)) (nth (- (nfix i) 1) x))
               (t (nth i x))))
  :induct (nth-dup-induct i n x)
  :enable (dup-nth nth nfix zp len))

(defrule rev-of-dup-nth
  (implies (< (nfix n) (len x))
           (equal (rev (dup-nth n x))
                  (dup-nth (- (len x) (+ 1 (nfix n))) (rev x))))
  :induct (dup-nth n x)
  :enable (dup-nth rev len nfix)
  :expand ((rev x))
  :prep-lemmas
  ((defrule dup-nth-of-append-when-in-first
     (implies (< (nfix n) (len x))
              (equal (dup-nth n (append x y))
                     (append (dup-nth n x) y)))
     :induct (dup-nth n x)
     :enable (dup-nth len nfix))
   (defruled dup-nth-of-append-of-len-lemma
     (implies (consp y)
              (equal (dup-nth (len x) (append x y))
                     (append x (dup-nth 0 y))))
     :induct (len x)
     :enable (dup-nth len fix)
     :expand ((dup-nth 0 y)
              (dup-nth (+ 1 (len (cdr x))) (append x y))
              (:free (z) (append x z))))
   (defrule dup-nth-of-append-of-len
     (implies (and (equal n (len x))
                   (consp y))
              (equal (dup-nth n (append x y))
                     (append x (dup-nth 0 y))))
     :enable dup-nth-of-append-of-len-lemma)))



(defrule car-of-insert-after-nth
  (equal (car (insert-after-nth n elem x))
         (car x))
  :expand (insert-after-nth n elem x))

(defrule insert-after-nth-when-too-far
  (implies (<= (len x) (nfix n))
           (equal (insert-after-nth n elem x)
                  (true-list-fix x)))
  :induct (insert-after-nth n elem x)
  :enable (insert-after-nth len nfix))

(defrule nth-of-insert-after-nth
  (equal (nth i (insert-after-nth n elem x))
         (cond ((<= (nfix i) (nfix n)) (nth i x))
               ((not (< (nfix n) (len x))) (nth i x))
               ((equal (nfix i) (+ 1 (nfix n))) elem)
               (t (nth (- (nfix i) 1) x))))
  :induct (nth-dup-induct i n x)
  :enable (insert-after-nth nth nfix zp len)
  :expand ((:free (a b) (nth (+ -1 i) (cons a b)))))

(defrule nthcdr-of-insert-after-nth
  (implies (and (natp i)
                (natp n)
                (<= i n))
           (equal (nthcdr i (insert-after-nth n elem x))
                  (insert-after-nth (- n i) elem (nthcdr i x))))
  :induct (nth-dup-induct i n x)
  :enable (insert-after-nth nthcdr len))

(defrule nthcdr-of-insert-after-nth-after
  (implies (and (natp i)
                (natp n)
                (< (+ 1 n) i)
                (< n (len x)))
           (equal (nthcdr i (insert-after-nth n elem x))
                  (nthcdr (- i 1) x)))
  :induct (nth-dup-induct i n x)
  :enable (insert-after-nth nthcdr len)
  :expand ((nthcdr (+ -1 i) x)
           (nthcdr i x)))

(defrule dup-nth-of-cons
  (equal (dup-nth n (cons a x))
         (if (zp n)
             (list* a a x)
           (cons a (dup-nth (- n 1) x))))
  :expand (dup-nth n (cons a x)))

(defrule insert-after-nth-of-cons
  (equal (insert-after-nth n elem (cons a x))
         (if (zp n)
             (list* a elem x)
           (cons a (insert-after-nth (- n 1) elem x))))
  :expand (insert-after-nth n elem (cons a x)))
