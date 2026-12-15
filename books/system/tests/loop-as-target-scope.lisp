; This book is modified from one produced by Claude and passed along by Eric
; Smith.  It illustrates a soundness bug fixed before ACL2 Version 8.8.  This
; book was modified by J Moore from what Claude produced, as noted below,
; because the bug fix was not the one proposed by Claude.

; Logically, the targets of all the iteration clauses of a FOR loop$ are
; evaluated outside the scope of the loop$'s iteration variables.  But in
; guard-verified code, Common Lisp LOOP evaluated the target of an AS clause
; in the scope of the iteration variables of the preceding clauses.  So below,
; (f 10) is logically (10 10 10), but it evaluated to (nil nil nil), since the
; target (list x x x) used the iteration variable x, which Common Lisp LOOP
; had initialized to nil, instead of the formal x.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system) ; for the guard proof of h

(must-fail ; This must-fail wrapper was added by J Moore.
 (defun f (x)
   (declare (xargs :guard t))
   (loop$ for x in '(1 2 3) as y in (list x x x) collect y)))

(must-fail ; This must-fail wrapper was added by J Moore.
 (defthm f-of-10
   (equal (f 10) '(10 10 10))
   :rule-classes nil))

(defevaluator evl evl-list ((if x y z)))

(must-fail ; This must-fail wrapper was added by J Moore.
 (defun cp (cl)
   (declare (xargs :guard t))
   (if (equal (f 10) '(10 10 10))
       (list cl)
       nil)))

(must-fail ; This must-fail wrapper was added by J Moore.
 (defthm cp-correct
   (implies (and (pseudo-term-listp cl)
                 (alistp a)
                 (evl (conjoin-clauses (cp cl)) a))
            (evl (disjoin cl) a))
   :rule-classes :clause-processor))

; Before the fix, the clause processor was evaluated by running the
; guard-verified code for f, which returned (nil nil nil), so the following
; proof of nil succeeded.

(must-fail
 (thm nil
      :hints (("Goal" :clause-processor (cp clause)))))

(must-fail ; This must-fail wrapper was added by J Moore.
 (assert-event (equal (f 10) '(10 10 10))))

; More evaluation tests of guard-verified code, where targets of AS clauses
; mention iteration variables of preceding clauses.

(must-fail ; This must-fail wrapper was added by J Moore.
 (defun g (x y)
   (declare (xargs :guard (natp y)))
   (loop$ for x from 1 to 3
          as y from y to (+ y 5)
          as z on (list x y)
          collect (list x y z))))

(must-fail ; This must-fail wrapper was added by J Moore.
 (assert-event (equal (g '(a b) 7)
                      '((1 7 ((a b) 7))
                        (2 8 (7))))))

(must-fail ; This must-fail wrapper was added by J Moore.
 (defun h (x)
   (declare (xargs :guard (true-listp x)))
   (loop$ for x in '(a b c d e)
          as y in x
          until (eq x 'd)
          when (not (eq x 'b))
          collect (list x y))))

(must-fail ; This must-fail wrapper was added by J Moore.
 (assert-event (equal (h '(1 2 3 4 5))
                      '((a 1) (c 3)))))

; [Slight wording tweak by J Moore:]
; Loop$ expressions with AS clauses whose targets do not mention iteration
; variables are still handled.

(defun k (lst1 lst2)
  (declare (xargs :guard (and (integer-listp lst1)
                              (integer-listp lst2))))
  (loop$ for x of-type integer in lst1
         as i of-type integer from 1 to 4
         as y of-type integer in lst2
         sum (* i (+ x y))))

(assert-event (equal (k '(1 2 3) '(10 20 30 40)) ; 11 + 2*22 + 3*33
                     154))
