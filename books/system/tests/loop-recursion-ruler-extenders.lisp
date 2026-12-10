; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; When a loop$ scion such as sum$ was among the :ruler-extenders of a function
; defined with :loop$-recursion t (in particular, with :ruler-extenders :all),
; the termination analysis treated the call of the scion like any other
; ruler-extender and only explored its arguments, so the recursive calls in the
; body of the loop$ generated no measure conjectures.  F below was thus
; admitted although (f (list a)) calls (f (list a)), so its warrant is
; provably false; but warrants are true when a clause processor is evaluated,
; which gives a proof of nil.

(in-package "ACL2")

(include-book "projects/apply/top" :dir :system)
(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (encapsulate
   ()
   (defun f (x)
     (declare (xargs :loop$-recursion t
                     :measure (acl2-count x)
                     :ruler-extenders :all))
     (if (consp x)
         (+ 1 (loop$ for e in (list x) sum (f e)))
       0))
   (defwarrant f)
   (defthm f-step
     (implies (warrant f)
              (equal (f (list a)) (+ 1 (f (list a)))))
     :hints (("Goal" :use ((:instance (:definition f) (x (list a))))
              :in-theory (disable f)))
     :rule-classes nil)
   (defthm warrant-f-false
     (not (warrant f))
     :hints (("Goal" :use f-step
              :in-theory (disable f)))
     :rule-classes nil)
   (defevaluator evl evl-list ((if x y z)))
   (defun cp (cl)
     (if (apply$-warrant-f) nil (list cl)))
   (defthm cp-correct
     (implies (and (pseudo-term-listp cl)
                   (alistp a)
                   (evl (conjoin-clauses (cp cl)) a))
              (evl (disjoin cl) a))
     :hints (("Goal" :use warrant-f-false))
     :rule-classes :clause-processor)
   (defthm contradiction
     nil
     :hints (("Goal" :clause-processor (cp clause)))
     :rule-classes nil)))

; The same problem occurred when the loop$ scion was listed explicitly.

(must-fail
 (defun f2 (x)
   (declare (xargs :loop$-recursion t
                   :measure (acl2-count x)
                   :ruler-extenders (sum$)))
   (if (consp x)
       (+ 1 (loop$ for e in (list x) sum (f2 e)))
     0)))

; Terminating functions are still admitted, and ruler-extenders still apply
; outside the loop$: below, (consp x) rules the recursive call in the loop$
; only because binary-+ is a ruler-extender.

(defun g (x)
  (declare (xargs :loop$-recursion t
                  :measure (acl2-count x)
                  :ruler-extenders :all))
  (+ 1 (if (consp x)
           (loop$ for e in (list (car x) (cdr x)) sum (g e))
         0)))

(must-fail
 (defun g2 (x)
   (declare (xargs :loop$-recursion t
                   :measure (acl2-count x)))
   (+ 1 (if (consp x)
            (loop$ for e in (list (car x) (cdr x)) sum (g2 e))
          0))))
