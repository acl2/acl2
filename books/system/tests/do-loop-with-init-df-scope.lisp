; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Raw Lisp LOOP binds the WITH variables of a DO loop$ expression one after
; another, so a variable in the initial value form of a WITH clause refers to
; an enclosing binding unless it is bound by an earlier WITH clause.  But the
; translation of that form treated the variable of the clause itself as a df
; if declared double-float, and a variable of an earlier WITH clause as a df if
; it shadowed an enclosing df variable, even if it was not declared
; double-float.  Below, the x in the initial value form of the WITH clause of f
; is the formal x of f, an ordinary rational, but it was taken to be a df.  So
; the logic binds the WITH variable x to the rational 1/2, while raw Lisp
; treats that rational as a double-float: (f 1/2) is 3/4 logically, but in
; SBCL its evaluation returned 1/4.  A clause processor that evaluates (f 1/2)
; turns that difference into a proof of nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system)

(defevaluator f-ev f-ev-list ((if x y z)))

(must-fail
 (encapsulate
   ()
   (defun f (x)
     (declare (xargs :guard (dfp x)))
     (loop$ with x of-type double-float = x
            do
            (return (from-df (df+ x (to-df 1/4))))))
   (defthm f-logic
     (equal (f 1/2) 3/4)
     :hints (("Goal" :in-theory (disable (:e f)) :expand ((f 1/2))))
     :rule-classes nil)
   (defun f-cp (cl)
     (declare (xargs :guard t))
     (if (equal (f 1/2) 3/4)
         (list cl)
       nil))
   (defthm f-cp-correct
     (implies (and (pseudo-term-listp cl)
                   (alistp a)
                   (f-ev (conjoin-clauses (f-cp cl)) a))
              (f-ev (disjoin cl) a))
     :hints (("Goal" :use f-logic :in-theory (disable f (:e f))))
     :rule-classes :clause-processor)
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor f-cp))
     :rule-classes nil)))

; Here the initial value form of y is in the scope of the WITH variable x,
; which is not declared double-float, so x is an ordinary value there although
; it shadows the df formal x.  The following was formerly accepted, but then
; the logic binds y to 5 while raw Lisp binds y, which is declared
; double-float, to that rational.

(must-fail
 (defun g (x)
   (declare (type double-float x)
            (ignorable x))
   (loop$ with x = 5
          with y of-type double-float = x
          do
          (return (from-df y)))))

; Such forms are accepted when the initial value forms respect the scopes.
; (The definitions of f2 and g2 were formerly rejected.)

(defun f2 (x)
  (declare (xargs :guard (dfp x)))
  (loop$ with x of-type double-float = (to-df x)
         with y of-type double-float = (df+ x (to-df 1/4))
         do
         (return (from-df y))))

(defun g2 (x)
  (declare (type double-float x)
           (ignorable x))
  (loop$ with x = 5
         with y of-type double-float = (to-df x)
         do
         (return (from-df y))))

(assert-event (and (equal (f2 1/2) 3/4)
                   (equal (g2 (to-df 1/2)) 5)))
