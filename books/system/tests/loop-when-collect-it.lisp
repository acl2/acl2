; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The raw Lisp code for a guard-verified function containing a FOR loop$ runs
; the corresponding Common Lisp LOOP.  But in (loop ... when test collect it),
; Common Lisp LOOP collects the value of test, while logically the loop$ body
; IT is an ordinary variable (and :IT is a constant).  That raw Lisp code runs
; when attachments are allowed, in particular when a clause processor runs, so
; it could lead to a proof of nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun f (lst)
  (declare (xargs :guard (true-listp lst)))
  (loop$ for it in lst when (consp it) collect it))

; Logically, (f '((a))) is ((a)), so cp returns (list cl).

(defevaluator evl evl-list ((if x y z)))

(defun cp (cl)
  (declare (xargs :guard t))
  (if (equal (f '((a))) '(t))
      nil
    (list cl)))

(defthm cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses (cp cl)) a))
           (evl (disjoin cl) a))
  :rule-classes :clause-processor)

; Before the fix, (f '((a))) evaluated to (t) in raw Lisp, so cp returned nil
; and the following proof succeeded.

(must-fail
 (thm nil
      :hints (("Goal" :clause-processor (cp clause)))))

; Evaluation now agrees with the logic.

(assert-event (equal (f '((a) b (c d))) '((a) (c d))))

(defun g (lst)
  (declare (xargs :guard (true-listp lst)))
  (loop$ for x in lst when (consp x) collect :it))

(assert-event (equal (g '((a) b (c d))) '(:it :it)))

(defun h (lst)
  (declare (xargs :guard (integer-listp lst)))
  (loop$ for it of-type integer in lst
         until (< 5 it)
         when :guard (integerp it) (< 0 it)
         collect :guard (integerp it) it))

(assert-event (equal (h '(1 -1 2 6 3)) '(1 2)))
