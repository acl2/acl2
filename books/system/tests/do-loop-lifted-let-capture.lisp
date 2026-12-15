; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The logical translation of a DO loop$ body moved the rest of a PROGN into the
; scope of a LET (or MV-LET) that is the first form of the PROGN.  So a
; variable bound both around the PROGN and by that LET could be captured: in
; the loop$ of f below, (setq y v) saw the inner v = 2 in the logic but the
; outer v = 1 in Common Lisp.  For MV-LET, the variable captured was the one
; named MV that its translation binds.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system)

(defun f (a)
  (declare (xargs :guard t))
  (loop$ with x = a
         with y = a
         with n of-type (integer 0 *) = 1
         do
         (if (zp n)
             (return (list x y))
           (let ((v 1))
             (progn (let ((v 2)) (setq x v))
                    (setq y v)
                    (setq n 0))))))

(defun g (a)
  (declare (xargs :guard t))
  (loop$ with x = a
         with y = a
         with n of-type (integer 0 *) = 1
         do
         (if (zp n)
             (return (list x y))
           (let ((mv 1))
             (progn (mv-let (p q) (mv 2 3) (declare (ignore q)) (setq x p))
                    (setq y mv)
                    (setq n 0))))))

(defevaluator evl evl-list ((if x y z)))

; Before the fix, the following theorems about the logical values of (f 0) and
; (g 0) were provable, while their raw Lisp values are (2 1).  A clause
; processor that checks those values then proved nil.

(must-fail
 (encapsulate
   ()
   (defthm f-logic
     (equal (f 0) '(2 2))
     :hints (("Goal" :in-theory (disable (:e f))))
     :rule-classes nil)
   (defun cp-f (cl)
     (declare (xargs :guard t))
     (if (equal (f 0) '(2 2)) (list cl) nil))
   (defthm cp-f-correct
     (implies (and (pseudo-term-listp cl)
                   (alistp a)
                   (evl (conjoin-clauses (cp-f cl)) a))
              (evl (disjoin cl) a))
     :hints (("Goal" :use f-logic))
     :rule-classes :clause-processor)
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (cp-f clause)))
     :rule-classes nil)))

(must-fail
 (encapsulate
   ()
   (defthm g-logic
     (equal (g 0) '(2 (2 3)))
     :hints (("Goal" :in-theory (disable (:e g))))
     :rule-classes nil)
   (defun cp-g (cl)
     (declare (xargs :guard t))
     (if (equal (g 0) '(2 (2 3))) (list cl) nil))
   (defthm cp-g-correct
     (implies (and (pseudo-term-listp cl)
                   (alistp a)
                   (evl (conjoin-clauses (cp-g cl)) a))
              (evl (disjoin cl) a))
     :hints (("Goal" :use g-logic))
     :rule-classes :clause-processor)
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (cp-g clause)))
     :rule-classes nil)))

; Now the logic agrees with Common Lisp.

(defthm f-value
  (equal (f 0) '(2 1))
  :hints (("Goal" :in-theory (disable (:e f))))
  :rule-classes nil)

(defthm g-value
  (equal (g 0) '(2 1))
  :hints (("Goal" :in-theory (disable (:e g))))
  :rule-classes nil)

(assert-event (and (equal (f 0) '(2 1))
                   (equal (g 0) '(2 1))))
