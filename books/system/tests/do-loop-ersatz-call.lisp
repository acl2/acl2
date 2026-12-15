; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The translation of a DO loop$ body turns RETURN, SETQ, LOOP-FINISH and
; MV-SETQ into calls of "ersatz" functions such as ERSATZ-RETURN, which the
; logical meaning of the loop$ treats specially.  Calls of those functions
; written by the user were refused, but not inside a DO loop$ body, where the
; logic treated a user-written call of ERSATZ-RETURN as a RETURN while Common
; Lisp simply called the function.  With an attachment to ERSATZ-RETURN that
; returns nil, the loop$ in f below returned LOGIC in the logic but RAW in
; Common Lisp, and a clause processor then proved nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system)

(defun ret-nil (x)
  (declare (xargs :guard t)
           (ignore x))
  nil)

(defattach-system ersatz-return ret-nil)

(defevaluator evl evl-list ((if x y z)))

(must-fail
 (encapsulate
   ()
   (defun f ()
     (declare (xargs :guard t))
     (loop$ with i of-type (integer 0 *) = 1
            do
            (if (zp i)
                (return 'raw)
              (progn (setq i 0)
                     (ersatz-return 'logic)))))
   (defthm f-logic
     (equal (f) 'logic)
     :hints (("Goal" :in-theory (disable (:e f))))
     :rule-classes nil)
   (defun cp (cl)
     (declare (xargs :guard t))
     (if (equal (f) 'logic) (list cl) nil))
   (defthm cp-correct
     (implies (and (pseudo-term-listp cl)
                   (alistp a)
                   (evl (conjoin-clauses (cp cl)) a))
              (evl (disjoin cl) a))
     :hints (("Goal" :use f-logic))
     :rule-classes :clause-processor)
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (cp clause)))
     :rule-classes nil)))

; User-written calls of the other ersatz functions in DO loop$ bodies were
; accepted, too, and could be exploited in the same way.

(must-fail
 (defun f-setq ()
   (declare (xargs :guard t))
   (loop$ with i of-type (integer 0 *) = 1
          with v = 'raw
          do
          (if (zp i)
              (return v)
            (progn (ersatz-setq v 'logic)
                   (setq i 0))))))

(must-fail
 (defun f-mv-setq ()
   (declare (xargs :guard t))
   (loop$ with i of-type (integer 0 *) = 1
          with v = 'raw
          do
          (if (zp i)
              (return v)
            (progn (ersatz-mv-setq '(logic 1) v)
                   (setq i 0))))))

(must-fail
 (defun f-loop-finish ()
   (declare (xargs :guard t))
   (loop$ with i of-type (integer 0 *) = 1
          do
          (if (zp i)
              (return 'raw)
            (progn (setq i 0)
                   (ersatz-loop-finish)))
          finally (return 'logic))))

; RETURN, SETQ, MV-SETQ and LOOP-FINISH are of course still allowed.

(defun g (n)
  (declare (xargs :guard (natp n)))
  (loop$ with i of-type (integer 0 *) = n
         with acc = nil
         with k of-type (integer 0 *) = 0
         do
         (if (zp i)
             (loop-finish)
           (progn (mv-setq (acc k) (mv (cons i acc) (1+ k)))
                  (setq i (1- i))
                  (if (> k 5) (return :big) nil)))
         finally (return (list k acc))))

(defthm g-3
  (equal (g 3) '(3 (1 2 3)))
  :hints (("Goal" :in-theory (disable (:e g))))
  :rule-classes nil)

(assert-event (and (equal (g 3) '(3 (1 2 3)))
                   (equal (g 7) :big)))
