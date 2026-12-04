; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; When the signature of the producer of an MV-LET was not yet known, as for
; the recursive call in f1 below, translate tried again with a computed
; signature but then translated the MV-LET body as though the only :DF
; variables were those bound by the MV-LET.  So a :DF variable bound outside
; the MV-LET, like y in f1, was treated as an ordinary object in the body and
; could be passed to h.  Logically (h y) is t, since a :DF is a rational; but
; the raw Lisp code passed a double-float to h, so (f1 '(1) (to-df 1/2))
; evaluated to (mv nil 0).  The consumer of a STOBJ-LET, as in f-mom below,
; had the same problem.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun h (r)
  (declare (xargs :guard t))
  (rationalp r))

(must-fail
 (encapsulate
   ()
   (defun f1 (x y)
     (declare (type double-float y))
     (if (consp x)
         (mv-let (a b)
           (f1 (cdr x) y)
           (declare (ignore a))
           (mv (h y) b))
       (mv nil 0)))
   (defthm f1-of-dfp
     (implies (and (dfp y) (consp x))
              (mv-nth 0 (f1 x y)))
     :rule-classes nil)
   (defthm f1-eval
     (equal (mv-nth 0 (f1 '(1) (to-df 1/2))) nil)
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (f1-eval
                           (:instance f1-of-dfp (x '(1)) (y (to-df 1/2))))))
     :rule-classes nil)))

(defstobj kid (kfld :initially 0))

(defstobj mom (kid-field :type kid))

(set-bogus-mutual-recursion-ok t)

(must-fail
 (encapsulate
   ()
   (mutual-recursion
    (defun f-mom (mom y)
      (declare (xargs :stobjs mom :measure 1)
               (type double-float y))
      (stobj-let ((kid (kid-field mom)))
                 (v)
                 (f-kid kid)
                 (list v (h y))))
    (defun f-kid (kid)
      (declare (xargs :stobjs kid :measure 0))
      (kfld kid)))
   (defun g (y)
     (declare (type double-float y))
     (with-local-stobj mom
       (mv-let (val mom)
         (mv (f-mom mom y) mom)
         val)))
   (defthm g-of-dfp
     (implies (dfp y)
              (equal (cadr (g y)) t))
     :rule-classes nil)
   (defthm g-eval
     (equal (g (to-df 1/2)) '(0 nil))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (g-eval (:instance g-of-dfp (y (to-df 1/2))))))
     :rule-classes nil)))

; Uses of y as a :DF in such an MV-LET body, which were formerly rejected, are
; now accepted.

(defun f2 (x y)
  (declare (type double-float y))
  (if (consp x)
      (mv-let (a b)
        (f2 (cdr x) y)
        (declare (ignore a))
        (mv (h (from-df y)) b))
    (mv nil 0)))

(assert-event (equal (mv-let (a b)
                       (f2 '(1) (to-df 1/2))
                       (declare (ignore b))
                       a)
                     t))

(defun f3 (x y)
  (declare (type double-float y))
  (if (consp x)
      (mv-let (a b)
        (f3 (cdr x) y)
        (declare (type double-float a))
        (mv (df+ a y) b))
    (mv y 0)))

(assert-event (equal (mv-let (a b)
                       (f3 '(1 2) (to-df 1/2))
                       (declare (ignore b))
                       (from-df a))
                     3/2))
