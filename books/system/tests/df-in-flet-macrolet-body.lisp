; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Translate treated a variable declared of type double-float as an ordinary
; object, rather than as a :DF, inside the body of an FLET or MACROLET form.
; So below, the :DF x could be passed to h, which expects an ordinary object.
; Logically (h x) is t, since a :DF is a rational; but the raw Lisp code passed
; a double-float to h, so (f1 (to-df 1/2)) evaluated to nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun h (r)
  (declare (xargs :guard t))
  (rationalp r))

(must-fail
 (encapsulate
   ()
   (defun f1 (x)
     (declare (type double-float x))
     (flet ((g (y) y))
       (h x)))
   (defthm f1-of-dfp
     (implies (dfp x) (f1 x))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance f1-of-dfp (x (to-df 1/2)))))
     :rule-classes nil)))

(must-fail
 (encapsulate
   ()
   (defun f2 (x)
     (declare (type double-float x))
     (macrolet ((m () 3))
       (h x)))
   (defthm f2-of-dfp
     (implies (dfp x) (f2 x))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance f2-of-dfp (x (to-df 1/2)))))
     :rule-classes nil)))

; Uses of x as a :DF in the body of an FLET or MACROLET, which were formerly
; rejected, are now accepted.

(defun f3 (x)
  (declare (type double-float x))
  (flet ((g (y) (if y 1 0)))
    (g (h (from-df x)))))

(assert-event (equal (f3 (to-df 1/2)) 1))

(defun f4 (x)
  (declare (type double-float x))
  (macrolet ((m (a) `(df+ ,a ,a)))
    (m x)))

(assert-event (equal (from-df (f4 (to-df 1/2))) 1))
