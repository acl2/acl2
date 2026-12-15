; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The initial value forms of the WITH clauses of a DO loop$ expression were
; translated without the output signatures recorded for the functions being
; defined.  So a call there of such a function, for example a recursive call,
; was assumed to return a single ordinary value, even if the function returns
; multiple values or a :df.  For g below, the logic binds y to the list of both
; values of (g (1- n)), while raw Lisp binds y to the first value, so (g 1) is
; ((1 2) 3) logically but evaluates to (1 3).  Now such a call is checked
; against the recorded signature, or is illegal if that signature is not yet
; known.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (encapsulate
   ()
   (defun g (n)
     (if (zp n)
         (mv 1 2)
       (mv (loop$ with y = (g (1- n))
                  do
                  (return y))
           3)))
   (defthm g-logic
     (equal (g 1) '((1 2) 3))
     :hints (("Goal" :in-theory (disable (:e g)) :expand ((g 1))))
     :rule-classes nil)
   (defthm g-exec
     (equal (g 1) '(1 3))
     :rule-classes nil)
   (defthm nil-from-g
     nil
     :hints (("Goal" :use (g-logic g-exec)))
     :rule-classes nil)))

; The same, but where the output signature of g2 is not yet known when the
; loop$ expression is translated

(must-fail
 (encapsulate
   ()
   (defun g2 (n)
     (declare (xargs :ruler-extenders :lambdas))
     (let ((z (if (zp n)
                  0
                (loop$ with y = (g2 (1- n))
                       do
                       (return y)))))
       (mv z 3)))
   (defthm g2-logic
     (equal (g2 1) '((0 3) 3))
     :hints (("Goal" :in-theory (disable (:e g2)) :expand ((g2 1))))
     :rule-classes nil)
   (defthm g2-exec
     (equal (g2 1) '(0 3))
     :rule-classes nil)
   (defthm nil-from-g2
     nil
     :hints (("Goal" :use (g2-logic g2-exec)))
     :rule-classes nil)))

; A recursive call returning a :df, used where an ordinary value is expected,
; was also accepted.

(must-fail
 (defun d (n)
   (if (zp n)
       (to-df 1/2)
     (prog2$ (loop$ with y = (d (1- n))
                    do
                    (return (rationalp y)))
             (to-df 0)))))

; Recursive calls whose output signatures are known and match are still
; allowed.  (The definition of d2 was formerly rejected, since its recursive
; call was assumed to return an ordinary value.)

(defun h (n)
  (if (zp n)
      0
    (loop$ with y = (h (1- n))
           do
           (return (+ 1 y)))))

(defun d2 (n)
  (if (zp n)
      (to-df 1/2)
    (df+ (to-df (loop$ with y of-type double-float = (d2 (1- n))
                       do
                       (return (from-df y))))
         (to-df 1))))

(assert-event (and (equal (h 3) 3)
                   (equal (from-df (d2 2)) 5/2)))
