; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The function g below applies a quoted lambda object whose body is tagged as
; the translation of (lambda$ (y) (mv y y)), which is not legal in a definition
; since its body returns two values.  The tag was checked only by a translation
; not for execution, so the lambda$ was nevertheless added to lambda$-alist,
; after which the compiled lambda cache ran (mv y y) in raw Lisp, returning y
; instead of the logical value, (list y y).  Memoization carried that wrong
; value into a proof.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system)

(must-fail
 (encapsulate
   ()
   (defun g (x)
     (declare (xargs :guard t))
     (apply$ '(lambda (y)
                (declare (ignorable y))
                (return-last 'progn
                             '(lambda$ (y) (mv y y))
                             (cons y (cons y 'nil))))
             (list x)))
   (memoize 'g)
   (value-triple (g 3)) ; formerly 3, which was stored in the memo table
   (defthm g-3
     (equal (g 3) 3)
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use g-3 :in-theory (disable (:e g))))
     :rule-classes nil)))

; The definition is still accepted, and evaluation agrees with the logic.

(defun g (x)
  (declare (xargs :guard t))
  (apply$ '(lambda (y)
             (declare (ignorable y))
             (return-last 'progn
                          '(lambda$ (y) (mv y y))
                          (cons y (cons y 'nil))))
          (list x)))

(assert-event (equal (g 3) '(3 3)))

; Legal lambda$ expressions in definitions are still recorded as before.

(defun h (x)
  (declare (xargs :guard t))
  (apply$ (lambda$ (y) (list y y)) (list x)))

(assert-event (assoc-equal '(lambda$ (y) (list y y))
                           (global-val 'lambda$-alist (w state))))

(assert-event (equal (h 3) '(3 3)))
