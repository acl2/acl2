; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A FOR loop$ expression returns a single ordinary value, but translate did not
; check that against the expected output signature.  So a FOR loop$ was
; accepted where, for example, two values were expected.  In the definition of
; k below, the logic destructures the list returned by the loop$, so (k) is
; (1 2); but the raw Lisp code binds a to that list and b to nil, so (k)
; evaluated to ((1 2) nil).

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (encapsulate
   ()
   (defun k ()
     (declare (xargs :guard t))
     (mv-let (a b)
       (loop$ for v in '(1 2) collect v)
       (list a b)))
   (defthm k-logic
     (equal (k) '(1 2))
     :hints (("Goal" :in-theory (disable (:e k))))
     :rule-classes nil)
   (defthm k-exec
     (equal (k) '((1 2) nil))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (k-logic k-exec)))
     :rule-classes nil)))

; The following was also accepted, giving k2 two return values.

(must-fail
 (defun k2 (x)
   (declare (xargs :guard (true-listp x)))
   (if (consp x)
       (mv x x)
     (loop$ for v in x collect v))))

; FOR loop$ expressions are still accepted where a single value is expected.

(defun k3 (x)
  (declare (xargs :guard (true-listp x)))
  (if (consp x)
      (loop$ for v in x collect (cons v v))
    x))

(defun k4 (x)
  (declare (xargs :guard (true-listp x)))
  (mv (loop$ for v in x collect v) (k3 x)))

(assert-event (equal (mv-let (a b)
                       (k4 '(1 2))
                       (list a b))
                     '((1 2) ((1 . 1) (2 . 2)))))
