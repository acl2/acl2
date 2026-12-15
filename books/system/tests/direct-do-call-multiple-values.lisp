; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A call of do$ was allowed in code to be executed if it agreed with the
; translation of a corresponding DO loop$ expression.  When that loop$ returns
; multiple values, translate gave the call those values, but the executable
; code for the call, a call of the do$ function, returns their list.  So below,
; (h) evaluated to ((1 2) nil) although logically it is (1 2).  The same was
; true for the translation of the loop$ expression, which wraps the call of do$
; in a call of return-last.  Such calls are now rejected.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system)

(defun g ()
  (loop$ with y = 0 do :values (nil nil) (return (mv 1 2))))

; The body of g is the translation of the loop$ expression above.  Its last
; argument is the call of do$.

(must-fail
 (encapsulate
   ()
   (make-event
    `(defun f ()
       ,(fargn (body 'g nil (w state)) 3)))
   (defun h ()
     (mv-let (a b) (f) (list a b)))
   (defthm h-logic
     (equal (h) '(1 2))
     :hints (("Goal" :in-theory (disable (:e h) (:e f))))
     :rule-classes nil)
   (defthm h-exec
     (equal (h) '((1 2) nil))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (h-logic h-exec)))
     :rule-classes nil)))

; The same, but with guards verified so that raw Lisp code runs, and using the
; entire translation of the loop$ expression.

(must-fail
 (encapsulate
   ()
   (make-event
    `(defun f ()
       (declare (xargs :guard t))
       ,(body 'g nil (w state))))
   (defun h ()
     (declare (xargs :guard t))
     (mv-let (a b) (f) (list a b)))
   (defthm h-logic
     (equal (h) '(1 2))
     :hints (("Goal" :in-theory (disable (:e h) (:e f))))
     :rule-classes nil)
   (defthm h-exec
     (equal (h) '((1 2) nil))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (h-logic h-exec)))
     :rule-classes nil)))

; The loop$ expression itself is still fine in code.

(defun h0 ()
  (declare (xargs :guard t))
  (mv-let (a b)
    (loop$ with y = 0 do :values (nil nil) (return (mv 1 2)))
    (list a b)))

(assert-event (equal (h0) '(1 2)))

(defthm h0-value
  (equal (h0) '(1 2))
  :rule-classes nil)

; A direct call of do$ that returns multiple values is still allowed in
; theorems, and at the top level, where its translation is evaluated.

(make-event
 `(defthm do$-value
    (equal ,(fargn (body 'g nil (w state)) 3)
           '(1 2))
    :rule-classes nil))

(make-event
 `(assert-event
   (equal (mv-let (a b)
            ,(fargn (body 'g nil (w state)) 3)
            (list a b))
          '(1 2))))

; A direct call of do$ that returns a single value is still allowed in code.

(defun g1 ()
  (loop$ with y = 0 do (return 3)))

(make-event
 `(defun f1 ()
    (declare (xargs :guard t))
    ,(fargn (body 'g1 nil (w state)) 3)))

(assert-event (equal (f1) 3))
