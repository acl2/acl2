; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Guard verification generates guard obligations for the LAMBDA object in the
; translation of a loop$ statement only when that LAMBDA object is well-formed.
; But when the loop$ variable was declared of-type real or complex (or of
; certain types built from those or from (and)), the type expressions used for
; checking well-formedness were not translated terms -- they contained calls of
; the macros real/rationalp or complex/complex-rationalp, or the variable T --
; so they were not conjuncts of the translated guard of the LAMBDA object,
; which was thus ill-formed.  So formerly the guards of a function could be
; verified with no obligations for such a loop$ body, while the raw Lisp code
; for the loop$ ran that body directly.  Here the raw Lisp code for zp thus
; returned nil on -1, though (zp -1) is t logically.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun g (x)
  (declare (xargs :guard t))
  x)

(defevaluator evl evl-list ((g x)))

; Before the fix, the guards of f were verified and (f '(-1)) evaluated to
; (nil), and a metafunction (which runs with attachments allowed, hence runs
; the raw Lisp code for f) could exploit that.

(must-fail
 (encapsulate
   ()
   (defun f (lst)
     (declare (xargs :guard (rational-listp lst)))
     (loop$ for i of-type real in lst collect (zp i)))
   (defthm f-logic
     (equal (f '(-1)) '(t))
     :rule-classes nil)
   (defun meta-g (term)
     (declare (xargs :guard (pseudo-termp term)))
     (if (equal (f '(-1)) '(t))
         term
       ''nil))
   (defthm meta-g-correct
     (equal (evl x a) (evl (meta-g x) a))
     :hints (("Goal" :use f-logic))
     :rule-classes ((:meta :trigger-fns (g))))
   (defthm g-is-nil
     (equal (g x) nil)
     :hints (("Goal" :in-theory (disable g)))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use ((:instance g-is-nil (x t)))))
     :rule-classes nil)))

; Similarly, guard verification formerly generated no obligations for the
; following loop$ bodies.

(defun complex-rational-listp (x)
  (declare (xargs :guard t))
  (if (atom x)
      (null x)
    (and (complex-rationalp (car x))
         (complex-rational-listp (cdr x)))))

(must-fail
 (defun f-complex (lst)
   (declare (xargs :guard (complex-rational-listp lst)))
   (loop$ for i of-type complex in lst collect (zp i))))

(must-fail
 (defun f-or-and (lst)
   (declare (xargs :guard (integer-listp lst)))
   (loop$ for i of-type (or (and) integer) in lst collect (zp i))))

; Guards are still verified when the loop$ bodies satisfy their guards.

(defun f-real-ok (lst)
  (declare (xargs :guard (rational-listp lst)))
  (loop$ for i of-type real in lst collect (< i 0)))

(assert-event (equal (f-real-ok '(-1 1/2)) '(t nil)))

(defun f-complex-ok (lst)
  (declare (xargs :guard (complex-rational-listp lst)))
  (loop$ for i of-type complex in lst collect (realpart i)))

(assert-event (equal (f-complex-ok '(#c(1 2) #c(-3 4))) '(1 -3)))

; A lambda$ with :split-types t may now declare type real, since its type
; expression is the translated term (rationalp x).

(defun f-lambda$ (lst)
  (declare (xargs :guard (rational-listp lst)))
  (collect$ (lambda$ (x)
                     (declare (type real x)
                              (xargs :guard (rationalp x) :split-types t))
                     (- x))
            lst))

(assert-event (equal (f-lambda$ '(-1 1/2)) '(1 -1/2)))
