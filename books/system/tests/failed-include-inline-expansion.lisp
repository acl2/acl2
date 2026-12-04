; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Include-book loads a book's compiled file before processing the book's
; events, and then restores the existing definition of each function that the
; compiled file redefined.  But for a function whose calls are inlined (here,
; because its name ends in "$INLINE"), loading the compiled file also replaced
; the host Lisp's inline expansion of the function, which was not restored.
; So after a failed include-book of a book with a different definition of such
; a function, functions compiled later inlined the book's definition.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun f$inline (x)
  (declare (xargs :guard t))
  (cons 'a x))

; The following include-book fails because the included book defines f$inline
; differently, as (cons 'b x).

(must-fail
 (include-book "failed-include-inline-expansion-sub"))

; Before the fix, the call of f$inline below was compiled as (cons 'b x), so
; (g 1) evaluated to (b . 1).

(defun g (x)
  (declare (xargs :guard t))
  (f$inline x))

(defthm g-1-by-definition
  (equal (g 1) '(a . 1))
  :hints (("Goal" :in-theory (disable (:e g))))
  :rule-classes nil)

(must-fail
 (defthm nil-proved
   nil
   :hints (("Goal" :use g-1-by-definition))
   :rule-classes nil))

(assert-event (equal (g 1) '(a . 1)))
