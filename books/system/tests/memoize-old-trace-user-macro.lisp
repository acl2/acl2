; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Memoize evaluated (old-trace) in raw Lisp, to untrace the function to be
; memoized if the host Lisp's original trace utility was tracing it.  ACL2
; defines the raw Lisp macro old-trace only in CCL, GCL, and Allegro CL.  In
; other Lisps, such as SBCL, a user could define a macro named old-trace, and
; then every memoize evaluated its expansion in raw Lisp.  Below, that
; expansion replaces the raw code for a guard-verified function f, so that
; evaluation contradicts the definition of f.  (In CCL, GCL, and Allegro CL,
; the defmacro of old-trace is rejected because that name is already defined
; in raw Lisp.)

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun f (x)
  (declare (xargs :guard t)
           (ignore x))
  t)

(defthm f-is-t
  (equal (f x) t)
  :rule-classes nil)

(defun g (x)
  (declare (xargs :guard t))
  x)

; Before the fix, this encapsulate was accepted in SBCL.

(must-fail
 (encapsulate
   ()
   (defmacro old-trace ()
     '(progn (setf (symbol-function 'f)
                   (lambda (x) (declare (ignore x)) nil))
             nil))
   (memoize 'g)
   (defthm nil-proved
     nil
     :hints (("Goal"
              :use (:instance f-is-t (x 1))
              :in-theory (disable f)))
     :rule-classes nil)))

; Memoization still works, and f still evaluates according to its definition.

(memoize 'g)

(assert-event (equal (g 3) 3))

(assert-event (equal (f 1) t))
