; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A function memoized with the default :aokp nil must not store a value that
; depends on attachments, which for apply$ includes the use of warrants.  But
; the compiled code that apply$ runs for a LAMBDA from the compiled-lambda
; cache, and the Common Lisp loop run for a loop$, call user-defined functions
; directly without recording that use.  So a value computed with attachments
; allowed (e.g., at the top level) was stored, and the prover then used it to
; prove theorems that require warrants without assuming those warrants.

(in-package "ACL2")

(include-book "projects/apply/top" :dir :system)
(include-book "std/testing/must-fail" :dir :system)

; Compiled-lambda cache.  Logically, without a warrant for FN, the value of
; (f fn x) is unknown.

(defun f (fn x)
  (declare (xargs :guard (symbolp fn)))
  (apply$ (list 'lambda '(x) (list fn 'x)) (list x)))

(memoize 'f)

(defmacro fill-and-export (val name)
  `(encapsulate
     ()
     (local (defun foo (x) (declare (xargs :guard t) (ignore x)) ,val))
     (local (defwarrant foo))

; The first call puts the LAMBDA into the compiled-lambda cache (using an
; attachment, so no result is stored); the second call runs the compiled code.

     (local (value-triple (f 'foo 3)))
     (local (value-triple (f 'foo 3)))
     (defthm ,name
       (equal (f 'foo 3) ,val)
       :rule-classes nil)))

(must-fail
 (encapsulate
   ()
   (fill-and-export 1 f-is-1)
   (value-triple (clear-memoize-table 'f))
   (fill-and-export 2 f-is-2)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (f-is-1 f-is-2)))
     :rule-classes nil)))

; The same problem, where the stored value is computed during the proof, in the
; first argument of prog2$ (where attachments are allowed).

(defun bar (x) (declare (xargs :guard t)) (cons x x))

(defwarrant bar)

(defun h (x)
  (declare (xargs :guard t))
  (prog2$ (list (f 'bar x) (f 'bar x))
          (f 'bar x)))

(must-fail
 (defthm h-3-no-warrant
   (equal (h 3) '(3 . 3))
   :rule-classes nil))

(defthm h-3
  (implies (apply$-warrant-bar)
           (equal (h 3) '(3 . 3)))
  :rule-classes nil)

; Loop$.

(defun sq (x) (declare (xargs :guard (acl2-numberp x))) (* x x))

(defwarrant sq)

(defun g (n)
  (declare (xargs :guard (natp n)))
  (loop$ for i of-type integer from 1 to n collect (sq i)))

(memoize 'g)

(assert-event (equal (g 3) '(1 4 9)))

(must-fail
 (defthm g-3-no-warrant
   (equal (g 3) '(1 4 9))
   :rule-classes nil))

(defthm g-3
  (implies (apply$-warrant-sq)
           (equal (g 3) '(1 4 9)))
  :rule-classes nil)
