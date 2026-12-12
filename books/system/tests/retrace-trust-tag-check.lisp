; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Trace$ refuses the :def option without an active trust tag, except when
; compile-function or comp-fn (which implements comp) re-installs traces, as
; indicated by state global retrace-p, which they bind with state-global-let*.
; But when that re-tracing caused an error (below, from an illegal :notinline
; option for a memoized function) and the resulting throw was caught by
; trans-eval, the binding stayed in force for the rest of the make-event
; expansion.  So a :def trace could then be installed without a trust tag, and
; nil could be proved.  Now the trust-tag check is skipped only for the trace
; specs that were present when the re-tracing began.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun mem-fn (x)
  (declare (xargs :guard t))
  (if (consp x) 1 2))

(memoize 'mem-fn)

(defun h (x)
  (declare (xargs :guard t))
  (if (consp x) 3 3))

(defthm h-is-3
  (equal (h x) 3)
  :rule-classes nil)

; Below, the first trans-eval records the trace spec (mem-fn :notinline t) in
; state global trace-specs before trace$ causes an error, and the second
; trans-eval tries to install that trace spec again while binding retrace-p.

(must-fail
 (encapsulate
   ()
   (make-event
    (mv-let (erp val state)
      (trans-eval '(trace$ (mem-fn :notinline t)) 'top state t)
      (declare (ignore erp val))
      (pprogn
       (set-compiler-enabled t state)
       (mv-let (erp val state)
         (trans-eval '(compile-function 'top 'mem-fn state) 'top state t)
         (declare (ignore erp val))
         (er-progn (trace$ (h :def (h (x) (declare (ignore x)) 7)))
                   (value '(defthm h-1-is-7
                             (equal (h 1) 7)
                             :rule-classes nil)))))))
   (defthm nil-proved
     nil
     :hints (("Goal"
              :use (h-1-is-7 (:instance h-is-3 (x 1)))
              :in-theory (disable h (:e h))))
     :rule-classes nil)))

; Similarly for comp applied to more than one function.

(must-fail
 (encapsulate
   ()
   (make-event
    (mv-let (erp val state)
      (trans-eval '(trace$ (mem-fn :notinline t)) 'top state t)
      (declare (ignore erp val))
      (pprogn
       (set-compiler-enabled t state)
       (mv-let (erp val state)
         (trans-eval '(comp '(mem-fn h)) 'top state t)
         (declare (ignore erp val))
         (er-progn (trace$ (h :def (h (x) (declare (ignore x)) 7)))
                   (value '(defthm h-1-is-7
                             (equal (h 1) 7)
                             :rule-classes nil)))))))
   (defthm nil-proved
     nil
     :hints (("Goal"
              :use (h-1-is-7 (:instance h-is-3 (x 1)))
              :in-theory (disable h (:e h))))
     :rule-classes nil)))
