; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The system function simple-translate-and-eval, its variants
; simple-translate-and-eval-cmp and simple-translate-and-eval-error-double, and
; functions that call them such as eval-theory-expr, translated a form in a
; world supplied by the caller but evaluated it in the current world.  So user
; code could supply a world in which translate accepted a form that modified
; state in a way that translate does not allow, for example by setting the
; untouchable state global temp-touchable-fns.  Now the form must also have the
; same translation in the current world.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; A world in which put-global does not return state and temp-touchable-fns is
; not an untouchable state global:

(defun forged-world (wrld)
  (declare (xargs :mode :program))
  (putprop 'put-global 'stobjs-out '(nil)
           (global-set 'untouchable-vars
                       (remove1-eq 'temp-touchable-fns
                                   (global-val 'untouchable-vars wrld))
                       wrld)))

; Each make-event form below sets temp-touchable-fns to t, which allows
; trans-eval to install a world in which nil is a theorem, and then proves nil.

(must-fail
 (make-event
  (er-progn
   (simple-translate-and-eval
    '(prog2$ (put-global 'temp-touchable-fns t state) t)
    nil '(state) "The form" 'top (forged-world (w state)) state nil)
   (trans-eval '(set-w 'extension (putprop 'bad-1 'theorem *nil* (w state))
                       state)
               'top state nil)
   (thm-fn nil state nil '(("Goal" :use bad-1)) nil nil)
   (value '(value-triple :nil-proved)))))

(must-fail
 (make-event
  (mv-let (erp val)
    (simple-translate-and-eval-error-double
     '(prog2$ (put-global 'temp-touchable-fns t state) t)
     nil '(state) "The form" 'top (forged-world (w state)) state nil nil nil)
    (declare (ignore val))
    (if erp
        (er soft 'top "Error from simple-translate-and-eval-error-double.")
      (er-progn
       (trans-eval '(set-w 'extension (putprop 'bad-2 'theorem *nil* (w state))
                           state)
                   'top state nil)
       (thm-fn nil state nil '(("Goal" :use bad-2)) nil nil)
       (value '(value-triple :nil-proved)))))))

; Eval-theory-expr passes its world argument to simple-translate-and-eval.
; Here, a theory expression is translated in a world in which set is a key of
; return-last-table, so its evaluation applies the Common Lisp function set to
; give the raw Lisp variable *safe-mode-verified-p* a non-nil value (the error
; flag from the guard violation of (car 'a)).  Then ec-call runs raw Lisp code
; on arguments that violate the guard.

(defun f (x)
  (declare (xargs :guard (natp x)))
  (mbe :logic (nfix x) :exec x))

(defun g (x)
  (declare (xargs :guard t))
  (ec-call (f x)))

(defthm g-of-minus-1
  (not (equal (g -1) -1))
  :rule-classes nil)

(must-fail
 (encapsulate
   ()
   (make-event
    (mv-let (erp val state)
      (state-global-let*
       ((inhibit-output-lst (cons 'error (@ inhibit-output-lst))))
       (eval-theory-expr '(return-last 'set '*safe-mode-verified-p* (car 'a))
                         'top
                         (putprop 'return-last-table 'table-alist
                                  (acons 'set 'prog2$
                                         (table-alist 'return-last-table
                                                      (w state)))
                                  (w state))
                         state))
      (declare (ignore erp val))
      (value '(value-triple :set))))
   (defthm nil-proved
     nil
     :hints (("Goal" :use g-of-minus-1))
     :rule-classes nil)))

; Positive controls: a world other than the current one is fine when the form
; has the same translation in both.

(make-event
 (er-let* ((pair (simple-translate-and-eval
                  '(list (f-get-global 'temp-touchable-fns state) (g 3))
                  nil '(state) "The form" 'top
                  (putprop 'my-prop-holder 'my-prop t (w state))
                  state nil)))
   (value `(defconst *pair* ',pair))))

(assert-event (equal (cdr *pair*) '(nil 3)))

(make-event
 (er-let* ((theory (eval-theory-expr '(e/d (g) (f))
                                     'top
                                     (putprop 'my-prop-holder 'my-prop t
                                              (w state))
                                     state)))
   (value `(defconst *theory* ',theory))))

(assert-event (and (member-equal '(:definition g) *theory*)
                   (not (member-equal '(:definition f) *theory*))))
