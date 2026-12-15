; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Some system functions, for example table-fn1 and
; prove-termination-non-recursive, install a logical world built from a world
; passed to them.  These functions were not untouchable, so user code could
; pass them a forged world, for example one in which nil is a theorem or the
; acl2-defaults-table has a trust tag that was never checked.  At the top level
; such a world stays installed.  Make-event discards it, but only after
; evaluating the rest of its form, which can use a forged trust tag to redefine
; a function in raw Lisp.  Now table-fn1, prove-termination-non-recursive, and
; other such functions are untouchable, and chk-acceptable-defuns1 (also called
; by chk-acceptable-defuns), which some community books call, checks that it
; is given the installed world.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun forged-theorem-world (name wrld)
  (declare (xargs :mode :program))
  (putprop name 'theorem *nil* wrld))

(defun forged-ttag-world (wrld)
  (declare (xargs :mode :program))
  (putprop 'acl2-defaults-table 'table-alist
           (acons :ttag :forged
                  (table-alist 'acl2-defaults-table wrld))
           wrld))

(defun f-is-1 ()
  (declare (xargs :guard t))
  1)

(defthm f-is-1-is-1
  (equal (f-is-1) 1)
  :rule-classes nil)

; Table-fn1 installs a world with a trust tag, so the rest of the make-event
; form can redefine f-is-1 in raw Lisp.  Then the defthm proves nil, although
; this book has no defttag.  (Before the fix, a book containing these two
; events certified, and including it with :ttags nil proved nil.)

(must-fail
 (progn
   (make-event
    (er-progn
     (table-fn1 'my-table 'key 'val :put nil 'top
                (forged-ttag-world (w state))
                (ens state) state nil)
     (progn!-fn '((set-raw-mode-on state)
                  (defun f-is-1 () 2))
                nil state)
     (value '(value-triple :forged))))
   (defthm bad-1
     nil
     :hints (("Goal" :use f-is-1-is-1))
     :rule-classes nil)))

(assert-event (equal (f-is-1) 1))

; Each make-event form below proves nil in the world installed by its first
; function call, in which nil is a theorem named bad-2 or bad-3.

(must-fail
 (make-event
  (er-progn
   (prove-termination-non-recursive '(g) '('1) nil 'o< nil nil t 'top
                                    (ens state)
                                    (forged-theorem-world 'bad-2 (w state))
                                    state)
   (thm-fn nil state nil '(("Goal" :use bad-2)) nil nil)
   (value '(value-triple :nil-proved)))))

(must-fail
 (make-event
  (er-progn
   (chk-acceptable-defuns
    '((h (x)
         (declare (xargs :loop$-recursion t :measure (acl2-count x)))
         (if (atom x)
             0
           (loop$ for y in x sum (h y)))))
    'top
    (forged-theorem-world 'bad-3 (w state))
    state)
   (thm-fn nil state nil '(("Goal" :use bad-3)) nil nil)
   (value '(value-triple :nil-proved)))))

; Positive controls: table, theory-invariant (which calls table-fn1), defun,
; and a call of chk-acceptable-defuns on the installed world.

(table my-table 'key 'val)

(theory-invariant (active-runep '(:definition f-is-1)))

(defun h (x)
  (declare (xargs :loop$-recursion t :measure (acl2-count x)))
  (if (atom x)
      0
    (loop$ for y in x sum (h y))))

(make-event
 (er-progn
  (chk-acceptable-defuns '((k (x) x)) 'top (w state) state
                         #+non-standard-analysis nil)
  (value '(value-triple :ok))))
