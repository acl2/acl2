; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Include-book loads a book's compiled file before processing the book's
; events, and afterwards restores the previous definitions of the functions,
; macros, and constants that the book defines.  But the compiled file also
; contains the book's redundant events, and the definitions they installed
; were not restored.  That was a problem when such a definition differs from
; the existing one: for example, an attachment that was later removed, or
; code compiled for a generic stobj that now has an implementation attached
; with attach-stobj.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; Book redundant-event-early-load/dup.lisp has redundant copies of two events
; from redundant-event-early-load/sub.lisp: an encapsulate that attaches g1,
; which returns 7, to c; and a defstobj event for ctr.

(include-book "redundant-event-early-load/sub")

(defattach c nil)

(memoize 'ctr-val)

(make-event (er-progn (trans-eval '(update-val 1 ctr) 'top state t)
                      (value '(value-triple :ok))))

(assert-event (equal (ctr-val ctr) 1))

(include-book "redundant-event-early-load/dup")

; Before the fix, including dup.lisp emptied the list of memoize tables to be
; flushed when ctr is updated, so the following assertion failed: ctr-val
; returned its memoized result, 1.

(make-event (er-progn (trans-eval '(update-val 2 ctr) 'top state t)
                      (value '(value-triple :ok))))

(assert-event (equal (ctr-val ctr) 2))

; Including dup.lisp also reinstalled the attachment of g1 to c in raw Lisp, so
; c was unattached logically but evaluated to 7.  A :meta rule whose
; metafunction calls c is accepted, since c has no attachment, and was then
; used to prove nil.

(defevaluator evc evc-list ((c)))

(defun meta-c (x)
  (declare (xargs :guard t))
  (if (equal x '(c))
      (list 'quote (c))
    x))

(defthm meta-c-correct
  (equal (evc x a)
         (evc (meta-c x) a))
  :rule-classes ((:meta :trigger-fns (c))))

(must-fail
 (encapsulate
   ()
   (defthm c-is-7
     (equal (c) 7)
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal"
              :use ((:functional-instance c-is-7 (c (lambda () 8))))))
     :rule-classes nil)))

; The generic stobj st, introduced in
; attachable-stobjs/include-include-sub.lisp, signals an error when the misc
; field is accessed, but the implementation st{impl} attached to st by
; attachable-stobjs/impl.lisp does not.  Book
; redundant-event-early-load/dup-st.lisp, certified without that attachment,
; contains redundant copies of the defabsstobj event for st and of the
; definition of function f-sub, which accesses that field.  Before the fix,
; including it reinstalled the generic code for f-sub and for the primitives
; of st, so the calls of f-sub and g below caused errors.

(include-book "attachable-stobjs/impl")

(include-book "attachable-stobjs/include-include-sub")

(include-book "redundant-event-early-load/dup-st")

(assert-event (equal (f-sub st) 0))

(defun g (st)
  (declare (xargs :stobjs st))
  (misc st))

(assert-event (equal (g st) 0))
