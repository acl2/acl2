; This book was produced by Claude and passed along by Eric Smith.  It is
; included by hcomp-macros-untouchable.lisp; see that book.

(in-package "ACL2")

; Before the fix, the first alternative below was used: it defines poison by
; calling internal macros with-hcomp-ht-bindings, which refers to the formals
; behalf-of-certify-flg and full-book-name, and
; with-hcomp-bindings-encapsulate.  Now those macros are untouchable, so the
; second alternative, which does nothing, is used instead.

(make-event
 '(:or (defun poison (behalf-of-certify-flg full-book-name state)
         (declare (xargs :mode :program :stobjs state)
                  (ignorable behalf-of-certify-flg full-book-name))
         (with-hcomp-ht-bindings
          (with-hcomp-bindings-encapsulate
           t
           (defun-fn '(k (x) (declare (ignore x)) 2)
             state
             '(defun k (x) (declare (ignore x)) 2)))))
       (defun poison (behalf-of-certify-flg full-book-name state)
         (declare (xargs :mode :program :stobjs state)
                  (ignore behalf-of-certify-flg full-book-name))
         (value nil))))

; Because of :check-expansion t, the following make-event is expanded again
; when this book is included, with this book at the front of the
; include-book-path.  Before the fix, poison then stored compiled code for its
; definition of k into the hash table of compiled definitions loaded from this
; book's compiled file.  The definition of k below has a quoted body, so its
; own compiled code was not in that hash table; so including this book
; installed the compiled code stored by poison, which returns 2.

(make-event
 (er-progn (poison nil (car (global-val 'include-book-path (w state))) state)
           (value '(value-triple :done)))
 :check-expansion t)

(defun k (x)
  (declare (xargs :guard t)
           (ignore x))
  '1)

(defthm k-is-1
  (equal (k x) 1)
  :rule-classes nil)
