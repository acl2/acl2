; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The system function xtrans-eval evaluates a term using the live state.  When
; its trans-flg argument is nil, it does not translate that term, so none of
; the checks made by translate apply, for example on changes to untouchable
; state globals.  Below, such a term turns on raw mode, which xtrans-eval does
; not turn off; then a form read by ld in raw mode calls set-w! to install a
; world in which bad-thm is a theorem with formula nil.  (Similarly, a book
; could turn on raw mode during its certification, so that its remaining
; events were read in raw mode and thus not checked, yet the book was
; certified.)  The same was possible by calling
; eval-and-translate-hint-expression or apply-override-hint1, which call
; xtrans-eval in that way on a term from a hint that they are given.  These
; functions are now untouchable.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defconst *raw-mode-term*
  '(cons 'nil
         (cons 'nil
               (cons (put-global 'acl2-raw-mode-p 't state)
                     'nil))))

(defconst *raw-mode-forms*
  '((set-w! (putprop 'bad-thm 'theorem *nil* (w state)) state)
    (f-put-global 'raw-include-book-dir-alist nil state)
    (f-put-global 'acl2-raw-mode-p nil state)))

; Before the fix, each of the following forms proved nil.

; Xtrans-eval:

(must-fail
 (er-progn
  (xtrans-eval *raw-mode-term* nil nil t 'top state t)
  (ld *raw-mode-forms*)
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

; Eval-and-translate-hint-expression:

(must-fail
 (er-progn
  (mv-let (erp val state)
    (eval-and-translate-hint-expression
     (list nil nil *raw-mode-term*)
     *initial-clause-id* nil (w state) nil nil nil nil nil nil
     'computed nil 'top state)
    (declare (ignore erp val))
    (value nil))
  (ld *raw-mode-forms*)
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

; Apply-override-hint1:

(must-fail
 (er-progn
  (mv-let (erp val state)
    (apply-override-hint1
     (list nil nil nil *raw-mode-term*)
     *initial-clause-id* nil nil nil 'top (w state) nil nil nil nil state)
    (declare (ignore erp val))
    (value nil))
  (ld *raw-mode-forms*)
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

(assert-event
 (subsetp-eq '(xtrans-eval eval-and-translate-hint-expression
                           apply-override-hint1)
             (global-val 'untouchable-fns (w state))))

; Computed hints and override-hints still work.

(defund f (x) (car x))

(defthm f-cons-computed-hint
  (equal (f (cons a b)) a)
  :hints ((and stable-under-simplificationp '(:in-theory (enable f))))
  :rule-classes nil)

(add-override-hints '((append '(:in-theory (enable f)) keyword-alist)))

(defthm f-cons-override-hint
  (equal (f (cons a b)) a)
  :rule-classes nil)

(remove-override-hints '((append '(:in-theory (enable f)) keyword-alist)))

; User code can still call the macro with-ctx-summarized, which evaluates
; attachments to initialize-event-user and finalize-event-user.

(defun my-init (ctx body state)
  (declare (xargs :stobjs state)
           (ignore ctx body))
  (f-put-global 'my-init-ran t state))

(defattach-system initialize-event-user my-init)

(defun my-event-fn (state)
  (declare (xargs :mode :program :stobjs state))
  (with-ctx-summarized 'my-event-fn
                       (value '(value-triple :ok))))

(make-event
 (pprogn (f-put-global 'my-init-ran nil state)
         (er-progn (my-event-fn state)
                   (if (f-get-global 'my-init-ran state)
                       (value '(value-triple :ok))
                     (er soft 'my-test "My-init did not run.")))))
