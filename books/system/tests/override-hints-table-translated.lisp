; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Override-hints are stored, already translated, as the value of key :override
; in default-hints-table, and every proof evaluates them on the live state.
; Set-override-hints translates its hints, which enforces the restrictions on
; modifying state and calling untouchable functions.  But a table event could
; store any term there, as the table's guard only checked that it was a term.
; Below, such a term turns on raw mode, in which set-w! installs a world where
; bad-thm is a theorem with formula nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; Before the fix, the table event below was accepted, the thm turned on raw
; mode, and nil-proved was proved.

(must-fail
 (er-progn
  (table default-hints-table :override
         '((eval-and-translate-hint-expression
            override-hints nil
            (cons 'nil
                  (cons keyword-alist
                        (cons (put-global 'acl2-raw-mode-p 't state)
                              'nil))))))
  (thm (equal (car (cons x y)) x))
  (ld '((set-w! (putprop 'bad-thm 'theorem *nil* (w state)) state)
        (f-put-global 'raw-include-book-dir-alist nil state)
        (f-put-global 'acl2-raw-mode-p nil state)))
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil)))

; Now each stored override-hint ends with the untranslated hint, and the rest
; must be its translation.

(must-fail
 (table default-hints-table :override
        '((eval-and-translate-hint-expression
           override-hints nil
           (cons 'nil
                 (cons keyword-alist
                       (cons (put-global 'acl2-raw-mode-p 't state)
                             'nil)))
           keyword-alist))))

; Override-hints still work, and their stored value can still be restored by a
; table event, as is done for example in community book
; books/acl2s/cgen/fixers2.lisp.

(add-override-hints '((append '(:no-thanks t) keyword-alist)))

(local
 (make-event
  (let ((old (override-hints (w state))))
    `(progn (table default-hints-table :override nil)
            (assert-event (null (override-hints (w state))))
            (table default-hints-table :override ',old)
            (assert-event (equal (override-hints (w state)) ',old))))))

(defthm car-cons-with-override-hint
  (equal (car (cons x y)) x)
  :rule-classes nil)

(remove-override-hints '((append '(:no-thanks t) keyword-alist)))

(assert-event (null (override-hints (w state))))
