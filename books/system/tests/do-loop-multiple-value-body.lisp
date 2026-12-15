; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The body of a DO loop$ is represented by a lambda object tagged as the
; translation of a generated lambda$ expression, whose text is the body in
; translated form.  That pair was added to lambda$-alist, so the compiled
; lambda cache trusted the text and compiled it as raw Lisp.  But in
; translated code, a call of a function returning multiple values, such as
; er-cmp-fn below, stands for the list of its values, while in raw Lisp only
; the first value is used.  So applying the lambda object (as do$ does) could
; return a value other than its logical value, and memoization carried that
; wrong value into a proof.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system)

(defun g (x)
  (declare (xargs :guard (true-listp x)))
  (loop$ with l = x with result = nil
         do
         :guard (true-listp l)
         (if (endp l)
             (return result)
           (mv-let (a b)
             (er-cmp-fn (car l) 7)
             (progn (setq result (cons (list a b) result))
                    (setq l (cdr l)))))))

; The body of h is the translated body of g: a call of do$ on the lambda
; objects generated for the loop$, which are thus applied when h is run.

(make-event
 `(defun h (x)
    (declare (xargs :guard (true-listp x)))
    ,(body 'g nil (w state))))

(defun k ()
  (declare (xargs :guard t))
  (h '(1)))

(must-fail
 (encapsulate
   ()
   (memoize 'k)
   (value-triple (k)) ; formerly ((nil nil)), then stored in the memo table
   (defthm k-val
     (equal (k) '((nil nil)))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use k-val :in-theory (disable (:e k))))
     :rule-classes nil)))

; Evaluation agrees with the logic.

(assert-event (equal (g '(1)) '((1 7))))

(memoize 'k)

(assert-event (equal (k) '((1 7))))
