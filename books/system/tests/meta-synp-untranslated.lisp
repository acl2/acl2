; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A hypothesis (synp 'vars 'form 'term) is relieved by evaluating term using
; the live state.  When the hypothesis comes from translating a call of syntaxp
; or bind-free, term has passed the checks done by translate.  But a synp
; hypothesis returned by a metafunction, either by its hypothesis metafunction
; or as an implicit hypothesis, or passed to mfc-relieve-hyp, was only required
; to contain a term.  Each of these ways was used to evaluate the term
; (return-last 'set '*safe-mode-verified-p* (stub '0)), which gave the raw Lisp
; variable *safe-mode-verified-p* a non-nil value (the error flag from
; evaluating the call of the undefined function stub).  Then ec-call ran raw
; Lisp code on arguments that violate the guard, and evaluation disagreed with
; the logic.  A term that sets untouchable state globals could be evaluated,
; too.  Now each such synp hypothesis must be the translation of its second
; argument, the call of syntaxp or bind-free that it purportedly came from.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun f (x)
  (declare (xargs :guard (natp x)))
  (mbe :logic (nfix x) :exec x))

(defun g (x)
  (declare (xargs :guard t))
  (ec-call (f x)))

(defthm g-of-minus-1
  (not (equal (g -1) -1))
  :rule-classes nil)

(defstub stub (x) t)

(defun foo (x)
  (declare (xargs :guard t))
  x)

; This rule is used after a meta rule below fails to apply.

(defthm foo-id
  (equal (foo x) (if (consp x) x x)))

(defthm foo-consp
  (implies (consp x)
           (equal (foo x) x)))

(defevaluator evl evl-list ((foo x) (if x y z)))

(defun foo-meta (term)
  (declare (xargs :guard (pseudo-termp term)))
  (if (and (consp term) (eq (car term) 'foo) (consp (cdr term)))
      (cadr term)
    term))

; A hypothesis returned by a hypothesis metafunction:

(defun foo-hyp-bad (term)
  (declare (xargs :guard (pseudo-termp term))
           (ignore term))
  '(synp 'nil '(syntaxp t)
         '(return-last 'set '*safe-mode-verified-p* (stub '0))))

(must-fail
 (encapsulate
   ()
   (local (defthm foo-meta-hyp-bad-correct
            (implies (evl (foo-hyp-bad x) a)
                     (equal (evl x a)
                            (evl (foo-meta x) a)))
            :rule-classes ((:meta :trigger-fns (foo)))))
   (local (in-theory (disable foo)))
   (local (defthm trigger (equal (foo y) y)
            :rule-classes nil))
   (defthm nil-proved-1
     nil
     :hints (("Goal" :use g-of-minus-1))
     :rule-classes nil)))

; An implicit hypothesis returned by a metafunction (see :DOC
; meta-implicit-hypothesis):

(defun foo-meta-implicit-bad (term)
  (declare (xargs :guard (pseudo-termp term)))
  (if (and (consp term) (eq (car term) 'foo) (consp (cdr term)))
      (list 'if
            '(synp 'nil '(syntaxp t)
                   '(return-last 'set '*safe-mode-verified-p* (stub '0)))
            (cadr term)
            term)
    term))

(must-fail
 (encapsulate
   ()
   (local (defthm foo-meta-implicit-bad-correct
            (equal (evl x a)
                   (evl (foo-meta-implicit-bad x) a))
            :rule-classes ((:meta :trigger-fns (foo)))))
   (local (in-theory (disable foo)))
   (local (defthm trigger (equal (foo y) y)
            :rule-classes nil))
   (defthm nil-proved-2
     nil
     :hints (("Goal" :use g-of-minus-1))
     :rule-classes nil)))

; A hypothesis passed to mfc-relieve-hyp:

(defun foo-meta-mfc-bad (term mfc state)
  (declare (xargs :guard (pseudo-termp term) :stobjs state))
  (prog2$ (mfc-relieve-hyp
           '(synp 'nil '(syntaxp t)
                  '(return-last 'set '*safe-mode-verified-p* (stub '0)))
           nil '(:rewrite foo-consp) term 1 mfc state)
          term))

(must-fail
 (encapsulate
   ()
   (local (defthm foo-meta-mfc-bad-correct
            (equal (evl x a)
                   (evl (foo-meta-mfc-bad x mfc state) a))
            :rule-classes ((:meta :trigger-fns (foo)))))
   (local (in-theory (disable foo)))
   (local (defthm trigger (equal (foo y) y)
            :rule-classes nil))
   (defthm nil-proved-3
     nil
     :hints (("Goal" :use g-of-minus-1))
     :rule-classes nil)))

; A hypothesis metafunction may still return the translation of a call of
; syntaxp.

(defun foo-hyp-ok (term)
  (declare (xargs :guard (pseudo-termp term)))
  (if (and (consp term) (consp (cdr term)) (cadr term) (symbolp (cadr term)))
      (let ((v (cadr term)))
        (list 'synp ''nil
              (list 'quote (list 'syntaxp (list 'eq v ''a)))
              (list 'quote (list 'if (list 'eq v ''a) ''t ''nil))))
    ''nil))

(defthm foo-meta-hyp-ok-correct
  (implies (evl (foo-hyp-ok x) a)
           (equal (evl x a)
                  (evl (foo-meta x) a)))
  :rule-classes ((:meta :trigger-fns (foo))))

(in-theory (disable foo foo-id foo-consp))

(defthm foo-a-is-a
  (equal (foo a) a)
  :hints (("Goal" :in-theory (enable foo-meta-hyp-ok-correct)))
  :rule-classes nil)

(must-fail
 (defthm foo-b-is-b
   (equal (foo b) b)
   :rule-classes nil))
