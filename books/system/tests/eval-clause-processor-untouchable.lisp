; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The system function eval-clause-processor evaluates a term using the live
; state, on the assumption that the term comes from a :clause-processor hint
; and hence has passed the checks made by translate, for example on changes to
; untouchable state globals.  But it could be called directly on any term.
; Below, such a term turns on raw mode, which eval-clause-processor does not
; turn off; then a form read by ld in raw mode calls set-w! to install a world
; in which bad-thm is a theorem with formula nil.  (Similarly, a book could
; turn on raw mode during its certification, so that its remaining events were
; read in raw mode and thus not checked, yet the book was certified.)
; Eval-clause-processor is now untouchable.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; The following term returns (mv nil (list clause) state), as for a
; clause-processor that returns its input clause, but it also turns on raw
; mode.

(defconst *raw-mode-term*
  '(cons 'nil
         (cons (cons clause 'nil)
               (cons (put-global 'acl2-raw-mode-p 't state)
                     'nil))))

(defconst *raw-mode-forms*
  '((set-w! (putprop 'bad-thm 'theorem *nil* (w state)) state)
    (f-put-global 'raw-include-book-dir-alist nil state)
    (f-put-global 'acl2-raw-mode-p nil state)))

; Before the fix, the following form proved nil.

(must-fail
 (er-progn
  (mv-let (erp val state)
    (eval-clause-processor '((foo x)) *raw-mode-term* '(nil nil state)
                           nil nil 'top state)
    (declare (ignore erp val))
    (value nil))
  (ld *raw-mode-forms*)
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

(assert-event
 (subsetp-eq '(eval-clause-processor eval-clause-processor@par)
             (global-val 'untouchable-fns (w state))))

; Clause-processor hints still work, including ones that return state.  The
; following example is from :DOC clause-processor.

(defun note-fact-clause-processor (cl term)
  (declare (xargs :guard t))
  (list (cons (list 'not term)
              cl)
        (list term)))

(defevaluator evl0 evl0-list
  ((not x) (if x y z)))

(defthm correctness-of-note-fact-clause-processor
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl0 (conjoin-clauses
                       (note-fact-clause-processor cl term))
                      a))
           (evl0 (disjoin cl) a))
  :rule-classes :clause-processor)

(defthm car-cons-note-fact
  (equal (car (cons x y))
         x)
  :hints (("Goal"
           :clause-processor
           (note-fact-clause-processor clause '(equal a a))))
  :rule-classes nil)

(defun note-fact-clause-processor-state (cl term state)
  (declare (xargs :stobjs state :guard t))
  (mv nil (note-fact-clause-processor cl term) state))

(defthm correctness-of-note-fact-clause-processor-state
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl0 (conjoin-clauses
                       (clauses-result
                        (note-fact-clause-processor-state cl term state)))
                      a))
           (evl0 (disjoin cl) a))
  :rule-classes :clause-processor)

(defthm car-cons-note-fact-state
  (equal (car (cons x y))
         x)
  :hints (("Goal"
           :clause-processor
           (note-fact-clause-processor-state clause '(equal a a) state)))
  :rule-classes nil)
