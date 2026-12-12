; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A syntaxp or bind-free hypothesis is relieved by evaluating its term, using
; the live state, with the system function ev-synp.  That is safe because
; translate checks such terms, for example disallowing changes to state and
; calls of untouchable functions.  Ev-synp is untouchable, but functions in the
; rewriter and the proof-builder that call ev-synp on the term of a hypothesis
; that they are given could be called directly on any term.  Below, such calls
; evaluate a term that installs a world in which bad-thm is a theorem with
; formula nil.  These functions are now untouchable.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defconst *bad-term*
  '(if (set-w! (putprop 'bad-thm 'theorem ''nil (w state)) state)
       't
     't))

(defconst *bad-hyp*
  (list 'synp ''nil ''(syntaxp t) (kwote *bad-term*)))

; Before the fix, each of the following forms proved nil.

; Relieve-hyp-synp:

(must-fail
 (er-progn
  (mv-let (wonp failure-reason unify-subst ttree)
    (relieve-hyp-synp '(:rewrite foo) *bad-hyp* nil
                      (rewrite-stack-limit (w state)) nil (w state) state
                      nil nil nil nil
                      (make-rcnst (ens state) (w state) state
                                  :force-info 'weak)
                      nil nil nil)
    (declare (ignore wonp failure-reason unify-subst ttree))
    (value nil))
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

; Relieve-hyp:

(must-fail
 (er-progn
  (mv-let (step-limit wonp failure-reason unify-subst ttree memo)
    (relieve-hyp '(:rewrite foo) '(foo x) *bad-hyp* nil 1 nil
                 (rewrite-stack-limit (w state)) 1000 nil '? nil nil
                 (w state) state nil nil nil nil
                 (make-rcnst (ens state) (w state) state
                             :force-info 'weak)
                 nil nil)
    (declare (ignore step-limit wonp failure-reason unify-subst ttree memo))
    (value nil))
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

; Pc-relieve-hyp:

(must-fail
 (er-progn
  (mv-let (wonp unify-subst ttree)
    (pc-relieve-hyp '(:rewrite foo) *bad-hyp* nil nil (w state) state
                    (ens state) nil)
    (declare (ignore wonp unify-subst ttree))
    (value nil))
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

; Unrelieved-hyps:

(must-fail
 (er-progn
  (mv-let (hyps unify-subst ttree)
    (unrelieved-hyps '(:rewrite foo) (list *bad-hyp*) nil nil nil (w state)
                     state (ens state) nil)
    (declare (ignore hyps unify-subst ttree))
    (value nil))
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

(assert-event
 (subsetp-eq '(relieve-hyp-synp relieve-hyp relieve-hyps1
               relieve-hyps1-unify-subst-lst relieve-hyps
               pc-relieve-hyp pc-relieve-hyps1 pc-relieve-hyps1-iter
               pc-relieve-hyps unrelieved-hyps)
             (global-val 'untouchable-fns (w state))))

; Syntaxp hypotheses still work in the rewriter and in the proof-builder.

(defund f (x) x)

(defthm f-of-non-variable
  (implies (syntaxp (not (variablep x)))
           (equal (f x) x))
  :hints (("Goal" :in-theory (enable f))))

(defthm f-of-cons
  (equal (f (cons a b)) (cons a b))
  :rule-classes nil)

(defthm f-of-cons-pc
  (equal (f (cons a b)) (cons a b))
  :instructions ((:dv 1) (:rewrite f-of-non-variable) :top :s)
  :rule-classes nil)

(must-fail
 (defthm f-of-variable
   (equal (f a) a)))
