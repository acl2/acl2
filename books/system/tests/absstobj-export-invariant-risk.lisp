; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; An abstract stobj export got invariant-risk only from its :exec function.
; But the {CORRESPONDENCE} and {PRESERVED} theorems for an export assume its
; guard, which comes from its :logic function.  So a :program mode function
; could call an export on arguments violating that guard, without a guard
; check, leaving the live stobj corresponding to no abstract stobj.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; The field has type t, so update-fld$c has no invariant-risk.

(defstobj gen$c (fld$c :initially 0))

; The abstract stobj gen holds an integer.

(defun gen$ap (x) (declare (xargs :guard t)) (integerp x))
(defun create-gen$a () (declare (xargs :guard t)) 0)
(defun gen-get$a (gen) (declare (xargs :guard (gen$ap gen))) gen)
(defun gen-upd$a (v gen)
  (declare (xargs :guard (and (integerp v) (gen$ap gen))) (ignore gen))
  v)
(defun gen-upd2$a (v gen)
  (declare (xargs :guard (and (integerp v) (gen$ap gen))) (ignore gen))
  v)
(defun gen-clear$a (gen)
  (declare (xargs :guard (gen$ap gen)) (ignore gen))
  0)

; The :exec function of the export gen-upd2 below has a guard of its own, yet
; no invariant-risk, since update-fld$c has none.

(defun upd$c (v gen$c)
  (declare (xargs :stobjs gen$c :guard (integerp v)))
  (update-fld$c v gen$c))

(defun clear$c (gen$c)
  (declare (xargs :stobjs gen$c))
  (update-fld$c 0 gen$c))

(defun gen$corr (gen$c gen)
  (declare (xargs :stobjs gen$c))
  (and (gen$cp gen$c) (equal (fld$c gen$c) gen)))

(defthm create-gen{correspondence}
  (gen$corr (create-gen$c) (create-gen$a))
  :rule-classes nil)
(defthm create-gen{preserved}
  (gen$ap (create-gen$a))
  :rule-classes nil)
(defthm gen-get{correspondence}
  (implies (and (gen$corr gen$c gen) (gen$ap gen))
           (equal (fld$c gen$c) (gen-get$a gen)))
  :rule-classes nil)
(defthm gen-upd{correspondence}
  (implies (and (gen$corr gen$c gen) (integerp v) (gen$ap gen))
           (gen$corr (update-fld$c v gen$c) (gen-upd$a v gen)))
  :rule-classes nil)
(defthm gen-upd{preserved}
  (implies (and (integerp v) (gen$ap gen))
           (gen$ap (gen-upd$a v gen)))
  :rule-classes nil)
(defthm gen-upd2{correspondence}
  (implies (and (gen$corr gen$c gen) (integerp v) (gen$ap gen))
           (gen$corr (upd$c v gen$c) (gen-upd2$a v gen)))
  :rule-classes nil)
(defthm gen-upd2{preserved}
  (implies (and (integerp v) (gen$ap gen))
           (gen$ap (gen-upd2$a v gen)))
  :rule-classes nil)
(defthm gen-upd2{guard-thm}
  (implies (and (gen$corr gen$c gen) (integerp v) (gen$ap gen))
           (integerp v))
  :rule-classes nil)
(defthm gen-clear{correspondence}
  (implies (and (gen$corr gen$c gen) (gen$ap gen))
           (gen$corr (clear$c gen$c) (gen-clear$a gen)))
  :rule-classes nil)
(defthm gen-clear{preserved}
  (implies (gen$ap gen)
           (gen$ap (gen-clear$a gen)))
  :rule-classes nil)

(defabsstobj gen
  :foundation gen$c
  :recognizer (genp :logic gen$ap :exec gen$cp)
  :creator (create-gen :logic create-gen$a :exec create-gen$c)
  :corr-fn gen$corr
  :exports ((gen-get :logic gen-get$a :exec fld$c)
            (gen-upd :logic gen-upd$a :exec update-fld$c)
            (gen-upd2 :logic gen-upd2$a :exec upd$c)
            (gen-clear :logic gen-clear$a :exec clear$c)))

(defun p (v state)
  (declare (xargs :stobjs state :mode :program))
  (with-global-stobj gen (gen) (gen-upd v gen)))

(defun p2 (v state)
  (declare (xargs :stobjs state :mode :program))
  (with-global-stobj gen (gen) (gen-upd2 v gen)))

; Logically cp always returns (list cl), but its raw code returns no clauses
; if the live stobj gen does not hold an integer.

(defevaluator cp-ev cp-ev-list ((if a b c)))

(defun cp (cl hint gen)
  (declare (xargs :stobjs gen :guard t) (ignore hint))
  (mv nil
      (mbe :logic (list cl)
           :exec (if (integerp (gen-get gen)) (list cl) nil))
      gen))

(defthm cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (cp-ev (conjoin-clauses (clauses-result (cp cl hint gen))) a))
           (cp-ev (disjoin cl) a))
  :rule-classes :clause-processor)

; Before the fix, neither p nor p2 had invariant-risk, so each call below
; stored "abc" in the live stobj gen, and nil was proved.

(must-fail
 (encapsulate
   ()
   (make-event (pprogn (p "abc" state)
                       (value '(value-triple nil))))
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (cp clause nil gen)))
     :rule-classes nil)))

(must-fail
 (encapsulate
   ()
   (make-event (pprogn (p2 "abc" state)
                       (value '(value-triple nil))))
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (cp clause nil gen)))
     :rule-classes nil)))

; Calls that respect the guard still work.

(make-event (pprogn (p 5 state)
                    (value '(value-triple nil))))

(assert-event (equal (gen-get gen) 5))

; Exports that do not update gen, or whose guard is just the recognizer of
; gen, still get no invariant-risk.

(assert-event (and (not (getpropc 'gen-get 'invariant-risk))
                   (not (getpropc 'gen-clear 'invariant-risk))))
