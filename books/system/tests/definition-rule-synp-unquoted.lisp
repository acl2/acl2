; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The term in a call of synp, which is quoted as its third argument, is
; translated only when all three arguments of that call are quoted.  A
; :definition rule could have a hypothesis that is such a call with an unquoted
; argument, because the hypotheses of :definition rules did not get the check
; on calls of synp that is made for hypotheses of :rewrite rules.  Relieving
; such a hypothesis causes a hard error, except when the rewriter is called
; (here, by mfc-rw) while evaluating a syntaxp hypothesis, since hard errors
; then return nil; so the untranslated term was evaluated.  Below, that term
; sets the untouchable state globals temp-touchable-fns and
; temp-touchable-vars, after which the untouchable function set-w! could be
; called to make nil a theorem.  Now the hypotheses of a :definition rule are
; checked as for a :rewrite rule.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun hh (x) x)

(defun foo (x) x)

(defun rw-hh (a mfc state)
  (declare (xargs :stobjs state :mode :program))
  (prog2$ (mfc-rw (list 'hh a) t t mfc state)
          t))

(defthm foo-rule
  (implies (syntaxp (rw-hh a mfc state))
           (equal (foo a) a)))

(in-theory (disable foo (:type-prescription foo) (:definition hh)))

(must-fail
 (er-progn
  (defthm hh-def-bad
    (implies (synp 'nil
                   x
                   '(if (put-global 'temp-touchable-fns 't
                                    (put-global 'temp-touchable-vars 't
                                                state))
                        'nil
                      'nil))
             (equal (hh x) x))
    :hints (("Goal" :in-theory (enable hh)))
    :rule-classes :definition)

; The proof of the following theorem uses foo-rule, which calls mfc-rw to
; rewrite (hh y), which tries hh-def-bad.

  (defthm trigger
    (equal (foo y) y)
    :rule-classes nil)
  (trans-eval-default-warning
   '(set-w! (putprop 'bad-thm 'theorem ''nil (w state)) state)
   'top state t)
  (defthm nil-proved
    nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil)))

; A :definition rule with a syntaxp hypothesis is still accepted and used.

(defthm hh-def-ok
  (implies (syntaxp (quotep x))
           (equal (hh x) x))
  :hints (("Goal" :in-theory (enable hh)))
  :rule-classes :definition)

(in-theory (disable (:executable-counterpart hh)))

(defthm hh-of-3
  (equal (hh 3) 3)
  :rule-classes nil)

(must-fail
 (defthm hh-of-y
   (equal (hh y) y)
   :rule-classes nil))
