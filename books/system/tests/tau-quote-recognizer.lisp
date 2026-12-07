; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A tau Boolean rule (booleanp 't), i.e., (booleanp (quote t)), made QUOTE a
; tau recognizer, so that tau read a quoted constant 'c in a later rule as a
; recognizer call with subject c.  A quoted keyword then switched off the
; check that all hypotheses of a conjunctive rule are about a single variable:
; the subject :VARIOUS-ANY of ':VARIOUS-ANY was taken as the criterion "the
; subjects may be any terms".  So the vacuous rule r1 below was stored as the
; conjunctive rule "QUOTE(x) and (integerp x) imply false", and with r2 below,
; tau proved (not (integerp x)).

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (encapsulate
   ()
   (defthm quote-booleanp
     (booleanp 't)
     :rule-classes :tau-system)
   (defthm r1
     (implies (and ':various-any 'nil (integerp x))
              (not (integerp y)))
     :rule-classes :tau-system)
   (defthm r2
     (implies (integerp x) 'x)
     :rule-classes :tau-system)
   (defthm not-integerp
     (not (integerp x))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance not-integerp (x 0))))
     :rule-classes nil)))

; The theorem (booleanp 't) is still accepted as a tau rule (now about
; BOOLEANP applied to T), but it no longer makes QUOTE a tau recognizer.

(defthm quote-booleanp
  (booleanp 't)
  :rule-classes :tau-system)

(assert-event (null (getpropc 'quote 'tau-pair nil (w state))))

; A Boolean tau rule for an ordinary monadic function still makes it a tau
; recognizer.

(encapsulate
  (((p *) => *))
  (local (defun p (x) (consp x)))
  (defthm booleanp-p-constraint
    (booleanp (p x))
    :rule-classes nil))

(assert-event (null (getpropc 'p 'tau-pair nil (w state))))

(defthm booleanp-p
  (booleanp (p x))
  :hints (("Goal" :use booleanp-p-constraint))
  :rule-classes :tau-system)

(assert-event (getpropc 'p 'tau-pair nil (w state)))
