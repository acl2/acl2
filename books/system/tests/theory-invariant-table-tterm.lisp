; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Theory invariants are evaluated on the live state, for example after a
; defthm is admitted.  The theory-invariant event translates its term, which
; enforces the restrictions on modifying state and calling untouchable
; functions.  But a table event could store in theory-invariant-table any term
; in the variables ens and state, as the table's guard only checked that it was
; a termp.  Below, such a term installs a world in which bad-thm is a theorem
; with formula nil.  The touchable function chk-theory-invariant1 could also be
; called directly on such a term.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defconst *bad-theory-invariant*
  (make theory-invariant-record
        :tterm '(set-w! (putprop 'bad-thm 'theorem ''nil (w state)) state)
        :error t
        :untrans-term t
        :book nil))

; Before the fix, the table event below was accepted and the theory invariant
; was evaluated after trigger was admitted, so that nil-proved was proved.

(must-fail
 (progn
   (table theory-invariant-table 'bad *bad-theory-invariant*)
   (defthm trigger t :rule-classes nil)
   (defthm nil-proved nil
     :hints (("Goal" :use bad-thm))
     :rule-classes nil)))

; Before the fix, chk-theory-invariant1 could be called directly.

(must-fail
 (er-progn
  (chk-theory-invariant1 :install (ens state)
                         (list (cons 'bad *bad-theory-invariant*))
                         nil 'top state)
  (defthm nil-proved nil
    :hints (("Goal" :use bad-thm))
    :rule-classes nil))
 :expected :any)

; Theory invariants and their direct use with table events still work.

(defund my-id (x) x)

(defthmd my-id-is-identity
  (equal (my-id x) x)
  :hints (("Goal" :in-theory (enable my-id))))

(theory-invariant (not (active-runep '(:rewrite my-id-is-identity)))
                  :key my-inv)

(must-fail
 (in-theory (enable my-id-is-identity)))

(table theory-invariant-table 'my-inv
       (change theory-invariant-record
               (cdr (assoc-eq 'my-inv
                              (table-alist 'theory-invariant-table world)))
               :error nil))

(in-theory (enable my-id-is-identity))

(table theory-invariant-table nil nil :clear)
