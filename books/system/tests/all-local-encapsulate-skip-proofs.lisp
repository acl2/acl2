; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; An encapsulate whose events are all local introduces no events, so ACL2
; restored the world from before the encapsulate.  That also removed the
; records, left by its first pass, of skip-proofs, trust tags, included books,
; and packages, although effects of that pass could persist.  In the book
; all-local-encapsulate-skip-proofs-sub.lisp, such an encapsulate uses
; skip-proofs to store a bad value in a live stobj, which is then used to prove
; nil.  Before the fix, the certificate of that book did not record that it
; skipped proofs, so the book could be included with :skip-proofs-okp nil, and
; nil could be proved.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (progn (include-book "all-local-encapsulate-skip-proofs-sub"
                      :skip-proofs-okp nil)
        (defthm nil-proved
          nil
          :hints (("Goal" :use nil-proved-in-sub))
          :rule-classes nil)))

; An encapsulate whose events are all local and that leaves no such records
; still introduces no event.

(deflabel before-trivial-encapsulate)

(encapsulate
  ()
  (local (defthm trivial-thm (equal x x) :rule-classes nil)))

(assert-event (eq (access-event-tuple-namex (cddr (car (w state))))
                  'before-trivial-encapsulate))
