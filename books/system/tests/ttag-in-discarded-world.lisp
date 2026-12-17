; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The trust tags (ttags) listed in a book's certificate were those in world
; global ttags-seen at the end of certification.  But a ttag used in a world
; that is then discarded -- for example in a wormhole, a computed hint, or an
; event that fails -- disappears from ttags-seen, while raw Lisp code
; installed using that ttag remains.  The book ttag-in-discarded-world-sub.lisp
; uses ttags only in such worlds, in seven ways.  In the first way it redefines
; the raw Lisp code of a function, ttag-k, and then proves a theorem by
; evaluation that contradicts the definition of ttag-k.  Before the fix, the
; certificate of that book listed no ttags, so the book could be included with
; :ttags nil, and nil could be proved.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (progn (include-book "ttag-in-discarded-world-sub" :ttags nil)
        (defthm nil-proved
          nil
          :hints (("Goal" :use ttag-k-is-7))
          :rule-classes nil)))

; The certificate now lists the ttag used in each of the seven ways.

(local (include-book "ttag-in-discarded-world-sub" :ttags :all))

(local
 (assert-event
  (subsetp-eq '(:wormhole-ttag :hint-ttag :pc-macro-ttag :or-ttag :caught-ttag
                :revert-world-ttag :top-level-ttag)
              (strip-cars (global-val 'ttags-seen (w state))))))
