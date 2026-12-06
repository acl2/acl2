; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The raw Lisp definition of sync-ephemeral-whs-with-persistent-whs handled
; only the live state: for any other state it simply returned that state.  But
; logically, when the wormhole-name of the state is the given name, the
; function sets wormhole-status to a value read from the acl2-oracle.  So
; evaluation of a ground call on a non-live state during a proof disagreed with
; the logical definition, which is used when the executable counterpart is
; disabled.  The same was true of set-persistent-whs-and-ephemeral-whs, which
; calls sync-ephemeral-whs-with-persistent-whs.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; A non-live state that appears to be inside wormhole foo, whose oracle will
; supply 7 as the new wormhole-status.  (Wormhole-name is untouchable, so we
; build the state directly rather than with put-global.)

(defconst *state-in-wormhole-foo*
  (build-state1 nil nil
                (add-pair 'wormhole-name 'foo *initial-global-table*)
                nil '(7) 1 nil nil nil nil nil))

(must-fail
 (progn
   (defthm sync-eval-says-nil
     (equal (get-global 'wormhole-status
                        (sync-ephemeral-whs-with-persistent-whs
                         'foo *state-in-wormhole-foo*))
            nil)
     :rule-classes nil)
   (defthm sync-logic-says-7
     (equal (get-global 'wormhole-status
                        (sync-ephemeral-whs-with-persistent-whs
                         'foo *state-in-wormhole-foo*))
            7)
     :hints (("Goal" :in-theory
              (disable (:executable-counterpart
                        sync-ephemeral-whs-with-persistent-whs))))
     :rule-classes nil)
   (defthm nil-proved-1
     nil
     :hints (("Goal" :use (sync-eval-says-nil sync-logic-says-7)))
     :rule-classes nil)))

(must-fail
 (progn
   (defthm set-eval-says-nil
     (equal (get-global 'wormhole-status
                        (set-persistent-whs-and-ephemeral-whs
                         'foo 3 *state-in-wormhole-foo*))
            nil)
     :rule-classes nil)
   (defthm set-logic-says-7
     (equal (get-global 'wormhole-status
                        (set-persistent-whs-and-ephemeral-whs
                         'foo 3 *state-in-wormhole-foo*))
            7)
     :hints (("Goal" :in-theory
              (disable (:executable-counterpart
                        set-persistent-whs-and-ephemeral-whs)
                       (:executable-counterpart
                        sync-ephemeral-whs-with-persistent-whs))))
     :rule-classes nil)
   (defthm nil-proved-2
     nil
     :hints (("Goal" :use (set-eval-says-nil set-logic-says-7)))
     :rule-classes nil)))

; Evaluation now agrees with the definition.  (The hints ensure that these
; theorems are proved by evaluation.)

(defthm sync-eval-says-7
  (equal (get-global 'wormhole-status
                     (sync-ephemeral-whs-with-persistent-whs
                      'foo *state-in-wormhole-foo*))
         7)
  :hints (("Goal" :in-theory
           (disable sync-ephemeral-whs-with-persistent-whs)))
  :rule-classes nil)

(defthm set-eval-says-7
  (equal (get-global 'wormhole-status
                     (set-persistent-whs-and-ephemeral-whs
                      'foo 3 *state-in-wormhole-foo*))
         7)
  :hints (("Goal" :in-theory
           (disable set-persistent-whs-and-ephemeral-whs
                    sync-ephemeral-whs-with-persistent-whs)))
  :rule-classes nil)
