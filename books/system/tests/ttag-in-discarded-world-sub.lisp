; This book was produced by Claude and passed along by Eric Smith.  It is
; included by ttag-in-discarded-world.lisp; see that book.

; The events below use trust tags (ttags) only in worlds that are then
; discarded, so these ttags are no longer in world global ttags-seen at the end
; of certification.  The first such use, in a wormhole, also redefines the raw
; Lisp code of a function, which is then used by a proof.

(in-package "ACL2")

(defun ttag-k ()
  (declare (xargs :guard t))
  3)

; A wormhole.

(make-event
 (prog2$
  (wormhole 'ttag-in-discarded-world
            '(lambda (whs) (make-wormhole-status whs :enter nil))
            nil
            '(er-progn (ld '((defttag :wormhole-ttag)
                             (progn! (set-raw-mode-on state)
                                     (defun ttag-k () 7))))
                       (value :q))
            :ld-error-action :return
            :ld-verbose nil
            :ld-prompt nil
            :ld-pre-eval-print nil
            :ld-post-eval-print nil)
  '(value-triple :wormhole)))

; The following is proved by evaluating the raw Lisp code of ttag-k.

(defthm ttag-k-is-7
  (equal (ttag-k) 7)
  :hints (("Goal" :in-theory (disable ttag-k))))

; A computed hint.

(defthm ttag-hint-route
  (equal x x)
  :hints ((er-progn (defttag :hint-ttag)
                    (value nil)))
  :rule-classes nil)

; A proof-builder macro.

(define-pc-macro ttag-pc-macro ()
  (er-progn (trans-eval '(defttag :pc-macro-ttag) 'ttag-pc-macro state t)
            (value :prove)))

(defthm ttag-pc-macro-route
  (equal x x)
  :instructions ((ttag-pc-macro))
  :rule-classes nil)

; A failed alternative of make-event :or.

(make-event
 '(:or (progn (defttag :or-ttag)
              (defthm ttag-or-route-fails nil :rule-classes nil))
       (value-triple :or)))

; A failed event whose error is ignored.

(make-event
 (mv-let (erp val state)
   (progn (defttag :caught-ttag)
          (defthm ttag-caught-route-fails nil :rule-classes nil))
   (declare (ignore erp val))
   (value '(value-triple :caught))))

; Revert-world.

(make-event
 (er-progn (revert-world (progn (defttag :revert-world-ttag)
                                (value-triple :ignored)))
           (value '(value-triple :revert-world))))

; Top-level.

(make-event
 (er-progn (top-level (ld '((defttag :top-level-ttag))
                          :ld-user-stobjs-modified-warning :same))
           (value '(value-triple :top-level))))
