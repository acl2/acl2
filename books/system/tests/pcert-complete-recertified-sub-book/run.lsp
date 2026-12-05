; This file was produced by Claude and passed along by Eric Smith.  It is
; loaded by ../pcert-complete-recertified-sub-book.acl2 using ld, which sets
; the connected book directory to this directory; see
; ../pcert-complete-recertified-sub-book.lisp.  Any error below that is not
; inside an inner call of ld or must-fail makes that book fail to certify.

; We start by writing three small books in this directory.  Their names start
; with a dot so that the build system, which ignores such files when looking
; for books to certify, does not try to certify them if a failure below leaves
; them behind.  The include-book forms below are broken across two lines so
; that the build system does not take them as dependencies.

(defun write-forms (forms channel state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp forms)
      state
    (pprogn (print-object$ (car forms) channel state)
            (write-forms (cdr forms) channel state))))

(defun write-book (name forms state)
  (declare (xargs :mode :program :stobjs state))
  (mv-let (channel state)
    (open-output-channel (concatenate 'string (cbd) name) :object state)
    (pprogn (write-forms forms channel state)
            (close-output-channel channel state))))

(write-book ".sub.lisp"
            '((in-package "ACL2")
              (defthm sub-bad (foo) :rule-classes nil))
            state)

(write-book ".par.lisp"
            '((in-package "ACL2")
              (local (include-book
                      ".sub"))
              (defthm par-nil nil
                :hints (("Goal" :use sub-bad))
                :rule-classes nil))
            state)

(write-book ".gpar.lisp"
            '((in-package "ACL2")
              (local (include-book
                      ".sub"))
              (local (defthm gpar-lemma (foo)
                       :hints (("Goal" :use sub-bad))
                       :rule-classes nil))
              (defthm gpar-thm (equal (car (cons x y)) x)))
            state)

; We next delete certificates that a failed earlier run may have left behind.
; The following function is undone by the ubt! after its use (each certify-book
; call below requires an empty certification world), so we define it again at
; the end of this file.

(defun delete-files (names state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp names)
      state
    (mv-let (flg state)
      (delete-file$ (concatenate 'string (cbd) (car names)) state)
      (declare (ignore flg))
      (delete-files (cdr names) state))))

(delete-files '(".sub.pcert0" ".sub.pcert1" ".sub.cert"
                ".par.pcert0" ".par.pcert1" ".par.cert"
                ".gpar.pcert0" ".gpar.pcert1" ".gpar.cert")
              state)

(ubt! 1)

; First, the Pcertify, Convert, and Complete procedures still succeed for
; .sub.lisp and .gpar.lisp in a world where foo returns t, so that sub-bad is
; true.

(defun foo () t)

(certify-book ".sub" 1 nil
              :pcert :create :write-port nil :useless-runes nil)

(ubt! 1)

(certify-book ".gpar" 0 nil
              :pcert :create :write-port nil :useless-runes nil)

(ubt! 1)

(defun foo () t)

(certify-book ".sub" 1 nil
              :pcert :convert :write-port nil :useless-runes nil)

(ubt! 1)

(certify-book ".gpar" 0 nil
              :pcert :convert :write-port nil :useless-runes nil)

(ubt! 1)

(certify-book ".sub" 0 nil
              :pcert :complete :write-port nil :useless-runes nil)

(ubt! 1)

(certify-book ".gpar" 0 nil
              :pcert :complete :write-port nil :useless-runes nil)

(ubt! 1)

; Now provisionally certify .sub.lisp in a world where foo returns nil, so that
; sub-bad is false, which goes unnoticed because the Pcertify procedure skips
; proofs.  This call deletes .sub.cert.

(defun foo () nil)

(certify-book ".sub" 1 nil
              :pcert :create :write-port nil :useless-runes nil)

(ubt! 1)

; The Pcertify and Convert procedures for .par.lisp succeed, since they use
; sub-bad, which is nil in this world.

(certify-book ".par" 0 nil
              :pcert :create :write-port nil :useless-runes nil)

(ubt! 1)

(certify-book ".par" 0 nil
              :pcert :convert :write-port nil :useless-runes nil)

(ubt! 1)

; Next we certify .sub.lisp again, using skip-proofs in its certification
; world.  This call deletes .sub.pcert0.

(defstub foo () t)

(skip-proofs (defthm foo-holds (foo)))

(certify-book ".sub" 2 nil
              :skip-proofs-okp t :write-port nil :useless-runes nil)

(ubt! 1)

; The following Complete procedure for .par.lisp succeeded before the fix but
; now fails.  We use ld so that its failure does not cause an exit.

(ld '((certify-book ".par" 0 nil
                    :pcert :complete :write-port nil :useless-runes nil))
    :ld-error-action :continue)

(ubt! 1)

; We delete the .pcert0 and .pcert1 files for .par.lisp, which can serve as
; certificates (with a warning), so that the include-book below uses .par.cert
; if it exists.  Before the fix it did exist, and the following proof of nil
; succeeded, with no warning.

(delete-file$ (concatenate 'string (cbd) ".par.pcert0") state)

(delete-file$ (concatenate 'string (cbd) ".par.pcert1") state)

(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (encapsulate
   ()
   (local (include-book
           ".par" :uncertified-okp nil))
   (defthm nil-proved nil
     :hints (("Goal" :use par-nil))
     :rule-classes nil)))

(ubt! 1)

; Finally, we delete the files written above and undo our commands, leaving an
; empty certification world for ../pcert-complete-recertified-sub-book.lisp.

(defun delete-files (names state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp names)
      state
    (mv-let (flg state)
      (delete-file$ (concatenate 'string (cbd) (car names)) state)
      (declare (ignore flg))
      (delete-files (cdr names) state))))

(delete-files '(".sub.lisp" ".sub.pcert0" ".sub.pcert1" ".sub.cert"
                ".par.lisp" ".par.pcert0" ".par.pcert1" ".par.cert"
                ".gpar.lisp" ".gpar.pcert0" ".gpar.pcert1" ".gpar.cert")
              state)

(ubt! 1)
