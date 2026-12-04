; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Serialize-read accepted a file in the old V1 serialization format whose
; object count is 0, and then returned the element at index -1 of an empty
; array, read without a bounds check.  On SBCL that value was 0, but on CCL it
; was not an ACL2 object, and the proof of nil below succeeded.  Now such a
; file causes an error.  The proof of nil needed CCL, but on any Lisp this book
; failed to certify before the fix, since the file was read without error.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "std/testing/must-eval-to-t" :dir :system)

(defconst *v1-empty-file* "serialize-read-v1-empty.sao")
(defconst *v1-seven-file* "serialize-read-v1-seven.sao")

; The trust tag is only for writing the files below with open-output-channel!,
; since open-output-channel is illegal during make-event expansion.

(defttag :serialize-read-v1-empty)

(defun write-bytes (bytes channel state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp bytes)
      state
    (let ((state (write-byte$ (car bytes) channel state)))
      (write-bytes (cdr bytes) channel state))))

(defun write-byte-file (file bytes state)
  (declare (xargs :mode :program :stobjs state))
  (mv-let (channel state)
    (open-output-channel! file :byte state)
    (let ((state (write-bytes bytes channel state)))
      (close-output-channel channel state))))

; A V1 object is the V1 magic number, the object count, the lengths of the
; seven sections (naturals, rationals, complexes, characters, strings,
; packages, conses) each followed by that many items, and the magic number
; again.  The second file holds the natural 7.

(make-event
 (let* ((state (write-byte-file *v1-empty-file*
                                '(#xAC #x12 #x0B #xC7
                                  0
                                  0 0 0 0 0 0 0
                                  #xAC #x12 #x0B #xC7)
                                state))
        (state (write-byte-file *v1-seven-file*
                                '(#xAC #x12 #x0B #xC7
                                  1
                                  1 7 0 0 0 0 0 0
                                  #xAC #x12 #x0B #xC7)
                                state)))
   (value '(value-triple :files-written))))

(defttag nil)

(defun my-charp (x)
  (declare (xargs :guard t))
  (characterp x))

(defevaluator v1-ev v1-ev-list
  ((if x y z) (characterp x) (my-charp x) (not x)))

; The clause processor below returns two clauses that cannot both be true.  For
; the value read on CCL before the fix, type-set-quote proved the first (it
; treats an atom that is not a number, symbol, or string as a character) and
; evaluation proved the second.

(defun v1-empty-cp (cl hint state)
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore cl hint))
  (mv-let (val state)
    (serialize-read *v1-empty-file*)
    (mv nil
        (list (list (list 'characterp (list 'quote val)))
              (list (list 'not (list 'my-charp (list 'quote val)))))
        state)))

(defthm v1-empty-cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (v1-ev (conjoin-clauses
                        (clauses-result (v1-empty-cp cl hint state)))
                       a))
           (v1-ev (disjoin cl) a))
  :rule-classes :clause-processor)

(defmacro quiet-ld (forms)
  `(ld ,forms
       :ld-prompt nil
       :ld-verbose nil
       :ld-pre-eval-print nil
       :ld-post-eval-print nil
       :ld-error-action :error))

; Before the fix, the proof of nil below succeeded on CCL; on SBCL its first
; clause, (characterp '0), was not proved.  Now serialize-read causes a raw
; Lisp error for the file, which aborts to the innermost call of LD; so we call
; LD inside make-event.

(must-fail
 (make-event
  (er-progn
   (quiet-ld '((defthm nil-is-true
                 nil
                 :hints (("Goal"
                          :clause-processor (v1-empty-cp clause nil state)
                          :in-theory (disable (:e characterp))))
                 :rule-classes nil)))
   (value '(value-triple :nil-proved)))))

; Before the fix, the following read succeeded on every Lisp (on SBCL it
; returned 0).

(must-fail
 (make-event
  (er-progn
   (quiet-ld '((mv-let (val state)
                 (serialize-read *v1-empty-file*)
                 (declare (ignore val))
                 (value :read))))
   (value '(value-triple :read)))))

; A V1 file with a positive object count can still be read.

(must-eval-to-t
 (mv-let (val state)
   (serialize-read *v1-seven-file*)
   (value (equal val 7))))

(make-event
 (mv-let (ok state)
   (delete-file$ *v1-empty-file* state)
   (declare (ignore ok))
   (mv-let (ok state)
     (delete-file$ *v1-seven-file* state)
     (declare (ignore ok))
     (value '(value-triple :files-deleted)))))
