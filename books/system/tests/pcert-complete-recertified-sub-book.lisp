; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The Complete procedure of provisional certification (see :DOC
; provisional-certification) renames a book's .pcert1 file, whose proofs were
; done using the certificates of its sub-books available at that time, to a
; .cert file.  It checked only the write dates of the sub-books' .cert files,
; not their contents.  So a sub-book could be certified again after those
; proofs, for example using skip-proofs in its certification world, and the
; Complete procedure still succeeded; and if the sub-book was included locally,
; nothing in the resulting .cert file showed the use of skip-proofs.  For
; example, suppose that s.lisp contains (defthm bad (foo)) and is certified
; with :pcert :create after (defun foo () nil), so that the proof of bad is
; skipped, and that p.lisp contains (local (include-book "s")) followed by a
; proof of nil from bad, and is certified with :pcert :create and then :pcert
; :convert.  Then s is certified after (defstub foo () t) and (skip-proofs
; (defthm foo-holds (foo))).  Before the fix, (certify-book "p" 0 nil :pcert
; :complete) succeeded, after which including p proved nil without any
; warning.  Now the Complete procedure checks that each sub-book's .cert file
; records the book-hash and certificate annotations (which record the use of
; skip-proofs) that are recorded for it in the .pcert1 file.

; Since certify-book cannot be called in a book, the test is carried out by
; pcert-complete-recertified-sub-book/run.lsp, which
; pcert-complete-recertified-sub-book.acl2 loads before this book is
; certified.  That file writes books s.lisp and p.lisp as above (named
; .sub.lisp and .par.lisp), certifies them as above, and then checks, using
; must-fail, that including p does not prove nil.  If that check fails, then
; this book fails to certify.  It also checks that the usual Pcertify, Convert,
; and Complete procedures still succeed for s and a book like p that uses bad
; to prove (foo) instead of nil, when foo is defined to return t.

(in-package "ACL2")
