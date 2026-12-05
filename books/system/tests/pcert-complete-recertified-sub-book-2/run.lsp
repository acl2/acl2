; Pcertify sub where (foo) is false; no proofs are done.
(defun foo () nil)
(certify-book "sub" 1 nil :pcert :create)
(ubt! 1)

; Pcertify and Convert par, proving nil from the bogus sub-bad.
(certify-book "par" 0 nil :pcert :create)
(ubt! 1)
(certify-book "par" 0 nil :pcert :convert)
(ubt! 1)

; Fully certify sub in a world where (foo) holds.
(defun foo () t)
(certify-book "sub" 1 nil :skip-proofs-okp t)
(ubt! 1)

; Complete par (this is the step the fix rejects), then use its .cert.
(make-event
 (mv-let (erp val state)
   (certify-book "par" 0 nil :pcert :complete)
   (declare (ignore val))
   (value `(assert-event (not (equal ',erp nil))))))

#|
(ubt! 1)
(include-book "par")
(thm nil :hints (("Goal" :use par-nil)))
|#
