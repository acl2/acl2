; Tests of the AES block cipher (equivalent-inverse version)
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "AES")

(include-book "equivalent-inverse")
(include-book "aes-spec-tests")
(include-book "kestrel/utilities/deftest" :dir :system)

;; Tests from Appendix B

(acl2::assert-equal (aes-128-decrypt-equivalent *aes-128-example-ciphertext* *aes-128-example-key*) *aes-128-example-plaintext*)

(acl2::assert-equal (aes-128-decrypt-equivalent (aes-128-encrypt *aes-128-example-plaintext* *aes-128-example-key*) *aes-128-example-key*)
                   *aes-128-example-plaintext*)

;; Tests from Appendix C

(acl2::assert-equal (aes-128-decrypt-equivalent *aes-test-ciphertext-128* *aes-test-key-128*) *aes-test-plaintext*)

(acl2::assert-equal (aes-128-decrypt-equivalent (aes-128-encrypt *aes-test-plaintext* *aes-test-key-128*) *aes-test-key-128*)
                     *aes-test-plaintext*)

(acl2::assert-equal (aes-192-decrypt-equivalent *aes-test-ciphertext-192* *aes-test-key-192*) *aes-test-plaintext*)

(acl2::assert-equal (aes-192-decrypt-equivalent (aes-192-encrypt *aes-test-plaintext* *aes-test-key-192*) *aes-test-key-192*) *aes-test-plaintext*)

(acl2::assert-equal (aes-256-decrypt-equivalent *aes-test-ciphertext-256* *aes-test-key-256*) *aes-test-plaintext*)

(acl2::assert-equal (aes-256-decrypt-equivalent (aes-256-encrypt *aes-test-plaintext* *aes-test-key-256*) *aes-test-key-256*)
                    *aes-test-plaintext*)
