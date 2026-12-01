; An equivalent decryption algorithm for AES
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "AES")

;; This specification covers the "Equivalent inverse cipher" from section 5.3.5
;; of FIPS 197.

(include-book "aes-spec")
(include-book "kestrel/lists-light/update-subrange" :dir :system)
(local (include-book "kestrel/lists-light/subrange" :dir :system))

(defund eqinvapply-round (round state nk dw)
  (declare (xargs :guard (and (acl2::member nk '(4 6 8))
                              (integerp round)
                              (<= 1 round)
                              (<= round (+ -1 (nr nk)))
                              (statep state)
                              (expanded-keyp dw nk))
                  :guard-hints (("Goal" :in-theory (enable expanded-keyp))))
           (acl2::ignore nk) ; only used in the guard
           )
  (let* ((state (invsubbytes state))
         (state (invshiftrows state))
         (state (invmixcolumns state))
         (state (addroundkey state (subrange (* round *nb*) (+ -1 (* (+ 1 round) *nb*)) dw))))
    state))

(defthm statep-of-eqinvapply-round
  (statep (eqinvapply-round round state nk dw))
  :hints (("Goal" :in-theory (e/d (eqinvapply-round) ()))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund eqinvapply-rounds (round state dw nk)
  (declare (xargs :guard (and (acl2::member nk '(4 6 8))
                              (natp round)
                              (<= round (+ -1 (nr nk)))
                              (statep state)
                              (expanded-keyp dw nk))
                  :verify-guards nil ; done below
                  ))
  (if (zp round)
      state
    (eqinvapply-round (- (nr nk) round)
                      (eqinvapply-rounds (+ -1 round) state dw nk)
                      nk
                      dw)))

(defthm statep-of-eqinvapply-rounds
  (implies (statep state)
           (statep (eqinvapply-rounds round state dw nk)))
  :hints (("Goal" :in-theory (e/d (eqinvapply-rounds) ()))))

(acl2::verify-guards eqinvapply-rounds)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund eqinvcipher-core (state dw nk)
  (declare (xargs :guard (and (statep state)
                              (acl2::member nk '(4 6 8))
                              (expanded-keyp dw nk))
                  :guard-hints (("Goal" :in-theory (enable expanded-keyp)))))
  (let* ((state (addroundkey state (subrange (* (nr nk) *nb*) (+ -1 (* (+ 1 (nr nk)) *nb*)) dw)))
         (state (eqinvapply-rounds (+ -1 (nr nk)) state dw nk)) ;most of the work is here
         (state (invsubbytes state))
         (state (invshiftrows state))
         (state (addroundkey state (subrange 0 (+ -1 *nb*) dw))))
    state))

(defthm statep-of-eqinvcipher-core
  (statep (eqinvcipher-core state dw nk))
  :hints (("Goal" :in-theory (enable eqinvcipher-core))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund eqinvcipher (in dw nk)
  (declare (xargs :guard (and (inp in)
                              (acl2::member nk '(4 6 8))
                              (expanded-keyp dw nk))))
  (let* ((state (copyarraytostate in))
         (state (eqinvcipher-core state dw nk)))
    (copy-state-to-array state)))

(defthm inp-of-eqinvcipher
  (implies (inp in)
           (inp (eqinvcipher in w nk)))
  :hints (("Goal" :in-theory (enable eqinvcipher))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund invmixkey (key)
  (declare (xargs :guard (and (true-listp key)
                              (word-listp key))))
  (if (endp key)
      nil
    (cons (invmixcolumn (car key))
          (invmixkey (cdr key)))))

(defthm bv-arrayp-list-8-4-of-invmixkey
  (bv-arrayp-list 8 4 (invmixkey key))
  :hints (("Goal" :in-theory (enable invmixkey))))

(defthm len-of-invmixkey
  (equal (len (invmixkey key))
         (len key))
  :hints (("Goal" :in-theory (enable invmixkey))))

(defthm bv-arrayp-list-of-update-nth
  (implies (and (acl2::bv-arrayp bytesize len val)
;                (natp index)
                (<= index (len items))
                (acl2::bv-arrayp-list bytesize len items))
           (acl2::bv-arrayp-list bytesize len (update-nth index val items)))
  :hints (("Goal" :in-theory (enable acl2::bv-arrayp-list update-nth))))

(local
  (defthmd update-subrange-of-update-nth
    (implies (and (< low start)
                  (natp start)
                  (natp end)
                  (natp low))
             (equal (acl2::update-subrange start end vals (update-nth low val arr))
                    (update-nth low val (acl2::update-subrange start end vals arr))))
    :hints (("Goal" :in-theory (enable acl2::update-subrange)))))

(local
  (defthm <-of-if-1
    (equal (< (if test x1 x2) y)
           (if test (< x1 y) (< x2 y)))))

;; (local
;;   (defthm bv-arrayp-list-8-4-of-invmixcolumns
;;     (bv-arrayp-list '8 '4 (invmixcolumns state))
;;     :hints (("Goal" :use statep-of-invmixcolumns
;;              :in-theory (e/d (invmixcolumns)
;;                              (statep-of-invmixcolumns invmixcolumns))))))
;; (local
;;   (defthm len-of-invmixcolumns
;;     (equal (len (invmixcolumns state))
;;            4)
;;     :hints (("Goal" :in-theory (enable invmixcolumns)))))

(local
  (defthm bv-arrayp-list-of-update-subrange
    (implies (and (bv-arrayp-list size length vals)
                  (bv-arrayp-list size length list)
                  (equal (len vals) (+ 1 (- end start)))
                  (natp start)
                  (natp end)
                  (<= start end)
                  (< end (len list)))
             (bv-arrayp-list size length (acl2::update-subrange start end vals list)))
    :hints (("Goal" :in-theory (e/d (bv-arrayp-list acl2::update-subrange update-subrange-of-update-nth)
                                    (acl2::update-nth-of-update-subrange-diff update-nth))))))

(defund eqinv-keyexpansion-loop (round dw nk)
  (declare (xargs :guard (and (acl2::member nk '(4 6 8))
                              (acl2::posp round)
                              (<= round (nr nk))
                              (expanded-keyp dw nk))
                  :guard-hints (("Goal" :in-theory (enable expanded-keyp 2d-bv-arrayp)))
                  :measure (nfix (+ 1 (- (nr nk) round)))))
  (if (or (> round (- (nr nk) 1))
          (not (mbt (and (integerp round) (integerp nk)))))
      dw
    (let ((dw (acl2::update-subrange (* round *nb*)
                                     (- (* (+ round 1) *nb*) 1)
                                     ;; we just invmix each column, rather than packing into a state
                                     ;; todo: clarify
                                     (invmixkey (subrange (* round *nb*)
                                                          (- (* (+ round 1) *nb*) 1)
                                                          dw))
                                     dw)))
      (eqinv-keyexpansion-loop (+ 1 round) dw nk))))

(defthm expanded-keyp-of-eqinv-keyexpansion-loop
  (implies (and (acl2::member nk '(4 6 8))
                (acl2::posp round)
                (<= round (nr nk))
                (expanded-keyp dw nk))
           (expanded-keyp (eqinv-keyexpansion-loop round dw nk) nk))
  :hints (("Goal" :in-theory (enable eqinv-keyexpansion-loop expanded-keyp 2d-bv-arrayp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund eqinv-keyexpansion (key nk)
  (declare (xargs :guard (and (acl2::member nk '(4 6 8))
                              (keyp key nk))))
  (let* ((w (keyexpansion key nk))
         (dw w) ; no need for the loop, just copy the whole thing
         (dw (eqinv-keyexpansion-loop 1 dw nk)))
    dw))

(defthm expanded-keyp-of-eqinv-keyexpansion
  (implies (and (acl2::member nk '(4 6 8))
                (keyp key nk))
           (expanded-keyp (eqinv-keyexpansion key nk) nk))
  :hints (("Goal" :in-theory (enable eqinv-keyexpansion))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund aes-128-decrypt-equivalent (ciphertext key)
  (declare (xargs :guard (and (inp ciphertext)
                              (keyp key 4))))
  (let ((nk 4)) ;nk=4 means 128-bit AES (four 32-bit words)
    (eqinvcipher ciphertext (eqinv-keyexpansion key nk) nk)))

(defthm inp-of-aes-128-decrypt-equivalent (implies (inp ciphertext) (inp (aes-128-decrypt-equivalent ciphertext key)))  :hints (("Goal" :in-theory (enable aes-128-decrypt-equivalent))))

(defund aes-192-decrypt-equivalent (ciphertext key)
  (declare (xargs :guard (and (inp ciphertext)
                              (keyp key 6))))
  (let ((nk 6)) ;nk=6 means 192-bit AES (six 32-bit words)
    (eqinvcipher ciphertext (eqinv-keyexpansion key nk) nk)))

(defthm inp-of-aes-192-decrypt-equivalent (implies (inp ciphertext) (inp (aes-192-decrypt-equivalent ciphertext key))) :hints (("Goal" :in-theory (enable aes-192-decrypt-equivalent))))

(defund aes-256-decrypt-equivalent (ciphertext key)
  (declare (xargs :guard (and (inp ciphertext)
                              (keyp key 8))))
  (let ((nk 8)) ;nk=8 means 256-bit AES (eight 32-bit words)
    (eqinvcipher ciphertext (eqinv-keyexpansion key nk) nk)))

(defthm inp-of-aes-256-decrypt-equivalent (implies (inp ciphertext) (inp (aes-256-decrypt-equivalent ciphertext key))) :hints (("Goal" :in-theory (enable aes-256-decrypt-equivalent))))
