; Proofs about the equivalent decryption algorithm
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
(local (include-book "gf-proofs"))
(local (include-book "kestrel/utilities/defopeners" :dir :system))
(local (include-book "kestrel/lists-light/rules2" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nth" :dir :system))
(local (include-book "kestrel/bv/bvxor" :dir :system))

(local (acl2::defopeners invapply-rounds))
(local (acl2::defopeners eqinvapply-rounds))
(local (acl2::defopeners eqinv-keyexpansion-loop))

(local (in-theory (disable acl2::update-subrange-reorder
                           acl2::update-subrange-out-of-order
                           acl2::update-subrange-combine-adjacent-1
                           len
                           acl2::update-subrange-when-no-third-piece
                           true-listp
                           acl2::subrange-of-update-subrange-all-cases-better
                           acl2::subrange-of-update-subrange-all-cases ; todo: remove?
                           acl2::subrange-to-end-becomes-nthcdr
                           acl2::subrange-too-far

                           binary-gf256add ; todo
                           )))

(local
  (defthm len-of-keyexpansionloop2
  (implies (and (acl2::member nk '(4 6 8))
                (integerp i)
                (<= nk i)
                (equal bound (* *nb* (+ 1 (nr nk))))
                (<= i bound)
                (expanded-keyp w nk))
           (equal (len (keyexpansionloop2 i bound nk w))
                  (* *nb* (+ (nr nk) 1))))
  :hints (("Goal" :use (expanded-keyp-of-keyexpansionloop2)
           :in-theory (e/d (expanded-keyp true-listp)
                           (expanded-keyp-of-keyexpansionloop2))))))

(local
  (defthm bv-array-listp-of-keyexpansionloop2
  (implies (and (acl2::member nk '(4 6 8))
                (integerp i)
                (<= nk i)
                (equal bound (* *nb* (+ 1 (nr nk))))
                (<= i bound)
                (expanded-keyp w nk))
           ;; todo: rename bv-arrayp-list !
           (acl2::bv-arrayp-list 8 4 (keyexpansionloop2 i bound nk w)))
  :hints (("Goal" :use (expanded-keyp-of-keyexpansionloop2)
           :in-theory (e/d (expanded-keyp true-listp)
                           (expanded-keyp-of-keyexpansionloop2))))))

(defthm invshiftrows-of-invsubbytes
  (equal (invshiftrows (invsubbytes state))
         (invsubbytes (invshiftrows state)))
  :hints (("Goal" :in-theory (enable invsubbytes invshiftrows))))

;; todo: collect GF rules into new file
(local
  (defthm gf256add-commutative
  (equal (gf256add b a)
         (gf256add a b))
  :hints (("Goal" :in-theory (enable binary-gf256add)))))

(local
  (defthm gf256add-commutative-2
    (equal (gf256add b a c)
           (gf256add a b c))
    :hints (("Goal" :in-theory (enable binary-gf256add)))))

(local (acl2::defopeners invmixkey :disable t))

(defthm addroundkey-of-invmixcolumns-and-invmixkey
  (implies (and (statep roundkey)
                (statep state))
           (equal (addroundkey (invmixcolumns state) (invmixkey roundkey))
                  (invmixcolumns (addroundkey state roundkey))))
  :hints (("Goal" :in-theory (enable invmixcolumns addroundkey acl2::get-columns invmixcolumn addroundkey-elem
                                     acl2::car-becomes-nth-of-0
                                     invmixkey-unroll))))

(local
  (defthm take-of-invmixkey
  (implies (and (<= n (len key))
                (natp n))
           (equal (acl2::take n (invmixkey key))
                  (invmixkey (acl2::take n key))))
  :hints (("Goal" :in-theory (enable invmixkey)))))

(defthm eqinvcipher-correct-helper
  (implies (and (acl2::member nk '(4 6 8))
                (expanded-keyp dw nk)
                (inp ciphertext))
           (equal (eqinvcipher ciphertext (eqinv-keyexpansion-loop 1 dw nk) nk)
                  (invcipher ciphertext dw nk)))
  :hints (("Goal" :in-theory (enable expanded-keyp
                                     eqinvcipher
                                     invcipher
                                     eqinv-keyexpansion-loop
                                     eqinvcipher-core
                                     invcipher-core
                                     eqinvapply-round
                                     invapply-round
                                     ;invmixkey
                                     acl2::memberp
                                     2d-bv-arrayp
                                     ))))

(defthm eqinvcipher-correct
  (implies (and (acl2::member nk '(4 6 8))
                (keyp key nk)
                (inp ciphertext))
           (equal (eqinvcipher ciphertext (eqinv-keyexpansion key nk) nk)
                  (invcipher ciphertext (keyexpansion key nk) nk)))
  :hints (("Goal" :in-theory (enable eqinv-keyexpansion))))

(defthm aes-128-decrypt-equivalent-correct
  (implies (and (inp ciphertext)
                (keyp key 4))
           (equal (aes-128-decrypt-equivalent ciphertext key)
                  (aes-128-decrypt ciphertext key)))
  :hints (("Goal" :in-theory (enable aes-128-decrypt-equivalent
                                     aes-128-decrypt))))

(defthm aes-192-decrypt-equivalent-correct
  (implies (and (inp ciphertext)
                (keyp key 6))
           (equal (aes-192-decrypt-equivalent ciphertext key)
                  (aes-192-decrypt ciphertext key)))
  :hints (("Goal" :in-theory (enable aes-192-decrypt-equivalent
                                     aes-192-decrypt))))

(defthm aes-256-decrypt-equivalent-correct
  (implies (and (inp ciphertext)
                (keyp key 8))
           (equal (aes-256-decrypt-equivalent ciphertext key)
                  (aes-256-decrypt ciphertext key)))
  :hints (("Goal" :in-theory (enable aes-256-decrypt-equivalent
                                     aes-256-decrypt))))
