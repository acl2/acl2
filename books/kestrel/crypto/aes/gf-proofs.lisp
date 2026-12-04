; Proofs about the Galois field operations
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "AES")

(include-book "gf")
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/bv/bvxor" :dir :system))
(local (include-book "kestrel/bv/bitxor" :dir :system))
(local (include-book "kestrel/bv/getbit" :dir :system))
(local (include-book "kestrel/bv/rules" :dir :system)) ; reduce? ; for bvxor-blast

(local (in-theory (disable unsigned-byte-p
                           ;; for speed:
                           ;acl2::rewrite-unsigned-byte-p-when-term-size-is-larger
                           ;acl2::slice-too-high-is-0
                           ;acl2::slice-upper-bound-linear
                           )))

(defthm gf256add-of-0-arg1
  (equal (gf256add 0 y)
         (bvchop 8 y))
  :hints (("Goal" :in-theory (enable binary-gf256add))))

(defthm gf256add-same
  (equal (gf256add x x)
         0)
  :hints (("Goal" :in-theory (enable binary-gf256add))))

(defthm gf256add-same-alt
  (equal (gf256add x x y)
         (bvchop 8 y))
  :hints (("Goal" :in-theory (enable binary-gf256add))))

(defthm gf256add-associative
  (equal (gf256add (gf256add x y) z)
         (gf256add x (gf256add y z)))
  :hints (("Goal" :in-theory (enable binary-gf256add))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Turns the unsigned-byte-p into a disjunction with 256 cases.
;; todo: duplicated elsewhere

(local
  (defun cases-terms (var val)
    (if (zp val)
        (list `(equal ,var 0))
      (cons `(equal ,var ,val)
            (cases-terms var (+ -1 val))))))

(local
  (defmacro cases-for-var (var max)
    `(or ,@(cases-terms var max))))

(local
  (defthmd usbp-8-cases
    (equal (unsigned-byte-p 8 x)
           (cases-for-var x 255))
    :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

(defthm gf256mult-of-1-arg1
  (implies (unsigned-byte-p 8 x)
           (equal (gf256mult 1 x)
                  x))
  :hints (("Goal" :in-theory (enable usbp-8-cases))))

(defthm gf256mult-of-0-arg1
  (implies (unsigned-byte-p 8 x)
           (equal (gf256mult 0 x)
                  0))
  :hints (("Goal" :in-theory (enable usbp-8-cases))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defthm gf256mult-aux-of-bvxor-arg4
  (equal (gf256mult-aux d n ctxn (gf256add acc val))
         (gf256add val (gf256mult-aux d n ctxn acc)))
  :hints (("Goal" :in-theory (enable gf256mult-aux binary-gf256add))))

(defthm gf256mult-aux-pull-out-acc
  (implies (and (syntaxp (not (equal acc ''0))) ;prevents loops
                (unsigned-byte-p 8 acc)
                (unsigned-byte-p 8 ctxn))
           (equal (gf256mult-aux d n ctxn acc)
                  (gf256add acc (gf256mult-aux d n ctxn 0))))
  :hints (("Goal" :use (:instance gf256mult-aux-of-bvxor-arg4 (acc 0) (val acc))
           :in-theory (disable gf256mult-aux-of-bvxor-arg4))))

(defthm gf256mult-aux-of-gf256ad-arg1
  (implies (and (bytep d1)
                (bytep d2)
                (bytep c-times-x-to-the-n)
                (natp n)
                (bytep acc))
           (equal (gf256mult-aux (gf256add d1 d2) n c-times-x-to-the-n acc)
                  (gf256add (gf256mult-aux d1 n c-times-x-to-the-n acc)
                            (gf256mult-aux d2 n c-times-x-to-the-n 0))))
  :hints (("Goal" :in-theory (enable gf256mult-aux binary-gf256add))))

(defthm xtime-of-bvxor
  (equal (xtime (bvxor 8 a b))
         (bvxor 8 (xtime a) (xtime b)))
  :hints (("Goal" :in-theory (e/d (xtime acl2::bvshl acl2::bvxor-blast)
                                  (;acl2::rewrite-bv-equality-when-sizes-dont-match-1 ; todo: loop if we don't use acl2::bvxor-blast
                                   )))))

(defthm gf256mult-aux-of-gf256add-arg3
  (implies (and (bytep d)
                (bytep ctxn1)
                (bytep ctxn2)
                (natp n)
                (bytep acc))
           (equal (gf256mult-aux d n (gf256add ctxn1 ctxn2) acc)
                  (gf256add (gf256mult-aux d n ctxn1 acc)
                            (gf256mult-aux d n ctxn2 0))))
  :hints (("Goal" :in-theory (enable gf256mult-aux binary-gf256add))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defthm gf256mult-of-gf256add-arg2
  (implies (and (unsigned-byte-p 8 x)
                (unsigned-byte-p 8 y)
                (unsigned-byte-p 8 z))
           (equal (gf256mult x (gf256add y z))
                  (gf256add (gf256mult x y)
                            (gf256mult x z))))
  :hints (("Goal" :in-theory (enable gf256mult))))

(defthm gf256mult-of-gf256add-arg1
  (implies (and (unsigned-byte-p 8 x)
                (unsigned-byte-p 8 y)
                (unsigned-byte-p 8 z))
           (equal (gf256mult (gf256add x y) z)
                  (gf256add (gf256mult x z) (gf256mult y z))))
  :hints (("Goal" :in-theory (enable gf256mult))))

(defthmd gf256mult-of-gf256add-arg1-back
  (implies (and (syntaxp (quotep x))
                (syntaxp (quotep y))
                (unsigned-byte-p 8 x)
                (unsigned-byte-p 8 y)
                (unsigned-byte-p 8 z))
           (equal (gf256add (gf256mult x z) (gf256mult y z))
                  (gf256mult (gf256add x y) z)))
  :hints (("Goal" :use (:instance gf256mult-of-gf256add-arg1)
           :in-theory (disable  gf256mult-of-gf256add-arg1))))

(defthm gf256mult-of-gf256add-distributivity-back-with-rest
  (implies (and (syntaxp (and (quotep x)
                              (quotep y)))
                (unsigned-byte-p 8 x)
                (unsigned-byte-p 8 y)
                (unsigned-byte-p 8 z))
           (equal (gf256add (gf256mult x z) (gf256add (gf256mult y z) rest))
                  (gf256add (gf256mult (gf256add x y) z) rest))))
