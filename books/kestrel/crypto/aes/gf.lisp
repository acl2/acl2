; Galois field operations for the AES block cipher
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "AES")

(include-book "portcullis")
(include-book "kestrel/bv/bvxor-def" :dir :system)
(include-book "kestrel/bv/getbit-def" :dir :system)
(include-book "kestrel/bv/bvshl-def" :dir :system)
;(local (include-book "kestrel/bv/bvcat" :dir :system))
(local (include-book "kestrel/bv/rules" :dir :system)) ; for unsigned-byte-p-when-top-bit-0

;; todo: make this a function, or use a standard function
;the "bytes" mentioned by the standard are 8-bit unsigned-byte-p's
(defmacro bytep (item)
  `(unsigned-byte-p 8 ,item))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund binary-gf256add (x y)
  (declare (xargs :guard (and (bytep x)
                              (bytep y))))
  (acl2::bvxor 8 x y))

(defthm bytep-of-binary-GF256add
  (bytep (binary-gf256add x y))
  :hints (("Goal" :in-theory (enable binary-gf256add))))

;adapted from the macro for "+".
(defmacro gf256add (&rest rst)
  (if rst
      (if (cdr rst)
          (xxxjoin 'binary-gf256add rst)
        (cons 'binary-gf256add
              (cons 0 (cons (car rst) nil))))
    0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;The bit-vector representation of the special polynomial m(x) = x^8+x^4+x^3+x+1.
(defconst *m* #b100011011)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Multiply the polynomial b by the polynomial x, modulo m.  There is of course a
;more efficient way to do this while remaining in the 8 bit (not 9 bit) world.
(defund xtime (b)
  (declare (xargs :guard (bytep b)))
  (let* ((b (acl2::bvshl 9 b 1)) ;shift left one bit, giving a 9-bit result
         (b (if (equal 1 (getbit 8 b)) ;check the top bit
                (bvxor 9 b *m*) ; subtract m (using XOR) if needed to reduce the polynomial
              b)))
    b))

(defthm bytep-of-xtime
  (implies (bytep b)
           (bytep (xtime b)))
  :hints (("Goal" :in-theory (enable acl2::bvshl xtime))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;We traverse the bits of d from 0 to 7.  For each bit n, if d[n] is 1, we add
;c*x^n to the accumulator, where x is the polynomial 'x'.  We maintain
;c-times-x-to-the-n to be equal to c*x^n by repeatedly calling xtime.
;TODO: Can we obtain this from finite-differencing applied to something without
;the c-times-x-to-the-n parameter?
(defund gf256mult-aux (d n c-times-x-to-the-n acc)
  (declare (xargs :measure (nfix (- 8 n))
                  :guard (and (bytep d)
                              (natp n)
                              (bytep c-times-x-to-the-n)
                              (bytep acc))
                  :guard-hints (("Goal" :in-theory (enable binary-gf256add)))))
  (if (or (not (mbt (natp n)))
          (>= n 8))
      acc
    (let* ((bit (getbit n d))
           (acc (if (acl2::eql 1 bit) (gf256add acc c-times-x-to-the-n) acc))
           (c-times-x-to-the-n (xtime c-times-x-to-the-n)))
      (gf256mult-aux d (+ 1 n) c-times-x-to-the-n acc))))

(defthm bytep-of-gf256mult-aux
  (implies (bytep acc)
           (bytep (gf256mult-aux d n c-times-x-to-the-n acc)))
  :hints (("Goal" :in-theory (enable gf256mult-aux))))

(defund gf256mult (c d)
  (declare (xargs :guard (and (bytep c)
                              (bytep d))))
  (gf256mult-aux d
                 0     ;start at bit 0
                 c     ;c*x^0 = c*1 = c
                 0     ;initial accumulator
                 ))

(defthm bytep-of-gf256mult
  (bytep (gf256mult c d))
  :hints (("Goal" :in-theory (enable gf256mult))))
