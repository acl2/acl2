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

(local (in-theory (disable unsigned-byte-p)))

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
