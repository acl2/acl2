; A function to read from an array of bit-vectors
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

(include-book "kestrel/arithmetic-light/ceiling-of-lg-def" :dir :system)
(include-book "kestrel/arithmetic-light/lg-def" :dir :system)
(include-book "kestrel/arithmetic-light/power-of-2p-def" :dir :system)
(include-book "kestrel/bv/bvchop-def" :dir :system)
(include-book "kestrel/bv-lists/unsigned-byte-listp-def" :dir :system)
(include-book "kestrel/bv/bvlt-def" :dir :system)
(local (include-book "kestrel/arithmetic-light/ceiling-of-lg" :dir :system))
(local (include-book "kestrel/bv/unsigned-byte-p" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/lists-light/nth" :dir :system))
(local (include-book "kestrel/arithmetic-light/integer-length" :dir :system)) ;for UNSIGNED-BYTE-P-INTEGER-LENGTH-ONE-LESS
(local (include-book "kestrel/lists-light/take" :dir :system))
(local (include-book "kestrel/lists-light/member-equal" :dir :system))
(local (include-book "kestrel/arithmetic-light/expt" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))

;; Read the element at position INDEX of the array DATA, which should be a
;; bv-array of length LEN and have elements that are bit-vectors of size
;; ELEMENT-SIZE.  The INDEX should be less than LEN.  This function chops the
;; index, to follow the convention that BV functions chop their arguments. This
;; function now returns 0 if the chopped index is too long.  Don't change that
;; behavior without also changing how calls to bv-array-read are translated to
;; STP.
(defund bv-array-read (element-size len index data)
  (declare (xargs :guard (and (natp element-size)
                              (equal len (len data))
                              (natp index)
                              ;; (< index (len data)) ; todo uncomment but consider using the chopped index
                              (unsigned-byte-listp element-size data) ; (true-listp data)
                              )
                  :type-prescription (natp (bv-array-read element-size len index data))))
  (let* ((len (nfix len))
          ;number of index bits needed ; todo: disallow len=0 (no valid indices):
         (numbits (mbe :exec (if (equal 0 len) 0 (ceiling-of-lg len)) ; avoid calling ceiling-of-lg on 0 (guard violation)
                       :logic (ceiling-of-lg len)))
         ;; Chop the index down to the needed number of bits:
         (index (bvchop numbits (ifix index))))
    (if (< index len) ;; always true when LEN is a power of 2
        (bvchop element-size (ifix ; drop if we change the guard on bvchop
                              (nth index data)))
      0)))

(defthm bv-array-read-of-true-list-fix
  (equal (bv-array-read element-size len index (true-list-fix data))
         (bv-array-read element-size len index data))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthmd bv-array-read-opener
  (implies (and (natp index)
                (< index len)
                (natp len))
           (equal (bv-array-read element-size len index data)
                  (bvchop element-size (nth index data))))
  :hints (("Goal" :in-theory (enable bv-array-read ceiling-of-lg))))

(defthm unsigned-byte-p-of-bv-array-read-gen
  (implies (and (<= element-size n)
                (natp n)
                (natp element-size))
           (unsigned-byte-p n (bv-array-read element-size len index data)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm equal-of-bvchop-of-car-and-bv-array-read
  (implies (equal len (len x))
           (equal (equal (bvchop 8 (car x)) (bv-array-read 8 len 0 x))
                  t))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(local
 (defthm bv-array-read-of-bvchop-helper
   (implies (and (<= m n)
                 (natp n)
                 (natp m))
            (equal (bv-array-read size (expt 2 m) (bvchop n index) vals)
                   (bv-array-read size (expt 2 m) index vals)))
   :hints (("Goal" :in-theory (enable bv-array-read ceiling-of-lg)))))

(defthm bv-array-read-of-bvchop
  (implies (and (power-of-2p len)
                (<= (lg len) n)
                (natp n))
           (equal (bv-array-read size len (bvchop n index) vals)
                  (bv-array-read size len index vals)))
  :hints (("Goal" :in-theory (e/d (lg)
                                  (bv-array-read-of-bvchop-helper))
           :use (:instance bv-array-read-of-bvchop-helper (m (+ -1 (integer-length len)))))))

(defthm bv-array-read-of-bvchop-gen
  (implies (and (<= (ceiling-of-lg len) n)
                (natp n))
           (equal (bv-array-read size len (bvchop n index) vals)
                  (bv-array-read size len index vals)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

;or do we want to go to nth?
(defthm bv-array-read-of-take
  (implies (posp len)
           (equal (bv-array-read elem-size len index (take len array))
                  (bv-array-read elem-size len index array)))
  :hints (("Goal" :cases ((posp len))
           :in-theory (enable bv-array-read))))

;kind of gross to mix theories like this?
(defthm bv-array-read-of-cons
  (implies (and (natp len)
                (< 0 index)
                (< index len)
                (natp index))
           (equal (BV-ARRAY-READ element-size len index (cons a b))
                  (BV-ARRAY-READ element-size (+ -1 len) (+ -1 index) b)))
  :hints (("Goal"
           :cases ((equal index (+ -1 len)))
           :in-theory (enable bv-array-read unsigned-byte-p-of-integer-length-gen ceiling-of-lg))))

(defthm bv-array-read-of-cons-base
  (implies (and (natp len)
                (< 0 len) ;new!
                )
           (equal (BV-ARRAY-READ element-size len 0 (cons a b))
                  (bvchop element-size a)))
  :hints (("Goal" :in-theory (enable BVCHOP-WHEN-I-IS-NOT-AN-INTEGER bv-array-read))))

(defthm bv-array-read-of-cons-both
  (implies (and (syntaxp (not (and (quotep a)  ;prevent application to a constant array
                                   (quotep b))))
                (natp len)
                ;(< 0 index)
                (< index len)
                (natp index))
           (equal (bv-array-read element-size len index (cons a b))
                  (if (equal 0 index)
                      (bvchop element-size a)
                    (bv-array-read element-size (+ -1 len) (+ -1 index) b)))))

;; Reading from an array of length 1 always gives the 0th element (and is in
;; fact independent from the index).
;drop this one?
;; (defthmd bv-array-read-of-1-arg2
;;   (equal (bv-array-read element-size 1 index data)
;;          (bvchop element-size (nth 0 data)))
;;   :hints (("Goal" :in-theory (enable bv-array-read))))

;; unusual case: when the array has size 1, the only valid index is 0 (because
;; the index gets chopped down to 0 bits).  Thus, the index is irrelevant.
;todo: maybe enable
(defthmd bv-array-read-of-1-arg2-better
  (implies (< 0 index) ;prevents loops (could also do a syntactic check against '0 but not for axe?)
           (equal (bv-array-read element-size 1 index data)
                  (bv-array-read element-size 1 0 data)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-of-nil
  (equal (bv-array-read width len index nil)
         0)
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-of-0-arg2
  (equal (bv-array-read size 0 index data)
         0)
  :hints (("Goal" :in-theory (enable bv-array-read))))

;; If the index fits in ISIZE bits, we only need 2^ISIZE elements.
(defthmd bv-array-read-shorten-core
  (implies (and (unsigned-byte-p isize index)
                (< (expt 2 isize) len)
                (equal len (len data)))
           (equal (bv-array-read element-size len index data)
                  (bv-array-read element-size (expt 2 isize) index (take (expt 2 isize) data))))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-when-equal-of-take-and-constant
  (implies (and (equal k (take m x))
                (syntaxp (and (quotep k)
                              (not (quotep x))))
                (< n m)
                (< n len)
                (natp len)
                (natp n)
                (natp m))
           (equal (bv-array-read size len n x)
                  (bv-array-read size len n k)))
  :hints (("Goal" :in-theory (enable bv-array-read-opener))))

(defthm bv-array-read-of-0-arg1
  (equal (bv-array-read 0 len index data)
         0)
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm BV-ARRAY-READ-when-width-negative
  (implies (< width 0)
           (equal (BV-ARRAY-READ width len INDEX data)
                  0))
  :hints (("Goal" :in-theory (enable BV-ARRAY-READ))))

;; I'm going to try disabling this, now that we are not trimming array reads...
;hope the nfixes are okay - could make a function min-nfix..
(defthmd bvchop-of-bv-array-read
  (equal (bvchop n (bv-array-read element-size len index data))
         (bv-array-read (min (nfix n) (ifix element-size)) len index data))
  :hints (("Goal"
;           :cases ((natp n))
           :in-theory (enable bv-array-read natp))))

(defthm bvchop-of-bv-array-read-same
  (equal (bvchop element-size (bv-array-read element-size len index data))
         (bv-array-read element-size len index data))
  :hints (("Goal" :in-theory (enable bv-array-read natp))))

;gross because it mixes theories?
;fixme could make an append operator with length params for two arrays..
;does this depend on weird behavior of bv-array-read that may change?
(defthm bv-array-read-of-append
  (implies (and; (equal len (+ (len x) (len y))) ;gen?
                (< index len)
                (natp len)
                (natp index))
           (equal (bv-array-read width len index (binary-append x y))
                  (if (< index (len x))
                      (bv-array-read width (len x) index x)
                    (bv-array-read width
                                   (- len (len x)) ;(len y)
                                   (- index (len x)) y))))
  :hints (("Goal"
           :cases ((equal 0 (len y)))
           :in-theory (enable bv-array-read ;-opener
                              natp))))

;use bv-array-read-of-append?
(defthm bv-array-read-of-append-of-cons
  (implies (and (equal (len x) index)
                (< index len)
                (natp len))
           (equal (bv-array-read width len index (binary-append x (cons a b)))
                  (bvchop width a)))
  :hints (("Goal" :in-theory (enable bv-array-read ceiling-of-lg))))

;rename and gen
(defthm equal-of-bvchop-and-bv-array-read
  (implies (and (natp n)
                (< n 16)
                )
           (equal (equal (bvchop 8 (nth n data)) (bv-array-read 8 16 n data))
                  t))
  :hints (("Goal" :in-theory (enable bv-array-read bvchop-when-i-is-not-an-integer))))

;rename and gen
(defthm equal-of-bvchop-and-bv-array-read-gen
  (implies (and (equal m n)
                (natp m)
                (< n 16)
                )
           (equal (equal (bvchop 8 (nth n data))
                         (bv-array-read 8 16 m data))
                  t))
  :hints (("Goal" :use equal-of-bvchop-and-bv-array-read)))

(defthm bv-array-read-of-+-of-expt-of-ceiling-of-lg
  (implies (and (natp len)
                (natp index))
           (equal (bv-array-read element-width len (+ index (expt 2 (ceiling-of-lg len))) data)
                  (bv-array-read element-width len index data)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm equal-of-nth-and-bv-array-read-better
  (implies (and (equal len (len x)) ;weaken
                (unsigned-byte-p size (nth n x))
                (natp n)
                (< n len))
           (equal (equal (nth n x) (bv-array-read size len n x))
                  t))
  :hints (("Goal" :in-theory (enable bv-array-read-opener))))

(defthm equal-of-nth-and-bv-array-read-alt-better
  (implies (and (equal len (len x)) ;weaken
                (unsigned-byte-p size (nth n x))
                (natp n)
                (< n len))
           (equal (equal (bv-array-read size len n x) (nth n x))
                  t))
  :hints (("Goal" :use equal-of-nth-and-bv-array-read-better
           :in-theory (disable equal-of-nth-and-bv-array-read-better))))

(defthm bv-array-read-when-not-integerp-arg1-cheap
  (implies (not (integerp element-size))
           (equal (bv-array-read element-size len index data)
                  0))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-when-arg3-not-integer
  (implies (not (integerp arg3))
           (equal (bv-array-read arg1 arg2 arg3 arg4)
                  (bv-array-read arg1 arg2 0 arg4)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

;; When the index is < k, we discard all but the first k array elements,
;; because later elements cannot be accessed.
(defthmd bv-array-read-shorten-when-<
  (implies (and (syntaxp (quotep data))
                (< index k) ; k is a free var
                (syntaxp (and (quotep k)
                              (quotep len)))
                (< k len) ; avoid loops
                (natp index)
                (natp k)
                (natp len))
           (equal (bv-array-read element-size len index data)
                  (bv-array-read element-size k index (take k data))))
  :hints (("Goal" :in-theory (enable bv-array-read))))

;; When the index is <= k, we discard all but the first k+1 array elements,
;; because later elements cannot be accessed.
(defthmd bv-array-read-shorten-when-<=
  (implies (and (syntaxp (quotep data))
                (<= index k) ; k is a free var
                (syntaxp (and (quotep k)
                              (quotep len)))
                (< (+ 1 k) len) ; avoids loops
                (natp index)
                (natp k)
                (natp len))
           (equal (bv-array-read element-size len index data)
                  (bv-array-read element-size (+ 1 k) index (take (+ 1 k) data))))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-of-expt2-of-+-of-ceiling-of-lg
  (implies (integerp i)
           (equal (bv-array-read element-size array-len (+ i (expt 2 (ceiling-of-lg array-len))) array)
                  (bv-array-read element-size array-len i array)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-of-expt2-of-ceiling-of-lg
  (equal (bv-array-read element-size array-len (expt 2 (ceiling-of-lg array-len)) array)
         (bv-array-read element-size array-len 0 array))
  :hints (("Goal" :use (:instance bv-array-read-of-expt2-of-+-of-ceiling-of-lg (i 0))
                  :in-theory (disable bv-array-read-of-expt2-of-+-of-ceiling-of-lg))))

(defthm bv-array-read-of-+-of-bvchop-bigger
  (implies (and (<= (ceiling-of-lg len) size)
                (natp len)
                (integerp i)
                (integerp j)
                (natp size))
           (equal (bv-array-read element-size len (+ i (bvchop size j)) data)
                  (bv-array-read element-size len (+ i j) data)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-of-bvchop-bigger
  (implies (and (<= (ceiling-of-lg len) size)
                (natp len)
                (integerp i)
                (natp size))
           (equal (bv-array-read element-size len (bvchop size i) data)
                  (bv-array-read element-size len i data)))
  :hints (("Goal" :in-theory (enable bv-array-read))))

(defthm bv-array-read-of-+-len-when-power-of-2p
  (implies (and (power-of-2p len)
                (natp len)
                (integerp i))
           (equal (bv-array-read element-size len (+ i len) data)
                  (bv-array-read element-size len i data)))
  :hints (("Goal" :in-theory (enable bv-array-read bvchop-of-sum-cases))))

(defthm bv-array-read-of---len-when-power-of-2p
  (implies (and (power-of-2p len)
                (natp len)
                (integerp i))
           (equal (bv-array-read element-size len (- i len) data)
                  (bv-array-read element-size len i data)))
  :hints (("Goal" :in-theory (enable bv-array-read bvchop-of-sum-cases))))

(defthmd bv-array-read-out-of-bounds
  (implies (bvlt (ceiling-of-lg len) (+ -1 len) index) ; can only happen if len is not a power of 2
           (equal (bv-array-read size len index data)
                  0))
  :hints (("Goal" :in-theory (enable bv-array-read bvlt))))

;; the bv-array-read can't equal a constant that is not among the values in the array
(defthm not-equal-of-constant-and-bv-array-read
  (implies (and (syntaxp (and (quotep k)
                              (quotep data)))
                (not (member-equal k data))
                (unsigned-byte-listp size data)
                (equal (len data) len)
                ;; avoid odd case with non-power-of-2 length (an out of bounds
                ;; read can give 0):
                (or (not (equal k 0))
                    (power-of-2p len) ; no out-of-bounds reads possible
                    (bvlt (ceiling-of-lg len) index len)))
           (not (equal k (bv-array-read size len index data))))
  :hints (("Goal" :in-theory (enable bv-array-read bvlt))))
