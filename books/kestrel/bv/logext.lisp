; A book about the sign-extending operation logext
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

(include-book "logext-def")
(include-book "getbit-def")
(local (include-book "logapp"))
(local (include-book "logbitp"))
(local (include-book "unsigned-byte-p"))
(local (include-book "getbit-rules"))
(local (include-book "slice"))
(local (include-book "kestrel/utilities/equal-of-booleans" :dir :system))
(local (include-book "kestrel/arithmetic-light/expt" :dir :system))
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))
(local (include-book "kestrel/arithmetic-light/times" :dir :system))
(local (include-book "kestrel/arithmetic-light/times-and-divide" :dir :system))
(local (include-book "kestrel/arithmetic-light/divide" :dir :system))
(local (include-book "kestrel/arithmetic-light/expt2" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod-and-expt" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/evenp" :dir :system))
(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))
(local (include-book "kestrel/arithmetic-light/truncate" :dir :system))
(local (include-book "bvcat")) ;for BVCHOP-OF-LOGAPP-BIGGER

(in-theory (disable logext))

;; only needed for axe?
(defthmd integerp-of-logext
  (integerp (logext size x)))

(defthm logext-when-i-is-not-an-integer
  (implies (not (integerp i))
           (equal (logext size i)
                  0))
  :hints (("Goal" :in-theory (enable logext logbitp))))

(defthm logext-when-size-not-posp
  (implies (not (posp size))
           (equal (logext size x)
                  (logext 1 x)))
  :hints (("Goal" :in-theory (enable logext getbit slice))))

(defthm logext-of-bvchop-same
  (equal (logext size (bvchop size x))
         (if (posp size)
             (logext size x)
           0))
  :hints (("Goal" :cases ((posp size))
           :in-theory (enable logext))))

;; (thm
;;  (IMPLIES (AND (INTEGERP X)
;;                (INTEGERP Y)
;;                (INTEGERP z)
;;                (INTEGERP w)
;;                )
;;           (EQUAL (LOGAPP 31 (* X (LOGAPP 31 Y z)) w)
;;                  (LOGAPP 31 (* X Y) w)))
;;  :hints (("Goal" :in-theory (enable logapp bvchop))))

;; (thm
;;  (implies (and (integerp x)
;;                (integerp y))
;;           (equal (logapp 31 (* x (logapp 31 y -1)) -1)
;;                  (logapp 31 (* x y) -1)))
;;  :hints (("Goal" :in-theory (enable logapp))))

;; (thm
;;  (implies (and (integerp x)
;;                (integerp y))
;;           (equal (LOGBITP 31 (* X (BVCHOP 31 Y)))
;;                  (LOGBITP 31 (* X Y))))
;;  :hints (("Goal" :do-not '(generalize eliminate-destructors)
;;           :in-theory (e/d (logbitp bvchop) (evenp)))))

;; (defthm logbitp-of-31-of-*-of-bvchop
;;   (IMPLIES (AND (EVENP X)
;;                 (INTEGERP X)
;;                 (INTEGERP Y)
;;                 (NOT (LOGBITP 31 Y))
;;                 (NOT (LOGBITP 31 (* X Y))))
;;            (equal (LOGBITP 31 (* X (BVCHOP 31 Y)))
;;                   (LOGBITP 31 (* X Y))))
;;   :hints (("Goal" :do-not '(generalize eliminate-destructors)
;;            :cases ((evenp x))
;;            :in-theory (e/d (LOGEXT
;;                             logapp logbitp
;;                             BVCHOP
;;                             mod
;;                             evenp
;;                             oddp
;;                             INTEGERP-OF-*-OF-/-BECOMES-EQUAL-OF-0-AND-MOD
;;                             )
;;                            (LOGBITP-TO-GETBIT-EQUAL-1
;;                             EQUAL-OF-*-2-OF-FLOOR-OF-2-SAME)))))

(defthm bvchop-of-*-of-logapp
  (implies (and (<= size size2)
                (integerp x)
                (integerp y)
                (integerp z)
                (natp size)
                (natp size2))
           (equal (bvchop size (* x (logapp size2 y z)))
                  (bvchop size (* x y))))
  :hints (("Goal" :in-theory (enable logapp))))

(defthmd widen-logapp-when-top-bit-1
  (IMPLIES (AND (EQUAL 1 (GETBIT (+ -1 SIZE) X))
                (INTEGERP X)
                (INTEGERP SIZE)
                (< 0 SIZE)
                )
           (equal (LOGAPP (+ -1 SIZE) X -1)
                  (LOGAPP SIZE X -1))))

(defthmd widen-bvchop-when-top-bit-0
  (IMPLIES (AND (EQUAL 0 (GETBIT (+ -1 SIZE) X))
                (INTEGERP X)
                (posp SIZE))
           (equal (bvchop (+ -1 SIZE) X)
                  (bvchop SIZE X))))

(theory-invariant (incompatible (:rewrite widen-bvchop-when-top-bit-0)
                                (:rewrite bvchop-when-top-bit-not-1-fake-free)))

(defthm getbit-of-*-of-logapp
  (implies (and (< size size2)
                (integerp x)
                (integerp y)
                (integerp z)
                (natp size)
                (natp size2))
           (equal (getbit size (* x (logapp size2 y z)))
                  (getbit size (* x y))))
  :hints (("Goal" :in-theory (enable logapp getbit slice-alt-def))))

(defthm getbit-of-*-of-bvchop
  (implies (and (< size size2)
                (integerp x)
                (integerp y)
                (natp size)
                (natp size2))
           (equal (getbit size (* x (bvchop size2 y)))
                  (getbit size (* x y))))
  :hints (("Goal" :in-theory (enable getbit slice-alt-def))))

(defthm logext-of-*-of-logext-arg1
  (implies (and (integerp x)
                (integerp y)
                (posp size))
           (equal (logext size (* (logext size x) y))
                  (logext size (* x y))))
  :hints (("Goal" :in-theory (e/d (logext
                                   widen-logapp-when-top-bit-1
                                   widen-bvchop-when-top-bit-0)
                                  (bvchop-when-top-bit-not-1-fake-free)))))

(defthm logext-of-*-of-logext-arg2
  (implies (and (integerp x)
                (integerp y)
                (posp size))
           (equal (logext size (* x (logext size y)))
                  (logext size (* x y))))
  :hints (("Goal" :in-theory (e/d (logext
                                   widen-logapp-when-top-bit-1
                                   widen-bvchop-when-top-bit-0)
                                  (bvchop-when-top-bit-not-1-fake-free)))))



;fixme gen
(defthm logapp-lemma
  (IMPLIES (AND (<= M N)
                (<= 0 M)
                (INTEGERP M)
                (INTEGERP N)
                (LOGBITP (+ -1 N) X)
                (LOGBITP (+ -1 M) X))
           (EQUAL (LOGAPP (+ -1 M)
                          (LOGAPP (+ -1 N) X -1)
                          -1)
                  (LOGAPP (+ -1 M) X -1)))
  :hints (("Goal" :do-not '(generalize eliminate-destructors)
           :in-theory (e/d (logapp bvchop) (MOD-EXPT-SPLIT)))))

(defthm oddp-of-bvchop
  (equal (ODDP (BVCHOP n X))
         (if (not (posp n))
             nil
           (ODDP (ifix X))))
  :hints (("Goal" :in-theory (enable bvchop ODDP EVENP-BECOMES-EQUAL-OF-0-AND-MOD))))

(defthm logext-of-logext
  (implies (and (<= m n)
                (< 0 m) ;gen
                (integerp m)
                (integerp n))
           (equal (logext m (logext n x))
                  (logext m x)))
  :hints (("Goal" :in-theory (enable logext getbit slice))))

(defthm logext-of-0
  (equal (logext size 0)
         0)
  :hints (("Goal" :in-theory (enable logext))))

;should (logext 0 0) be 0 or -1?

(defthm logext-does-nothing-rewrite
  (implies (posp size)
           (equal (equal x (logext size x))
                  (signed-byte-p size x)))
  :hints (("Goal" :in-theory (e/d (logext logbitp logtail unsigned-byte-p) (LOGBITP-TO-GETBIT-EQUAL-1)))))

;; See also logext-identity
(defthm logext-when-signed-byte-p
  (implies (signed-byte-p size x)
           (equal (logext size x)
                  x))
  :hints (("Goal" :in-theory (e/d (logext logbitp logtail unsigned-byte-p) (LOGBITP-TO-GETBIT-EQUAL-1)))))

;hope the new hyps are okay
(defthm bvchop-of-logext
  (implies (and (<= final-size ext-size)
                (integerp ext-size))
           (equal (bvchop final-size (logext ext-size i))
                  (bvchop final-size i)))
  :hints (("Goal" :cases (;messy
                          (not (integerp final-size))
                          (< final-size 0)
;                          (< EXT-SIZE (+ 1 FINAL-SIZE))
                          (equal 0 ext-size)
                          )
           :use (:instance BVCHOP-OF-LOGAPP-BIGGER
                           (X -1)
                 (Y I)
                 (N2 (+ -1 EXT-SIZE))
                 (N FINAL-SIZE))
           :do-not '(generalize eliminate-destructors)
           :in-theory (e/d (;BVCHOP-OF-LOGTAIL
                            LOGTAIL-OF-BVCHOP
                            logext ;bvchop logapp
                                   getbit
                                   slice
                                   ) (BVCHOP-OF-LOGAPP-BIGGER
                                   MOD-EXPT-SPLIT ;bad?
                                   )))))

; no hyps
(defthm bvchop-of-logext-same
  (equal (bvchop size (logext size x))
         (bvchop size x))
  :hints (("Goal" :cases ((integerp size)))))

(defthm logext-of-bvchop-smaller
  (implies (and (<= size n)
                (integerp n)
                (posp size))
           (equal (logext size (bvchop n x))
                  (logext size x)))
  :hints (("Goal" :cases ((integerp x))
           :in-theory (enable logext))))

(defthm signed-byte-p-of-logext
  (implies (and (>= size1 size)
                (integerp size1)
                (posp size))
           (signed-byte-p size1 (logext size i)))
  :hints (("Goal" :in-theory (enable logext
                                     logapp ; todo
                                     ))))

;; Splits based on the high bit
(defthmd logext-cases
  (implies (posp size)
           (equal (logext size x)
                  (if (equal 1 (getbit (+ -1 size) x))
                      (+ (bvchop (+ -1 size) x)
                         (- (expt 2 (+ -1 size))))
                    (bvchop (+ -1 size) x))))
  :hints (("Goal" :in-theory (enable logext))))



;todo: prove without opening up so much stuff
(defthm equal-of-0-and-logext
  (implies (posp n)
           (equal (equal 0 (logext n x))
                  (equal 0 (bvchop n x))))
  :hints (("Goal" :in-theory (enable logext bvchop getbit slice logtail
                                     expt-of-+
                                     ;; mod-=-0
                                     equal-of-0-and-mod
                                     floor-when-integerp-of-quotient))))

(defthm logext-of-expt-same
  (implies (posp size)
           (equal (logext size (expt 2 size))
                  0))
  :hints (("Goal" :cases ((posp size)))))

(defthm logext-of-+-of-1-and-expt-same
  (implies (integerp size)
           (equal (logext size (+ -1 (expt 2 size)))
                  (if (equal (nfix size) 0)
                      0
                    -1)))
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-of-+-of-expt-same
  (implies (and (posp size)
                (integerp x))
           (equal (logext size (+ x (expt 2 size)))
                  (logext size x)))
  :hints (("Goal" :use ((:instance logext-of-bvchop-same
                                   (x (+ x (expt 2 size))))
                        (:instance logext-of-bvchop-same
                                   (x x)))
           :in-theory (disable logext-of-bvchop-same expt
                               logext-of-bvchop-smaller))))

(defthm logext-of-+-of-expt-arg2
  (implies (and (<= size size2)
                ;(integerp x)
                (posp size)
                (integerp size2))
           (equal (logext size (+ x (expt 2 size2)))
                  (logext size x)))
  :hints (("Goal" :cases ((not (acl2-numberp x))
                          (integerp x))
           :in-theory (enable logext))))

(defthm logext-of-+-of-expt-arg1
  (implies (and (<= size size2)
                ;(integerp x)
                (posp size)
                (integerp size2))
           (equal (logext size (+ (expt 2 size2) x))
                  (logext size x))))

(defthm logext-of-minint
  (implies (posp size)
           (equal (logext size (expt 2 (+ -1 size)))
                  (- (expt 2 (+ -1 size)))))
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-of-minus1
  (equal (logext size -1)
         -1)
  :hints (("Goal" :cases ((posp size)
                          (equal 0 size)))))

(defthm equal-of-logext-of-1-and-minus1
  (equal (equal (logext 1 x) -1)
         (equal 1 (getbit 0 x)))
  :hints (("Goal" :in-theory (enable logext))))

(defthm equal-of-logext-of-1-and-0
  (equal (equal (logext 1 x) 0)
         (equal 0 (getbit 0 x)))
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-of-1-arg2
  (implies (posp size)
           (equal (logext size 1)
                  (if (equal 1 size)
                      -1
                    1))))

(defthm logext-of-logext-same
  (equal (logext size (logext size i))
         (logext size i))
  :hints (("Goal" :cases ((posp size)))))

;; (defthm <-of-logext-linear-upper
;;   (implies (posp size)
;;            (< (logext size x) (expt 2 (+ -1 size))))
;;   :rule-classes :linear)

(defthm <=-of-logext-linear-upper
  (implies (posp size)
           (<= (logext size x) (+ -1 (expt 2 (+ -1 size)))))
  :rule-classes :linear
  :hints (("Goal" :in-theory (enable logext))))

(defthm <-of-logext-linear-lower
  (implies (posp size)
           (<= (- (expt 2 (+ -1 size))) (logext size x)))
  :rule-classes :linear
  :hints (("Goal" :in-theory (enable logext
                                     logapp ; todo
                                     ))))

(defthm <-of-logext-same-linear
  (implies (and (natp x)
                (posp size))
           (<= (logext size x) x))
  :rule-classes :linear
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-when-top-bit-0
  (implies (and (equal (getbit (+ -1 n) x) 0)
                (posp n))
           (equal (logext n x)
                  (bvchop (+ -1 n) x)))
  :hints (("Goal" :use ((:instance logext-when-signed-byte-p (size n) (x (bvchop n x))))
           :in-theory (e/d (logext)
                           (logext-when-signed-byte-p
                            logext-does-nothing-rewrite)))))

;could loop?
(defthmd logext-when-positive-gen
  (implies (<= 0 (logext size x))
           (equal (logext size x)
                  (bvchop (+ -1 size) x)))
  :hints (("Goal" :in-theory (enable logext logapp))))

(defthmd logext-when-negative
  (implies (and (< (logext size x) 0)
                (posp size))
           (equal (logext size x)
                  (+ (bvchop (+ -1 size) x)
                     (- (expt 2 (+ -1 size))))))
  :hints (("Goal" :in-theory (enable logext logapp))))

(defthmd logext-when-negative-2
  (implies (and (equal 1 (getbit (+ -1 size) x))
                (posp size))
           (equal (logext size x)
                  (+ (bvchop (+ -1 size) x)
                     (- (expt 2 (+ -1 size))))))
  :hints (("Goal" :in-theory (e/d (logext logapp bvchop)
                                  (logapp-equal-rewrite)))))

(defthm logext-negative
  (implies (and (integerp x)
                (< 0 n)
                (natp n))
           (equal (< (logext n x) 0)
                  (equal 1 (getbit (+ -1 n) x))))
  :hints (("Goal" :in-theory (enable logext))))

(defthmd logext-bound-when-unsigned-byte-p
  (implies (and (syntaxp (quotep k))
                ;; (< 0 k)
                (natp k)
                (<= k (expt 2 (+ -1 n)))
                (< x k)
                (unsigned-byte-p n x)
                ;; (< 0 n)
                )
           (< (logext n x) k))
  :hints (("Goal" :cases ((equal n 0))
           :in-theory (enable ;logext
                              ))))

;for axe
(defthmd logext-not-nil1
  (not (equal (logext n x) nil)))

;for axe
(defthm logext-not-nil2
  (not (equal nil (logext n x))))

;; A bit odd
(defthm logext-of-0-arg1
  (equal (logext 0 x)
         (if (equal (getbit 0 x) 1)
             -1
           0))
  :hints (("Goal" :in-theory (enable logext))))

;todo better than logext-negative above
(defthmd <-of-logext-and-0
  (implies (posp size)
           (equal (< (logext size k) 0)
                  (equal 1 (getbit (+ -1 size) k))))
  :hints (("Goal" :in-theory (enable logext))))

(defthmd <-of-0-and-logext-alt
  (implies (posp size)
           (equal (< 0 (logext size x))
                  (and (equal 0 (getbit (+ -1 size) x))
                       (not (equal 0 (bvchop (+ -1 size) x))))))
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-of-maxint
  (implies (posp size)
           (equal (logext size (+ -1 (expt 2 (+ -1 size))))
                  (+ -1 (expt 2 (+ -1 size))))))

(defthmd equal-of-logext-and-logext
  (equal (equal (logext size x) (logext size y))
         (if (posp size)
             (equal (bvchop size x) (bvchop size y))
           (equal (bvchop 1 x) (bvchop 1 y))))
  :hints (("Goal" :use ((:instance bvchop-of-logext-same (size (if (posp size) size 1)) (x x))
                        (:instance bvchop-of-logext-same (size (if (posp size) size 1)) (x y))
                        (:instance logext-of-bvchop-same (size (if (posp size) size 1)) (x x))
                        (:instance logext-of-bvchop-same (size (if (posp size) size 1)) (x y)))
           :in-theory (disable bvchop-of-logext-same
                               logext-of-bvchop-same
                               logext-of-bvchop-smaller
                               bvchop-of-logext))))

(defthm logext-of-+-of-logext-arg1-same
  (implies (and (integerp x)
                (integerp y))
           (equal (logext size (+ (logext size x) y))
                  (logext size (+ x y))))
  :hints (("Goal" :in-theory (enable equal-of-logext-and-logext))))

(defthm logext-of-+-of-logext-arg2-same
  (implies (and (integerp x)
                (integerp y))
           (equal (logext size (+ x (logext size y)))
                  (logext size (+ x y))))
  :hints (("Goal" :in-theory (enable equal-of-logext-and-logext))))

(defthm logext-of-+-of-logext-arg2
  (implies (and (<= smallsize bigsize)
                (integerp smallsize)
                (integerp bigsize)
                (< 0 smallsize)
                (force (integerp x))
                (force (integerp y)))
           (equal (logext smallsize (+ x (logext bigsize y)))
                  (logext smallsize (+ x y))))
  :hints (("Goal" :in-theory (enable equal-of-logext-and-logext))))

(defthm logext-of-+-of-logext-arg1
  (implies (and (<= smallsize bigsize)
                (integerp smallsize)
                (integerp bigsize)
                (< 0 smallsize)
                (force (integerp x))
                (force (integerp y)))
           (equal (logext smallsize (+ (logext bigsize y) x))
                  (logext smallsize (+ x y)))))

;; Normalizes the constant
(defthm logext-of-+-of-constant
  (implies (and (syntaxp (quotep k))
                (not (signed-byte-p size k))
                (integerp k)
                (integerp x)
                (posp size))
           (equal (logext size (+ k x))
                  (logext size (+ (logext size k) x)))))

(defthm logext-of---of-bvchop
  (implies (and (integerp x)
                (posp size))
           (equal (logext size (- (bvchop size x)))
                  (logext size (- x))))
  :hints (("Goal" :in-theory (enable logext-cases))))

;used to allow n=1 but untrue for that case?
;rename
(defthm logext-shift
  (implies (and (integerp x)
                (natp n)
                (< 1 n))
           (equal (logext n (* 2 x))
                  (* 2 (logext (+ -1 n) x))))
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-of-expt-of-one-less
  (implies (posp size)
           (equal (logext size (expt 2 (+ -1 size)))
                  (- (expt 2 (+ -1 size)))))
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-of-*-of-expt-arg1
  (implies (and (integerp x)
                (integerp size)
                (posp i)
                (< i size))
           (equal (logext size (* (expt 2 i) x))
                  (* (expt 2 i) (logext (- size i) x))))
  :hints (("Goal" :in-theory (enable logext))))

(defthm logext-when-low-bits-known
  (implies (and (equal (bvchop 31 x) free)
                (syntaxp (quotep free)))
           (equal (logext 32 x)
                  (if (equal 0 (getbit 31 x))
                      free
                    (+ (- (expt 2 31))
                       free))))
  :hints (("Goal" :in-theory (enable logext logapp))))

(defthm logext-negative-linear-cheap
  (implies (equal (getbit 31 x) 1)
           (< (logext 32 x) 0))
  :rule-classes ((:linear :backchain-limit-lst (0)))
  :hints (("Goal" :in-theory (enable logext))))

(defthmd apply-logext-32-to-both-sides
  (implies (and (equal x y)
                (equal a (logext 32 x))
                (equal b (logext 32 y)))
           (equal (equal a b)
                  t)))

(defthmd apply-logext-32-to-both-sides-alt
  (implies (and (equal y x)
                (equal b (logext 32 x))
                (equal a (logext 32 y)))
           (equal (equal a b)
                  t)))

;yikes, don't we want to go the other way?
(defthmd bvchop-of-sbp-equal-constant
  (implies (and (syntaxp (quotep k))
                (signed-byte-p 32 x) ;backchain limit?
                )
           (equal (equal k (bvchop 32 x))
                  (and (unsigned-byte-p 32 k)
                       (equal (logext 32 k) x))))
  :hints (("Goal" :in-theory (enable apply-logext-32-to-both-sides-alt apply-logext-32-to-both-sides))))

;gen
(defthm bvchop-times-logext-32
  (implies (and (integerp x)
                (integerp y))
           (equal (bvchop 32 (* x (logext 32 y)))
                  (bvchop 32 (* x y))))
  :hints (("Goal" :in-theory (disable bvchop-of-*-of-bvchop)
           :use ((:instance bvchop-of-*-of-bvchop (size 32) (x (logext 32 y)) (y x))
                 (:instance bvchop-of-*-of-bvchop (size 32) (x y) (y x))))))

(defthm bvchop-of---of-logext-same
  (implies (and (integerp x)
                (posp size))
           (equal (bvchop size (- (logext size x)))
                  (bvchop size (- x)))))

(defthm logext-of---of-logext
  (implies (and (integerp x)
                (posp size))
           (equal (logext size (- (logext size x)))
                  (logext size (- x))))
  :hints (("Goal" :use ((:instance logext-of-bvchop-same (x (- x)))
                        (:instance logext-of-bvchop-same (x (- (logext size x)))))
           :in-theory (disable logext-of-bvchop-same
                               logext-of-bvchop-smaller
                               logext-when-signed-byte-p
                               ;; logext-identity
                               bvchop-of-minus))))

(defthm logext-of-+-of---of-logext-arg2
  (implies (and (integerp x)
                (integerp y)
                (posp size))
           (equal (logext size (+ x (- (logext size y))))
                  (logext size (+ x (- y)))))
  :hints (("Goal" :in-theory (enable equal-of-logext-and-logext))))

(defthm logext-of-minus
  (implies (and (integerp x)
                (posp size)
                )
           (equal (logext size (- x))
                  (if (and (equal 0 (bvchop (+ -1 size) x))
                           (equal 1 (getbit (+ -1 size) x)))
                      (+ (- (expt 2 size)) (- (logext size x)))
                    (- (logext size x)))))
  :hints (("Goal" :in-theory (e/d (logext logapp getbit slice logtail-of-bvchop bvchop-32-split-hack)
                                  (;anti-slice
                                   bvchop-of-logtail)))))

(defthm bvchop-subst-constant-from-logext
  (implies (and (syntaxp (not (quotep x)))
                (equal (logext free x) k)
                (syntaxp (quotep k))
                (<= size free)
                (posp size)
                (integerp free)
                )
           (equal (bvchop size x)
                  (bvchop size k)))
  :hints (("Goal"
           :cases ((equal size (+ -1 free))
                   (< size (+ -1 free)))
           :in-theory (e/d (logext logtail-of-bvchop)
                           (slice bvchop-of-logtail)))))

(defthm getbit-of-logext
  (implies (and (< n size)
                (integerp size)
                (< 0 size)
                (natp n))
           (equal (getbit n (logext size x))
                  (getbit n x)))
  :hints (("Goal" :cases ((integerp x))
           :in-theory (e/d (getbit slice BVCHOP-OF-LOGTAIL)
                           (;LOGTAIL-BVCHOP
                            ;;BVCHOP-OF-LOGTAIL
                            )))))

(defthmd logext-both-sides
  (implies (equal x y)
           (equal (logext size x) (logext size y))))

(defthmd equal-of-logext
  (implies (posp n)
           (equal (equal x (logext n y))
                  (and (equal (bvchop n x)
                              (bvchop n y))
                       (signed-byte-p n x))))
  :hints (("Goal"
           :use (:instance logext-both-sides
                           (x (bvchop n x))
                           (y (bvchop n y)) (size n))
           :in-theory (disable signed-byte-p))))

(defthm equal-of-logext-and-constant
  (implies (and (syntaxp (and (quotep k)
                              (quotep n)
                              (not (quotep x)) ; prevent loops
                              ))
                (posp n))
           (equal (equal k (logext n x))
                  (and (equal (bvchop n k) ; gets computed
                              (bvchop n x))
                       (signed-byte-p n k) ; gets computed
                       )))
  :hints (("Goal" :use (:instance equal-of-logext (x k) (y x))
                  :in-theory (disable equal-of-logext))))


;todo gen
(defthm signed-byte-p-of-one-less-of-logext
  (implies (posp size)
           (equal (signed-byte-p size (+ -1 (logext size x)))
                  (not (equal (expt 2 (+ -1 size)) (bvchop size x)))))
  :hints (("Goal"
           :use (:instance split-bv-top-add (size size) (x (bvchop size x)))
           :in-theory (enable logext-cases signed-byte-p))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Can help if our limit-expt scheme, to avoid huge calls of expt, is in use
;; and prevents a :linear rule from firing.
(defthm <-of-logext-true
  (implies (<= (expt 2 (+ -1 size)) k)
           (< (logext size x) k))
  :hints (("Goal" :in-theory (enable logext logapp))))

;; Can help if our limit-expt scheme, to avoid huge calls of expt, is in use
;; and prevents a :linear rule from firing.
(defthm <-of-logext-false
  (implies (and (<= k (- (expt 2 (+ -1 size))))
                (posp size))
           (not (< (logext size x) k)))
  :hints (("Goal" :in-theory (enable logext logapp))))

(defthm bvchop-of-sum-of-logext
  (implies (and (<= size size2)
                (natp size)
                (natp size2)
                (integerp x)
                (integerp y))
           (equal (bvchop size (+ x (logext size2 y)))
                  (bvchop size (+ x y)))))

(defthm bvchop-of-sum-of-logext-alt
  (implies (and (<= size size2)
                (natp size)
                (natp size2)
                (integerp x)
                (integerp y))
           (equal (bvchop size (+ (logext size2 y) x))
                  (bvchop size (+ x y)))))

;rename
(defthm slice-of-logext
  (implies (and (< highbit n)
                (posp n)
                (natp lowbit)
                (integerp highbit))
           (equal (slice highbit lowbit (logext n x))
                  (slice highbit lowbit x)))
  :hints (("Goal" :expand (slice highbit lowbit x)
           :cases ((and (integerp x) (<= lowbit highbit))
                   (and (integerp x) (> lowbit highbit)))
           :in-theory (enable slice getbit logtail-of-bvchop logext))))

(defthm logext-of-truncate
  (implies (and (signed-byte-p size i)
                (posp size)
                (integerp j))
           (equal (logext size (truncate i j))
                  (if (and (equal (- (expt 2 (+ -1 size)))
                                  i)
                           (equal -1 j))
                      (- (expt 2 (+ -1 size)))
                    (truncate i j)))))

(defthm logext-of-fix
  (equal (logext size (fix x))
         (logext size x)))

;bozo gen!
(defthm logext-equal-0-rewrite-32
  (equal (equal 0 (logext 32 x))
         (equal 0 (bvchop 32 x))))

;gen
(defthm logext-when-equal-of-getbit
  (implies (and (equal 0 (getbit 31 x))
                (integerp x))
           (equal (logext 32 x)
                  (bvchop 31 x))))

;gen
(defthm <-of-0-and-logext-2
  (equal (< 0 (logext 32 x))
         (and (equal (getbit 31 x) 0)
              (not (equal 0 (bvchop 32 x)))))
  :hints (("Goal" :in-theory (enable logext))))

;gen?
;use polarities?
(defthm logext-min-value
  (equal (< -2147483648 (logext 32 x))
         (not (equal -2147483648 (logext 32 x))))
  :hints (("Goal" :in-theory (disable equal-of-logext-and-constant))))

(defthm logext-of-+-of-bvchop-arg1
  (implies (and (integerp x)
                (integerp y)
                (posp size))
           (equal (logext size (+ (bvchop size x) y))
                  (logext size (+ x y))))
  :hints (("Goal" :in-theory (enable equal-of-logext-and-logext))))

(defthm logext-of-+-of-bvchop-arg2
  (implies (and (integerp x)
                (integerp y)
                (posp size))
           (equal (logext size (+ x (bvchop size y)))
                  (logext size (+ x y))))
  :hints (("Goal" :use (:instance logext-of-+-of-bvchop-arg1 (x y) (y x))
                  :in-theory (disable logext-of-+-of-bvchop-arg1))))

;; Disabled by default since this is pretty aggressive and splits into cases.
(defthmd logext-of-plus
  (implies (and (integerp x)
                (posp size)
                (integerp y))
           (equal (logext size (+ x y))
                  (if (>= (+ (logext size x) (logext size y))
                          (expt 2 (+ -1 size)))
                      (- (+ (logext size x) (logext size y))
                         (expt 2 size))
                    (if (< (+ (logext size x) (logext size y))
                           (- (expt 2 (+ -1 size))))
                        (+ (+ (logext size x) (logext size y))
                           (expt 2 size))
                      (+ (logext size x) (logext size y))))))
  :hints (("Goal" :in-theory (enable logext-cases getbit-of-+-new bvchop-of-sum-cases))))

(defthmd <-of-logext-arg1
  (implies (posp size)
           (equal (< (logext size x) y)
                  (if (<= (expt 2 (+ -1 size)) y)
                      t
                    (if (<= y (- (expt 2 (+ -1 size))))
                        nil
                      (if (<= y 0)
                          (and (<= (expt 2 (+ -1 size)) (loghead size x))
                               (< (loghead size x) (+ (expt 2 size) y)))
                        (or (< (loghead size x) y)
                            (<= (expt 2 (+ -1 size)) (loghead size x))))))))
  :hints (("Goal"
           :use ((:instance split-bv
                            (x (bvchop size x))
                            (n size)
                            (m (+ -1 size))))
           :in-theory (enable logext-cases bvcat logapp getbit))))

;; much of the RHS gets evaluated since K is a constant
(defthmd <-of-logext-and-constant-arg1
  (implies (and (syntaxp (and (quotep k)
                              (quotep size)))
                (posp size))
           (equal (< (logext size x) k)
                  (if (<= (expt 2 (+ -1 size)) k)
                      t
                    (if (<= k (- (expt 2 (+ -1 size))))
                        nil
                      (if (<= k 0)
                          (and (<= (expt 2 (+ -1 size)) (loghead size x))
                               (< (loghead size x) (+ (expt 2 size) k)))
                        (or (< (loghead size x) k)
                            (<= (expt 2 (+ -1 size)) (loghead size x))))))))
  :hints (("Goal" :use (:instance <-of-logext-arg1 (y k)))))

(defthmd <-of-logext-arg2
  (implies (posp size)
           (equal (< y (logext size x))
                  (if (<= (+ -1 (expt 2 (+ -1 size))) y)
                      nil
                    (if (< y (- (expt 2 (+ -1 size))))
                        t
                      (if (<= -1 y)
                          (and (< y (loghead size x))
                               (< (loghead size x) (expt 2 (+ -1 size))))
                        (or (< (loghead size x) (expt 2 (+ -1 size)))
                            (< (+ y (expt 2 size)) (loghead size x))))))))
  :hints (("Goal"
           :use ((:instance split-bv
                            (x (bvchop size x))
                            (n size)
                            (m (+ -1 size))))
           :in-theory (e/d (logext-cases bvcat logapp getbit)
                           (equal-of-bvchop-and-bvchop-same equal-of-bvchop-and-bvchop-one-wider)))))

;; much of the RHS gets evaluated since K is a constant
(defthmd <-of-logext-and-constant-arg2
  (implies (and (syntaxp (and (quotep k)
                              (quotep size)))
                (posp size))
           (equal (< k (logext size x))
                  (if (<= (+ -1 (expt 2 (+ -1 size))) k)
                      nil
                    (if (< k (- (expt 2 (+ -1 size))))
                        t
                      (if (<= -1 k)
                          (and (< k (loghead size x))
                               (< (loghead size x) (expt 2 (+ -1 size))))
                        (or (< (loghead size x) (expt 2 (+ -1 size)))
                            (< (+ k (expt 2 size)) (loghead size x))))))))
  :hints (("Goal" :use (:instance <-of-logext-arg2 (y k)))))
