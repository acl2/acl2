; Rules about memory-related functions
;
; Copyright (C) 2016-2019 Kestrel Technology, LLC
; Copyright (C) 2020-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "X")

;; Rules about the functions defined in books/projects/x86isa/machine/top-level-memory.lisp
;; along with supporting functions used to state the rules

(include-book "projects/x86isa/machine/top-level-memory" :dir :system)
(include-book "memory32")
(include-book "kestrel/bv/bvchop-def" :dir :system)
(include-book "kestrel/bv/bvuminus-def" :dir :system)
(include-book "kestrel/bv/bvplus-def" :dir :system)
(local (include-book "kestrel/bv/rules" :dir :system))

(in-theory (disable seg-visiblei seg-hidden-basei seg-hidden-limiti))

(defthm unsigned-byte-p-32-of-seg-hidden-limiti
  (unsigned-byte-p 32 (seg-hidden-limiti seg-reg x86))
  :hints (("Goal" :in-theory (enable seg-hidden-limiti))))

(defthm <=-of-of-seg-hidden-limiti-linear
  (<= (seg-hidden-limiti seg-reg x86) 4294967295)
  :rule-classes :linear
  :hints (("Goal" :in-theory (enable seg-hidden-limiti))))

(defthm natp-of-seg-hidden-limiti-type
  (natp (seg-hidden-limiti seg-reg x86))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable seg-hidden-limiti))))

(defthm natp-of-seg-hidden-basei-type
  (natp (seg-hidden-basei seg-reg x86))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable seg-hidden-basei))))

(defthm seg-hidden-basei-of-xw-irrel
  (implies (not (equal  fld :seg-hidden-base))
           (equal (seg-hidden-basei seg-reg (xw fld index val x86))
                  (seg-hidden-basei seg-reg x86)))
  :hints (("Goal" :in-theory (enable seg-hidden-basei))))

(defthm natp-of-seg-visiblei-type
  (natp (seg-visiblei seg-reg x86))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable seg-visiblei))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Check whether the segment is a 32-bit segment, not a 16-bit segment.
(defund segment-is-32-bitsp (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (if (equal *cs* seg-reg)
      (equal 1 (x86isa::code-segment-descriptor-attributesbits->d (seg-hidden-attri seg-reg x86)))
    (equal 1 (x86isa::data-segment-descriptor-attributesbits->d/b (seg-hidden-attri seg-reg x86)))))

(defthm segment-is-32-bitsp-intro-code
  (equal (x86isa::code-segment-descriptor-attributesbits->d (xr :seg-hidden-attr *cs* x86))
         (if (segment-is-32-bitsp *cs* x86)
             1
           0))
  :hints (("Goal" :in-theory (enable segment-is-32-bitsp
                                     x86isa::code-segment-descriptor-attributesbits->d))))

;; For any seg-reg other than *cs*.
(defthm segment-is-32-bitsp-intro-data
  (implies (not (equal *cs* seg-reg))
           (equal (x86isa::data-segment-descriptor-attributesbits->d/b (xr :seg-hidden-attr seg-reg x86))
                  (if (segment-is-32-bitsp seg-reg x86)
                      1
                    0)))
  :hints (("Goal" :in-theory (enable segment-is-32-bitsp
                                     x86isa::data-segment-descriptor-attributesbits->d/b))))

(defthm segment-is-32-bitsp-of-xw-irrel
  (implies (not (equal :seg-hidden-attr fld))
           (equal (segment-is-32-bitsp seg-reg (xw fld index val x86))
                  (segment-is-32-bitsp seg-reg x86)))
  :hints (("Goal" :in-theory (e/d (segment-is-32-bitsp)
                                  (;segment-is-32-bitsp-intro-1
                                   ;segment-is-32-bitsp-intro-2
                                   )))))

(defthm unsigned-byte-p-of-xr-of-seg-hidden-limit
  (implies (and ;(equal (segment-expand-down-bit seg-reg x86) 1)
                (segment-is-32-bitsp seg-reg x86)
                (x86p x86))
           (unsigned-byte-p 32 (xr :seg-hidden-limit seg-reg x86))))

(defthm xr-of-seg-hidden-limit-type
  (implies (and ;(equal (segment-expand-down-bit seg-reg x86) 1)
            (segment-is-32-bitsp seg-reg x86)
            (x86p x86))
           (natp (xr :seg-hidden-limit seg-reg x86)))
  :rule-classes :type-prescription)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;;
;;; the expand-down-bit
;;;

(defund segment-expand-down-bit (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (if (equal *cs* seg-reg)
      0 ;code segment is always expand-up
    ;; anything other than a code segment (including a stack segment) is treated like a data segment:
    (x86isa::data-segment-descriptor-attributesbits->e (seg-hidden-attri seg-reg x86))))

(defthm segment-expand-down-bit-intro
  (implies (not (equal *cs* seg-reg))
           (equal (x86isa::data-segment-descriptor-attributesbits->e (xr :seg-hidden-attr seg-reg x86))
                  (segment-expand-down-bit seg-reg x86)))
  :hints (("Goal" :in-theory (enable segment-expand-down-bit))))

(theory-invariant (incompatible (:definition segment-expand-down-bit) (:rewrite segment-expand-down-bit-intro)))

(defthm segment-expand-down-bit-of-xw-irrel
  (implies (not (equal fld :seg-hidden-attr))
           (equal (segment-expand-down-bit seg-reg1 (xw fld index val x86))
                  (segment-expand-down-bit seg-reg1 x86)))
  :hints (("Goal" :in-theory (e/d (segment-expand-down-bit)
                                  (segment-expand-down-bit-intro)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;
;;; segment-min-eff-addr32
;;;

;; The minimum valid effective address in the segment. This assumes we are in
;; *compatibility-mode* (see comment above).
(defund segment-min-eff-addr32 (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (b* (((mv & lower &)
        (segment-base-and-bounds *compatibility-mode* seg-reg x86)))
    lower))

;; The minimum effective address of an expand-up segment is 0.
(defthm segment-min-eff-addr32-when-expand-up
  (implies (equal (segment-expand-down-bit seg-reg x86) 0)
           (equal (segment-min-eff-addr32 seg-reg x86)
                  0))
  :hints (("Goal" :in-theory (e/d (segment-min-eff-addr32
                                   segment-base-and-bounds
                                   ACL2::MOD-BECOMES-BVCHOP-WHEN-POWER-OF-2P)
                                  (;; x86isa::seg-hidden-basei-is-n64p
                                   ;; x86isa::seg-hidden-limiti-is-n32p
                                   ;; x86isa::seg-hidden-attri-is-n16p
                                   )))))

;; The minimum effective address of an expand-down segment
(defthm segment-min-eff-addr32-when-expand-down
  (implies (equal (segment-expand-down-bit seg-reg x86) 1)
           (equal (segment-min-eff-addr32 seg-reg x86)
                  (if (equal seg-reg *cs*)
                      0
                    ;; what if this overflows?:
                    (+ 1
                       (bvchop 32 (xr :seg-hidden-limit seg-reg x86))))))
  :hints (("Goal" :in-theory (e/d (segment-min-eff-addr32
                                   segment-base-and-bounds
                                   acl2::mod-becomes-bvchop-when-power-of-2p
                                   seg-hidden-limiti)
                                  (;; x86isa::seg-hidden-basei-is-n64p
                                   ;; x86isa::seg-hidden-limiti-is-n32p
                                   ;; x86isa::seg-hidden-attri-is-n16p
                                   )))))

(defthm segment-min-eff-addr32-of-xw
  (implies (and (not (equal :seg-hidden-attr fld))
                (not (equal :seg-hidden-base fld))
                (not (equal :seg-hidden-limit fld))
                (not (equal fld :msr)))
           (equal (segment-min-eff-addr32 seg-reg (xw fld index val x86))
                  (segment-min-eff-addr32 seg-reg x86)))
  :hints (("Goal" :in-theory (enable SEGMENT-MIN-EFF-ADDR32))))

(defthm natp-of-segment-min-eff-addr32
  (implies (and (seg-regp seg-reg)
                (x86p x86))
           (natp (segment-min-eff-addr32 seg-reg x86)))
  :rule-classes (:rewrite :type-prescription)
  :hints (("Goal" :in-theory (enable segment-min-eff-addr32))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;
;;; segment-max-eff-addr32
;;;

;; The maximum valid effective address in the segment. This assumes we are in
;; *compatibility-mode* (see comment above).
(defund segment-max-eff-addr32 (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (b* (((mv & & upper)
        (segment-base-and-bounds *compatibility-mode* seg-reg x86)))
    upper))

(defthm segment-max-eff-addr32-of-xw
  (implies (and (not (equal :seg-hidden-attr fld))
                (not (equal :seg-hidden-base fld))
                (not (equal :seg-hidden-limit fld))
                (not (equal fld :msr)))
           (equal (segment-max-eff-addr32 seg-reg (xw fld index val x86))
                  (segment-max-eff-addr32 seg-reg x86)))
  :hints (("Goal" :in-theory (enable SEGMENT-MAX-EFF-ADDR32))))

(defthm natp-of-segment-max-eff-addr32
  (implies (and (seg-regp seg-reg)
                (x86p x86))
           (natp (segment-max-eff-addr32 seg-reg x86)))
  :rule-classes (:rewrite :type-prescription)
  :hints (("Goal" :in-theory (enable segment-max-eff-addr32))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;todo: rename?
;; Returns the lowest address in the given segment (a linear address) and the
;; size of the segment in bytes.  See also SEGMENT-BASE-AND-BOUNDS.
(defund 32-bit-segment-start-and-size (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (b* (;(hidden (xr :seg-hidden seg-reg x86))
       (base (seg-hidden-basei seg-reg x86) ;(bvchop 32 (x86isa::hidden-seg-reg-layout-slice :base-addr hidden))
             ) ;base should only be 32-bits, right?
       (limit (seg-hidden-limiti seg-reg x86) ;(x86isa::hidden-seg-reg-layout-slice :limit hidden)
              )
       (attr (seg-hidden-attri seg-reg x86) ;(x86isa::hidden-seg-reg-layout-slice :attr hidden)
             )
       (d/b (if (equal *cs* seg-reg)
                (x86isa::code-segment-descriptor-attributesbits->d attr)
              (x86isa::data-segment-descriptor-attributesbits->d/b attr)))
       (e (if (equal *cs* seg-reg)
              0 ;code segment is always expand-up ;(x86isa::code-segment-descriptor-attributesbits->e attr)
            (x86isa::data-segment-descriptor-attributesbits->e attr)))
       ;; the smallest legal effective address:
       (lower (if (= e 1) (1+ limit) 0))
       ;; the largest legal effective address:
       (upper (if (= e 1)
                  (if (= d/b 1) 4294967295 65535)
                limit))
       (size (+ 1 (- upper lower)))
       (start (if (= e 1)
                  (bvplus 32 base lower)
                (+ base lower))))
    (mv start size)))

(defthm natp-of-mv-nth-1-of-32-bit-segment-start-and-size
  (implies (and (segment-is-32-bitsp seg-reg x86)
                (x86p x86))
           (natp (mv-nth 1 (32-bit-segment-start-and-size seg-reg x86))))
  :hints (("Goal" :in-theory (enable 32-bit-segment-start-and-size))))

(defthm integerp-of-mv-nth-0-of-32-bit-segment-start-and-size
  (implies (and (segment-is-32-bitsp seg-reg x86)
                (x86p x86))
           (integerp (mv-nth 0 (32-bit-segment-start-and-size seg-reg x86))))
  :hints (("Goal" :in-theory (enable 32-bit-segment-start-and-size))))

;; An expand down segment can't have size 2^32.
(defthmd stack-segment-max-size-2
  (implies (and (equal (segment-expand-down-bit seg-reg x86) 1)
                (not (equal *cs* seg-reg)) ;*cs* is always expand up
                )
           (not (equal (cadr (32-bit-segment-start-and-size seg-reg x86))
                       4294967296)))
  :hints (("Goal" :in-theory (enable 32-bit-segment-start-and-size))))

;; An expand down segment can have size 2^32-1, and that's the best we can do.
(defthmd stack-segment-max-size
  (implies (and (segment-is-32-bitsp *ss* x86)
                (equal (segment-expand-down-bit *ss* x86) 1)
                (equal (seg-hidden-limiti 2 x86) 0) ;to max the size
                )
           (equal (cadr (32-bit-segment-start-and-size *ss* x86))
                  4294967295))
  :hints (("Goal" :in-theory (enable 32-bit-segment-start-and-size))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund 32-bit-segment-size (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (+ 1 (- (segment-max-eff-addr32 seg-reg x86)
          (segment-min-eff-addr32 seg-reg x86))))

;just as a cross check
(defthmd 32-bit-segment-size-matches-cadr-of-32-bit-segment-start-and-size
  (equal (32-bit-segment-size seg-reg x86)
         (cadr (32-bit-segment-start-and-size seg-reg x86)))
  :hints (("Goal" :in-theory (enable 32-bit-segment-size
                                     32-bit-segment-start-and-size
                                     segment-max-eff-addr32
                                     segment-min-eff-addr32
                                     segment-base-and-bounds))))

(defthm 32-bit-segment-size-of-xw
  (implies (and (not (equal :seg-hidden-attr fld))
                (not (equal :seg-hidden-base fld))
                (not (equal :seg-hidden-limit fld))
                (not (equal :msr fld)))
           (equal (32-bit-segment-size code (xw fld index val x86))
                  (32-bit-segment-size code x86)))
  :hints (("Goal" :in-theory (enable 32-bit-segment-size))))

(defthm eff-addr-bounds
  (implies (and (segment-is-32-bitsp seg-reg x86)
                (< 0 (32-bit-segment-size seg-reg x86)) ;give us: (not (equal (xr :seg-hidden-limit seg-reg x86) 4294967295)) ;why?
                (x86p x86))
           (<= (segment-min-eff-addr32 seg-reg x86) (segment-max-eff-addr32 seg-reg x86)))
  :hints (("Goal" :in-theory (enable segment-min-eff-addr32 segment-max-eff-addr32 segment-base-and-bounds 32-BIT-SEGMENT-SIZE))))

(defthm eff-addr-bounds2
  (implies (and (segment-is-32-bitsp seg-reg x86)
;                (< 0 (32-bit-segment-size seg-reg x86)) ;give us: (not (equal (xr :seg-hidden-limit seg-reg x86) 4294967295)) ;why?
                (x86p x86))
           (<= (+ -1 (segment-min-eff-addr32 seg-reg x86)) (segment-max-eff-addr32 seg-reg x86)))
  :hints (("Goal" :in-theory (enable segment-min-eff-addr32 segment-max-eff-addr32 segment-base-and-bounds 32-BIT-SEGMENT-SIZE
                                     ))))

(defthm natp-of-32-bit-segment-size
  (implies (and (seg-regp seg-reg)
                (segment-is-32-bitsp seg-reg x86)
                (x86p x86))
           (natp (32-bit-segment-size seg-reg x86)))
  :rule-classes (:rewrite :type-prescription)
  :hints (("Goal" :use (:instance eff-addr-bounds2)
           :in-theory (e/d (32-bit-segment-size) (eff-addr-bounds2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A linear address
(defund 32-bit-segment-start (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (mv-let (start size)
    (32-bit-segment-start-and-size seg-reg x86)
    (declare (ignore size))
    start))

(defthm natp-of-32-bit-segment-start
  (implies (and (seg-regp seg-reg)
                (x86p x86))
           (natp (32-bit-segment-start seg-reg x86)))
  :rule-classes (:rewrite :type-prescription)
  :hints (("Goal" :in-theory (enable 32-bit-segment-start 32-bit-segment-start-and-size))))

(defthm 32-bit-segment-start-of-xw
  (implies (and (not (equal :seg-hidden-attr fld))
                (not (equal :seg-hidden-base fld))
                (not (equal :seg-hidden-limit fld))
                (not (equal :msr fld)))
           (equal (32-bit-segment-start code (xw fld index val x86))
                  (32-bit-segment-start code x86)))
  :hints (("Goal" :in-theory (enable 32-bit-segment-start
                                     32-bit-segment-start-and-size
                                     seg-hidden-limiti))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Check whether a code segment is readable.
(defund code-segment-readable-bit (x86)
  (declare (xargs :stobjs x86))
  (x86isa::code-segment-descriptor-attributesbits->r (seg-hidden-attri *cs* x86)))

(defthm code-segment-readable-bit-intro
  (equal (x86isa::code-segment-descriptor-attributesbits->r (xr :seg-hidden-attr *cs* x86))
         (code-segment-readable-bit x86))
  :hints (("Goal" :in-theory (enable code-segment-readable-bit))))

(theory-invariant (incompatible (:definition code-segment-readable-bit) (:rewrite code-segment-readable-bit-intro)))

(defthm code-segment-readable-bit-of-xw-irrel
  (implies (not (equal :seg-hidden-attr fld))
           (equal (code-segment-readable-bit (xw fld index val x86))
                  (code-segment-readable-bit x86)))
  :hints (("Goal" :in-theory (e/d (code-segment-readable-bit)
                                  (code-segment-readable-bit-intro)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;prove that this follows from the code and stack segment preds
;todo: what about expand down segments?  maybe those are covered here too
(defun well-formed-32-bit-segmentp (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (and (seg-regp seg-reg)
                              (segment-is-32-bitsp seg-reg x86))))
  (and (unsigned-byte-p 32 (seg-hidden-basei seg-reg x86))
       (not (< (seg-visiblei seg-reg x86) 4))
       (<= (+ (32-bit-segment-start seg-reg x86)
              (32-bit-segment-size seg-reg x86))
           (expt 2 32))))

;todo: rename
(defthm seg-visible-not-equal-0-when-well-formed-32-bit-segmentp
  (implies (well-formed-32-bit-segmentp seg-reg x86)
           (not (< (xr :seg-visible seg-reg x86) 4)))
  :hints (("Goal" :in-theory (enable seg-visiblei))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; These do not depend on the code itself:
;; TODO: Maybe add 32 to the name.
(defund code-segment-well-formedp (x86)
  (declare (xargs :stobjs x86))
  (and (segment-is-32-bitsp *cs* x86) ;; The code segment is a 32-bit segment, not 16-bit:
       (well-formed-32-bit-segmentp *cs* x86)
       ;; The code segment is expand-up: the expand-down (e) bit is 0:
       (equal (segment-expand-down-bit *cs* x86) 0)

       ;; The code segment is readable:
       (equal (code-segment-readable-bit x86) 1)
       (let ;; The code segment begins at some unknown (linear) address:
           ((code-segment-base (seg-hidden-basei *cs* x86)))
         (unsigned-byte-p 32 code-segment-base) ;needed?
         )))

(defthm segment-is-32-bitsp-when-code-segment-well-formedp
  (implies (code-segment-well-formedp x86)
           (segment-is-32-bitsp *cs* x86))
  :hints (("Goal" :in-theory (enable code-segment-well-formedp))))

(defthm well-formed-32-bit-segmentp-when-code-segment-well-formedp
  (implies (code-segment-well-formedp x86)
           (well-formed-32-bit-segmentp *cs* x86))
  :hints (("Goal" :in-theory (enable code-segment-well-formedp))))

(defthm code-segment-readable-bit-when-code-segment-well-formedp
  (implies (code-segment-well-formedp x86)
           (equal (code-segment-readable-bit x86)
                  1))
  :hints (("Goal" :in-theory (enable code-segment-well-formedp))))

(defthm segment-expand-down-bit-of-cs-when-code-segment-well-formedp
  (implies (code-segment-well-formedp x86)
           (equal (segment-expand-down-bit *cs* x86)
                  0))
  :hints (("Goal" :in-theory (enable code-segment-well-formedp))))

(defthm code-segment-well-formedp-of-xw
  (implies (and (not (equal :mem fld))
                (not (equal :seg-hidden-attr fld))
                (not (equal :seg-hidden-base fld))
                (not (equal :seg-hidden-limit fld))
                (not (equal :seg-visible fld))
                (not (equal :msr fld)))
           (equal (code-segment-well-formedp (xw fld index val x86))
                  (code-segment-well-formedp x86)))
  :hints (("Goal" :in-theory (enable code-segment-well-formedp seg-hidden-limiti seg-visiblei))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;todo: Do we need to say something about the base+limit not overflowing?
;; Says that CODE is present in the code segment, starting at OFFSET.
(defund code-segment-assumptions32-for-code (code
                                             offset ; offset to the code from the base of the code segment
                                             x86)
  (declare (xargs :stobjs x86
                  :guard (and (natp offset)
                              (true-listp code)
                              (acl2::all-unsigned-byte-p 8 code))))
  (let ( ;; The code segment limit (an offset from the base of the code
        ;; segment) is some unknown amount large enough for the code
        ;; to fit:
        (code-segment-limit (seg-hidden-limiti *cs* x86))
        (last-byte (+ offset (+ -1 (len code)))))
    (and
     ;;(unsigned-byte-p 32 code-segment-limit) ;implied by the above

     ;; The code-segment-limit is large enough for the code to fit in the code segment:
     (<= last-byte code-segment-limit)

     ;; The program is loaded, starting at the base of the code segment:
     ;; todo: gen this to indicate some offset from the code-segment-base and constrain the PC to start there.
     (equal (read-byte-list-from-segment (len code)
                                         offset
                                         *cs* x86)
            code))))

(defthm code-segment-assumptions32-for-code-of-xw
  (implies (and (not (equal :mem fld))
                (not (equal :seg-hidden-attr fld))
                (not (equal :seg-hidden-base fld))
                (not (equal :seg-hidden-limit fld))
                (not (equal :seg-visible fld))
                (not (equal :msr fld)))
           (equal (code-segment-assumptions32-for-code code offset (xw fld index val x86))
                  (code-segment-assumptions32-for-code code offset x86)))
  :hints (("Goal" :in-theory (e/d (code-segment-assumptions32-for-code seg-hidden-limiti seg-visiblei)
                                  (;; x86isa::seg-hidden-basei-is-n64p
                                   ;; x86isa::seg-hidden-limiti-is-n32p
                                   ;; x86isa::seg-hidden-attri-is-n16p
                                   )))))

(defthm read-byte-from-segment-when-code-segment-assumptions32-for-code
  (implies (and (code-segment-assumptions32-for-code code offset x86)
                ;(syntaxp (quotep code))
                (<= offset eff-addr)
                (< eff-addr (+ offset (len code)))
                (natp offset)
                (natp eff-addr))
           (equal (read-byte-from-segment eff-addr *cs* x86)
                  (nth (- eff-addr offset) code)))
  :hints (("Goal" :use (:instance read-byte-from-segment-when-equal-of-read-byte-list-from-segment
                                  (eff-addr2 offset)
                                  (seg-reg *cs*)
                                  (n (len code)))
           :in-theory (e/d (code-segment-assumptions32-for-code)
                           (read-byte-from-segment-when-equal-of-read-byte-list-from-segment)))))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Check whether a data segment is writeable.
(defund data-segment-writeable-bit (seg-reg x86)
  (declare (xargs :stobjs x86
                  :guard (seg-regp seg-reg)))
  (x86isa::data-segment-descriptor-attributesbits->w (seg-hidden-attri seg-reg x86)))

(defthm data-segment-writeable-bit-intro
  (equal (x86isa::data-segment-descriptor-attributesbits->w (xr :seg-hidden-attr seg-reg x86))
         (data-segment-writeable-bit seg-reg x86))
  :hints (("Goal" :in-theory (enable data-segment-writeable-bit))))

(theory-invariant (incompatible (:definition data-segment-writeable-bit) (:rewrite data-segment-writeable-bit-intro)))

(defthm data-segment-writeable-bit-of-xw-irrel
  (implies (not (equal :seg-hidden-attr fld))
           (equal (data-segment-writeable-bit seg-reg (xw fld index val x86))
                  (data-segment-writeable-bit seg-reg x86)))
  :hints (("Goal" :in-theory (e/d (data-segment-writeable-bit)
                                  (data-segment-writeable-bit-intro)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defthm address-aligned-p-of-0-arg1
  (address-aligned-p 0 nbytes memory-ptr)
  :hints (("Goal" :in-theory (enable address-aligned-p))))

(defthm address-aligned-p-of-4-and-nil
  (equal (x86isa::address-aligned-p addr 4 nil)
         (equal (acl2::bvchop 2 addr) 0))
  :hints (("Goal" :cases ((integerp addr)) ;because of the force in acl2::logand-with-mask
           :in-theory (enable x86isa::address-aligned-p))))

(defthm address-aligned-p-of-8-and-nil
  (equal (x86isa::address-aligned-p addr 8 nil)
         (equal (acl2::bvchop 3 addr) 0))
  :hints (("Goal" :cases ((integerp addr)) ;because of the force in acl2::logand-with-mask
           :in-theory (enable x86isa::address-aligned-p))))

(defthm address-aligned-p-of-16-and-nil
  (equal (x86isa::address-aligned-p addr 16 nil)
         (equal (acl2::bvchop 4 addr) 0))
  :hints (("Goal" :cases ((integerp addr)) ;because of the force in acl2::logand-with-mask
           :in-theory (enable x86isa::address-aligned-p))))

(defthm address-aligned-p-of-bvchop
  (implies (and (<= 6 size)
                (integerp size)
                (integerp addr)
                (member-equal operand-size '(1 2 4 6 8 10 16 32 64)))
           (equal (address-aligned-p (bvchop size addr) operand-size memory-ptr?)
                  (address-aligned-p addr operand-size memory-ptr?)))
  :hints (("Goal" :in-theory (enable address-aligned-p))))

(defthm address-aligned-p-of-logext
  (implies (and (<= 6 size)
                (integerp size)
                (integerp addr)
                (member-equal operand-size '(1 2 4 6 8 10 16 32 64)))
           (equal (address-aligned-p (logext size addr) operand-size memory-ptr?)
                  (address-aligned-p addr operand-size memory-ptr?)))
  :hints (("Goal" :in-theory (enable address-aligned-p))))

(defthm address-aligned-p-of-+
  (implies (and (address-aligned-p addr1 operand-size memory-ptr?)
                (address-aligned-p addr2 operand-size memory-ptr?)
                (member-equal operand-size '(1 2 4 6 8 10 16 32 64))
                (integerp addr1)
                (integerp addr2))
           (address-aligned-p (+ addr1 addr2) operand-size memory-ptr?))
  :hints (("Goal" :in-theory (enable address-aligned-p))))

(defthm address-aligned-p-of-mv-nth-1-of-ea-to-la
  (implies (and (address-aligned-p eff-addr nbytes mem-ptr?)
                (address-aligned-p (mv-nth 0 (segment-base-and-bounds proc-mode seg-reg x86)) ; (32-bit-segment-start 2 x86)
                                   nbytes mem-ptr?)
                (integerp eff-addr)
;                (signed-byte-p '64 eff-addr)
                (member-equal nbytes '(1 2 4 6 8 10 16 32 64))
                (equal proc-mode *compatibility-mode*))
           (address-aligned-p (mv-nth 1 (ea-to-la proc-mode eff-addr seg-reg nbytes x86)) nbytes mem-ptr?))
  :hints (("Goal" :in-theory (enable ea-to-la))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;


(defun stack-segment-assumptions32-helper (stack-segment-base stack-segment-limit esp stack-slots-needed)
  (declare (xargs :guard (and (unsigned-byte-p 32 stack-segment-base)
                              (unsigned-byte-p 32 stack-segment-limit)
                              (unsigned-byte-p 32 esp)
                              (natp stack-slots-needed))))
  (let* ( ;; lower limit seems exclusive: see (ss-lower (if (= ss.e 1) (1+ ss.limit) 0)) in add-to-*sp:
         (relative-lower-bound (+ 1 stack-segment-limit)) ;;  (todo: check this, the limit is exclusive?)
;          (relative-upper-bound (+ -1 (expt 2 32))) ; a linear address (todo: check this)
         (available-space (+ 1 (-
                                (+ -1 esp) ;esp is the lowest occupied address, so ESP-1 is available
                                  relative-lower-bound))))
    (and (not (equal 0 stack-segment-limit)) ;todo: think about this

         (<= (bvuminus 32 stack-segment-limit) stack-segment-base)

         ;;(< (+ 3 esp) (+ -1 (expt 2 32))) ;need enough space to store an item on the stack at ESP...
         (<= (* 4 stack-slots-needed) available-space)

         ;; the stack has enough space to expand downward the given number of slots:

         (natp stack-slots-needed)
         ;; (<= (+ relative-lower-bound (* 4 (- stack-slots-needed 1)))
         ;;     esp)

         ;;need to know that the stack frame itself is ok (TODO: how big might it be?  pass in the number of args?)
         ;; for now, assuming it's at least 12 bytes (RSP, RBP, return address)
         (<= (+ esp 11) (+ -1 (expt 2 32)))
         )))

; test: (stack-segment-assumptions32-helper #x7000000 #xffff0000 #xffff7000 10)

;; in a flat model, the stack segment would take up 2^32 bytes, but you can only write above the limit
(defun stack-segment-assumptions32 (stack-slots-needed x86)
  (declare (xargs :stobjs x86
                  :guard (natp stack-slots-needed)))
  (and ;; the stack segment is a 32-bit segment, not 16-bit:
   (segment-is-32-bitsp *ss* x86)
   (well-formed-32-bit-segmentp *ss* x86)
   (equal (data-segment-writeable-bit *ss* x86) 1)
   ;; the segment is expand-down (the expand-down (e) bit is 1):
   (equal (segment-expand-down-bit *ss* x86) 1)
   (let* ((stack-segment-base (seg-hidden-basei *ss* x86)) ;example: 0, which is essentially #x10000000?
          ;; limit (effective, offset from base, essentially negative), leaves usable space above the limit:
          (stack-segment-limit (seg-hidden-limiti *ss* x86)) ;example:  ;#xffff0000
          (esp (rgfi *rsp* x86)) ;relative to the base? essentially negative? ;example: #xffff7000 (but note that this is an effective address)
          )
     (and (unsigned-byte-p 32 stack-segment-base)
          (unsigned-byte-p 32 esp)
          (stack-segment-assumptions32-helper stack-segment-base stack-segment-limit esp stack-slots-needed)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; ;; Under suitable assumptions, we turn rme08 into a call of read-byte-from-segment, which is a much simpler function
;; (defthm mv-nth-1-of-rme08-of-cs-becomes-read-byte-from-segment
;;   (implies (and (not (64-bit-modep x86))
;;                 (app-view x86)
;;                 (code-segment-assumptions32 code x86) ;code is a free var and usually will be a constant
;;                 (< eff-addr (len code))
;;                 (<= 0 eff-addr)
;;                 (integerp eff-addr)
;;                 (X86P X86) ;drop?
;;                 )
;;            (equal (mv-nth 1 (x86isa::rme08 *compatibility-mode* eff-addr *cs* r-x x86))
;;                   (read-byte-from-segment eff-addr *cs* x86)))
;;   :hints (("Goal" :expand (RB-1 1
;;                                 (BVCHOP 32
;;                                          (+ EFF-ADDR (XR :SEG-HIDDEN-BASE 1 X86)))
;;                                 R-X X86)
;;            :in-theory (enable x86isa::rme08 segment-base-and-bounds rb rb-1 rvm08 n48 read-byte-from-segment))))

;; (defthm mv-nth-1-of-rme08-of-cs-becomes-read-byte-from-segment-gen
;;   (implies (and (not (64-bit-modep x86))
;;                 (app-view x86)
;;                 (code-segment-assumptions32 code x86-2) ;code is a free var and usually will be a constant
;;                 (code-segment-assumptions32 code x86) ;code is a free var and usually will be a constant
;;                 (< eff-addr (len code))
;;                 (<= 0 eff-addr)
;;                 (integerp eff-addr)
;;                 (X86P X86) ;drop?
;;                 )
;;            (equal (mv-nth 1 (x86isa::rme08 *compatibility-mode* eff-addr *cs* r-x x86))
;;                   (read-byte-from-segment eff-addr *cs* x86)))
;;   :hints (("Goal" :expand (RB-1 1
;;                                 (BVPLUS 32 EFF-ADDR (XR :SEG-HIDDEN-base *cs* X86))
;;                                 R-X X86)
;;            :in-theory (e/d (x86isa::rme08 segment-base-and-bounds rb rb-1 rvm08 n48 read-byte-from-segment)
;;                            (X86ISA::SEG-HIDDEN-LIMITI-IS-N32P
;;                             X86ISA::SEG-HIDDEN-BASEI-IS-N64P
;;                             X86ISA::SEG-HIDDEN-ATTRI-IS-N16P)))))

(defthm mv-nth-1-of-rme08-of-ss-becomes-read-byte-from-segment
  (implies (and (stack-segment-assumptions32 stack-slots-needed x86)
                (not (64-bit-modep x86))
                (app-view x86)
                (< (bvuminus 32 (* 4 stack-slots-needed)) eff-addr) ; ok?
;                (<= 0 eff-addr)
                (unsigned-byte-p 32 eff-addr) ;; (integerp eff-addr)
                (natp stack-slots-needed)
                (< 0 stack-slots-needed) ;todo think
;                (< stack-slots-needed 100) ;gen
;                (equal stack-slots-needed 20) ;drop
                )
           (equal (mv-nth 1 (x86isa::rme08 *compatibility-mode* eff-addr *ss* r-x x86))
                  (read-byte-from-segment eff-addr *ss* x86)))
  :hints (("Goal"
           :in-theory (e/d (x86isa::rme08 segment-base-and-bounds rb rb-1 rvm08 n48 read-byte-from-segment unsigned-byte-p
                                          rml08
                                          bvuminus
                                          bvplus
                                          BVMINUS
                                          acl2::bvchop-of-sum-cases
                                          ea-to-la
                                          ACL2::ASH-0 ; why?
                                          acl2::bvchop-identity
                                          )
                           (;ACL2::BVMINUS-BECOMES-BVPLUS-OF-BVUMINUS
                            )))))

; not strictly necessary since not-mv-nth-0-of-rme-size$inline should fire, but this can get rid of irrelevant stuff
(defthm x86isa::mv-nth-0-of-rme-size-of-xw-when-app-view
  (implies (and (not (equal fld :mem))
                (not (equal fld :app-view))
                (not (equal fld :seg-hidden-attr))
                (not (equal fld :seg-hidden-base))
                (not (equal fld :seg-hidden-limit))
                (not (equal fld :seg-visible))
                (not (equal fld :msr))
                (app-view x86))
           (equal (mv-nth 0 (x86isa::rme-size$inline proc-mode nbytes eff-addr seg-reg r-x check-alignment? (xw fld index val x86) mem-ptr?))
                  (mv-nth 0 (x86isa::rme-size$inline proc-mode nbytes eff-addr seg-reg r-x check-alignment? x86 mem-ptr?))))
  :hints (("Goal" :in-theory (e/d (x86isa::rme-size) (x86isa::ea-to-la-is-i48p-when-no-error)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Most uses of rme-XXX are for 32-bit mode, but this is for 64-bit mode.
;; This version has (canonical-address-p eff-addr) in the conclusion
(defthm x86isa::rme-size-when-64-bit-modep-and-not-fs/gs-strong
  (implies (and (not (equal seg-reg *fs*))
                (not (equal seg-reg *gs*))
                (or (not check-alignment?)
                    (address-aligned-p eff-addr nbytes mem-ptr?)))
           (equal (rme-size *64-bit-mode* nbytes eff-addr seg-reg r-x check-alignment? x86 :mem-ptr? mem-ptr?)
                  (if (canonical-address-p eff-addr)
                      (rml-size nbytes eff-addr r-x x86)
                    (list (list :non-canonical-address eff-addr) 0 x86)))))

;; Most uses of rme-XXX are for 32-bit mode, but this is for 64-bit mode.
;; This version has (canonical-address-p eff-addr) in the conclusion
(defthm x86isa::wme-size-when-64-bit-modep-and-not-fs/gs-strong
  (implies (and (not (equal seg-reg *fs*))
                (not (equal seg-reg *gs*))
                (or (not check-alignment?)
                    (address-aligned-p eff-addr nbytes mem-ptr?)))
           (equal (wme-size *64-bit-mode* nbytes eff-addr seg-reg val check-alignment? x86 :mem-ptr? mem-ptr?)
                  (if (canonical-address-p eff-addr)
                      (wml-size nbytes eff-addr val x86)
                    (list (list :non-canonical-address eff-addr) x86)))))
