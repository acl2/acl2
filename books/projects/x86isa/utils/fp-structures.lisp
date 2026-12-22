; X86ISA Library

; Note: The license below is based on the template at:
; http://opensource.org/licenses/BSD-3-Clause

; Copyright (C) 2015, Regents of the University of Texas
; All rights reserved.

; Redistribution and use in source and binary forms, with or without
; modification, are permitted provided that the following conditions are
; met:

; o Redistributions of source code must retain the above copyright
;   notice, this list of conditions and the following disclaimer.

; o Redistributions in binary form must reproduce the above copyright
;   notice, this list of conditions and the following disclaimer in the
;   documentation and/or other materials provided with the distribution.

; o Neither the name of the copyright holders nor the names of its
;   contributors may be used to endorse or promote products derived
;   from this software without specific prior written permission.

; THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
; "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
; LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
; A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
; HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
; SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
; LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
; DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
; THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
; (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
; OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

; Original Author(s):
; Shilpi Goel <shigoel@cs.utexas.edu>
; Contributing Author(s):
; Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "X86ISA")

(include-book "basic-structs")

(include-book "xdoc/defxdoc-plus" :dir :system)

;; We do these once, here, to avoid each defbitstruct below doing them locally:
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ fp-bitstructs
  :parents (structures)
  :short "Bitstructs related to floating-point operations."
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct fp-statusBits
  :short "The x87 FPU status register."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 1, Sep 2026, Figure 8-4]
     and [AMD 1, Oct 2026, Figure 6-3]."))
  ((ie bitp)    ;; Invalid Operation
   (de bitp)    ;; Denormalized Operand
   (ze bitp)    ;; Zero Divide
   (oe bitp)    ;; Overflow
   (ue bitp)    ;; Underflow
   (pe bitp)    ;; Precision
   (sf bitp)    ;; Stack Fault
   (es bitp)    ;; Exception Summary Status
   (c0 bitp)    ;; Condition Code
   (c1 bitp)    ;; Condition Code
   (c2 bitp)    ;; Condition Code
   (top 3bits)  ;; Top of Stack Pointer
   (c3 bitp)    ;; Condition Code
   (b bitp))    ;; FPU Busy
  :msb-first nil
  :inline t)

(local
 (defthm fp-status-layout-ok
   (iff (fp-statusBits-p x)
        (unsigned-byte-p 16 x))
   :rule-classes nil))

(in-theory (disable unsigned-byte-p-when-fp-statusbits-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct mxcsrBits
  :short "The Media eXtension Control and Status Register (MXCSR)."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 1, Sep 2026, Figure 10-3]
     and [AMD 1, Oct 2026, Figure 4-2].
     The latter shows bit 17 as Misaligned Exception Mask (MM),
     while the former just shows it as part of the reserved bits.
     [AMD 1, Oct 2026, Section 4.2.2] says that
     this MM bit is applicable only to certain processors;
     for now we do not model this bit here."))
  ;; From the manual:
  ;;   Bits 16 through 31 of the MXCSR register are reserved and are
  ;;   cleared on a power-up or reset of the processor; attempting to
  ;;   write a non-zero value to these bits, using either the FXRSTOR
  ;;   or LDMXCSR instructions, will result in a general-protection
  ;;   exception (#GP) being generated.
  ((ie bitp)          ;; Invalid Operation Flag
   (de bitp)          ;; Denormal Flag
   (ze bitp)          ;; Divide-by-Zero Flag
   (oe bitp)          ;; Overflow Flag
   (ue bitp)          ;; Underflow Flag
   (pe bitp)          ;; Precision Flag
   (daz bitp)         ;; Denormals are Zeros
   (im bitp)          ;; Invalid Operation Mask
   (dm bitp)          ;; Denormal Operation Mask
   (zm bitp)          ;; Divide-by-Zero Mask
   (om bitp)          ;; Overflow Mask
   (um bitp)          ;; Underflow Mask
   (pm bitp)          ;; Precision Mask
   (rc 2bits)         ;; Rounding Control
   (ftz bitp)         ;; Flush to Zero
   (reserved 16bits)) ;; Reserved bits
  :msb-first nil
  :inline t)

(local
 (defthm mxcsr-layout-ok
   (iff (mxcsrBits-p x)
        (unsigned-byte-p 32 x))
   :rule-classes nil))

(in-theory (disable unsigned-byte-p-when-mxcsrbits-p))
