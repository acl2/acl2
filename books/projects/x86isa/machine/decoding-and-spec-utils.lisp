; X86ISA Library

; Note: The license below is based on the template at:
; http://opensource.org/licenses/BSD-3-Clause

; Copyright (C) 2015, Regents of the University of Texas
; Copyright (C) 2019, Kestrel Technology, LLC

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
; Shilpi Goel         <shigoel@cs.utexas.edu>
; Matt Kaufmann       <kaufmann@cs.utexas.edu>
; Contributing Author(s):
; Alessandro Coglio   <coglio@kestrel.edu>

(in-package "X86ISA")

(include-book "std/util/def-bound-theorems" :dir :system)
(include-book "state")
(include-book "application-level-memory")
(include-book "segmentation")
(include-book "top-level-memory")
(include-book "../utils/segmentation-structures")

(local (include-book "centaur/bitops/ihs-extensions" :dir :system))
(in-theory (e/d () (mv-nth)))

;; ======================================================================

(defsection decoding-and-spec-utils
  :parents (machine)
  :short "Miscellaneous utilities for instruction decoding and for writing
  instruction specification functions")

(local (xdoc::set-default-parents decoding-and-spec-utils))

;; ======================================================================

(defsection error-objects

  :parents (decoding-and-spec-utils)

  :short "Utilities trafficking in @('erp') objects"

  :long "<p>We introduce several utilities trafficking in @('erp')
objects, each of which is a stack of individual error objects
typically of the form <tt>(ctx . kwd-alist)</tt>, where @('ctx') is
typically a function name.  We do not enforce the shape of an
individual error object, however.</p>

<ul>
<li> @('!ms-erp'): This macro assumes that @('erp') is already bound
to an error stack, and @('ctx') is bound to the current context, which
is typically the function name (a symbol).</li>

<li> @('!ms-erp-fresh'): This is same as @('!ms-erp'), but where
@('erp') is not bound and we bind it to @('nil').  </li>

<li> @('!!ms'): @('erp'), @('ctx'), and also @('x86') must already
be bound.  We return an updated @('x86') that has a non-nil @('ms')
field conveying useful information. </li>

<li>@('!!ms-fresh'): @('ctx') and @('x86') must already be bound.</li>

<li>@('!!fault-fresh'): like @('!!ms-fresh') but it updates
the @('fault') field instead.</li>

</ul>

@(def !ms-erp)

@(def !ms-erp-fresh)

@(def !!ms)

@(def !!ms-fresh)

@(def !!fault-fresh)"

  (defmacro !ms-erp (&rest args)
    `(cons (list ctx ,@args)
           erp))

  (defmacro !ms-erp-fresh (&rest args)
    `(let ((erp nil))
       (!ms-erp ,@args)))

  (defmacro !!ms (&rest args)
    `(!ms (!ms-erp :rip (rip x86) ,@args)
          x86))

  (defmacro !!ms-fresh (&rest args)
    `(!ms (!ms-erp-fresh :rip (rip x86) ,@args)
          x86))

  (defmacro !!fault-fresh (&rest args)
    `(!fault (!ms-erp-fresh :rip (rip x86) ,@args)
             x86)))

;; ======================================================================

(defsection instruction-pointer-operations
  :parents (decoding-and-spec-utils)
  :short "Operations to manipulate instruction pointers."

  (define read-*ip ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
                    x86)
    :returns (*ip i48p :hyp (x86p x86))

    :parents (instruction-pointer-operations)
    :short "Read the instruction pointer from the register RIP, EIP, or IP."
    :long
    "<p>
     In 64-bit mode, a 64-bit instruction pointer is read from the full RIP.
     Since, in the model, this is a 48-bit signed integer,
     this function returns a 48-bit signed integer.
     </p>
     <p>
     In 32-bit mode, a 32-bit or 16-bit instruction pointer is read from
     EIP (i.e. the low 32 bits of RIP)
     or IP (i.e. the low 16 bits of RIP),
     based on the CS.D bit,
     i.e. the D bit of the current code segment descriptor.
     Either way, this function returns an unsigned 32-bit or 16-bit integer,
     which is also a signed 48-bit integer.
     </p>
     <p>
     See AMD manual, Oct'13, Vol. 1, Sec. 2.2.4 and Sec. 2.5.
     AMD manual, Apr'16, Vol. 2, Sec 4.7.2.,
     and Intel manual, Mar'17, Vol. 1, Sec. 3.6.
     </p>
     <p>
     In 32-bit mode, the address-size override prefix (if present)
     should not affect the instruction pointer size.
     It does not seem to make sense
     to change the instruction pointer size on a per-instruction basis.
     </p>"
    (b* ((*ip (the (signed-byte #.*max-linear-address-size*) (rip x86))))
      (case proc-mode
        (#.*64-bit-mode* *ip)
        ((#.*compatibility-mode* #.*protected-mode*)
         (b* (((the (unsigned-byte 16) cs-attr)
               (seg-hidden-attri #.*cs* x86))
              (cs.d (code-segment-descriptor-attributesBits->d cs-attr)))
           (if (= cs.d 1)
               (n32 *ip)
             (n16 *ip))))
        (otherwise
         ;; Unimplemented for other modes!
         0)))
    :inline t
    :no-function t
    ///

    (defthm-signed-byte-p read-*ip-is-i48p
      :hyp (x86p x86)
      :bound 48
      :concl (read-*ip proc-mode x86)
      :gen-type t
      :gen-linear t)

    (defrule read-*ip-when-64-bit-modep
      (equal (read-*ip #.*64-bit-mode* x86)
             (rip x86)))

    (defthm-unsigned-byte-p read-*ip-when-not-64-bit-modep
      :hyp (not (equal proc-mode #.*64-bit-mode*))
      :bound 32
      :concl (read-*ip proc-mode x86)
      :gen-type t
      :gen-linear t))

  (define add-to-*ip ((proc-mode :type (integer     0 #.*num-proc-modes-1*))
                      (*ip       :type (signed-byte #.*max-linear-address-size*))
                      (delta     :type (signed-byte #.*max-linear-address-size*))
                      x86)
    :returns (mv flg
                 (*ip+delta i48p
                            :hyp (and (i48p *ip) (i48p delta))))
    :prepwork
    ((local (in-theory (e/d () (force (force))))))
    :parents (instruction-pointer-operations)
    :short "Add a specified amount to an instruction pointer."
    :long
    "<p>
     The amount may be positive (increment) or negative (decrement).
     This just calculates the new instruction pointer value,
     without storing it into the register RIP, EIP, or IP.
     The starting value is the result of @(tsee read-*ip)
     or a previous invocation of @(tsee add-to-*ip).
     </p>
     <p>
     In 64-bit mode, we check whether the result is a canonical address;
     in 32-bit mode, we check whether the result is within the segment limit.
     If these checks are not satisfied,
     this function returns an error flag (and 0 as incremented address),
     which causes the x86 model to stop execution with an error.
     It is not clear whether these checks should be performed
     when the instruction pointer is incremented
     or when an instruction byte is eventually accessed;
     the Intel and AMD manuals seem unclear in this respect.
     But since the failure of these checks stops execution with an error,
     and it is in a way always ``safe'' to stop execution with an error
     (in the sense that the model provides no guarantees when this happens),
     for now we choose to perform these checks here.
     </p>
     <p>
     Note that a code segment is never expand-down,
     so the valid effective addresses are always between 0 and the segment limit
     (cf. @(tsee segment-base-and-bounds)).
     </p>"

    (b* ((*ip+delta
          (the (signed-byte #.*max-linear-address-size+1*)
            (+ *ip delta))))

      (case proc-mode

        (#.*64-bit-mode*
         (if (mbe :logic (canonical-address-p *ip+delta)
                  :exec (and (<= #.*-2^47* *ip+delta)
                             (< *ip+delta #.*2^47*)))
             (mv nil *ip+delta)
           (mv (list :non-canonical-instruction-pointer *ip+delta) 0)))

        ((#.*compatibility-mode* #.*protected-mode*)
         (b* (((the (unsigned-byte 32) cs.limit)
               (mbe :logic (loghead 32 (seg-hidden-limiti #.*cs* x86))
                    :exec (seg-hidden-limiti #.*cs* x86))))
           (if (and (<= 0 *ip+delta)
                    (<= *ip+delta cs.limit))
               (mv nil (the (unsigned-byte 32) *ip+delta))
             (mv (list :out-of-segment-instruction-pointer cs.limit *ip+delta)
                 0))))

        (otherwise
         (mv (list :unimplemented-proc-mode proc-mode)
             0))))

    :inline t
    :no-function t
    ///

    (defthm-signed-byte-p add-to-*ip-is-i48p
      :hyp (and (integerp *ip)
                (<= -140737488355328 *ip)
                (< *ip 140737488355328)
                (integerp delta))
      :bound 48
      :concl (mv-nth 1 (add-to-*ip proc-mode *ip delta x86))
      :gen-type t
      :gen-linear t)

    (encapsulate ()
      (local (include-book "kestrel/arithmetic-light/expt2" :dir :system))
      (defthm signed-byte-p-of-mv-nth-1-of-add-to-*ip
        (implies (and (<= 48 size)
                      (integerp size)
                      (integerp *ip)
                      (integerp delta))
                 (signed-byte-p size
                                (mv-nth 1
                                        (add-to-*ip proc-mode *ip delta x86))))))

    ;; The following theorem is a rewrite rule version of the theorems
    ;; generated by the DEFTHM-SIGNED-BYTE-P just above. This rewrite rule is
    ;; somewhat inelegant, but without it some proofs fail. The proofs in
    ;; question are the ones that enable this rule explicitly, for example the
    ;; guard verification proof of TWO-BYTE-OPCODE-DECODE-AND-EXECUTE. The
    ;; proofs fail with subgoals about nested ADD-TO-*IPs being 48-bit signed
    ;; integers. Perhaps the reason for the failures is that the type
    ;; prescription and linear rules generated by the DEFTHM-SIGNED-BYTE-P
    ;; above are not triggered on the outer ADD-TO-*IPs of the nests because no
    ;; hypotheses about the inner ADD-TO-*IPs are available in the current
    ;; proof context. With a rewrite rule, instead, the prover is able to
    ;; backchain. We should see if we arrange things so that we can avoid this
    ;; rewrite rule. We leave it disabled by default so it's more clear where
    ;; it's needed.
    (defruled add-to-*ip-is-i48p-rewrite-rule
      (implies
       (and (integerp *ip)
            (<= -140737488355328 *ip)
            (< *ip 140737488355328)
            (integerp delta))
       (and (integerp (mv-nth 1 (add-to-*ip proc-mode *ip delta x86)))
            (rationalp (mv-nth 1 (add-to-*ip proc-mode *ip delta x86)))
            (<= -140737488355328 (mv-nth 1 (add-to-*ip proc-mode *ip delta x86)))
            (< (mv-nth 1 (add-to-*ip proc-mode *ip delta x86)) 140737488355328)
            ;; The following allow us to disable signed-byte-p in places where
            ;; add-to-*ip is followed by a check for canonical addresses.
            (signed-byte-p 48 (mv-nth 1 (add-to-*ip proc-mode *ip delta x86)))
            (signed-byte-p 64 (mv-nth 1 (add-to-*ip proc-mode *ip delta x86))))))

    (defrule add-to-*ip-rationalp-type
      (implies (and (rationalp *ip)
                    (rationalp delta))
               (rationalp (mv-nth 1 (add-to-*ip proc-mode *ip delta x86))))
      :rule-classes :type-prescription)

    (defrule mv-nth-0-of-add-to-*ip-when-64-bit-modep
      (equal (mv-nth 0 (add-to-*ip #.*64-bit-mode* *ip delta x86))
             (if (canonical-address-p (+ *ip delta))
                 nil
               (list
                :non-canonical-instruction-pointer (+ *ip delta)))))

    (defrule mv-nth-1-of-add-to-*ip-when-64-bit-modep
      (equal (mv-nth 1 (add-to-*ip #.*64-bit-mode* *ip delta x86))
             (if (canonical-address-p (+ *ip delta))
                 (+ *ip delta)
               0)))

    (defthm-unsigned-byte-p mv-nth-1-of-add-to-*ip-when-compatibility-modep
      :hyp (and (not (equal proc-mode #.*64-bit-mode*))
                (integerp (+ *ip delta))
                (not (mv-nth 0
                             (add-to-*ip
                              proc-mode *ip delta x86))))
      :bound 32
      :concl (mv-nth 1 (add-to-*ip proc-mode *ip delta x86))
      :gen-linear t
      :gen-type t))

  (define write-*ip ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
                     (*ip       :type (signed-byte #.*max-linear-address-size*))
                     x86)
    :returns (x86-new x86p
                      :hyp (x86p x86)
                      :hints (("Goal" :in-theory (e/d () (force (force))))))

    :guard (if (equal proc-mode #.*64-bit-mode*)
               t
             ;; Could strengthen the following, based on cs.d value...
             (unsigned-byte-p 32 *ip)
             ;; (b* (((the (unsigned-byte 16) cs-attr)
             ;;       (xr :seg-hidden-attr #.*cs* x86))
             ;;      (cs.d
             ;;       (code-segment-descriptor-attributesBits->d cs-attr)))
             ;;   (case cs.d
             ;;     (0 (unsigned-byte-p 16 *ip))
             ;;     (otherwise (unsigned-byte-p 32 *ip))))
             )

    :parents (instruction-pointer-operations)
    :short "Write an instruction pointer into the register RIP, EIP, or IP."
    :long
    "<p>
     In 64-bit mode, a 64-bit instruction pointer is written into the full RIP.
     Since, in the model, this is a 48-bit signed integer,
     this function consumes a 48-bit signed integer.
     </p>
     <p>
     In 32-bit mode, the instruction pointer is 32 or 16 bits
     based on the CS.D bit, i.e. the D bit of the current code segment descriptor.
     In these cases, the argument to this function should be
     a 32-bit or 16-bit unsigned integer, which is also a 48-bit signed integer.
     </p>
     <p>
     See AMD manual, Oct'13, Vol. 1, Sec. 2.2.4 and Sec. 2.5.
     AMD manual, Apr'16, Vol. 2, Sec 4.7.2.,
     and Intel manual, Mar'17, Vol. 1, Sec. 3.6.
     </p>
     <p>
     According to Intel manual, Mar'17, Vol. 1, Table 3-1,
     it seems that
     when writing a 32-bit instruction pointer (EIP)
     the high 32 bits of RIP should be set to 0,
     and when writing a 16-bit instruction pointer (IP)
     the high 48 bits of RIP should be left unmodified;
     since in our model the RIP is 48 bits,
     the above applies to the high 16 and 32 bits, respectively.
     The pseudocode for the JMP instruction in Intel manual, Mar'17, Vol. 2
     shows an assignment @('EIP <- tempEIP AND 0000FFFFh') for the 16-bit case,
     which seems to imply that
     the high 32 (or 16, in our model) bits are left unmodified
     and the high 16 bits of EIP are set to 0,
     which would contradict Table 3-1;
     the pseudocode for some other instructions
     that directly write the instruction pointer (e.g. RET and Jcc)
     show similar assignments.
     However, it is possible that this assignment has a typo and should be
     @('IP <- tempEIP AND 0000FFFFh') instead,
     which would be consistent with Table 3-1.
     But we also note that the pseudocode for the JMP instruction
     shows an assignment @('EIP <- tempEIP') for the 32-bit case,
     which seems to imply that
     the high 32 (or 16, in our model) bits are left unmodified,
     which would contradict Table 3-1.
     The AMD manuals do not show pseudocode for these instructions,
     and AMD manual, Oct'13, Vol. 1, Fig. 2-10
     (which is somewhat analogous to Intel's Table 3-1)
     shows the high bits simply grayed out;
     so the AMD manuals do not provide disambiguation help.
     It is also possible that Table 3-1 has a typo and should say
     that a 16-bit instruction pointer is zero-extended,
     but that is not quite consistent with the pseudocode assignments to EIP,
     which seem to imply that the high bits are untouched.
     Table 3-1 is under a section titled
     `Address Calculation in 64-Bit Mode',
     which may suggest that the table may not apply to 32-bit mode,
     but then it is not clear how it would just apply to 64-bit mode.
     For now, we decide to have this function follow Intel's Table 3-1,
     but we may revise that if we manage to resolve these ambiguities.
     We also note that Intel's Table 3-1 is consistent with the way in which
     32-bit and 16-bit values are written to general-purpose registers
     (even though RIP/EIP/IP is not a general-purpose register);
     see @(tsee wr32) and @(tsee wr16).
     </p>
     <p>
     This function should be always called
     with an instruction pointer of the right type
     (48-bit signed, 32-bit unsigned, or 16-bit unsigned)
     based on the mode and code segment.
     We may add a guard to ensure that in the future,
     but for now in the code below
     we coerce the instruction pointer to 32 and 16 bits as appropriate,
     to verify guards;
     these coercions are expected not to change
     the argument instruction pointer.
     </p>"

    :prepwork
    ((local
      (in-theory (e/d ()
                      (bitops::logand-with-bitmask
                       bitops::logand-with-negated-bitmask))))

     (local
      (defthm logtail-logbitp-lemma
        (equal (logand 1 (logtail n x))
               (bool->bit (logbitp n x)))
        :hints (("Goal" :in-theory (e/d* (bitops::ihsext-inductions
                                          bitops::ihsext-recursive-redefs)
                                         ()))))))

    :guard-hints (("Goal" :in-theory (e/d (loghead-to-logand)
                                          (unsigned-byte-p))))

    (case proc-mode

      (#.*64-bit-mode*
       (!rip *ip x86))

      ((#.*compatibility-mode* #.*protected-mode*)
       (b* ((cs-attr (the (unsigned-byte 16) (seg-hidden-attri #.*cs* x86)))
            (cs.d (code-segment-descriptor-attributesBits->d cs-attr)))
         (if (= cs.d 1)
             (mbe :logic (!rip (n32 *ip) x86)
                  :exec (!rip (the (unsigned-byte 32) *ip) x86))
           (b* ((rip (the (signed-byte #.*max-linear-address-size*)
                       (rip x86)))
                ((the (signed-byte #.*max-linear-address-size*) rip-new)
                 (mbe :logic (part-install (n16 *ip) rip :low 0 :width 16)
                      :exec (logior (logand #ux-1_0000  rip)
                                    (logand #uxFFFF *ip)))))
             (!rip rip-new x86)))))

      (otherwise
       ;; Unimplemented for other modes!
       x86))
    :inline t
    :no-function t
    ///

    (defrule write-*ip-when-64-bit-modep
      (equal (write-*ip #.*64-bit-mode* *ip x86)
             (!rip *ip x86)))))

;; ======================================================================

(defsection stack-pointer-operations
  :parents (decoding-and-spec-utils)
  :short "Operations to manipulate stack pointers."

  (define select-stack-address-size
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     x86)
    :returns (size (member-equal size '(2 4 8)))
    :parents (stack-pointer-operations)
    :short "Address size of the stack, in bytes."
    :long
    "<p>
     This is the @('StackAddrSize') attribute
     in Intel manual, June 2026, Vol. 2, Sec. 3.1.1.9,
     which is also called @('StackAddressSize') or @('StackSize')
     in the pseudocode of some instructions that operate on the stack.
     </p>
     <p>
     In 64-bit mode, the stack address size is always 64 bits.
     In 32-bit mode, it is 32 or 16 bits,
     based on the SS.B bit,
     i.e. the B bit of the current stack segment descriptor.
     See Intel manual, Jun 2026, Vol. 1, Sec. 6.2.3 and Sec. 6.2.5,
     and AMD manual, Jun'23, Vol. 2, Sec. 2.4.5 and Sec. 4.7.3.
     The address-size override prefix does not affect
     the stack address size (see @(tsee read-*sp)).
     </p>"
    (case proc-mode
      (#.*64-bit-mode* 8)
      ((#.*compatibility-mode* #.*protected-mode*)
       (b* (((the (unsigned-byte 16) ss-attr) (seg-hidden-attri #.*ss* x86))
            (ss.b (data-segment-descriptor-attributesBits->d/b ss-attr)))
         (if (= ss.b 1) 4 2)))
      (otherwise
       ;; Unimplemented for other modes,
       ;; but we return the stack address size of
       ;; real-address and virtual-8086 modes (i.e. 16 bits),
       ;; to keep the return type of this function simple.
       2))
    :inline t
    :no-function t
    ///

    (defrule select-stack-address-size-when-64-bit-modep
      (equal (select-stack-address-size #.*64-bit-mode* x86) 8))

    (defrule select-stack-address-size-lower-bound
      (<= 2 (select-stack-address-size proc-mode x86))
      :rule-classes :linear)

    (defrule select-stack-address-size-upper-bound
      (<= (select-stack-address-size proc-mode x86) 8)
      :rule-classes :linear)

    (defrule member-equal-of-select-stack-address-size-1-2-4-8
      (member-equal (select-stack-address-size proc-mode x86)
                    '(1 2 4 8))))

  (define read-*sp ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
                    x86)
    :returns (*sp i64p :hyp (x86p x86))
    :parents (stack-pointer-operations)
    :short "Read the stack pointer from the register RSP, ESP, or SP."
    :long
    "<p>
     In 64-bit mode, a 64-bit stack pointer is read from the full RSP.
     Since, in the model, this is a 64-bit signed integer,
     this function returns a 64-bit signed integer.
     </p>
     <p>
     In 32-bit mode, a 32-bit or 16-bit stack pointer is read from
     ESP (i.e. the low 32 bits of RSP)
     or SP (i.e. the low 16 bits of RSP),
     based on the SS.B bit,
     i.e. the B bit of the current stack segment register.
     Either way, this function returns an unsigned 32-bit or 16-bit integer,
     which is also a signed 64-bit integer.
     </p>
     <p>
     See Intel manual, Mar'23, Vol. 1, Sec. 6.2.3 and Sec. 6.2.5,
     and AMD manual, Jun'23, Vol. 2, Sec 2.4.5 and Sec. 4.7.3.
     The actual size of the value returned by this function
     is @('StackAddrSize'),
     introduced in Intel manual, Dec'23, Vol. 2, Sec. 3.1.1.9.
     </p>
     <p>
     In 32-bit mode, the address-size override prefix (if present)
     should not affect the stack address size.
     It does not seem to make sense
     to change the stack address size on a per-instruction basis.
     </p>"
    (b* ((*sp (the (signed-byte 64) (rgfi #.*rsp* x86))))
      (case proc-mode
        (#.*64-bit-mode*
         *sp)
        ((#.*compatibility-mode* #.*protected-mode*)
         (b* (((the (unsigned-byte 16) ss-attr) (seg-hidden-attri #.*ss* x86))
              (ss.b (data-segment-descriptor-attributesBits->d/b ss-attr)))
           (if (= ss.b 1)
               (n32 *sp)
             (n16 *sp))))
        (otherwise
         ;; Unimplemented for other modes!
         0)))
    :inline t
    :no-function t
    ///

    (defthm-signed-byte-p read-*sp-is-i64p
      :hyp (x86p x86)
      :bound 64
      :concl (read-*sp proc-mode x86)
      :gen-type t
      :gen-linear t)

    (defrule read-*sp-when-64-bit-modep
      (equal (read-*sp #.*64-bit-mode* x86) (rgfi *rsp* x86)))

    (defthm-unsigned-byte-p read-*sp-when-not-64-bit-modep
      :hyp (not (equal proc-mode #.*64-bit-mode*))
      :bound 32
      :concl (read-*sp proc-mode x86)
      :gen-type t
      :gen-linear t))

  (define check-*sp ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
                     (*sp :type (signed-byte 64))
                     x86)
    :returns flg
    :parents (stack-pointer-operations)
    :short "Check that a stack pointer is canonical or within the stack segment."
    :long
    "<p>
     In 64-bit mode, we check whether the stack pointer is a canonical address;
     in 32-bit mode, we check whether it is within the segment limit.
     If the check is satisfied, this function returns @('nil');
     otherwise, it returns an error flag.
     </p>
     <p>
     Note that a stack segment may be expand-down or expand-up
     (see Intel manual, Mar'17, Vol. 3, Sec. 3.4.5.1),
     so the check needs to cover these two cases.
     See @(tsee segment-base-and-bounds) and @(tsee ea-to-la).
     </p>
     <p>
     This check is made by @(tsee add-to-*sp), in 32-bit mode only,
     on the stack pointer that it calculates;
     and by @(tsee x86-enter), in both modes,
     on the stack pointer with which it ends.
     </p>"
    (case proc-mode
      (#.*64-bit-mode*
       (if (mbe :logic (canonical-address-p *sp)
                :exec (and (<= #.*-2^47* *sp)
                           (< *sp #.*2^47*)))
           nil
         (list :non-canonical-stack-address *sp)))
      ((#.*compatibility-mode* #.*protected-mode*)
       (b* (((the (unsigned-byte 32) ss.limit)
             (seg-hidden-limiti #.*ss* x86))
            ((the (unsigned-byte 16) ss-attr)
             (seg-hidden-attri #.*ss* x86))
            (ss.b (data-segment-descriptor-attributesBits->d/b ss-attr))
            (ss.e (data-segment-descriptor-attributesBits->e ss-attr))
            (ss-lower (if (= ss.e 1) (1+ ss.limit) 0))
            (ss-upper (if (= ss.e 1)
                          (if (= ss.b 1)
                              #xffffffff
                            #xffff)
                        ss.limit))
            ((unless (and (<= ss-lower *sp)
                          (<= *sp ss-upper)))
             (list :out-of-segment-stack-address *sp ss-lower ss-upper)))
         nil))
      (otherwise
       (list :unimplemented-proc-mode proc-mode)))
    :inline t
    :no-function t
    ///

    (defrule check-*sp-when-64-bit-modep
      (equal (check-*sp #.*64-bit-mode* *sp x86)
             (if (canonical-address-p *sp)
                 nil
               (list :non-canonical-stack-address *sp)))))

  (define add-to-*sp ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
                      (*sp   :type (signed-byte 64))
                      (delta :type (signed-byte 64))
                      x86)
    :returns (mv flg
                 (*sp+delta i64p))
    :parents (stack-pointer-operations)
    :short "Add a specified amount to a stack pointer."
    :long
    "<p>
     The amount may be positive (increment) or negative (decrement).
     This just calculates the new stack pointer value,
     without storing it into the register RSP, ESP, or SP.
     The starting value is the result of @(tsee read-*sp)
     or a previous invocation of @(tsee add-to-*sp).
     </p>
     <p>
     The increment or decrement is modular:
     64 bits in 64-bit mode,
     and either 32 or 16 bits in 32-bit mode (depending on the SS.B bit).
     Since our model uses signed 64-bit addresses, we use @(tsee i64) for them,
     while we use @(tsee n32) or @(tsee n16) for 32-bit and 16-bit addresses.
     </p>
     <p>
     In 64-bit mode, the result is not checked,
     and thus it may be a non-canonical address.
     What the processor checks, in general, is not the stack pointer,
     but the addresses of the bytes that are read from or written to the stack:
     an exception is caused by
     a memory reference that is not in canonical form
     (see Intel manual, Sep 2026, Volume 1, Section 3.3.7.1,
     and e.g. the exceptions of RET in Volume 2).
     For example, a POP of the 8 bytes that end at @('#x7fffffffffff')
     succeeds, and leaves the non-canonical @('#x800000000000') in RSP.
     The stack accesses are checked by
     @(tsee rme-size), @(tsee wme-size), and similar functions,
     and their errors are recorded by @(tsee stack-access-error).
     The stack pointer itself is checked only where
     an instruction calls for it: see @(tsee check-*sp).
     </p>
     <p>
     In 32-bit mode, we check whether the result is within the segment limit:
     see @(tsee check-*sp).
     If this check is not satisfied,
     this function returns an error flag (and 0 as new pointer),
     which causes the x86 model to stop execution with an error.
     It is not clear whether this check should be performed
     when the stack pointer is updated,
     or when the stack is eventually accessed through the updated pointer;
     the Intel and AMD manuals seem unclear in this respect.
     But since the failure of this check stops execution with an error,
     and it is in a way always ``safe'' to stop execution with an error
     (in the sense that the model provides no guarantees when this happens),
     for now we choose to perform this check here.
     </p>"
    (b* ((*sp+delta (the (signed-byte 65) (+ *sp delta))))
      (case proc-mode
        (#.*64-bit-mode*
         (mv nil (i64 *sp+delta)))
        ((#.*compatibility-mode* #.*protected-mode*)
         (b* (((the (unsigned-byte 16) ss-attr)
               (seg-hidden-attri #.*ss* x86))
              (ss.b (data-segment-descriptor-attributesBits->d/b ss-attr))
              (*sp+delta (if (= ss.b 1) (n32 *sp+delta) (n16 *sp+delta)))
              (flg (check-*sp proc-mode *sp+delta x86))
              ((when flg) (mv flg 0)))
           (mv nil *sp+delta)))
        (otherwise
         (mv (list :unimplemented-proc-mode proc-mode)
             0))))
    :inline t
    :no-function t
    ///

    (defthm-signed-byte-p add-to-*sp-is-i64p
      :bound 64
      :concl (mv-nth 1 (add-to-*sp proc-mode *sp delta x86))
      :gen-type t
      :gen-linear t)

    (defrule mv-nth-0-of-add-to-*sp-when-64-bit-modep
      (equal (mv-nth 0 (add-to-*sp #.*64-bit-mode* *sp delta x86))
             nil))

    (defrule mv-nth-1-of-add-to-*sp-when-64-bit-modep
      (equal (mv-nth 1 (add-to-*sp #.*64-bit-mode* *sp delta x86))
             (i64 (+ *sp delta))))

    (defthm-unsigned-byte-p mv-nth-1-of-add-to-*sp-when-compatibility-modep
      :hyp (and (not (equal proc-mode #.*64-bit-mode*))
                (integerp (+ *sp delta))
                (not (mv-nth 0 (add-to-*sp proc-mode *sp delta x86))))
      :bound 32
      :concl (mv-nth 1 (add-to-*sp proc-mode *sp delta x86))
      :hints (("Goal" :in-theory (e/d () (force (force)))))
      :gen-linear t
      :gen-type t))

  (define write-*sp ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
                     (*sp :type (signed-byte 64))
                     x86)
    :returns (x86-new x86p :hyp (x86p x86))
    :parents (stack-pointer-operations)

    :guard (if (equal proc-mode #.*64-bit-mode*)
               t
             ;; Could strengthen the following, based on ss.d.
             (unsigned-byte-p 32 *sp)
             ;; (b* (((the (unsigned-byte 16) ss-attr)
             ;;       (xr :seg-hidden-attr #.*ss* x86))
             ;;      (ss.d
             ;;       (data-segment-descriptor-attributesBits->d/b ss-attr)))
             ;;   (case ss.d
             ;;     (0 (unsigned-byte-p 16 *sp))
             ;;     (otherwise (unsigned-byte-p 32 *sp))))
             )

    :short "Write a stack pointer into the register RSP, ESP, or SP."
    :long
    "<p>
     In 64-bit mode, a 64-bit stack pointer is written into the full RSP.
     Since, in the model, this is a 64-bit signed integer,
     this function consumes a 64-bit signed integer.
     </p>
     <p>
     In 32-bit mode, the stack pointer is 32 or 16 bits based on the SS.B bit,
     i.e. the B bit of the current stack segment descriptor.
     In these cases, the argument to this function should be
     a 32-bit or 16-bit unsigned integer, which is also a 64-bit signed integer.
     </p>
     <p>
     See Intel manual, Mar'17, Vol. 1, Sec. 6.2.3 and Sec. 6.2.5,
     and AMD manual, Apr'16, Vol. 2, Sec 2.4.5 and Sec. 4.7.3.
     The actual size of the value consumed by this function
     should be @('StackAddrSize'),
     introduced in Intel manual, Mar'17, Vol. 2, Sec. 3.1.1.9.
     </p>
     <p>
     The pseudocode of stack instructions like PUSH
     in Intel manual, Mar'17, Vol. 2
     show assignments of the form
     @('RSP <- ...'), @('ESP <- ...'), and @('SP <- ...')
     based on the stack address size.
     This may suggests that
     when the stack address size is 32
     the assignment to ESP leaves the high 32 bits of RSP unchanged,
     and when the stack address size is 16
     the assignment to SP leaves the high 48 bits of RSP unchanged.
     However,
     as explained in the documentation of @(tsee wr32) and @(tsee wr16),
     normally writing to the low 32 bits of a general-purpose register
     (which RSP/ESP/SP is) zeros the high 32 bits,
     while writing the low 16 bits leaves the high 48 bits unchanged.
     Thus, we follow this requirement also when writing RSP/ESP/SP implicitly,
     via stack manipulation instructions like PUSH that use
     this @(tsee write-*sp) function to update the stack pointer register.
     </p>
     <p>
     This function should be always called
     with a stack pointer of the right type
     (64-bit signed, 32-bit unsigned, or 16-bit unsigned)
     based on the stack address size.
     We may add a guard to ensure that in the future,
     but for now in the code below
     we coerce the stack pointer to 32 and 16 bits as appropriate,
     to verify guards;
     these coercions are expected not to change the argument stack pointer.
     </p>"

    :prepwork
    ((local
      (in-theory (e/d ()
                      (bitops::logand-with-bitmask
                       bitops::logand-with-negated-bitmask))))

     (local
      (defthm logtail-logbitp-lemma
        (equal (logand 1 (logtail n x))
               (bool->bit (logbitp n x)))
        :hints (("Goal" :in-theory (e/d* (bitops::ihsext-inductions
                                          bitops::ihsext-recursive-redefs)
                                         ()))))))

    :guard-hints (("Goal" :in-theory (e/d (loghead-to-logand)
                                          (unsigned-byte-p))))

    (case proc-mode
      (#.*64-bit-mode*
       (!rgfi #.*rsp* *sp x86))
      ((#.*compatibility-mode* #.*protected-mode*)
       (b* (((the (unsigned-byte 16) ss-attr) (seg-hidden-attri #.*ss* x86))
            (ss.b (data-segment-descriptor-attributesBits->d/b ss-attr)))
         (if (= ss.b 1)
             (mbe :logic (!rgfi #.*rsp* (n32 *sp) x86)
                  :exec (!rgfi #.*rsp* (the (unsigned-byte 32) *sp) x86))
           (b* (((the (signed-byte 64) rsp) (rgfi #.*rsp* x86))
                ((the (signed-byte 64) rsp-new)
                 (mbe :logic (part-install (n16 *sp) rsp :low 0 :width 16)
                      :exec (logior (logand #ux-1_0000  rsp)
                                    (logand #xFFFF *sp)))))
             (!rgfi #.*rsp* rsp-new x86)))))
      (otherwise
       ;; Unimplemented for other modes!
       x86))
    :inline t
    :no-function t
    ///

    (defrule write-*sp-when-64-bit-modep
      (equal (write-*sp #.*64-bit-mode* *sp x86)
             (!rgfi #.*rsp* *sp x86))))

  (define stack-access-error (ctx flg x86)
    :returns (x86 x86p :hyp (x86p x86))
    :parents (stack-pointer-operations)
    :short "Record the failure of a read from or write to the stack,
            given the error flag returned by the access."
    :long
    "<p>
     This function concerns the pushes onto and pops from the stack
     (e.g. in PUSH, POP, CALL, RET),
     whose effective addresses are derived from
     the stack pointer RSP, ESP, or SP;
     it also concerns the reads that ENTER makes
     via the frame pointer RBP, EBP, or BP.
     It is called when one of these accesses
     returns a non-@('nil') error flag @('flg').
     It does not concern the memory operands of instructions,
     whose effective address is normally calculated
     by @(tsee x86-effective-addr):
     these may be in the stack segment too,
     even with the stack pointer as base register (e.g. @('[rsp+8]')),
     but their errors are not recorded by this function.
     This is a limitation of the model:
     according to Intel manual, Sep 2026, Volume 1, Section 3.3.7.1 and Table 3-5,
     and to the exceptions of instructions like ADD in Volume 2,
     the memory operands that reference the SS segment also cause #SS(0)
     when their bytes are not all at canonical addresses (in 64-bit mode)
     or not all within the stack segment (in 32-bit mode),
     but the model currently records these errors as model errors.
     The @('ctx') argument is the context of the caller,
     which goes into the error object that is recorded
     (see @(see error-objects)).
     </p>
     <p>
     A stack fault, i.e. #SS(0), is recorded
     if the error flag says that
     the accessed bytes are not all at canonical addresses (in 64-bit mode)
     or not all within the stack segment (in 32-bit mode).
     In 64-bit mode,
     if the first byte is not at a canonical address,
     the error flag is a list that starts with @(':non-canonical-address'),
     returned by @(tsee ea-to-la);
     if instead the first byte is at a canonical address
     but a subsequent byte is not,
     the error flag is one of the symbols
     @('rml16'), @('rml32'), @('rml64'),
     @('wml16'), @('wml32'), @('wml64'),
     returned by the function with the same name.
     In 32-bit mode,
     the error flag is a list that starts with @(':segment-limit-fail'),
     returned by @(tsee ea-to-la).
     </p>
     <p>
     An alignment check fault, i.e. #AC(0), is recorded
     if the error flag is a list
     that starts with @(':unaligned-linear-address'),
     returned by @(tsee rme-size), @(tsee wme-size), and similar functions
     when alignment checking is enabled
     and the address is not suitably aligned.
     </p>
     <p>
     Those functions make the checks mentioned above in a fixed order,
     and return the error flag of the first one that fails:
     first the checks made by @(tsee ea-to-la),
     then the alignment check,
     and finally the checks made by @('rml16') etc.
     So an access that fails more than one check
     does not always result in #SS(0).
     If alignment checking is enabled and the address is not suitably aligned,
     #SS(0) is still recorded
     when the first byte is not at a canonical address (in 64-bit mode)
     or the bytes are not all within the stack segment (in 32-bit mode);
     but #AC(0) is recorded, in 64-bit mode,
     when the first byte is at a canonical address
     and a subsequent byte is not.
     A stack access of the latter kind is never suitably aligned,
     because its size, and thus its alignment, is 2, 4, or 8 bytes:
     thus, it results in #SS(0) only if alignment checking is disabled.
     Intel manual, Sep 2026, Volume 3, Section 7.9
     prioritizes the events that may be pending at an instruction boundary,
     but says that it does not specify the prioritization of the faults
     that arise during instruction execution, which include #SS and #AC.
     </p>
     <p>
     In all the other cases, a model error is recorded,
     in the @('ms') field.
     This includes the case of a page fault, whose error flag is @('t'):
     in that case, @(tsee page-fault-exception) has already added
     the page fault to the @('fault') field,
     which therefore must not be replaced here,
     so that the page fault can be delivered (see @('handle-faults')).
     </p>
     <p>
     The error flag that starts with @(':out-of-segment-stack-address')
     is returned by @(tsee add-to-*sp), in 32-bit mode, not by a stack access.
     It is handled here, as a stack fault,
     because @(tsee x86-enter) merges
     the error flags of some of its calls of @(tsee add-to-*sp)
     with the error flags of its stack accesses.
     </p>"
    (cond ((or (and (consp flg)
                    (member-eq (car flg) '(:non-canonical-address
                                           :segment-limit-fail
                                           ;; from ADD-TO-*SP, via ENTER:
                                           :out-of-segment-stack-address)))
               (member-eq flg '(rml16 rml32 rml64 wml16 wml32 wml64)))
           (!!fault-fresh :ss 0 :stack-access flg)) ;; #SS(0)
          ((and (consp flg)
                (eq (car flg) :unaligned-linear-address))
           (!!fault-fresh :ac 0 :stack-access flg)) ;; #AC(0)
          (t
           ;; This includes a page fault, whose flag is T: it is already
           ;; in the FAULT field, which must not be replaced here.
           (!!ms-fresh :stack-access flg)))))

;; ======================================================================

(define select-address-size ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
                             (p4? booleanp)
                             (x86 x86p))
  :prepwork
  ((local (in-theory (e/d () (force (force))))))
  :returns (address-size (member-equal address-size '(2 4 8)))
  :inline t
  :no-function t
  :parents (decoding-and-spec-utils)
  :short "Address size of an instruction, in bytes."
  :long
  "<p>
   This is based on AMD manual, Dec'17, Volume 3, Table 1-3,
   and AMD manual, Dec'17, Volume 2, Sections 4.7 and 4.8.
   </p>
   <p>
   In 64-bit mode, the address size is
   64 bits if there is no address override prefix,
   32 bits if there is an address override prefix.
   In 32-bit mode, the address size is
   32 bits if either
   (i) the default address size is 32 bits
   and there is no address override prefix, or
   (ii) the default address size is 16 bits
   and there is an eddress override prefix;
   otherwise, the address size is 16 bits.
   In 32-bit mode,
   the default address size is determined by the CS.D bit of the code segment:
   32 bits if CS.D is 1, 16 bits if CS.D is 0.
   </p>
   <p>
   The boolean argument of this function
   indicates whether there is an override prefix or not.
   </p>"
  (case proc-mode
    (#.*64-bit-mode* (if p4? 4 8))
    ((#.*compatibility-mode* #.*protected-mode*)
     (b* (((the (unsigned-byte 16) cs-attr) (seg-hidden-attri #.*cs* x86))
          (cs.d (code-segment-descriptor-attributesBits->d cs-attr)))
       (if (= cs.d 1) (if p4? 2 4) (if p4? 4 2))))
    (otherwise
     ;; Use a dummy size of 2 bytes for unimplemented modes.
     2))
  ///

  (defrule select-address-size-not-2-when-64-bit-modep
    (not (equal 2 (select-address-size #.*64-bit-mode* p4? x86))))

  (defrule select-address-size-leq-8
    (<= (select-address-size proc-mode p4? x86) 8)
    :rule-classes :linear)

  (encapsulate ()
    (local (include-book "kestrel/arithmetic-light/expt2" :dir :system))
    (defthm signed-byte-p-of-select-address-size
      (implies (and (<= 5 size)
                    (integerp size))
               (signed-byte-p size (select-address-size proc-mode p4? x86)))
      :hints (("Goal" :in-theory (enable signed-byte-p))))))

;; ======================================================================

(defsection effective-address-computations

  :parents (decoding-and-spec-utils)

  :short "Computing effective address using ModR/M, SIB bytes, and
  displacement bytes present in the instruction"

  (local (xdoc::set-default-parents effective-address-computations))

  ;; Alignment checks are only carried out in data (or stack)
  ;; accesses, and not in code fetches or system segment accesses.
  ;; Since these functions are used during code fetching, we call all
  ;; r*me* functions with check-alignment? nil.

  (define x86-effective-addr-from-sib
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     (temp-rip  :type (signed-byte #.*max-linear-address-size*))
     (rex-byte  :type (unsigned-byte 8) "REX byte")
     (mod       :type (unsigned-byte 2) "mod field of a ModR/M byte")
     (sib       :type (unsigned-byte 8) "SIB byte")
     x86)

    :guard (sib-p sib)
    :guard-hints (("Goal"
                   :use ((:instance bitops::unsigned-byte-p-incr
                                    (a 3)
                                    (b 4)
                                    (x (sib->base sib))))
                   :in-theory (e/d ()
                                   (unsigned-byte-p
                                    bitops::unsigned-byte-p-incr))))

    :short "Calculates effective address when SIB is present."
    :long "<p>Source: Intel Vol. 2A, Table 2-3.</p>
           <p>Also see Intel Vol. 2A, Table 2-2 and Figure 2-6.</p>
           <p>In 64-bit mode,
           we use @('rgfi') to read bases as signed linear addresses,
           which encode canonical linear addresses,
           which are also effective addresses in 64-bit mode.
           In 32-bit mode,
           we use @('rr32') to read bases as unsigned effective addresses.</p>
           <p>In 64-bit mode,
           we use @('rgfi') to read indices as signed 64-bit values.
           In 32-bit mode,
           we limit them to signed 32-bit values.</p>
           <p>Note that, in 32-bit mode,
           we call this function only when the address size is 32 bits.
           When the address size is 16 bits, there is no SIB byte:
           See Intel Vol. 2 Table 2-1.</p>
           <p>The displacement is read as a signed values:
           see AMD manual, Dec'17, Volume 3, Section 1.5.</p>"

    :returns (mv flg
                 (non-truncated-memory-address
                  integerp :hyp (and (force (x86p x86))
                                     (integerp temp-rip))
                  :rule-classes :type-prescription)
                 disp
                 (increment-RIP-by natp :rule-classes :type-prescription)
                 (x86 x86p :hyp (force (x86p x86))))

    :prepwork ((local (in-theory (e/d (rime-size riml-size)
                                      (unsigned-byte-p)))))

    (b* (((the (unsigned-byte 3) b) (sib->base sib))
         (check-alignment? nil)
         ((mv flg base displacement nrip-bytes x86)

          (case mod

            (0 (if (equal b 5)
                   (b* (((mv ?flg0 dword x86)
                         (rime-size-opt
                          proc-mode 4 temp-RIP #.*cs* :x check-alignment? x86
                          :mem-ptr? nil)) ;; sign-extended
                        ((when flg0)
                         (mv (cons flg0 'rime-size-opt-error) 0 0 0 x86)))
                     (mv nil 0 dword 4 x86))
                 (mv nil
                     (if (equal proc-mode #.*64-bit-mode*)
                         (rgfi (reg-index b rex-byte #.*b*) x86)
                       (rr32 b x86)) ; rex-byte is 0 in 32-bit mode
                     0
                     0
                     x86)))

            (1 (b* (((mv ?flg1 byte x86)
                     (rime-size-opt proc-mode 1 temp-RIP #.*cs* :x check-alignment? x86
                                :mem-ptr? nil)) ;; sign-extended
                    ((when flg1)
                     (mv (cons flg1 'rime-size-opt-error) 0 0 0 x86)))
                 (mv nil
                     (if (equal proc-mode #.*64-bit-mode*)
                         (rgfi (reg-index b rex-byte #.*b*) x86)
                       (rr32 b x86)) ; rex-byte is 0 in 32-bit mode
                     byte
                     1
                     x86)))

            (2 (b* (((mv ?flg2 dword x86)
                     (rime-size-opt proc-mode 4 temp-RIP #.*cs* :x check-alignment? x86
                                :mem-ptr? nil)) ;; sign-extended
                    ((when flg2)
                     (mv (cons flg2 'rime-size-opt-error) 0 0 0 x86)))
                 (mv nil
                     (if (equal proc-mode #.*64-bit-mode*)
                         (rgfi (reg-index b rex-byte #.*b*) x86)
                       (rr32 b x86)) ; rex-byte is 0 in 32-bit mode
                     dword
                     4
                     x86)))

            (otherwise ;; can't happen: (< mod 3)
             (mv 'mod-can-not-be-anything-other-than-0-1-or-2 0 0 0 x86))))

         (ix ;; use REX-BYTE prefix (cf. Intel Vol. 2, Table 2-4)
          (reg-index (sib->index sib) rex-byte #.*x*))

         (index (case ix ; Intel Vol. 2, Figure 2-6
                  (4 0)  ; no index register; "none" in Intel Table 2-3
                  (otherwise (if (equal proc-mode #.*64-bit-mode*)
                                 (rgfi ix x86)
                               (i32 (rgfi ix x86)))))) ; 32-bit signed index

         (scale (the (unsigned-byte 2) (sib->scale sib)))
         (scaled-index (ash index scale))

         (effective-addr (+ base scaled-index)))

      (mv flg effective-addr displacement nrip-bytes x86))

    ///

    (defthm x86-effective-addr-from-sib-returns-integerp-displacement
      (implies (x86p x86)
               (integerp
                (mv-nth 2 (x86-effective-addr-from-sib
                           proc-mode temp-RIP rex-byte mod sib x86))))
      :rule-classes (:rewrite :type-prescription)
      :hints (("Goal" :in-theory (e/d (rime-size riml-size) ()))))

    (defthm x86-effective-addr-from-sib-returns-<=-increment-rip-bytes
      (<= (mv-nth 3 (x86-effective-addr-from-sib
                     proc-mode temp-RIP rex-byte mod sib x86))
          4)
      :hints (("Goal" :in-theory (e/d (rime-size riml-size) ())))
      :rule-classes :linear))

  (encapsulate
    ()
    (local (include-book "arithmetic-5/top" :dir :system))

    (defthm logext-loghead-identity
      (implies (signed-byte-p n x)
               (equal (logext n (loghead n x)) x))
      :hints (("Goal" :in-theory (e/d (logext loghead logapp logbitp) ())))))

  (define x86-effective-addr-16-disp
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     (temp-rip  :type (signed-byte   #.*max-linear-address-size*) )
     (mod       :type (unsigned-byte 2) "mod field of ModR/M byte")
     x86)
    :guard (2bits-p mod)
    :returns (mv flg
                 (disp i16p
                       :hyp (x86p x86)
                       :hints (("Goal" :in-theory (enable rime-size))))
                 (increment-rip-by natp)
                 (x86 x86p :hyp (x86p x86)))
    :short "Calculate the displacement for
            16-bit effective address calculation."
    :long
    "<p>
     This is according to Intel manual, Mar'17, Vol. 2, Table 2-1.
     </p>
     <p>
     The displacement is absent (i.e. 0) when Mod is 00b.
     An exception to this is when R/M is 110b,
     in which case there is a 16-bit displacement that is added to the index.
     This case is not handled by this function,
     but is instead handled in
     its caller function @(tsee x86-effective-addr-16).
     </p>
     <p>
     The displacement is a signed 8-bit value when Mod is 01b.
     The displacement is a signed 16-bit value when Mod is 10b.
     This function is not called when Mod is 11b.
     </p>
     <p>
     If an error occurs when trying to read the displacement,
     0 is returned as displacement,
     but the caller ignores the returned displacement given the error.
     </p>
     <p>
     This function is called only when the address size is 16 bits.
     </p>"
    (case mod
      (0 (mv nil 0 0 x86))
      (1 (b* (((mv flg byte x86)
               (rime-size-opt proc-mode 1 temp-rip #.*cs* :x nil x86 :mem-ptr? nil))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil byte 1 x86)))
      (2 (b* (((mv flg word x86)
               (rime-size-opt proc-mode 2 temp-rip #.*cs* :x nil x86 :mem-ptr? nil))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil word 2 x86)))
      (otherwise ; shouldn't happen
       (mv 'mod-value-wrong 0 0 x86)))
    ///

    (more-returns
     (disp integerp
           :hyp (x86p x86)
           :name integerp-of-x86-effective-addr-16-disp.disp
           :rule-classes :type-prescription))

    (defthm mv-nth-2-x86-effective-addr-16-disp-<=-4
      (<= (mv-nth 2 (x86-effective-addr-16-disp proc-mode temp-RIP mod x86))
          4)
      :rule-classes :linear))

  (define x86-effective-addr-16
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     (temp-rip  :type (signed-byte   #.*max-linear-address-size*) )
     (r/m       :type (unsigned-byte 3) "r/m field of ModR/M byte")
     (mod       :type (unsigned-byte 2) "mod field of ModR/M byte")
     x86)
    :guard (and (2bits-p mod)
                (3bits-p r/m))
    :returns (mv flg
                 (address n16p)
                 (increment-rip-by natp)
                 (x86 x86p :hyp (x86p x86)))
    :short "Effective address calculation with 16-bit addressing."
    :long
    "<p>
     This is according to Intel manual, Mar'17, Vol. 2, Table 2-1.
     </p>
     <p>
     We assume that the additions in the table are modular,
     even though the documentation is not clear in that respect.
     So we simply apply @('n16') to the exact integer result.
     This is in analogy to the use of @('n32')
     for effective address calculation in 64-bit mode
     when there is an address size override prefix:
     see @(tsee x86-effective-addr-32/64).
     </p>"
    (case r/m
      (0 (b* ((bx (rr16 #.*rbx* x86))
              (si (rr16 #.*rsi* x86))
              ((mv flg disp increment-rip-by x86)
               (x86-effective-addr-16-disp proc-mode temp-rip mod x86))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil (n16 (+ bx si disp)) increment-rip-by x86)))
      (1 (b* ((bx (rr16 #.*rbx* x86))
              (di (rr16 #.*rdi* x86))
              ((mv flg disp increment-rip-by x86)
               (x86-effective-addr-16-disp proc-mode temp-rip mod x86))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil (n16 (+ bx di disp)) increment-rip-by x86)))
      (2 (b* ((bp (rr16 #.*rbp* x86))
              (si (rr16 #.*rsi* x86))
              ((mv flg disp increment-rip-by x86)
               (x86-effective-addr-16-disp proc-mode temp-rip mod x86))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil (n16 (+ bp si disp)) increment-rip-by x86)))
      (3 (b* ((bp (rr16 #.*rbp* x86))
              (di (rr16 #.*rdi* x86))
              ((mv flg disp increment-rip-by x86)
               (x86-effective-addr-16-disp proc-mode temp-rip mod x86))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil (n16 (+ bp di disp)) increment-rip-by x86)))
      (4 (b* ((si (rr16 #.*rsi* x86))
              ((mv flg disp increment-rip-by x86)
               (x86-effective-addr-16-disp proc-mode temp-rip mod x86))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil (n16 (+ si disp)) increment-rip-by x86)))
      (5 (b* ((di (rr16 #.*rdi* x86))
              ((mv flg disp increment-rip-by x86)
               (x86-effective-addr-16-disp proc-mode temp-rip mod x86))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil (n16 (+ di disp)) increment-rip-by x86)))
      (6 (case mod
           (0 (b* (((mv flg disp x86)
                    (rime-size-opt proc-mode 2 temp-rip #.*cs* :x nil x86
                               :mem-ptr? nil))
                   ((when flg) (mv flg 0 0 x86)))
                (mv nil (n16 disp) 2 x86)))
           (otherwise (b* ((bp (rr16 #.*rbp* x86))
                           ((mv flg disp increment-rip-by x86)
                            (x86-effective-addr-16-disp
                             proc-mode temp-rip mod x86))
                           ((when flg) (mv flg 0 0 x86)))
                        (mv nil (n16 (+ bp disp)) increment-rip-by x86)))))
      (7 (b* ((bx (rr16 #.*rbx* x86))
              ((mv flg disp increment-rip-by x86)
               (x86-effective-addr-16-disp proc-mode temp-rip mod x86))
              ((when flg) (mv flg 0 0 x86)))
           (mv nil (n16 (+ bx disp)) increment-rip-by x86)))
      (otherwise ; shouldn't happen
       (mv :r/m-out-of-range 0 0 x86)))
    ///

    (defthm-signed-byte-p i64p-mv-nth-1-x86-effective-addr-16
      :hyp t
      :bound 64
      :concl (mv-nth 1 (x86-effective-addr-16 proc-mode temp-RIP r/m mod x86))
      :gen-linear t
      :gen-type t)

    (defthm natp-mv-nth-2-x86-effective-addr-16
      (natp (mv-nth 2 (x86-effective-addr-16 proc-mode temp-RIP r/m mod x86)))
      :rule-classes :type-prescription)

    (defthm mv-nth-2-x86-effective-addr-16-<=-4
      (<= (mv-nth 2 (x86-effective-addr-16 proc-mode temp-RIP r/m mod x86))
          4)
      :rule-classes :linear))

  (define x86-effective-addr-32/64
    ((proc-mode      :type (integer 0 #.*num-proc-modes-1*))
     p4
     (temp-RIP       :type (signed-byte   #.*max-linear-address-size*) )
     (rex-byte       :type (unsigned-byte 8) "Rex byte")
     (r/m            :type (unsigned-byte 3) "r/m field of ModR/M byte")
     (mod            :type (unsigned-byte 2) "mod field of ModR/M byte")
     (sib            :type (unsigned-byte 8) "Sib byte")
     ;; num-imm-bytes is needed for computing the next RIP when
     ;; RIP-relative addressing is done.  Note that this argument is
     ;; only relevant when the operand addressing mode is I, i.e.,
     ;; when the operand value is encoded in subsequent bytes of the
     ;; instruction. For details, see *Z-addressing-method-info* in
     ;; x86isa/utils/decoding-utilities.lisp.
     (num-imm-bytes  :type (unsigned-byte 3)
                     "Number of immediate bytes (0, 1, 2, or 4)
                      that follow the sib (or displacement bytes, if any).")
     x86)

    :guard (and (2bits-p mod)
                (3bits-p r/m)
                (sib-p sib))
    :guard-hints (("Goal" :in-theory (e/d (n64-to-i64 rime-size) ())))

    ;; Returns the flag, the effective address (taking the SIB and
    ;; ModR/M bytes into account) and the number of bytes to increment
    ;; the temp-RIP by.
    :returns (mv
              flg
              i64p-memory-address
              increment-RIP-by
              (x86 x86p :hyp (force (x86p x86))))

    :short "Effective address calculation with 32-bit and 64-bit addressing."

    :long  "<p>Note that we do not add segment bases
    (such as the FS and GS bases, if FS and GS overrides are present)
    to the effective address computed in this function.
    Addition of those segment base addresses is a part of the
    segmentation process --- we handle that in the function @(see
    ea-to-la) that performs the segment address translation.</p>

    <p>Quoting from Intel Vol 1, Sec 3.3.7:</p>

       <p><em>In 64-bit mode, the effective address components are
       added and the effective address is truncated (See for example
       the instruction LEA) before adding the full 64-bit segment
       base. The base is never truncated, regardless of addressing
       mode in 64-bit mode.</em></p>

      <p>Quoting Intel Vol. 1 Sec. 3.3.7 (Address Calculations in
      64-Bit Mode):</p>

        <p><em>All 16-bit and 32-bit address calculations are
        zero-extended in IA-32e mode to form 64-bit addresses. Address
        calculations are first truncated to the effective address size
        of the current mode (64-bit mode or compatibility mode), as
        overridden by any address-size prefix. The result is then
        zero-extended to the full 64-bit address width. Because of
        this, 16-bit and 32-bit applications running in compatibility
        mode can access only the low 4 GBytes of the 64-bit mode
        effective addresses. Likewise, a 32-bit address generated in
        64-bit mode can access only the low 4 GBytes of the 64-bit
        mode effective addresses.</em></p>

    <p>Also: Intel Vol 1, Section 3.3.7 says that we need
    sign-extended displacements in effective address calculations. In
    Lisp, sign-extension is implicit.</p>

    <p>In 64-bit mode, instructions such as LEA use this function to
    compute the effective address.  LEA, at least, does not check
    whether the generated address is canonical or not, which is why we
    don't make the canonical-address-p check in this function.</p>

    <p>In 64-bit mode,
    we use @('rgfi-size') to read bases as signed linear addresses,
    which encode canonical linear addresses,
    which are also effective addresses in 64-bit mode.
    In 32-bit mode,
    we use @('rr32') to read bases as unsigned effective addresses.</p>"

    (b* (((mv flg addr displacement increment-RIP-by x86)

          (case mod

            (0
             (case r/m
               (4
                ;; Returns
                ;; (mv flg non-truncated-memory-address 0 increment-RIP-by x86)
                (x86-effective-addr-from-sib
                 proc-mode temp-RIP rex-byte mod sib x86))
               (5
                (if (equal proc-mode #.*64-bit-mode*)
                    ;; RIP-relative addressing in 64-bit mode:
                    (b* (((mv ?flg0 dword x86)
                          ;; dword is the sign-extended displacement
                          ;; present in the instruction.
                          (rime-size-opt
                           #.*64-bit-mode* 4 temp-RIP #.*cs* :x nil x86
                           :mem-ptr? nil))
                         ;; next-rip is the rip of the next instruction.
                         ;; temp-RIP + 4 bytes of the displacement
                         ;; mentioned above + bytes of rest of the
                         ;; instruction (immediate bytes)
                         ((mv flg next-rip)
                          (add-to-*ip #.*64-bit-mode* temp-RIP
                                      (+ 4 num-imm-bytes)
                                      x86))
                         ((when flg) (mv flg 0 0 0 x86)))
                      (mv flg0 next-rip dword 4 x86))
                  ;; displacement only in 32-bit mode:
                  (b* (((mv flg dword x86)
                        ;; dword is the sign-extended displacement
                        ;; present in the instruction.
                        (rime-size-opt
                         proc-mode 4 temp-RIP #.*cs* :x nil x86 :mem-ptr? nil))
                       ((when flg) (mv flg 0 0 0 x86)))
                    (mv nil 0 dword 4 x86))))

               (otherwise
                (mv nil
                    (if (equal proc-mode #.*64-bit-mode*)
                        (rgfi (reg-index r/m rex-byte #.*b*) x86)
                      (rr32 r/m x86)) ; rex-byte is 0 in 32-bit mode
                    0
                    0
                    x86))))

            (1
             (case r/m
               (4
                ;; Returns
                ;; (mv flg non-truncated-memory-address 0 increment-RIP-by x86)
                (x86-effective-addr-from-sib
                 proc-mode temp-RIP rex-byte mod sib x86))

               (otherwise
                (b* (((mv ?flg2 byte2 x86)
                      (rime-size-opt proc-mode 1 temp-RIP #.*cs* :x nil x86
                                 :mem-ptr? nil)) ; sign-extended
                     (reg (if (equal proc-mode #.*64-bit-mode*)
                              (rgfi (reg-index r/m rex-byte #.*b*) x86)
                            (rr32 r/m x86)))) ; rex-byte is 0 in 32-bit mode
                  (mv flg2 reg byte2 1 x86)))))

            (2
             (case r/m
               (4
                ;; Returns
                ;; (mv flg non-truncated-memory-address 0 increment-RIP-by x86)
                (x86-effective-addr-from-sib
                 proc-mode temp-RIP rex-byte mod sib x86))

               (otherwise
                (b* (((mv ?flg1 dword x86)
                      (rime-size-opt proc-mode 4 temp-RIP #.*cs* :x nil x86
                                 :mem-ptr? nil)) ; sign-extended
                     (reg (if (equal proc-mode #.*64-bit-mode*)
                              (rgfi (reg-index r/m rex-byte #.*b*) x86)
                            (rr32 r/m x86)))) ; rex-byte is 0 in 32-bit mode
                  (mv flg1 reg dword 4 x86)))))

            (otherwise ; shouldn't happen
             (mv 'mod-value-wrong 0 0 0 x86))))

         (dst-base (+ addr displacement))

         ;; In 64-bit mode, if #x67 (address-override prefix) is
         ;; present, the effective address size is 32 bits, else it is
         ;; 64 bits.  Note that our current virtual memory functions can
         ;; cause an error if the address we are reading from/writing to
         ;; is >= 2^47-8.
         ;; In 32-bit mode,
         ;; this function we are in is called when the address size is 32 bits
         ;; (X86-EFFECTIVE-ADDR-16 is called when the address size is 16 bits),
         ;; so the following code always returns
         ;; a 32-bit address in 32-bit mode.
         (dst-base (if (equal proc-mode #.*64-bit-mode*)
                       (if p4
                           (n32 dst-base)
                         (n64-to-i64 (n64 dst-base)))
                     (n32 dst-base))))

      (mv flg dst-base increment-RIP-by x86))

    ///

    (local (in-theory (e/d () (force (force)))))


    (defthm-signed-byte-p i64p-mv-nth-1-x86-effective-addr-32/64
      :hyp t
      :bound 64
      :concl (mv-nth 1 (x86-effective-addr-32/64
                        proc-mode p4 temp-RIP rex-byte r/m mod sib
                        num-imm-bytes x86))
      :gen-linear t
      :gen-type t)

    (defthm natp-mv-nth-2-x86-effective-addr-32/64
      (natp (mv-nth 2 (x86-effective-addr-32/64
                       proc-mode p4 temp-RIP rex-byte r/m mod sib
                       num-imm-bytes x86)))
      :rule-classes :type-prescription)

    (defthm mv-nth-2-x86-effective-addr-32/64-<=-4
      (<= (mv-nth 2 (x86-effective-addr-32/64
                     proc-mode p4 temp-RIP rex-byte r/m mod sib
                     num-imm-bytes x86))
          4)
      :rule-classes :linear))

  (define x86-effective-addr
    ((proc-mode      :type (integer 0 #.*num-proc-modes-1*))
     p4
     (temp-RIP       :type (signed-byte   #.*max-linear-address-size*) )
     (rex-byte       :type (unsigned-byte 8) "Rex byte")
     (r/m            :type (unsigned-byte 3) "r/m field of ModR/M byte")
     (mod            :type (unsigned-byte 2) "mod field of ModR/M byte")
     (sib            :type (unsigned-byte 8) "Sib byte")
     ;; num-imm-bytes is needed for computing the next RIP when
     ;; RIP-relative addressing is done.  Note that this argument is
     ;; only relevant when the operand addressing mode is I, i.e.,
     ;; when the operand value is encoded in subsequent bytes of the
     ;; instruction. For details, see *Z-addressing-method-info* in
     ;; x86isa/utils/decoding-utilities.lisp.
     (num-imm-bytes  :type (unsigned-byte 3)
                     "Number of immediate bytes (0, 1, 2, or 4)
                      that follow the sib (or displacement bytes, if any).")
     x86)


    :guard (and (2bits-p mod)
                (3bits-p r/m)
                (sib-p sib))

    ;; Returns the flag, the effective address (taking the SIB and
    ;; ModR/M bytes into account) and the number of bytes to increment
    ;; the temp-RIP by.
    :returns (mv
              flg
              i64p-memory-address
              increment-RIP-by
              (x86 x86p :hyp (force (x86p x86))))

    :short "Effective address calculation."

    :long
    "<p>
     This is a wrapper that calls
     @(tsee x86-effective-addr-16) or @(tsee x86-effective-addr-32/64)
     based on the address size.
     </p>"

    (if (eql 2 (select-address-size proc-mode (if p4 t nil) x86))
        (x86-effective-addr-16 proc-mode temp-rip r/m mod x86)
      (x86-effective-addr-32/64
       proc-mode p4 temp-rip rex-byte r/m mod sib num-imm-bytes x86))

    ///

    (defthm-signed-byte-p i64p-mv-nth-1-x86-effective-addr
      :hyp t
      :bound 64
      :concl (mv-nth 1 (x86-effective-addr
                        proc-mode p4 temp-RIP rex-byte r/m mod sib
                        num-imm-bytes x86))
      :gen-linear t
      :gen-type t)

    (defthm natp-mv-nth-2-x86-effective-addr
      (natp (mv-nth 2 (x86-effective-addr
                       proc-mode p4 temp-RIP rex-byte r/m mod sib
                       num-imm-bytes x86)))
      :rule-classes :type-prescription)

    (defthm mv-nth-2-x86-effective-addr-<=-4
      (<= (mv-nth 2 (x86-effective-addr
                     proc-mode p4 temp-RIP rex-byte r/m mod sib
                     num-imm-bytes x86))
          4)
      :rule-classes :linear)

    (defthm signed-byte-p-of-mv-nth-2-of-x86-effective-addr
      (implies (and (<= 48 size)
                    (integerp size))
               (signed-byte-p size (mv-nth 2 (x86-effective-addr
                                               proc-mode p4 temp-RIP rex-byte r/m mod sib
                                               num-imm-bytes x86))))
      :hints (("Goal" :in-theory (disable x86-effective-addr))))

    (defruled x86-effective-addr-when-64-bit-modep
      (equal (x86-effective-addr
              #.*64-bit-mode*
              p4 temp-rip rex-byte r/m mod sib num-imm-bytes x86)
             (x86-effective-addr-32/64
              #.*64-bit-mode*
              p4 temp-rip rex-byte r/m mod sib num-imm-bytes x86)))))

;; ======================================================================

(local
 (defthm-unsigned-byte-p usb-80-of-16-and-64
   :hyp (and (unsigned-byte-p 16 n16)
             (unsigned-byte-p 64 n64))
   :bound 80
   :concl (logior n16 (ash n64 16))
   :gen-type t
   :gen-linear t))

(local
 (defthm-unsigned-byte-p usb-48-of-16-and-32
   :hyp (and (unsigned-byte-p 16 n16)
             (unsigned-byte-p 32 n32))
   :bound 48
   :concl (logior n16 (ash n32 16))
   :gen-type t
   :gen-linear t))

(defsection read-operands-and-write-results

  :parents (decoding-and-spec-utils)

  :short "Functions to fetch and read operands from an instruction,
  and to write results to appropriate registers/memory locations,
  based on ModR/M, SIB, immediate, and/or displacement bytes."

  (local (xdoc::set-default-parents read-operands-and-write-results))

  (define alignment-checking-enabled-p (x86)
    :prepwork ((local (in-theory (e/d* () ()))))
    :returns (enabled booleanp :rule-classes :type-prescription)
    :short "Checking if alignment is enabled"
    :long "<p> Source: Intel Manuals, Volume 3, Section 6.15, Exception
  and Interrupt Reference:</p>

 <h4>Interrupt 17 Alignment Check Exception (#AC)</h4>

 <h5>Exception Class: Fault.</h5>

 <blockquote>Description: Indicates that the processor detected an
 unaligned memory operand when alignment checking was
 enabled. Alignment checks are only carried out in data (or stack)
 accesses (not in code fetches or system segment accesses). An example
 of an alignment-check violation is a word stored at an odd byte
 address, or a doubleword stored at an address that is not an integer
 multiple of 4.</blockquote>

 <blockquote>Note that the alignment check exception (#AC) is
 generated only for data types that must be aligned on word,
 doubleword, and quadword boundaries. A general-protection
 exception (#GP) is generated 128-bit data types that are not aligned
 on a 16-byte boundary.</blockquote>

 <blockquote>To enable alignment checking, the following conditions
 must be true:</blockquote>
 <ul>
   <li> AM flag in CR0 register is set. </li>
   <li> AC flag in the EFLAGS register is set. </li>
   <li> The CPL is 3 (protected mode or virtual-8086 mode). </li>
 </ul>

<blockquote> Alignment-check exceptions (#AC) are generated only when
operating at privilege level 3 (user mode). Memory references that
default to privilege level 0, such as segment descriptor loads, do not
generate alignment-check exceptions, even when caused by a memory
reference made from privilege level 3.</blockquote>"

    (b* ((cr0 (the (unsigned-byte 32) (n32 (ctri #.*cr0* x86))))
         (AM  (cr0Bits->am cr0))
         (AC (flgi :ac x86))
         (CPL (cpl x86)))
      (and (equal AM 1)
           (equal AC 1)
           (equal CPL 3)))

    ///

    (defthm alignment-checking-enabled-p-and-xw
      (implies (and (not (equal fld :ctr))
                    (not (equal fld :seg-visible))
                    (not (equal fld :rflags)))
               (equal (alignment-checking-enabled-p (xw fld index val x86))
                      (alignment-checking-enabled-p x86))))

    (defthm alignment-checking-enabled-p-and-xw-ctr
      (implies (case-split (or (not (equal (nfix index) *cr0*))
                               (and (equal (nfix index) *cr0*)
                                    (equal (cr0Bits->am (loghead 32 val))
                                           (cr0Bits->am (xr :ctr *cr0* x86))))))
               (equal (alignment-checking-enabled-p (xw :ctr index val x86))
                      (alignment-checking-enabled-p x86)))
      :hints (("Goal" :in-theory (e/d (cr0bits->am cr0bits-fix)
                                      ()))))

    (defthm alignment-checking-enabled-p-and-xw-rflags
      (implies (equal (rflagsBits->ac val)
                      (rflagsBits->ac (xr :rflags nil x86)))
               (equal (alignment-checking-enabled-p (xw :rflags nil val x86))
                      (alignment-checking-enabled-p x86)))
      :hints (("Goal" :in-theory (e/d (rflagsBits->ac rflagsBits-fix) ()))))

    (defthm alignment-checking-enabled-p-and-xw-seg-visible
      (implies (case-split
                 (or (not (equal index #.*cs*))
                     (and (equal index #.*cs*)
                          (equal (segment-selectorBits->rpl val)
                                 (segment-selectorBits->rpl
                                  (seg-visiblei #.*cs* x86))))))
               (equal (alignment-checking-enabled-p (xw :seg-visible index val x86))
                      (alignment-checking-enabled-p x86)))
      :hints (("Goal" :in-theory (e/d (segment-selectorbits->rpl segment-selectorbits-fix)
                                      ()))))

    (defthm alignment-checking-enabled-p-and-mv-nth-1-wb
      (equal (alignment-checking-enabled-p (mv-nth 1 (wb n addr w val x86)))
             (alignment-checking-enabled-p x86))
      :hints (("Goal" :in-theory (e/d* (wb write-to-physical-memory) ()))))

    (defthm alignment-checking-enabled-p-and-mv-nth-2-rb
      (equal (alignment-checking-enabled-p (mv-nth 2 (rb n addr r-x x86)))
             (alignment-checking-enabled-p x86))
      :hints (("Goal" :in-theory (e/d* (rb) ()))))

    (defthm alignment-checking-enabled-p-and-mv-nth-2-las-to-pas
      (equal (alignment-checking-enabled-p
              (mv-nth 2 (las-to-pas n lin-addr r-w-x x86)))
             (alignment-checking-enabled-p x86))))

  (defsection check-operand-alignment-p
    :short "Decide whether to check the alignment of a memory operand."
    :long
    "<p>
     An instruction specifies @('nil') to skip the check,
     @('t') to check only when @(tsee alignment-checking-enabled-p) holds,
     or @(':mandatory') to check regardless of that setting.
     The last case applies to instructions such as MOVAPS
     that require an aligned memory operand and raise #GP(0) on misalignment.
     The memory access functions use @(tsee address-aligned-p)
     to check the linear address for the alignment implied by the operand size.
     The guards of the operand access functions currently restrict
     @(':mandatory') to 16- and 32-byte operands.
     This catches, for example, accidental use of @(':mandatory')
     for the 8-byte MMX form of PADDD.
     </p>
     @(def check-operand-alignment-p)"

    (defabbrev check-operand-alignment-p (inst-ac? x86)
      (and inst-ac?
           (or (eq inst-ac? :mandatory)
               (alignment-checking-enabled-p x86)))))

  (define x86-operand-from-modr/m-and-sib-bytes
    ((proc-mode     :type (integer 0 #.*num-proc-modes-1*))
     (reg-type      :type (member #.*gpr-access*
                                  #.*xmm-access*
                                  #.*vex-xmm-access*
                                  #.*ymm-access*
                                  #.*mmx-access*)
                    "@('reg-type') is @('*gpr-access*') for GPRs,
                     @('*xmm-access*') for XMMs (non-VEX-encoded),
                     @('*vex-xmm-access*') for XMMs (VEX-encoded),
                     @('*ymm-access*') for YMMs, and
                     @('*mmx-access*') for MMXs.
                     (@('*zmm-access*'), for ZMMs, is not yet supported.)")
     (operand-size  :type (member 1 2 4 6 8 10 16 32))
     (inst-ac?      :type (member nil t :mandatory)
                    "See @(tsee check-operand-alignment-p).")
     (memory-ptr?   booleanp
                    "@('t') if the operand is a memory operand of the
                     form m16:16, m16:32, or m16:64")
     (seg-reg       (integer-range-p 0 *segment-register-names-len* seg-reg)
                    "Register of the segment to read the operand from
                     (when reading the operand from memory).")
     (p4?           :type (or t nil)
                    "Address-Size Override Prefix Present?")
     (temp-rip      :type (signed-byte #.*max-linear-address-size*))
     (rex-byte      :type (unsigned-byte 8))
     (r/m           :type (unsigned-byte 3))
     (mod           :type (unsigned-byte 2))
     (sib           :type (unsigned-byte 8))
     (num-imm-bytes :type (unsigned-byte 3))
     x86)

    :guard (and (or (not (eq inst-ac? :mandatory))
                    (member operand-size '(16 32)))
                (if (equal mod #b11)
                    (case reg-type
                      (#.*gpr-access* (member operand-size '(1 2 4 8)))
                      (#.*xmm-access* (member operand-size '(4 8 16)))
                      (#.*vex-xmm-access* (member operand-size '(4 8 16)))
                      (#.*ymm-access* (member operand-size '(4 8 16 32)))
                      (#.*mmx-access* (equal operand-size 8))
                      (t t))
                  (member operand-size '(1 2 4 6 8 10 16 32))))

    ;; [Shilpi] enabled segment-base-and-bounds for rme-size-opt.
    :guard-hints (("Goal" :in-theory (e/d* (segment-base-and-bounds)
                                           (las-to-pas
                                            unsigned-byte-p
                                            signed-byte-p))))

    :returns
    (mv flg
        (operand natp :rule-classes :type-prescription)
        increment-RIP-by
        addr
        (x86 x86p :hyp (force (x86p x86))))

    :short "Read an operand from memory or a register."

    :long
    "<p>
     Based on the ModR/M byte,
     the operand is read from either a register or memory.
     In the latter case, we calculate the effective address
     and then we read the operand from it.
     Besides returning the operand,
     we also return the calculated effective address.
     This is useful for instructions that modify the operand after reading it
     (e.g. the source/destination operand of ADD),
     which pass the effective address calculated by this function
     to @(tsee x86-operand-to-reg/mem) (which writes the result to memory).
     </p>"

    (b* (((mv ?flg0
              (the (signed-byte 64) addr)
              (the (integer 0 4) increment-RIP-by)
              x86)
          (if (equal mod #b11)
              (mv nil 0 0 x86)
            (x86-effective-addr
             proc-mode p4? temp-rip rex-byte r/m mod sib num-imm-bytes x86)))
         ((when flg0)
          (mv (cons 'x86-effective-addr-error flg0) 0 0 0 x86))
         ((mv ?flg2 operand x86)
          (if (equal mod #b11)
              (case reg-type
                (#.*gpr-access*
                 (mv nil
                     (rgfi-size operand-size
                                (reg-index r/m rex-byte #.*b*)
                                rex-byte
                                x86)
                     x86))
                (#.*mmx-access*
                 (mv nil
                     (mmx r/m x86) ; only MM0-MM7 exist
                     x86))
                (#.*xmm-access*
                 (mv nil
                     (xmmi-size operand-size
                                (reg-index r/m rex-byte #.*b*)
                                x86)
                     x86))
                (t
                 (mv nil
                     (zmmi-size operand-size
                                (reg-index r/m rex-byte #.*b*)
                                x86)
                     x86)))
            (b* ((check-alignment? (check-operand-alignment-p inst-ac? x86)))
              ;; The operand is being fetched from the memory, not the
              ;; instruction stream. That's why we have :r instead of :x
              ;; below.
              (rme-size-opt
               proc-mode operand-size addr seg-reg :r check-alignment? x86
               :mem-ptr? memory-ptr?
               :check-canonicity t))))
         ((when flg2)
          (mv (cons 'Rm-Size-Error flg2) 0 0 0 x86)))

      (mv nil operand increment-RIP-by addr x86))

    ///

    (defthm-unsigned-byte-p bound-of-mv-nth-1-x86-operand-from-modr/m-and-sib-bytes-operand
      :hyp (and (equal bound (ash operand-size 3))
                (member operand-size '(1 2 4 8 16 32))
                (or (not (equal reg-type #.*mmx-access*))
                    (equal operand-size 8))
                (x86p x86))
      :bound bound
      :concl (mv-nth 1 (x86-operand-from-modr/m-and-sib-bytes
                        proc-mode reg-type operand-size inst-ac? memory-ptr?
                        seg-reg p4? temp-RIP rex-byte r/m mod sib num-imm-bytes
                        x86))
      :gen-linear t
      :gen-type t
      :hints (("Goal" :in-theory (e/d (rme-size) ()))))

    (defthm-unsigned-byte-p bigger-bound-of-mv-nth-1-x86-operand-from-modr/m-and-sib-bytes-operand
      :hyp (and (<= (ash operand-size 3) bound)
                (member operand-size '(1 2 4 8 16 32))
                (or (not (equal reg-type #.*mmx-access*))
                    (equal operand-size 8))
                (integerp bound)
                (x86p x86))
      :bound bound
      :concl (mv-nth 1 (x86-operand-from-modr/m-and-sib-bytes
                        proc-mode reg-type operand-size inst-ac? memory-ptr?
                        seg-reg p4? temp-RIP rex-byte r/m mod sib num-imm-bytes
                        x86))
      :hints (("Goal" :in-theory (e/d ()
                                      (x86-operand-from-modr/m-and-sib-bytes
                                       unsigned-byte-p)))))

    (in-theory
     (disable
      bigger-bound-of-mv-nth-1-x86-operand-from-modr/m-and-sib-bytes-operand))

    (defthm-unsigned-byte-p bound-of-mv-nth-1-x86-operand-from-modr/m-and-sib-bytes-operand-6-and-10-bytes-read
      :hyp (and (equal bound (ash operand-size 3))
                (member operand-size '(6 10))
                (not (equal mod #b11))
                (x86p x86))
      :bound bound
      :concl (mv-nth 1 (x86-operand-from-modr/m-and-sib-bytes
                        proc-mode reg-type operand-size inst-ac? memory-ptr?
                        seg-reg p4? temp-RIP rex-byte r/m mod sib num-imm-bytes
                        x86))
      :gen-linear t
      :gen-type t
      :hints (("Goal" :in-theory (enable rme-size))))

    (defthm integerp-x86-operand-from-modr/m-and-sib-bytes-increment-RIP-by-type-prescription
      (implies (force (x86p x86))
               (natp (mv-nth
                      2
                      (x86-operand-from-modr/m-and-sib-bytes
                       proc-mode reg-type
                       operand-size inst-ac? memory-ptr? seg-reg p4 temp-RIP
                       rex-byte r/m mod sib num-imm-bytes x86))))
      :hints (("Goal" :in-theory (e/d (rml-size) ())))
      :rule-classes :type-prescription)

    (defthm mv-nth-2-x86-operand-from-modr/m-and-sib-bytes-increment-RIP-by-linear<=4
      (implies (x86p x86)
               (<= (mv-nth
                    2
                    (x86-operand-from-modr/m-and-sib-bytes
                     proc-mode reg-type operand-size inst-ac? memory-ptr?
                     seg-reg p4 temp-RIP rex-byte r/m mod sib num-imm-bytes x86))
                   4))
      :hints (("Goal" :in-theory (e/d (rml-size) ())))
      :rule-classes :linear)

    (defthm-signed-byte-p i48p-x86-operand-from-modr/m-and-sib-bytes
      ;; For guard proofs obligations originating from calls to add-to-*ip:
      :hyp (forced-and (x86p x86))
      :bound 48
      :concl (mv-nth 2 (x86-operand-from-modr/m-and-sib-bytes
                        proc-mode reg-type operand-size inst-ac? memory-ptr?
                        seg-reg p4 temp-rip rex-byte r/m mod sib num-imm-bytes x86))
      :hints (("Goal" :in-theory (e/d (signed-byte-p) ())))
      :gen-linear t
      :gen-type t)

    (defthm-signed-byte-p i64p-x86-operand-from-modr/m-and-sib-bytes
      :hyp (forced-and (x86p x86))
      :bound 64
      :concl (mv-nth 3 (x86-operand-from-modr/m-and-sib-bytes
                        proc-mode reg-type operand-size inst-ac? memory-ptr?
                        seg-reg p4 temp-rip rex-byte r/m mod sib num-imm-bytes x86))
      :gen-linear t
      :gen-type t))

  (define x86-operand-to-reg/mem
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     (operand-size :type (member 1 2 4 6 8 10 16))
     (inst-ac?      booleanp
                    "@('t') if instruction does alignment checking,
                     @('nil') otherwise")
     (memory-ptr?   booleanp
                    "@('t') if the operand is a memory operand
                     of the form m16:16, m16:32, or m16:64")
     (operand      :type (integer 0 *))
     (seg-reg       (integer-range-p 0 *segment-register-names-len* seg-reg)
                    "Register of the segment to write the operand to
                     (when writing the operand to memory).")
     (addr         :type (signed-byte 64))
     (rex-byte     :type (unsigned-byte 8))
     (r/m          :type (unsigned-byte 3))
     (mod          :type (unsigned-byte 2))
     x86)

    :short "Write an operand to memory or a general-purpose register."

    :long
    "<p>
   Based on the ModR/M byte,
   the operand is written to either a register or memory.
   The address argument of this function is often
   the effective address calculated and returned by
   @(tsee x86-operand-from-modr/m-and-sib-bytes).
   </p>"

    :guard (and (unsigned-byte-p (ash operand-size 3) operand)
                (if (equal mod #b11)
                    (member operand-size '(1 2 4 8))
                  (member operand-size '(1 2 4 6 8 10 16))))

    (b* (((when (equal mod #b11))
          (let* ((x86 (!rgfi-size operand-size (reg-index r/m rex-byte #.*b*)
                                  operand rex-byte x86)))
            (mv nil x86)))

         (check-alignment? (and inst-ac? (alignment-checking-enabled-p x86)))
         ((mv flg x86)
          (wme-size
           proc-mode operand-size addr seg-reg operand check-alignment? x86
           :mem-ptr? memory-ptr?)))
      (mv flg x86))

    ///

    (defthm x86p-x86-operand-to-reg/mem
      (implies (force (x86p x86))
               (x86p
                (mv-nth
                 1
                 (x86-operand-to-reg/mem
                  proc-mode operand-size inst-ac?
                  memory-ptr? operand addr seg-reg rex-byte r/m mod x86))))
      :hints (("Goal" :in-theory (e/d () (force (force)))))))

  (define x86-operand-to-mmx/mem
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     (inst-ac?   booleanp
                 "@('t') if instruction does alignment checking,
                  @('nil') otherwise")
     (operand   :type (unsigned-byte 64))
     (seg-reg   (integer-range-p 0 *segment-register-names-len* seg-reg)
                "Register of the segment to write the operand to
                 (when writing the operand to memory).")
     (addr      :type (signed-byte 64))
     (r/m       :type (unsigned-byte 3))
     (mod       :type (unsigned-byte 2))
     x86)

    :short "Write an operand to memory or an MMX register."

    :long
    "<p>
     Based on the ModR/M byte,
     the operand is written to either a register or memory.
     The address argument of this function is often
     the effective address calculated and returned by
     @(tsee x86-operand-from-modr/m-and-sib-bytes).
     </p>
     <p>
     After writing an MMX register, we update floating-point status:
     see @(see mmx-registers-reads-and-writes).
     </p>"

    (b* (((when (equal mod #b11))
          (let* ((x86 (!mmx r/m operand x86))
                 (x86 (mmx-instruction-updates x86)))
            (mv nil x86)))

         (check-alignment? (and inst-ac? (alignment-checking-enabled-p x86)))

         ((mv flg x86)
          (wme-size proc-mode
                    8
                    addr
                    seg-reg
                    operand
                    check-alignment?
                    x86
                    :mem-ptr? nil))) ; operand is never a memory pointer here
      (mv flg x86))

    ///

    (defthm x86p-x86-operand-to-mmx/mem
      (implies (force (x86p x86))
               (x86p (mv-nth 1 (x86-operand-to-mmx/mem proc-mode
                                                       inst-ac?
                                                       operand
                                                       seg-reg
                                                       addr
                                                       r/m
                                                       mod
                                                       x86))))
      :hints (("Goal" :in-theory (e/d () (force (force)))))))

  (define x86-operand-to-xmm/mem
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     (operand-size  :type (member 4 8 16))
     (inst-ac?      :type (member nil t :mandatory)
                    "See @(tsee check-operand-alignment-p).")
     (operand       :type (integer 0 *))
     (seg-reg       (integer-range-p 0 *segment-register-names-len* seg-reg)
                    "Register of the segment to write the operand to
                     (when writing the operand to memory).")
     (addr          :type (signed-byte 64))
     (rex-byte      :type (unsigned-byte 8))
     (r/m           :type (unsigned-byte 3))
     (mod           :type (unsigned-byte 2))
     x86)

    :short "Write an operand to memory or an XMM register."

    :long
    "<p>
     Based on the ModR/M byte,
     the operand is written to either a register or memory.
     The address argument of this function is often
     the effective address calculated and returned by
     @(tsee x86-operand-from-modr/m-and-sib-bytes).
     </p>
     <p>
     The writing to an XMM register is for a non-VEX-encoded instruction.
     </p>"

    :guard (and (unsigned-byte-p (ash operand-size 3) operand)
                (or (not (eq inst-ac? :mandatory))
                    (equal operand-size 16)))

    (b* (((when (equal mod #b11))
          (let* ((x86 (!xmmi-size operand-size (reg-index r/m rex-byte #.*b*)
                                  operand x86)))
            (mv nil x86)))

         (check-alignment? (check-operand-alignment-p inst-ac? x86))

         ((mv flg x86)
          ;; operand is never an m16:16 memory pointer here
          (wme-size proc-mode operand-size addr seg-reg operand
                    check-alignment? x86 :mem-ptr? nil)))
      (mv flg x86))

    ///

    (defthm x86p-x86-operand-to-xmm/mem
      (implies (force (x86p x86))
               (x86p
                (mv-nth
                 1
                 (x86-operand-to-xmm/mem
                  proc-mode operand-size inst-ac? operand
                  seg-reg addr rex-byte r/m mod x86))))
      :hints (("Goal" :in-theory (e/d () (force (force)))))))

  (define x86-operand-to-zmm/mem
    ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
     (reg-type :type (member #.*vex-xmm-access*
                             #.*ymm-access*
                             #.*zmm-access*))
     (operand-size  :type (member 4 8 16 32))
     (inst-ac?      :type (member nil t :mandatory)
                    "See @(tsee check-operand-alignment-p).")
     (operand       :type (integer 0 *))
     (seg-reg       (integer-range-p 0 *segment-register-names-len* seg-reg)
                    "Register of the segment to write the operand to
                     (when writing the operand to memory).")
     (addr          :type (signed-byte 64))
     (rex-byte      :type (unsigned-byte 8))
     (r/m           :type (unsigned-byte 3))
     (mod           :type (unsigned-byte 2))
     x86)

    :guard (and (unsigned-byte-p (ash operand-size 3) operand)
                (or (not (eq inst-ac? :mandatory))
                    (member operand-size '(16 32)))
                (if (equal mod #b11)
                    (case reg-type
                      (#.*vex-xmm-access* (member operand-size '(4 8 16)))
                      (#.*ymm-access* (member operand-size '(4 8 16 32)))
                      (t t))
                  (member operand-size '(4 8 16 32))))

    :short "Write an operand to memory or a ZMM register."

    :long
    "<p>
     Based on the ModR/M byte,
     the operand is written to either a register or memory.
     The address argument of this function is often
     the effective address calculated and returned by
     @(tsee x86-operand-from-modr/m-and-sib-bytes).
     </p>
     <p>
     This covers writing to ZMM or YMM or XMM registers,
     the latter for VEX instructions.
     The 512-bit (i.e. 64-byte) writes are not supported yet,
     because we first need to add appropriate memory writing functions.
     </p>"

    (b* (((when (equal mod #b11))
          (let* ((x86 (!zmmi-size operand-size (reg-index r/m rex-byte #.*b*)
                                  operand x86 :regtype reg-type)))
            (mv nil x86)))

         (check-alignment? (check-operand-alignment-p inst-ac? x86))

         ((mv flg x86)
          ;; operand is never an m16:16 memory pointer here
          (wme-size proc-mode operand-size addr seg-reg operand
                    check-alignment? x86 :mem-ptr? nil)))
      (mv flg x86))

    ///

    (defthm x86p-x86-operand-to-zmm/mem
      (implies (force (x86p x86))
               (x86p
                (mv-nth
                 1
                 (x86-operand-to-zmm/mem
                  proc-mode reg-type operand-size inst-ac? operand
                  seg-reg addr rex-byte r/m mod x86))))
      :hints (("Goal" :in-theory (e/d () (force (force)))))))

  (define aligned-operand-error (ctx (access keywordp) flg x86)
    :returns (x86 x86p :hyp (x86p x86))
    :short "Record an error accessing a memory operand that requires alignment."
    :long
    "<p>
     Use this function for instructions that require an aligned memory operand
     and raise #GP(0) on misalignment regardless of
     @(tsee alignment-checking-enabled-p).
     Pass it a non-@('nil') error flag from an operand access
     with @('inst-ac?') set to @(':mandatory')
     (see @(see check-operand-alignment-p)).
     The @('ctx') argument is the caller's context (see @(see error-objects))
     and @('access') is the keyword identifying the operand access.
     </p>
     <p>
     For SIMD instructions, [Intel 1, Sep 2026, Table 14-21]
     specifies #GP(0) for misalignment of explicitly aligned loads and stores.
     Table 14-22 gives the required alignments,
     e.g. 16 bytes for MOVAPS and VMOVAPS with XMM registers
     and 32 bytes for VMOVAPS with YMM registers.
     </p>
     <p>
     The @('op XMM, m128') row for legacy SSE in Table 14-21
     specifies the same fault for other instructions.
     For example, [Intel 2A, Sep 2026, Table 2-15] lists
     ADDPS, CMPPS, SQRTPD, and CVTPD2PS as Type 2
     and PADDD and PSHUFD as Type 4.
     Tables 2-19 and 2-21, respectively, specify #GP(0) for their
     legacy SSE forms when the memory operand is not 16-byte aligned.
     </p>
     <p>
     CMPXCHG16B is a non-SIMD example.
     The 64-bit mode exceptions for CMPXCHG8B/CMPXCHG16B
     in [Intel 2A, Sep 2026, page 3-198] specify #GP(0)
     if the memory operand of CMPXCHG16B is not 16-byte aligned.
     The #AC(0) entry in the same list does not apply
     to misalignment of the CMPXCHG16B operand.
     According to [Intel 3A, Sep 2026, Section 7.15] (Event 17),
     only data types requiring word, doubleword, or quadword alignment
     can cause #AC for misalignment.
     A misaligned 128-bit operand that requires 16-byte alignment causes #GP.
     </p>
     <p>
     On reads, @(tsee x86-operand-from-modr/m-and-sib-bytes)
     prefixes the memory error flag with @('rm-size-error').
     On writes, @(tsee x86-operand-to-xmm/mem) and @(tsee x86-operand-to-zmm/mem)
     return the memory error flag directly.
     </p>
     <p>
     This function records #GP(0) only when the memory error flag
     starts with @(':unaligned-linear-address').
     Before checking alignment, @(tsee rme-size) and @(tsee wme-size)
     check segment permissions and call @(tsee ea-to-la).
     If any of these earlier checks fails, this function records
     the error in @('ms') even if the operand is also misaligned.
     In 32-bit mode these checks reject reads from an execute-only code segment,
     writes to a non-writable segment,
     accesses through a null selector in DS, ES, FS, or GS,
     and accesses outside the segment limits.
     In 64-bit mode @(tsee ea-to-la) rejects a non-canonical linear address
     for the first byte of the operand.
     </p>
     <p>
     Recording these failures as model errors
     is a limitation of the model (see also @(tsee stack-access-error)).
     For the SIMD examples above,
     Tables 2-18, 2-19, and 2-21 of [Intel 2A, Sep 2026]
     specify #SS(0) for segment limit and canonicity violations
     in the SS segment and #GP(0) in the other segments.
     The CMPXCHG16B exception list cited above makes the same distinction
     for canonicity violations.
     [Intel 3A, Sep 2026, Section 7.15] (Event 13) specifies #GP(0)
     for the segment permission and null selector violations described above.
     It also explicitly states that #GP(0) for misalignment applies
     even in SS for SSE, SSE2, and SSE3 instructions
     that require 16-byte alignment.
     </p>
     <p>
     In 64-bit mode, if the first byte is at a canonical address
     but a later byte is not, the operand straddles the boundary
     at @('2^47') in the model (see @(tsee canonical-address-p)).
     An aligned 16-byte or 32-byte operand cannot straddle this boundary
     because both 16 and 32 divide @('2^47').
     Thus the alignment check fails before the last byte's address is checked,
     and this function records #GP(0) even for an access through SS.
     Outside SS, both violations call for #GP(0).
     For SS, the exception lists cited above do not specify
     whether #GP(0) for misalignment or #SS(0) for the non-canonical address
     takes precedence.
     As explained in [Intel 3A, Sep 2026, Section 7.9],
     the priorities in Table 7-2 do not cover faults
     that arise during instruction execution.
     </p>
     <p>
     This function records all other errors in @('ms') with the original flag,
     preserving any page fault already recorded in @('fault').
     </p>"
    (b* ((mem-flg (if (and (consp flg) (eq (car flg) 'rm-size-error))
                      (cdr flg)
                    flg)))
      (if (and (consp mem-flg) (eq (car mem-flg) :unaligned-linear-address))
          (!!fault-fresh :gp 0 access flg)
        (!!ms-fresh access flg)))))

;; ======================================================================

(define rip-guard-okp
  ((proc-mode :type (integer 0     #.*num-proc-modes-1*))
   (rip       :type (signed-byte #.*max-linear-address-size*)))
  :short "Size constraints on a memory address of some instruction byte"

  :long "<p>This function specifies the maximum size of a memory address that
  points to some instruction byte in a certain mode of operation.  We usually
  use this function to specify the guard on @('start-rip') or @('temp-rip') ---
  that way, we can put in suitable type declarations in our specification
  functions.</p>

  <p>This function doesn't really specify whether a memory address that points
  to some instruction byte is valid or not --- that notion is much more
  complicated; see @(see canonical-address-p), @(see ea-to-la), and @(see
  instruction-pointer-operations) for details.</p>"
  :parents (decoding-and-spec-utils)
  :enabled t
  (if (equal proc-mode #.*64-bit-mode*)
      (signed-byte-p 48 rip)
    (unsigned-byte-p 32 rip))

  ///

  (defthm rip-guard-okp-equiv-for-non-64-bit-modes
    (implies (and (rip-guard-okp proc-mode-1 rip)
                  (not (equal proc-mode-1 0))
                  (not (equal proc-mode-2 0)))
             (rip-guard-okp proc-mode-2 rip)))

  (defthm rip-guard-okp-for-64-bit-modep
    (equal (rip-guard-okp #.*64-bit-mode* rip)
           (signed-byte-p #.*max-linear-address-size* rip)))

  (defthm rip-guard-okp-for-compatibility-mode
    (equal (rip-guard-okp #.*compatibility-mode* rip)
           (unsigned-byte-p 32 rip))))

;; ======================================================================

(defmacro def-inst
  (name &key
        (operation   'nil)
        (sp/dp       'nil)
        (dp-to-sp    'nil)
        (high/low    'nil)
        (trunc       'nil)
        (vex         'nil)
        (evex        'nil)
        (modr/m      'nil)
        (additional-args 'nil)
        body parents short long
        inline enabled guard-debug guard
        guard-hints (verify-guards 't) prepwork thms
        returns)

  (if body
      `(define ,name
         (,@additional-args
          ,@(and operation `((operation :type (integer 0 38))))
          ,@(and sp/dp     `((sp/dp     :type (integer 0 1))))
          ,@(and dp-to-sp  `((dp-to-sp  :type (integer 0 1))))
          ,@(and high/low  `((high/low  :type (integer 0 1))))
          ,@(and trunc     `((trunc     booleanp)))
          (proc-mode     :type (integer 0     #.*num-proc-modes-1*))
          (start-rip     :type (signed-byte   #.*max-linear-address-size*))
          (temp-rip      :type (signed-byte   #.*max-linear-address-size*))
          (prefixes      :type (unsigned-byte #.*prefixes-width*))
          (rex-byte      :type (unsigned-byte 8))
          ,@(if vex
                `((vex-prefixes   :type (unsigned-byte 24)))
              `())
          ,@(if evex
                `((evex-prefixes  :type (unsigned-byte 32)))
              `())
          (opcode        :type (unsigned-byte 8))
          (modr/m        :type (unsigned-byte 8))
          (sib           :type (unsigned-byte 8))
          x86
          ;; If operation = -1, ignore this field.  Note that -1 is
          ;; the default value of operation.
          ;; &optional ((operation :type (integer -1 8)) '-1 )
          )

         (declare
          (ignorable proc-mode start-rip temp-rip prefixes rex-byte
                     opcode modr/m sib))

         ,@(and parents `(:parents ,parents))
         ,@(and short `(:short ,short))
         ,@(and long `(:long ,long))

         ,@(and prepwork `(:prepwork ,prepwork))

         :guard (and (prefixes-p prefixes)
                     (ModR/M-p modr/m)
                     (sib-p sib)
                     (rip-guard-okp proc-mode temp-rip)
                     ,@(and guard `(,guard)))

         ,@(and enabled `(:enabled ,enabled))
         ,@(and inline `(:inline ,inline :no-function t))
         ,@(and (not verify-guards) `(:verify-guards ,verify-guards))
         ,@(and guard-debug `(:guard-debug ,guard-debug))
         ,@(and guard-hints `(:guard-hints ,guard-hints))

         ,@(and returns `(:returns ,returns))

         (b* ((?ctx ',name)
              ,@(and modr/m
                     '((?r/m (the (unsigned-byte 3) (modr/m->r/m modr/m)))
                       (?mod (the (unsigned-byte 2) (modr/m->mod modr/m)))
                       (?reg (the (unsigned-byte 3) (modr/m->reg modr/m))))))
           ,body)

         ///

         (add-to-ruleset instruction-decoding-and-spec-rules
                         '(,name))

         ,@(and thms
                `(,@thms)))

    nil))

;; All the instruction decoding and spec functions will be added to
;; this ruleset automatically if def-inst is used to define these
;; functions.
(def-ruleset instruction-decoding-and-spec-rules nil)

;; ======================================================================

(define x86-step-unimplemented (message x86)
  :parents (instructions)
  :short "Semantic function corresponding to Intel's instructions unsupported
  in the @('x86isa') books"
  :long "<p>Note that the @('ms') field is populated with @('message') here
  because this function is called when a model-related error occurs.</p>"
  :returns (x86 x86p :hyp (x86p x86))
  (b* ((ctx 'x86-step-unimplemented))
    (!!ms-fresh :message message)))

(define x86-illegal-instruction
  (message
   (start-rip :type (signed-byte   #.*max-linear-address-size*))
   (temp-rip  :type (signed-byte   #.*max-linear-address-size*))
   x86)
  :parents (instructions)
  :short "Semantic function corresponding to opcodes that Intel deems to be
  illegal or reserved"
  :long "<p>Note that the @('#UD') (undefined operation) exception should be
  thrown here, which is why the @('fault') field is populated with
  @('message').</p>"
  :returns (x86 x86p :hyp (x86p x86))
  (b* ((ctx 'x86-illegal-instruction)
       ;; We update the RIP to point to the next instruction --- in case we
       ;; ever get to the point that we can recover from #UD exceptions, this
       ;; may be the right thing to do.
       (x86 (!rip temp-rip x86)))
    (!!fault-fresh :ud message :instruction-address start-rip)))

(define x86-general-protection
  (message
   (start-rip :type (signed-byte   #.*max-linear-address-size*))
   (temp-rip  :type (signed-byte   #.*max-linear-address-size*))
   x86)
  :parents (instructions)
  :short "Semantic function corresponding to a general protection fault"
  :long "<p>Note that the @('#GP') (general protection) exception should be
  thrown here, which is why the @('fault') field is populated with
  @('message').</p>"
  :returns (x86 x86p :hyp (x86p x86))
  (b* ((ctx 'x86-general-protection)
       ;; We update the RIP to point to the next instruction --- in case we
       ;; ever get to the point that we can recover from #GP exceptions, this
       ;; may be the right thing to do.
       (x86 (!rip temp-rip x86)))
    (!!fault-fresh :gp message :instruction-address start-rip)))

(define x86-device-not-available
  (message
   (start-rip :type (signed-byte   #.*max-linear-address-size*))
   (temp-rip  :type (signed-byte   #.*max-linear-address-size*))
   x86)
  :parents (instructions)
  :short "Semantic function corresponding to a device not available (no math coprocessor) fault"
  :long "<p>Note that the @('#NM') (device not available) exception should be
  thrown here, which is why the @('fault') field is populated with
  @('message').</p>"
  :returns (x86 x86p :hyp (x86p x86))
  (b* ((ctx 'x86-device-not-available)
       ;; We update the RIP to point to the next instruction --- in case we
       ;; ever get to the point that we can recover from #NM exceptions, this
       ;; may be the right thing to do.
       (x86 (!rip temp-rip x86)))
    (!!fault-fresh :nm message :instruction-address start-rip)))

(add-to-ruleset instruction-decoding-and-spec-rules
                '(x86-step-unimplemented
                  x86-illegal-instruction
                  x86-general-protection
                  x86-device-not-available))

;; ======================================================================

(define select-operand-size
  ((proc-mode     :type (integer 0 #.*num-proc-modes-1*))
   (byte-operand? :type (or t nil))
   (rex-byte      :type (unsigned-byte  8))
   (imm?          :type (or t nil))
   (prefixes      :type (unsigned-byte #.*prefixes-width*))
   (default64?    :type (or t nil))
   (ignore-rex?   :type (or t nil))
   (ignore-p3-64? :type (or t nil))
   (x86 x86p))

  :inline t
  :no-function t
  :parents (decoding-and-spec-utils)
  :guard (prefixes-p prefixes)

  :short "Selecting the operand size for general-purpose instructions"

  :long "<p>@('select-operand-size') selects the operand size of the
  instruction.  It is cognizant of the instruction prefixes, the
  @('rex') byte, the operand type (e.g., immediate operand or not),
  and the default operand size (obtained from the state).</p>

  <p>This function was written by referring to the following:
  <ol>
  <li>Intel Manuals, Vol. 1, Section 3.6, Table 3-3</li>
  <li>Intel Manuals, Vol. 1, Section 3.6, Table 3-4</li>
  <li>Intel Manuals, Vol. 2, Section 2.2.1.2</li>
  </ol>
  </p>

  <p><img src='res/x86isa/Vol-1-Table-3-3-small.png' width='8%'
  height='8%' />

  <p><img src='res/x86isa/Vol-1-Table-3-4-small.png' width='8%'
  height='8%' />

  The first image above has been captured from Volume 1: Basic Architecture,
  Intel\(R\) 64 and IA-32 Architectures Software Developer's Manual,
  Order Number: 253665-062US, March 2017.</p>

  The second image above has been captured from Volume 1: Basic Architecture,
  Intel\(R\) 64 and IA-32 Architectures Software Developer's Manual,
  Combined Volumes: 1, 2A, 2B, 2C, 3A, 3B and 3C, Order Number:
  325462-054US, April 2015.</p>

  <i>
  <ul>
  <li>Setting REX.W can be used to determine the operand size but does
  not solely determine operand width. Like the 66H size prefix, 64-bit
  operand size override has no effect on byte-specific operations.</li>

  <li>For non-byte operations: if a 66H prefix is used with prefix
  \(REX.W = 1\), 66H is ignored.</li>

  <li>If a 66H override is used with REX and REX.W = 0, the operand size
  is 16 bits.</li>
  </ul>
  </i>

  <p>This function also includes three additional boolean parameters that serve
  to accommodate instructions that do not quite follow the general rules
  specified by the table above:</p>

  <ul>

  <li>The @('default64?') parameter says whether the default operand size in
  64-bit mode should be 64 bits instead of 32 bits. Examples are @(tsee
  x86-near-jmp-op/en-m) and @(tsee x86-push-general-register).</li>

  <li>The @('ignore-rex?') parameter says whether, in 64-bit mode, REX.W should
  be ignored for the purpose of determining the operand size. Examples are
  @(tsee x86-two-byte-jcc), @(tsee x86-near-jmp-op/en-m), and @(tsee
  x86-push-general-register).</li>

  <li>The @('ignore-p3-64?') parameter says whether, in 64-bit mode, P3 should
  be ignored for the purpose of determining the operand size. Examples are
  @(tsee x86-two-byte-jcc) and @(tsee x86-near-jmp-op/en-m).</li>

  </ul>"

  :enabled t
  :returns (size natp :rule-classes :type-prescription)

  (if byte-operand?
      1
    (case proc-mode
      (#.*64-bit-mode*
       (if (and (logbitp #.*w* rex-byte)
                (not ignore-rex?))
           (if imm?
               ;; Fetch 4 bytes (sign-extended to 64 bits) if operand is
               ;; immediate.
               4
             8)
         (if (and (eql #.*operand-size-override*
                       (the (unsigned-byte 8) (prefixes->opr prefixes)))
                  (not ignore-p3-64?))
             2
           (if default64?
               8
             4))))
      ((#.*compatibility-mode* #.*protected-mode*)
       (b* (((the (unsigned-byte 16) cs-attr) (seg-hidden-attri #.*cs* x86))
            (cs.d (code-segment-descriptor-attributesBits->d cs-attr))
            (p3? (eql #.*operand-size-override*
                      (the (unsigned-byte 8) (prefixes->opr prefixes)))))
         (if (= cs.d 1)
             (if p3? 2 4)
           (if p3? 4 2))))
      (otherwise
       ;; Use a dummy size of 2 bytes for unimplemented modes.
       2)))
  ///
  (defthm select-operand-size-range
          (and (<= 1 (select-operand-size proc-mode byte-operand? rex-byte imm?
                                          prefixes default64? ignore-rex? ignore-p3-64? x86))
               (<= (select-operand-size proc-mode byte-operand? rex-byte imm?
                                        prefixes default64? ignore-rex? ignore-p3-64? x86)
                   8))
          :rule-classes :linear)

 (defthm select-operand-size-values
         (or (equal (select-operand-size proc-mode byte-operand? rex-byte
                                         imm? prefixes default64? ignore-rex? ignore-p3-64? x86)
                    1)
             (equal (select-operand-size proc-mode byte-operand? rex-byte
                                         imm? prefixes default64? ignore-rex? ignore-p3-64? x86)
                    2)
             (equal (select-operand-size proc-mode byte-operand? rex-byte
                                         imm? prefixes default64? ignore-rex? ignore-p3-64? x86)
                    4)
             (equal (select-operand-size proc-mode byte-operand? rex-byte
                                         imm? prefixes default64? ignore-rex? ignore-p3-64? x86)
                    8))))

;; ======================================================================

(define select-segment-register
  ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
   (p2 (unsigned-byte-p 8 p2))
   (p4? booleanp)
   (mod (unsigned-byte-p 2 mod))
   (r/m (unsigned-byte-p 3 r/m))
   (sib (unsigned-byte-p 8 sib))
   (x86 x86p))
  :returns (seg-reg (integer-range-p 0 *segment-register-names-len* seg-reg))
  :inline t
  :no-function t
  :parents (decoding-and-spec-utils)
  :short "Segment register to use for an instruction operand in memory."
  :long
  "<p>
   If there is a segment register override prefix,
   the prefix determines the segment register,
   according to Intel manual, Sep 2026, Volume 2, Section 2.1.1.
   </p>
   <p>
   Otherwise, we use the default segment selection rules
   in Intel manual, Sep 2026, Volume 1, Table 3-5.
   Since we only call this function for instruction operands,
   the CS rule does not apply.
   The ES rule applies to string instructions,
   but our model does not use this function
   to determine the ES segment for string instructions
   (which cannot be overridden,
   at least for the string instructions we currently support),
   so this function does not take the ES rule into account either.
   So the result is either SS or DS,
   based on whether the base register is one of rSP and rBP or not:
   this determination is made based on
   Intel manual, Sep 2026, Volume 2, Table 2-1 if the address size is 16 bits,
   and Intel manual, Sep 2026, Volume 2, Table 2-2 otherwise.
   However, when Mod is not 11b and R/M is 100b,
   the notation [--][--] in Table 2-2 indicates the use of a SIB byte:
   according to Intel manual, Sep 2026, Volume 2, Table 2-3,
   when the Base field of the SIB byte is 100b,
   the base register is rSP,
   and thus in this case the default segment register is SS.
   According to Note 1 of the same table,
   when the Base field of the SIB byte is 101b,
   the base register is rBP if Mod is 01b or 10b,
   and thus in this case the default segment register is SS as well;
   if instead Mod is 00b, there is no base register,
   and thus the default segment register is DS.
   As for Table 2-1,
   Note 1 of that table says that
   the default segment register is SS
   for the effective addresses that contain BP,
   and DS for the other effective addresses;
   the effective addresses that contain BP
   are the ones with R/M 010b or 011b (and Mod not 11b),
   as well as the ones with R/M 110b and Mod 01b or 10b:
   if instead R/M is 110b and Mod is 00b,
   the effective address is just a displacement.
   </p>
   <p>
   Note that here we may recalculate the address size
   even if that has already been calculated as part of
   the decoding of the instruction whose operand we are accessing.
   Thus, it may be possible to optimize the overall code.
   </p>"
  (case p2
    (#x2E #.*cs*)
    (#x36 #.*ss*)
    (#x3E #.*ds*)
    (#x26 #.*es*)
    (#x64 #.*fs*)
    (#x65 #.*gs*)
    (t (b* ((addr-size (select-address-size proc-mode p4? x86)))
         (if (= addr-size 2)
             (if (or (and (not (= mod 3))
                          (or (= r/m 2) (= r/m 3)))
                     (and (or (= mod 1) (= mod 2))
                          (= r/m 6)))
                 #.*ss*
               #.*ds*)
           (if (or (and (or (= mod 1) (= mod 2))
                        (= r/m 5))
                   (and (not (= mod 3))
                        (= r/m 4)
                        (= (sib->base sib) 4))
                   (and (or (= mod 1) (= mod 2))
                        (= r/m 4)
                        (= (sib->base sib) 5)))
               #.*ss*
             #.*ds*)))))
  ///

  (defret range-of-select-segment-register
    (and (<= 0 seg-reg)
         (< seg-reg #.*segment-register-names-len*))
    :rule-classes :linear))

;; ======================================================================

(define check-instruction-length
  ((start-rip :type (signed-byte #.*max-linear-address-size*))
   (temp-rip :type (signed-byte #.*max-linear-address-size*))
   (delta-rip :type (unsigned-byte 3)))
  :returns (badlength? acl2::maybe-natp
                       :hints (("Goal" :in-theory (enable acl2::maybe-natp))))
  :inline t
  :no-function t
  :parents (decoding-and-spec-utils)
  :short "Check if the length of an instruction exceeds 15 bytes."
  :long
  "<p>
   The maximum length of an instruction is 15 bytes;
   a longer instruction causes a #GP(0) exception.
   See AMD manual, Dec'17, Volume 2, Table 8-6.
   This function is used to check this condition.
   </p>
   <p>
   The @('start-rip') argument is
   the instruction pointer at the beginning of the instruction.
   The @('temp-rip') argument is generally
   the instruction pointer just past the end of the instruction,
   in which case the @('delta-rip') argument is 0.
   In the other cases, @('delta-rip') is a small non-zero number,
   and @('temp-rip + delta-rip') is
   the instruction pointer just past the end of the instruction.
   </p>
   <p>
   This function returns @('nil') if the length does not exceed 15 bytes.
   Otherwise, this function returns the offending length (a number above 15),
   which is useful for error reporting in the model.
   </p>"
  (b* ((start-rip (mbe :logic (ifix start-rip) :exec start-rip))
       (temp-rip (mbe :logic (ifix temp-rip) :exec temp-rip))
       (delta-rip (mbe :logic (nfix delta-rip) :exec delta-rip))
       ((the (signed-byte #.*max-linear-address-size+1*) end-rip)
        (+ (the (signed-byte #.*max-linear-address-size*) temp-rip)
           (the (unsigned-byte 3) delta-rip)))
       ((the (signed-byte #.*max-linear-address-size+2*) length)
        (- (the (signed-byte #.*max-linear-address-size+1*) end-rip)
           (the (signed-byte #.*max-linear-address-size*) start-rip))))
    (and (> length 15)
         length)))

;; ======================================================================

(define rex-byte-from-vex-prefixes
  ((proc-mode :type (integer 0 #.*num-proc-modes-1*))
   (vex-prefixes vex-prefixes-p))
  :guard (vex-prefixes-byte0-p vex-prefixes)
  :returns (rex-byte (unsigned-byte-p 8 rex-byte))
  :parents (decoding-and-spec-utils)
  :short "Calculate a REX byte from a VEX prefix."
  :long
  "<p>
   The VEX prefix (see Intel manual, Sep 2026, Volume 2, Section 2.3.5)
   provides an encoding of the REX byte.
   Since some of the functions in our model depend on the REX byte
   (e.g. @(tsee x86-operand-from-modr/m-and-sib-bytes)),
   here we introduce a function to build a REX byte
   from its encoding in the VEX prefix.
   We do that for both the 2-byte form and the 3-byte form of the VEX prefix;
   see @(tsee vex->r), @(tsee vex->x), @(tsee vex->b), and @(tsee vex->w).
   See Intel manual, Sep 2026, Volume 2, Figure 2-9.
   Note that the R, X, B bits are encoded negated,
   while the W is encoded directly (not negated).
   </p>
   <p>
   The above applies to 64-bit mode.
   Outside 64-bit mode, there is no REX byte, and this function returns 0.
   The decoder requires VEX.R = 1, and VEX.X = 1 in the 3-byte form,
   to distinguish the VEX prefix from LES and LDS,
   so REX.R and REX.X are already 0;
   see Intel manual, Sep 2026, Volume 2, Sections 2.3.5.2 and 2.3.5.3.
   VEX.B is ignored;
   see Intel manual, Sep 2026, Volume 2, Section 2.3.5.4.
   VEX.W is also ignored,
   in the instructions where it has the same meaning as REX.W;
   see Intel manual, Sep 2026, Volume 2, Section 2.3.5.5.
   </p>
   <p>
   Also see @(tsee vex-vvvv-reg-index),
   which similarly depends on the mode.
   </p>"
  (b* (((unless (equal proc-mode #.*64-bit-mode*)) 0)
       (vex.w (vex->w vex-prefixes))
       (vex.r (vex->r vex-prefixes))
       (vex.x (vex->x vex-prefixes))
       (vex.b (vex->b vex-prefixes))
       (rex-byte (+ #x40 ; 40h-4Fh
                    (if (= vex.w 0) 0 #b1000)
                    (if (= vex.r 1) 0 #b0100)
                    (if (= vex.x 1) 0 #b0010)
                    (if (= vex.b 1) 0 #b0001))))
    rex-byte)
  ///

  (defthm-unsigned-byte-p unsigned-byte-p-of-rex-byte-from-vex-prefixes
    :bound 8
    :concl (rex-byte-from-vex-prefixes proc-mode vex-prefixes)
    :gen-type t
    :gen-linear t)

  (defrule equal-of-rex-byte-from-vex-prefixes-and-0
    (equal (equal (rex-byte-from-vex-prefixes proc-mode vex-prefixes) 0)
           (not (equal proc-mode #.*64-bit-mode*)))))
