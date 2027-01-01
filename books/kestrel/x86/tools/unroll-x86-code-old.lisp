; An unrolling lifter for x86 code (not based on Axe)
;
; Copyright (C) 2016-2019 Kestrel Technology, LLC
; Copyright (C) 2020-2027 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "X")

;; This book includes a tool, def-lifted-x86, which can be used to unroll x86
;; programs using the ACL2 rewriter.  Note that this is much slower than using
;; Axe, as is done by the similar tool in unroll-x86-code.lisp, which we use
;; much more than the tool in this book.  But the tool in this book perhaps has
;; higher assurance.

;; Two approaches: 1. Use X86 as the only variable and get back a term
;; over the single variable X86 that captures the effect of the code.
;; 2. Introduce variables such as X and Y for the inputs and get back
;; a term over x86 and those variables.  This may make it easier to
;; state assumptions (since they can mention X and Y).  We use the
;; second approach here for now.

;; See also books/kestrel/axe/x86/unroll-x86-code.lisp, for the Axe-based
;; version of this lifter (which is what we mostly use).

(include-book "../support")
(include-book "lifter-support")
(include-book "../assumptions") ; for standard-state-assumption
(include-book "../read-bytes-and-write-bytes")
(include-book "symsim")
(include-book "kestrel/utilities/progn" :dir :system)
(include-book "kestrel/utilities/runes" :dir :system)
(include-book "kestrel/utilities/redundancy" :dir :system)
(include-book "kestrel/executable-parsers/parsed-executable-tools" :dir :system)
(include-book "kestrel/executable-parsers/parse-executable" :dir :system)
(include-book "kestrel/x86/run-until-return" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Returns a list of terms
(defund make-standard-state-assumptions-64-fn (state-var)
  (declare (xargs :guard (symbolp state-var)))
  `((standard-state-assumption ,state-var)
     (equal (64-bit-modep ,state-var) t)
     ;; Alignment checking is turned off:
     (not (alignment-checking-enabled-p ,state-var))

     ;; The RSP is 8-byte aligned (TODO: check with Shilpi):
     ;; This may not be respected by malware.
     ;; TODO: Try without this
     (equal 0 (bvchop 3 (rgfi *rsp* ,state-var)))

     ;; The return address must be canonical because we will transfer
     ;; control to that address when doing the return:
     (canonical-address-p (logext 64 (read 8 (rgfi *rsp* ,state-var) ,state-var)))

     ;; The stack slot contaning the return address must be canonical
     ;; because the stack pointer returns here when we pop the saved
     ;; RBP:
     (canonical-address-p (rgfi *rsp* ,state-var))

     ;; The stack slot 'below' the return address must be canonical
     ;; because the stack pointer returns here when we do the return:
     (canonical-address-p (+ 8 (rgfi *rsp* ,state-var)))))

(defmacro make-standard-state-assumptions-64 (state-var)
  `(and ,@(make-standard-state-assumptions-64-fn state-var)))

;; NOTE: Some of these conjuncts (e.g., stack pointer alignment) are
;; conventions that may not be respected by malware!
(defun standard-state-assumption-64 (x86)
  (declare (xargs :stobjs x86))
  (make-standard-state-assumptions-64 x86))

;; todo: move (calls x86isa::cpuid-flag, which is non-executable):
(in-theory (disable (:e feature-flag)))

;TODO: Show that there is a state that satisfies these assumptions
;TODO: Use this more
;TODO: Test this on a program which uses more than 1 stack slot


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund bytes-loaded-at-address-64 (bytes addr bvp x86)
  (declare (xargs :guard (and (acl2::all-unsigned-byte-p 8 bytes)
                              (true-listp bytes)
                              (consp bytes)
                              (booleanp bvp))
                  :stobjs x86))
  (and ;; We'll base all addresses on the address of the text section
   ;; (we can calculate the relative offset of other things by
   ;; taking their default load addresses (numbers from the
   ;; executable) and subtracting the default load address of the
   ;; text section (also a number stored in the executable).
   ;; The addresses where the program is located are canonical:
   ;; TODO: Or should these be guards (then we could just use program-at)?
   ;; todo: factor out these checks:
   (canonical-address-p addr)
   (canonical-address-p (+ addr
                           ;; (len bytes) ; todo: I've seen a program that ends in RET cause the model to check whether the next address is canonical.  However, changing this broke some proofs.
                           (- (len bytes) 1)
                           ))
   ;; We assume the program (and eventually all data from the
   ;; executable) is loaded into memory.
   ;; (TODO: What about more than 1 section?):
   ;; TODO: "program-at" is not a great name since the bytes may not represent a program:
   (if bvp
       ;; essentially the same as the below PROGRAM-AT claim:
       ;; todo: huge arrays cause STP crashes (exclude these claims from SMT queries)?
       (equal (read-bytes (len bytes) addr x86) bytes)
     (program-at addr bytes x86))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; todo: add 64 to the name
(defund addresses-of-subsequent-stack-slots-aux (num-stack-slots address)
  (declare (xargs :guard (and (natp num-stack-slots)
                              (integerp address) ; strengthen?  what if this goes negative?
                              )))
  (if (zp num-stack-slots)
      nil
    (cons address
          (addresses-of-subsequent-stack-slots-aux (+ -1 num-stack-slots) (+ -8 address)))))

(defthmd addresses-of-subsequent-stack-slots-aux-opener
  (implies (and (syntaxp (quotep num-stack-slots))
                (< num-stack-slots 1000) ;prevent huge expansions
                (not (zp num-stack-slots)))
           (equal (addresses-of-subsequent-stack-slots-aux num-stack-slots address)
                  (cons address
                        (addresses-of-subsequent-stack-slots-aux (+ -1 num-stack-slots) (+ -8 address)))))
  :hints (("Goal" :in-theory (enable addresses-of-subsequent-stack-slots-aux))))

(defthm canonical-address-listp-of-addresses-of-subsequent-stack-slots-aux
  (implies (and (posp num-stack-slots)
                (integerp address))
           (equal (x86isa::canonical-address-listp (addresses-of-subsequent-stack-slots-aux num-stack-slots address))
                  (and (x86isa::canonical-address-p address)
                       (x86isa::canonical-address-p (+ (* -8 (- num-stack-slots 1)) address)))))
  :hints (("Subgoal *1/2" :cases ((equal 1 num-stack-slots)))
          ("Goal" :expand (addresses-of-subsequent-stack-slots-aux 1 address)
           :in-theory (enable addresses-of-subsequent-stack-slots-aux
                              x86isa::canonical-address-p signed-byte-p integer-range-p))))


;; recall that the stack grows downward
;; These are just the starting addresses of the slots (1 address per 8-byte slot)
(defun addresses-of-subsequent-stack-slots (num-stack-slots rsp)
  (declare (xargs :guard (and (natp num-stack-slots)
                              (integerp rsp) ; strengthen?  what if this subsequent stack slots go negative?
                              )))
  (let ((first-slot-address (+ -8 rsp)))
    (addresses-of-subsequent-stack-slots-aux num-stack-slots first-slot-address)))

;; (defun all-addreses-of-stack-slots (num-slots rsp)
;;   (x86isa::create-canonical-address-list (* 8 num-slots) (+ (* -8 num-slots) rsp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Check that the x86 state has TEXT-SECTION-BYTES loaded starting at
;; TEXT-OFFSET and has the program counter set to TEXT-OFFSET plus
;; OFFSET-TO-SUBROUTINE.  Also assume things are disjoint.  TODO: Give this a
;; better name, this is logical, not meta.
(defun standard-assumptions-core-64 (text-section-bytes
                                     text-offset
                                     offset-to-subroutine ;from the start of the text section
                                     stack-slots-needed
                                     bvp
                                     x86)
  (declare (xargs :guard (and (consp text-section-bytes)
                              (true-listp text-section-bytes)
                              (acl2::all-unsigned-byte-p 8 text-section-bytes)
                              (< (len text-section-bytes) (expt 2 48)) ; allow =?
                              (integerp offset-to-subroutine) ; natp?
                              (integerp text-offset) ; strengthen?
                              (natp stack-slots-needed)
                              (booleanp bvp))
                  :stobjs x86))
  (and (standard-state-assumption-64 x86)
       (bytes-loaded-at-address-64 text-section-bytes text-offset bvp x86)
       ;; The program counter is at the start of the routine to lift:
       (equal (x86isa::rip x86) ; note that this is not x::rip!
              (+ text-offset offset-to-subroutine))

       ;; Stack addresses are canonical (could use something like all-addreses-of-stack-slots here, but these addresses are by definition canonical):
       (x86isa::canonical-address-listp (addresses-of-subsequent-stack-slots stack-slots-needed (rgfi *rsp* x86)))
       ;; old: (canonical-address-p (+ -8 (rgfi *rsp* x86))) ;; The stack slot where the RBP will be saved

       ;; The program is disjoint from the part of the stack that is written:
       (if (posp stack-slots-needed)
           ;; todo: make a better version of separate that doesn't require the Ns to be positive (and that doesn't have the useless rwx params):
           (if bvp
                ;; essentially the same as the below SEPARATE claim:
               (disjoint-regions48p (len text-section-bytes) (bvchop 48 text-offset) ; todo: drop the 2 bvchops
                                    (* 8 stack-slots-needed) (bvchop 48 (+ (* -8 stack-slots-needed) (rgfi *rsp* x86))))
             (separate :r (len text-section-bytes) text-offset
                       ;; Only a single stack slot is written
                       ;;old: (create-canonical-address-list 8 (+ -8 (rgfi *rsp* x86)))
                       :r (* 8 stack-slots-needed) (+ (* -8 stack-slots-needed) (rgfi *rsp* x86)))
             )
         ;; Can't call separate here because (* 8 stack-slots-needed) = 0.
         t)))

(defun standard-assumptions-mach-o-64 (subroutine-name
                                       parsed-mach-o
                                       stack-slots-needed
                                       text-offset
                                       bvp
                                       x86)
  (declare (xargs :guard (and (stringp subroutine-name)
                              (acl2::parsed-mach-o-p parsed-mach-o)
                              (natp stack-slots-needed)
                              (natp text-offset)
                              (booleanp bvp))

             :stobjs x86
             :verify-guards nil ;todo
             ))
  (let ((text-section-bytes (acl2::get-mach-o-code parsed-mach-o)) ;all the code, not just the given subroutine
        (text-section-address (acl2::get-mach-o-code-address parsed-mach-o))
        (subroutine-address (acl2::subroutine-address-mach-o subroutine-name parsed-mach-o)))
    (standard-assumptions-core-64 text-section-bytes
                                  text-offset
                                  (- subroutine-address text-section-address)
                                  stack-slots-needed
                                  bvp
                                  x86)))

;; TODO: The error below may not be thrown since this gets inserted as an assumption and simplified rather than being executed.
(defun standard-assumptions-pe-64 (subroutine-name
                                   parsed-executable
                                   stack-slots-needed
                                   text-offset
                                   bvp
                                   x86)
  (declare (xargs :stobjs x86
                  :verify-guards nil ;todo
                  ))
  (standard-assumptions-core-64 (b* (((mv erp info) (acl2::get-pe-text-section-info parsed-executable))
                                     ((when erp) nil))
                                  (acl2::lookup-eq :raw-data info)) ; text-section-bytes, all the code, not just the given subroutine
                                text-offset
                                (acl2::subroutine-address-within-text-section-pe-64 subroutine-name parsed-executable)
                                stack-slots-needed
                                bvp
                                x86))

;; TODO: What should this do if the parsed-elf is bad (e.g., doesn't have a
;; text section)?  Transition to just generating a list of terms?
(defun standard-assumptions-elf-64 (subroutine-name
                                    parsed-elf
                                    stack-slots-needed
                                    text-offset
                                    bvp
                                    x86)
  (declare (xargs :guard (and (stringp subroutine-name)
                              (acl2::parsed-elfp parsed-elf) ; todo: import
                              (natp stack-slots-needed)
                              ;; text-offset is a term?
                              (booleanp bvp)
                              )
                  :stobjs x86
                  :verify-guards nil ; todo
                  ))
  (let ((text-section-bytes (acl2::get-elf-code parsed-elf)) ;all the code, not just the given subroutine
        (text-section-address (acl2::get-elf-text-section-address parsed-elf))
        (subroutine-address (acl2::subroutine-address-elf subroutine-name parsed-elf)))
    (standard-assumptions-core-64 text-section-bytes
                                  text-offset
                                  (- subroutine-address text-section-address)
                                  stack-slots-needed
                                  bvp
                                  x86)))

;todo: factor some of this stuff out into a lifter-common file?

;; An attachable function that always returns nil.
(defun nil2 (x y) (declare (xargs :guard t) (ignore x y)) nil)

(defconst *standard-lifter-enables*
  '(run-until-return))

;; Returns (mv erp nil state)
(defun def-lifted-x86-fn (lifted-name
                          subroutine-name
                          executable
                          stack-slots-needed
                          enables
                          whole-form
                          prove-theorem
                          output
                          assumptions ;TODO: Translate these
                          non-executable
                          restrict-theory
                          state)
  (declare (xargs :stobjs state
                  :guard (and (symbolp lifted-name)
                              (stringp subroutine-name)
                              (natp stack-slots-needed)
                              ;; (output-indicatorp output)
                              (booleanp non-executable))
                  :mode :program))
  (b* (;; Check whether this call to the lifter is redundant:
       ((when (command-is-redundantp whole-form state))
        (mv nil '(value-triple :redundant) state))
       ;; Parse the executable, if needed:
       ((mv erp parsed-executable state)
        (if (stringp executable)
            ;; it's a filename, so parse the file:
            (acl2::parse-executable executable state)
          ;; it's already a parsed-executable:
          (mv nil executable state)))
       ((when erp)
        (er hard? 'def-lifted-x86-fn "Error parsing executable: ~s0." executable)
        (mv t nil state))
       (executable-type (acl2::parsed-executable-type parsed-executable))
       ;; assumptions (these get simplified and so don't have to be in normal form):
       (64-bitp (member-eq executable-type '(:mach-o-64 :elf-64 :pe-64)))
       (assumptions (if (eq :mach-o-64 executable-type)
                        (cons `(standard-assumptions-mach-o-64 ',subroutine-name
                                                               ',parsed-executable
                                                               ',stack-slots-needed
                                                               text-offset
                                                               nil ; bvp
                                                               x86)
                              assumptions)
                      ;; TODO: Support :pe-32
                      (if (eq :pe-64 executable-type)
                          (cons `(standard-assumptions-pe-64 ',subroutine-name
                                                             ',parsed-executable
                                                             ',stack-slots-needed
                                                             text-offset
                                                             nil ; bvp
                                                             x86)
                                assumptions)
                        (if (eq :elf-64 executable-type)
                            (cons `(standard-assumptions-elf-64 ',subroutine-name
                                                                ',parsed-executable
                                                                ',stack-slots-needed
                                                                text-offset
                                                                nil ; bvp
                                                                x86)
                                  assumptions)
                          assumptions))))
       (- (cw "Assumptions: ~x0.~%" assumptions))
       ;; Force the expander not to give up prematurely:
       ((mv & & state)
        ;; can't actually call defattach here for common lisp reasons:
        (acl2::defattach-fn '((acl2::too-many-ifs-pre-rewrite nil2)
                              :system-ok t)
                            state
                            '(defattach (acl2::too-many-ifs-pre-rewrite nil2)
                               :system-ok t)))
       ((mv & & state)
        (acl2::defattach-fn '((acl2::too-many-ifs-post-rewrite nil2)
                              :system-ok t)
                            state
                            '(defattach (acl2::too-many-ifs-post-rewrite nil2)
                               :system-ok t)))
       ;; Do the symbolic simulation:
       (enables (append enables *standard-lifter-enables*))
       (term-to-simulate '(run-until-return x86))
       (term-to-simulate (wrap-in-output-extractor term-to-simulate output 64-bitp state))
       ((mv result runes state)
        (symsim$-fn term-to-simulate
                    assumptions
                    enables
                    state))
       (- (cw "Result: ~x0" result))
       (- (cw "Runes used: ~x0" runes))
       (runes (acl2::drop-fake-runes runes))
       ((when (member-eq 'run-until-stack-shorter-than (acl2::all-ffn-symbs result nil)))
        (mv t (er hard 'lifter "Lifter error: The run did not finish.") state))
       (vars (acl2::all-vars result))
       ;;use defun-nx by default because stobj updates are not all let-bound to x86
       (defun-variant (if non-executable 'defun-nx 'defun))
       (event `(progn (,defun-variant ,lifted-name (,@vars)
                        (declare (xargs ,@(if (member-eq 'x86 vars)
                                              `(:stobjs x86)
                                            nil)
                                        :verify-guards nil ;TODO
                                        ))
                        ,result)
                      ,@(and prove-theorem
                             `((defthm ,(acl2::pack$ lifted-name '-correct)
                                 (implies (and ,@assumptions)
                                          (equal (run-until-return x86)
                                                 (,lifted-name x86)))
                                 :hints ,(if restrict-theory
                                             `(("Goal" :in-theory '(,lifted-name ,@runes)))
                                           `(("Goal" :in-theory (enable ,@enables))))
                                 :otf-flg t)))))
       (event (acl2::extend-progn event (redundancy-table-event whole-form event))))
    (mv nil event state)))

;TODO: Add show variant
(defmacro def-lifted-x86 (&whole whole-form
                                 lifted-name ;name to use for the generated function
                                 subroutine-name ;this assumes there is a symbol table!
                                 executable
                                 stack-slots-needed
                                 &key
                                 (enable 'nil)
                                 (prove-theorem 't)
                                 (output ':all)
                                 (assumptions 'nil) ;extra assumptions in addition to the standard assumptions
                                 (non-executable 't) ;allow :auto?
                                 (restrict-theory 't) ;try to prove the theorem using only the rules reported as being used by the expander tool
                                 )
  `(make-event (def-lifted-x86-fn
                 ',lifted-name
                 ,subroutine-name
                 ,executable
                 ',stack-slots-needed
                 ',enable
                 ',whole-form
                 ',prove-theorem
                 ',output
                 ,assumptions
                 ',non-executable
                 ',restrict-theory
                 state)))

;needed after some x86 model changes:
(in-theory (enable acl2::bvchop-of-+-becomes-bvplus))

(defthm bvchop-of-if
  (equal (bvchop n (if test tp ep))
         (if test
             (bvchop n tp)
           (bvchop n ep))))

(in-theory (enable ;; x86isa::rflagsbits->ac$inline-constant-opener
                   ;; x86isa::rflagsbits->af$inline-constant-opener
                   ;; x86isa::rflagsbits->cf$inline-constant-opener
                   ;; x86isa::rflagsbits->of$inline-constant-opener
                   ;; x86isa::rflagsbits->pf$inline-constant-opener
                   ;; x86isa::rflagsbits->sf$inline-constant-opener
                   ;; x86isa::rflagsbits->zf$inline-constant-opener

                   !rflags-of-!rflagsbits->af
                   !rflags-of-!rflagsbits->cf
                   !rflags-of-!rflagsbits->of
                   !rflags-of-!rflagsbits->pf
                   !rflags-of-!rflagsbits->sf
                   !rflags-of-!rflagsbits->zf

                   rflagsbits->cf$inline-of-xr
                   rflagsbits->pf$inline-of-xr
                   rflagsbits->af$inline-of-xr
                   rflagsbits->zf$inline-of-xr
                   rflagsbits->sf$inline-of-xr
                   rflagsbits->tf$inline-of-xr
                   rflagsbits->intf$inline-of-xr
                   rflagsbits->df$inline-of-xr
                   rflagsbits->of$inline-of-xr
                   rflagsbits->iopl$inline-of-xr
                   rflagsbits->nt$inline-of-xr
                   rflagsbits->rf$inline-of-xr
                   rflagsbits->vm$inline-of-xr
                   rflagsbits->ac$inline-of-xr
                   rflagsbits->vif$inline-of-xr
                   rflagsbits->vip$inline-of-xr
                   rflagsbits->id$inline-of-xr
                   ))
;; (in-theory (enable X86ISA::RFLAGSBITS-FIX$INLINE))
;; (in-theory (enable X86ISA::RFLAGSBITS->CF$INLINE))
;; (in-theory (enable X86ISA::RFLAGSBITS->PF$INLINE))
;; (in-theory (enable X86ISA::RFLAGSBITS->AF$INLINE))
;; (in-theory (enable X86ISA::RFLAGSBITS->ZF$INLINE))
;; (in-theory (enable X86ISA::RFLAGSBITS->SF$INLINE))
;; (in-theory (enable X86ISA::RFLAGSBITS->OF$INLINE))
;; (in-theory (enable X86ISA::RFLAGSBITS->AC$INLINE))

;; (in-theory (enable X86ISA::!RFLAGSBITS->CF$INLINE))
;; (in-theory (enable X86ISA::!RFLAGSBITS->PF$INLINE))
;; (in-theory (enable X86ISA::!RFLAGSBITS->AF$INLINE))
;; (in-theory (enable X86ISA::!RFLAGSBITS->ZF$INLINE))
;; (in-theory (enable X86ISA::!RFLAGSBITS->SF$INLINE))
;; (in-theory (enable X86ISA::!RFLAGSBITS->OF$INLINE))
;; (in-theory (enable X86ISA::!RFLAGSBITS->AC$INLINE))

(in-theory (disable x86isa::write-user-rflags$inline))

(in-theory (enable
            ;; TODO: Add other sizes?:
            x86isa::rml32
            x86isa::rml64))
