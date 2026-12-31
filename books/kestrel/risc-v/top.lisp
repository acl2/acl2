; RISC-V Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
; Copyright (C) 2026 Kestrel Technology LLC (http://kestreltechnology.com)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RISCV")

(include-book "specification/top")
(include-book "executable/top")
(include-book "optimized/top")
(include-book "specialized/top")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ riscv
  :parents (acl2::projects acl2::kestrel-books)
  :short "An ACL2 library for RISC-V."
  :long
  (xdoc::topstring
   (xdoc::p
    (xdoc::ahref "https://riscv.org" "RISC-V")
    " is an open instruction set architecture (ISA)
     based on reduced-instruction-set-computer (RISC) principles.
     RISC-V is modular, with base instruction sets and optional extensions.")
   (xdoc::p
    "This ACL2 library includes
     a formalization of part of the RISC-V ISA:
     unprivileged RV32IM, RV64IM, RV32EM, and RV64EM,
     (except for
     the @('FENCE'), @('HINT'), @('ECALL') and @('EBREAK') instructions),
     fully readable and writable address space,
     and no alignment checks for data in memory
     (but there are alignment checks for instructions).")
   (xdoc::p
    "We provide a generic model of RISC-V,
     parameterized over a growing set of features,
     and we also provide two specialized models tailored to RV32IM and RV64IM.
     We are working on re-obtaining the specialized models via
     transformation and specialization of the general model.")
   (xdoc::p
    "This library is based on the following sources:")
   (xdoc::ul
    (xdoc::li
     (xdoc::ahref "https://riscv.org/technical/specifications/"
                  "The RISC-V Instruction Set Manual Volume 1,
                   Unprivileged Architecture Version 20250508")
     ", referenced as `[ISA]' in the documentation of this library.
      Chapters and sections are referenced
      by appending their designations separated by colon,
      e.g. `[ISA:2.2]' references Section 2.2 of [ISA].")
    (xdoc::li
     (xdoc::ahref "https://riscv.org/technical/specifications/"
                  "The RISC-V Instruction Set Manual Volume 2,
                   Privileged Architecture Version 20250508")
     ", referenced as `[ISAP]' in the documentation of this library.
      Chapters and sections are referenced
      by appending their designations separated by colon,
      e.g. `[ISAP:3.3]' references Section 3.3 of [ISAP]."))
   (xdoc::p
    "These square-bracketed references may be used
     as nouns or parenthetically."))
  :order-subtopics (specification
                    executable
                    optimized
                    specialized))

(xdoc::defpointer risc-v riscv)
(xdoc::defpointer rv32im riscv)
(xdoc::defpointer rv64im riscv)
