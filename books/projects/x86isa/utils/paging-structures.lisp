; X86ISA Library

; Note: The license below is based on the template at:
; http://opensource.org/licenses/BSD-3-Clause

; Copyright (C) 2015, Regents of the University of Texas
; Copyright (C) 2026, Kestrel Technology, LLC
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
; Contributing Author:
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

(defxdoc+ paging-bitstructs
  :parents (structures)
  :short "Bitstructs related to the paging data structures."
  :long
  (xdoc::topstring
   (xdoc::p
    "For now we only model structures for 4-level paging,
     which AMD calls long-mode 4-level paging
     [AMD 2, Oct 2026, Section 5.3].
     As mentioned in [Intel 3, Sep 2026, Section 5.1.1, footnote 1],
     this paging mode was previously called `IA-32e paging':
     this is why the names of the bitstructs below start with @('ia32e').
     We may want to update these names at some point,
     perhaps when we add structures for the other three paging modes.")
   (xdoc::p
    "We use Intel's term `page-directory-pointer-table entry (PDPTE)'
     [Intel 3, Sep 2026, Tables 5-16 and 5-17].
     AMD calls it `page-directory-pointer entry (PDPE)'
     [AMD 2, Oct 2026, Sections 5.3.3 through 5.3.5].
     Both terms apply to entries that map a 1GB page
     and to entries that reference a page directory.")
   (xdoc::p
    "In all the paging structure entries modeled here,
     bit 0 is the present bit (P).
     A page walk that encounters a non-present entry (P = 0)
     causes a page fault.
     In such an entry, bits 63:1 are shown as ignored
     in [Intel 3, Sep 2026, Section 5.5.4 and Figure 5-11]
     and described as available to software
     in [AMD 2, Oct 2026, Section 5.4.1].
     The descriptions of these bits below apply to present entries (P = 1).")
   (xdoc::p
    "In PDPTEs and PDEs, bit 7 is the page size bit (PS).
     With PS = 0, the entry references an inferior paging structure.
     A PDE with PS = 1 maps a 2MB page.
     On processors that support 1GB pages,
     a PDPTE with PS = 1 maps a 1GB page [AMD 2, Oct 2026, Section 5.3].
     Both manuals use the name PS
     (see [Intel 3, Sep 2026, Tables 5-16 through 5-19]
     and [AMD 2, Oct 2026, Sections 5.1.5 and 5.4.1]),
     and the figures in both show the value of the bit, 1 or 0,
     instead of its name
     (see [Intel 3, Sep 2026, Figure 5-11]
     and [AMD 2, Oct 2026, Figures 5-21, 5-22, 5-28, 5-29, and 5-34]).
     The corresponding bitstructs have a @('ps') field for this bit.
     Bit 7 is reserved (must be 0) in PML4Es
     (see @(tsee ia32e-pml4eBits))
     and is the PAT bit in PTEs.")
   (xdoc::p
    "Intel specifies that on processors without 1GB page support,
     PS is reserved (must be 0) in present PDPTEs
     [Intel 3, Sep 2026, Section 5.5.4, page 5-24, footnote 1].
     CPUID function @('8000_0001h') reports 1GB page support in bit 26 of EDX
     (see [Intel 3, Sep 2026, Section 5.1.4]
     and [AMD 2, Oct 2026, Section 5.3.5]).
     Our model currently assumes support for 1GB pages.")
   (xdoc::p
    "In [Intel 3, Sep 2026, Tables 5-15 through 5-20 and Figure 5-11],
     the address in an entry ends at bit M-1,
     and bits 51:M are reserved (must be 0),
     where M is MAXPHYADDR [Intel 3, Sep 2026, Section 5.1.4],
     which is at most 52 and varies across processors.
     The figures in [AMD 2, Oct 2026, Sections 5.3.3 through 5.3.5]
     instead show an address field that ends at bit 51,
     noting that an implementation may support fewer bits.
     [AMD 2, Oct 2026, Section 5.4.1] says that
     software must clear the unimplemented high-order bits to 0
     in the address of an inferior paging structure,
     without calling these bits reserved.
     Like the AMD figures,
     our bitstructs have a single field that ends at bit 51;
     in Intel's terms, it consists of the address and the reserved bits.
     This works for any M:
     the reserved bits are 0 in every entry used for translation,
     so the field contains the address;
     [Intel 3, Sep 2026, Section 5.5.4] also takes
     bits 51:12, 51:21, or 51:30 from the entries.
     However, our model currently assumes M = 52:
     it has 52-bit physical addresses,
     and it does not check that bits 51:M are 0.")
   (xdoc::p
    "The page attribute table (PAT) bit is bit 7 in PTEs mapping 4KB pages
     and bit 12 in PDEs mapping 2MB pages and PDPTEs mapping 1GB pages
     (see [Intel 3, Sep 2026, Tables 5-16, 5-18, and 5-20]
     and [AMD 2, Oct 2026, Section 5.4.1]).
     Both [Intel 3, Sep 2026, Section 14.12.1]
     and [AMD 2, Oct 2026, Section 7.8.3]
     specify that CPUID function @('0000_0001h') reports PAT support
     in bit 16 of EDX and that PAT is always enabled when supported.
     AMD also specifies that CPUID function @('8000_0001h')
     reports PAT support in the same bit.")
   (xdoc::p
    "Intel states that all processors that support 4-level paging
     also support PAT
     [Intel 3, Sep 2026, Table 5-16, note 1, and Section 5.9.1].
     AMD states that some processors lack PAT support
     [AMD 2, Oct 2026, Section 5.4.1]
     and that on those processors the PAT bit is reserved (must be 0)
     [AMD 2, Oct 2026, Section 7.8.2].
     We have found no equivalent guarantee in the AMD manual,
     but this does not imply that AMD permits 4-level paging without PAT.
     Our model currently accepts either value of the @('pat') field
     without checking for PAT support.")
   (xdoc::p
    "In entries that map a page, bit 8 is the global bit (G):
     when CR4.PGE = 1, it determines whether the translation is global
     (see [Intel 3, Sep 2026, Tables 5-16, 5-18, and 5-20]
     and [AMD 2, Oct 2026, Sections 5.4.1 and 5.5.2]).
     When CR4.PGE = 0, the Intel tables say that G is ignored.
     AMD does not say so explicitly:
     it says that use of G requires CR4.PGE = 1
     [AMD 2, Oct 2026, Section 5.4.1]
     and that global-page extensions are disabled when CR4.PGE = 0
     [AMD 2, Oct 2026, Section 5.5.2].
     Our model currently ignores the @('g') field:
     it invalidates its whole TLB whenever CR3 is loaded.")
   (xdoc::p
    "The figures in [AMD 2, Oct 2026, Sections 5.3.3 through 5.3.5]
     show bits 11:9 as AVL (available to software)
     in all the paging structure entries modeled here.
     [Intel 3, Sep 2026, Figure 5-11] shows bits 10:9 as ignored
     and bit 11 as R (restart).
     Both architectures ignore all three bits for ordinary paging,
     which AMD calls normal paging.
     During HLAT paging [Intel 3, Sep 2026, Section 5.5.5]
     or GAAT paging [AMD 2, Oct 2026, Sections 5.4.1 and 15.40.1],
     the processor restarts translation with ordinary paging if bit 11 is set.
     Thus our bitstructs have a separate @('r') field for bit 11.")
   (xdoc::p
    "In entries that reference an inferior paging structure
     (PML4Es, PDPTEs with PS = 0, and PDEs with PS = 0),
     bits 62:52 are shown as ignored
     in [Intel 3, Sep 2026, Figure 5-11 and Tables 5-15, 5-17, and 5-19]
     and as available to software
     in [AMD 2, Oct 2026, Figures 5-20 through 5-22, 5-27, 5-28, and 5-33].
     In entries that map a page
     (PDPTEs mapping 1GB pages,
     PDEs mapping 2MB pages,
     and PTEs mapping 4KB pages),
     the same applies to bits 58:52
     (see [Intel 3, Sep 2026, Figure 5-11 and Tables 5-16, 5-18, and 5-20]
     and [AMD 2, Oct 2026, Figures 5-23, 5-29, and 5-34]).")
   (xdoc::p
    "In entries that map a page,
     bits 62:59 form the protection key field @('pkey'),
     which AMD calls memory protection key (MPK)
     [AMD 2, Oct 2026, Section 5.4.1].
     Intel uses it to control data accesses
     to user-mode addresses when CR4.PKE = 1
     and to supervisor-mode addresses when CR4.PKS = 1,
     and ignores these bits when CR4.PKE = 0 and CR4.PKS = 0
     [Intel 3, Sep 2026, Section 5.6.2].
     AMD has no supervisor protection keys:
     it uses the field to control data accesses
     to user-mode addresses when CR4.PKE = 1,
     and ignores it for supervisor-mode addresses
     [AMD 2, Oct 2026, Section 5.6.7].
     When CR4.PKE = 0,
     AMD describes these bits as ignored
     [AMD 2, Oct 2026, Section 5.4.1]
     and shows them as available to software
     [AMD 2, Oct 2026, Figures 5-23, 5-29, and 5-34].
     Our model currently performs no protection key checks.")
   (xdoc::p
    "In all the paging structure entries modeled here,
     Intel calls bit 63 XD (execute-disable)
     [Intel 3, Sep 2026, Sections 5.5.4 and 5.6.1]
     and AMD calls it NX (no execute)
     [AMD 2, Oct 2026, Sections 5.4.1 and 5.6.3].
     Our bitstructs use the name @('xd') for this bit.
     Both manuals specify that when EFER.NXE = 1,
     an instruction fetch causes a page fault if bit 63 is set
     in any entry controlling the translation.
     When EFER.NXE = 0, bit 63 is reserved (must be 0)
     in every present entry."))
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct ia32e-page-tablesBits
  :short "Common bit fields for paging structures."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 3, Sep 2026, Tables 5-15 through 5-20 and Figure 5-11]
     and [AMD 2, Oct 2026, Sections 5.3.3 through 5.3.5 and 5.4.1].")
   (xdoc::p
    "The field @('reference-addr') refers to
     the 40 bits in a paging structure entry
     that contain the address of the inferior paging structure.
     If this paging entry maps a page
     (a PDPTE or PDE with PS = 1, or any PTE)
     instead of referencing an inferior structure,
     do not use the @('reference-addr') field to access the address of the page.
     Use dedicated operations
     (e.g. those defined from the bitstruct @(tsee ia32e-pdpte-1GB-pageBits))
     in that case,
     because unlike @('reference-addr'),
     the address of the mapped page is contained in
     different-sized fields for each paging structure.")
   (xdoc::p
    "Note that the
     @('d'), @('ps'), @('res1'), @('res2'), and @('reference-addr') fields
     are not common to all the paging structures.
     It could be appropriate to:")
   (xdoc::ul
    (xdoc::li
     "Rename @('d') to @('d/res').")
    (xdoc::li
     "Rename @('ps') to @('ps/pat').")
    (xdoc::li
     "Split @('res1') into @('g/res') for bit 8
      and @('res1') for bits 10:9.")
    (xdoc::li
     "Split @('res2') into @('res2') for bits 58:52
      and @('pkey/res') for bits 62:59.")
    (xdoc::li
     "Split @('reference-addr') into multiple fields."))
   (xdoc::p
    "We may do that at some point,
     but the current names,
     although not fully descriptive,
     may be adequate for the current uses of this structure."))
  ((p bitp)                 ;; Present
   (r/w bitp)               ;; Read/write
   (u/s bitp)               ;; User/supervisor
   (pwt bitp)               ;; Page-level write-through
   (pcd bitp)               ;; Page-level cache disable
   (a bitp)                 ;; Accessed
   (d bitp)                 ;; Dirty (or ignored)
   (ps bitp)                ;; Page size (or PAT)
   (res1 3bits)             ;; Ignored (bits 10:8),
                            ;; or global translation in bit 8
   (r bitp)                 ;; Ignored for ordinary paging;
                            ;; restart for HLAT/GAAT paging
   (reference-addr 40bits)  ;; Address of inferior paging structure
   (res2 11bits)            ;; Ignored (bits 62:52),
                            ;; or protection key in bits 62:59
   (xd bitp))               ;; Execute-disable
  :msb-first nil
  :inline t)

(local
 (defthm ia32e-page-tables-layout-ok
   (iff (ia32e-page-tablesBits-p x)
        (unsigned-byte-p 64 x))
   :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct ia32e-pml4eBits
  :short "Format of a PML4 entry (PML4E)
          that references a page-directory-pointer table."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 3, Sep 2026, Table 5-15 and Figure 5-11]
     and [AMD 2, Oct 2026, Figures 5-20, 5-27, and 5-33].
     These AMD figures show the same format,
     repeated for clarity [AMD 2, Oct 2026, Sections 5.3.4 and 5.3.5].")
   (xdoc::p
    "The AMD figures show bit 7 as MBZ (must be zero),
     while the Intel table retains the name PS, which we use here.
     The Intel table says that it must be 0, so there is consistency.")
   (xdoc::p
    "The AMD figures show bit 8 as MBZ (must be zero).
     We follow Intel in treating this bit as ignored."))
  ((p bitp)      ;; Present
   (r/w bitp)    ;; Read/write
   (u/s bitp)    ;; User/supervisor
   (pwt bitp)    ;; Page-level write-through
   (pcd bitp)    ;; Page-level cache disable
   (a bitp)      ;; Accessed
   (ign1 bitp)   ;; Ignored
   (ps bitp)     ;; Reserved (must be 0)
   (ign2 3bits)  ;; Ignored (bits 10:8)
   (r bitp)      ;; Ignored for ordinary paging; restart for HLAT/GAAT paging
   (pdpt 40bits) ;; Address of page-directory-pointer table (bits 51:12)
   (ign3 11bits) ;; Ignored (bits 62:52)
   (xd bitp))    ;; If IA32_EFER.NXE = 1, execute-disable; otherwise reserved
  :msb-first nil
  :inline t)

(local
 (defthm ia32e-pml4e-layout-ok
   (iff (ia32e-pml4eBits-p x)
        (unsigned-byte-p 64 x))
   :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct ia32e-pdpte-1GB-pageBits
  :short "Format of a page-directory-pointer-table entry (PDPTE)
          that maps a 1GB page."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 3, Sep 2026, Table 5-16 and Figure 5-11]
     and [AMD 2, Oct 2026, Figure 5-34]."))
  ((p bitp)      ;; Present
   (r/w bitp)    ;; Read/write
   (u/s bitp)    ;; User/supervisor
   (pwt bitp)    ;; Page-level write-through
   (pcd bitp)    ;; Page-level cache disable
   (a bitp)      ;; Accessed
   (d bitp)      ;; Dirty
   (ps bitp)     ;; Page size (must be 1)
   (g bitp)      ;; Global translation
   (ign1 2bits)  ;; Ignored (bits 10:9)
   (r bitp)      ;; Ignored for ordinary paging; restart for HLAT/GAAT paging
   (pat bitp)    ;; PAT
   (res 17bits)  ;; Reserved (bits 29:13)
   (page 22bits) ;; Address of 1GB page (bits 51:30)
   (ign2 7bits)  ;; Ignored (bits 58:52)
   (pkey 4bits)  ;; Protection key (bits 62:59)
   (xd bitp))    ;; If IA32_EFER.NXE = 1, execute-disable; otherwise reserved
  :msb-first nil
  :inline t)

(local
 (defthm ia32e-pdpte-1GB-page-layout-ok
   (iff (ia32e-pdpte-1GB-pageBits-p x)
        (unsigned-byte-p 64 x))
   :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct ia32e-pdpte-pg-dirBits
  :short "Format of a page-directory-pointer-table entry (PDPTE)
          that references a page directory."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 3, Sep 2026, Table 5-17 and Figure 5-11]
     and [AMD 2, Oct 2026, Figures 5-21 and 5-28].
     These AMD figures show the same format,
     repeated for clarity [AMD 2, Oct 2026, Section 5.3.4]."))
  ((p bitp)      ;; Present
   (r/w bitp)    ;; Read/write
   (u/s bitp)    ;; User/supervisor
   (pwt bitp)    ;; Page-level write-through
   (pcd bitp)    ;; Page-level cache disable
   (a bitp)      ;; Accessed
   (ign1 bitp)   ;; Ignored
   (ps bitp)     ;; Page size (must be 0)
   (ign2 3bits)  ;; Ignored (bits 10:8)
   (r bitp)      ;; Ignored for ordinary paging; restart for HLAT/GAAT paging
   (pd 40bits)   ;; Address of 4KB page directory (bits 51:12)
   (ign3 11bits) ;; Ignored (bits 62:52)
   (xd bitp))    ;; If IA32_EFER.NXE = 1, execute-disable; otherwise reserved
  :msb-first nil
  :inline t)

(local
 (defthm ia32e-pdpte-pg-dir-layout-ok
   (iff (ia32e-pdpte-pg-dirBits-p x)
        (unsigned-byte-p 64 x))
   :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct ia32e-pde-2MB-pageBits
  :short "Format of a page-directory entry that maps a 2MB page."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 3, Sep 2026, Table 5-18 and Figure 5-11]
     and [AMD 2, Oct 2026, Figure 5-29]."))
  ((p bitp)      ;; Present
   (r/w bitp)    ;; Read/write
   (u/s bitp)    ;; User/supervisor
   (pwt bitp)    ;; Page-level write-through
   (pcd bitp)    ;; Page-level cache disable
   (a bitp)      ;; Accessed
   (d bitp)      ;; Dirty
   (ps bitp)     ;; Page size (must be 1)
   (g bitp)      ;; Global translation
   (ign1 2bits)  ;; Ignored (bits 10:9)
   (r bitp)      ;; Ignored for ordinary paging; restart for HLAT/GAAT paging
   (pat bitp)    ;; PAT
   (res 8bits)   ;; Reserved (bits 20:13)
   (page 31bits) ;; Address of 2MB page (bits 51:21)
   (ign2 7bits)  ;; Ignored (bits 58:52)
   (pkey 4bits)  ;; Protection key (bits 62:59)
   (xd bitp))    ;; If IA32_EFER.NXE = 1, execute-disable; otherwise reserved
  :msb-first nil
  :inline t)

(local
 (defthm ia32e-pde-2MB-page-layout-ok
   (iff (ia32e-pde-2MB-pageBits-p x)
        (unsigned-byte-p 64 x))
   :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct ia32e-pde-pg-tableBits
  :short "Format of a page-directory entry that references a page table."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 3, Sep 2026, Table 5-19 and Figure 5-11]
     and [AMD 2, Oct 2026, Figure 5-22]."))
  ((p bitp)      ;; Present
   (r/w bitp)    ;; Read/write
   (u/s bitp)    ;; User/supervisor
   (pwt bitp)    ;; Page-level write-through
   (pcd bitp)    ;; Page-level cache disable
   (a bitp)      ;; Accessed
   (ign1 bitp)   ;; Ignored
   (ps bitp)     ;; Page size (must be 0)
   (ign2 3bits)  ;; Ignored (bits 10:8)
   (r bitp)      ;; Ignored for ordinary paging; restart for HLAT/GAAT paging
   (pt 40bits)   ;; Address of 4KB page table (bits 51:12)
   (ign3 11bits) ;; Ignored (bits 62:52)
   (xd bitp))    ;; If IA32_EFER.NXE = 1, execute-disable; otherwise reserved
  :msb-first nil
  :inline t)

(local
 (defthm ia32e-pde-pg-table-layout-ok
   (iff (ia32e-pde-pg-tableBits-p x)
        (unsigned-byte-p 64 x))
   :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defbitstruct ia32e-pte-4K-pageBits
  :short "Format of a page-table entry that maps a 4KB page."
  :long
  (xdoc::topstring
   (xdoc::p
    "See [Intel 3, Sep 2026, Table 5-20 and Figure 5-11]
     and [AMD 2, Oct 2026, Figure 5-23]."))
  ((p bitp)      ;; Present
   (r/w bitp)    ;; Read/write
   (u/s bitp)    ;; User/supervisor
   (pwt bitp)    ;; Page-level write-through
   (pcd bitp)    ;; Page-level cache disable
   (a bitp)      ;; Accessed
   (d bitp)      ;; Dirty
   (pat bitp)    ;; PAT
   (g bitp)      ;; Global translation
   (ign1 2bits)  ;; Ignored (bits 10:9)
   (r bitp)      ;; Ignored for ordinary paging; restart for HLAT/GAAT paging
   (page 40bits) ;; Address of 4KB page (bits 51:12)
   (ign2 7bits)  ;; Ignored (bits 58:52)
   (pkey 4bits)  ;; Protection key (bits 62:59)
   (xd bitp))    ;; If IA32_EFER.NXE = 1, execute-disable; otherwise reserved
  :msb-first nil
  :inline t)

(local
 (defthm ia32e-pte-4k-page-layout-ok
   (iff (ia32e-pte-4k-pageBits-p x)
        (unsigned-byte-p 64 x))
   :rule-classes nil))
