; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)
; Contributing Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "types")
(include-book "built-ins/fixtypes")
(include-book "built-ins/clang")

;; The generated book built-ins/gcc.lisp is licensed under the GPL,
;; unlike the rest of this library (see that book).
;; To use this library without it,
;; remove the following include-book
;; and replace *gcc-built-in-functions* with nil in built-in-functions-for.
(include-book "built-ins/gcc")

(include-book "../language/implementation-environments/dialects")

(include-book "std/util/defval" :dir :system)
(include-book "std/strings/strprefixp" :dir :system)

(local (include-book "std/typed-lists/string-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins
  :parents (disambiguation validation)
  :short "Built-in functions, objects, and @('typedef') names in C dialects."
  :long
  (xdoc::topstring
   (xdoc::p
    "Compilers implementing an extended dialect of C often provide
     a variety of ``built-in'' functions, objects, and @('typedef') names.
     These may be used despite never being declared.
     Therefore, some information about built-ins must be hard-coded
     in order to "
    (xdoc::seetopic "disambiguation" "disambiguate")
    " and "
    (xdoc::seetopic "validation" "validate")
    " C programs written in those dialects.")
   (xdoc::p
    "For GCC and Clang, the built-in functions are listed in
     @('*gcc-built-in-functions*') and @('*clang-built-in-functions*'),
     defined in the books @('built-ins/gcc.lisp') and @('built-ins/clang.lisp').
     These books are generated from the compilers' own tables,
     for the compiler releases listed at the start of each book.
     Each book lists a subset of the built-in functions
     that those releases declare implicitly in C.
     Library functions that the compilers also treat as built-ins
     (e.g. @('memcpy')), which must be declared before use,
     are not included.
     When releases or targets disagree on the type of a built-in,
     it has unspecified parameters,
     and an unknown return type if the return types also disagree.
     A built-in whose arguments the compiler checks specially
     (e.g. a type-generic one)
     has unspecified parameters,
     and an unknown return type
     unless the compiler's table gives it reliably.")
   (xdoc::p
    "To regenerate these books, e.g. to add a compiler release,
     list the release in the script @('built-ins/prepare.sh') and run it:
     it fetches the compilers' tables
     and writes them as text files into a cache directory,
     as described in the comments of the script.
     Then, in an ACL2 session on @('built-ins/generate.lisp'), evaluate
     @('(generate-built-in-books \"<cache>/out/\" state)').")
   (xdoc::p
    "The book @('built-ins/gcc.lisp') is derived from GCC,
     and thus licensed under the GNU General Public License,
     unlike the rest of this library.
     A comment before its inclusion in this book
     explains how to omit it.")
   (xdoc::p
    "In the GCC and Clang dialects,
     built-in functions not in these tables
     (e.g. from compiler releases newer than the listed ones)
     are covered by @(tsee prefixed-built-in-identp)
     if their names start with @('__builtin_')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *gcc/clang-built-in-vars*
  :short "A partial list of variables built-in to GCC and Clang."
  :long
  (xdoc::topstring
   (xdoc::p
    "This list is likely incomplete.
     New built-ins are generally added on demand
     as they are encountered in real programs.")
   (xdoc::p
    "This list contains variables corresponding to certain x86 registers.
     We could not find mention of these variables in [GCCM],
     but they have been observed in practical code.
     Experiments suggest that these variables are somewhat restricted in usage.
     The normal pattern seems to be something like")
   (xdoc::codeblock
    "unsigned long __eax = __eax;")
   (xdoc::p
    "after which one can use @('__eax') as a regular variable.
     However, without the declaration above,
     @('__eax') cannot be used as a regular variable.
     This is odd, because the validity of the declaration above
     presupposes that @('__eax') is already in scope.
     It is not clear why such a declaration is needed in the first place.
     To add to the strangeness,
     one can change the above initializer to @('__eax + 1')
     (and presumably other similar expressions)
     and the compiler accepts it.
     Nonetheless, we need to regard these as built-in variables.
     These variables only make sense on an x86 platform:
     we should refine our implementation environments with
     a richer description of the C implementation.")
   (xdoc::p
    "We also include @('latent_entropy').
     This variable was observed in the preprocessed output
     of a kernel module
     This is presumably introduced by the ``latent entropy'' GCC plugin.")
   (xdoc::p
    "We regard these variables as also being built-in to Clang.
     This may need revision at some point."))
  (list (built-in-var "__eax" (type-unknown))
        (built-in-var "__ebp" (type-unknown))
        (built-in-var "__ebx" (type-unknown))
        (built-in-var "__ecx" (type-unknown))
        (built-in-var "__edi" (type-unknown))
        (built-in-var "__edx" (type-unknown))
        (built-in-var "__esi" (type-unknown))
        (built-in-var "__esp" (type-unknown))
        (built-in-var "latent_entropy" (type-unknown)))
  ///
  (assert-event (built-in-var-listp *gcc/clang-built-in-vars*))
  (assert-event (no-duplicatesp-equal
                 (built-in-var-list->name *gcc/clang-built-in-vars*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *cheri-built-in-functions*
  :short "The list of functions built-in to CHERI."
  :long
  (xdoc::topstring-p
   "This list contains all functions listed in [CHERI:Table 4.2],
    correcting two apparent typos in that table:
    the cause register functions are listed as
    @('__builtin_cheri_cause.get') and @('__builtin_cheri_cause.set'),
    which are not identifiers,
    and @('__builtin_cheri_kernel_cap1_get') is listed twice,
    where the second entry, for register @('$c28'),
    must be @('__builtin_cheri_kernel_cap2_get').")
  (list (built-in-fun "__builtin_memcap_length_set"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_length_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_bounds_set"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_base_increment"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_base_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_perms_and"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_perms_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_type_set"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_type_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_tag_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_sealed_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_tag_clear"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_seal"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_unseal"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_perms_check"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_type_check"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_offset_increment"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_offset_set"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_offset_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_program_counter_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_global_data_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_memcap_stack_get"
                      (type-unknown)
                      (type-params-unspecified))
        ;; Listed as __builtin_cheri_cause.get in [CHERI:Table 4.2].
        (built-in-fun "__builtin_cheri_cause_get"
                      (type-unknown)
                      (type-params-unspecified))
        ;; Listed as __builtin_cheri_cause.set in [CHERI:Table 4.2].
        (built-in-fun "__builtin_cheri_cause_set"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_cheri_invoke_data_cap_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_cheri_kernel_cap1_get"
                      (type-unknown)
                      (type-params-unspecified))
        ;; Listed as __builtin_cheri_kernel_cap1_get in [CHERI:Table 4.2].
        (built-in-fun "__builtin_cheri_kernel_cap2_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_cheri_kernel_code_cap_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_cheri_kernel_data_cap_get"
                      (type-unknown)
                      (type-params-unspecified))
        (built-in-fun "__builtin_cheri_exception_program_counter_cap_get"
                      (type-unknown)
                      (type-params-unspecified)))
  ///
  (assert-event (built-in-fun-listp *cheri-built-in-functions*))
  (assert-event (no-duplicatesp-equal
                 (built-in-fun-list->name *cheri-built-in-functions*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *cheri-built-in-fun/var-names*
  :short "A list of functions and variables built-in to CHERI."
  (built-in-fun-list->name *cheri-built-in-functions*)
  ///
  (assert-event (string-listp *cheri-built-in-fun/var-names*))
  (assert-event (no-duplicatesp-equal *cheri-built-in-fun/var-names*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *gcc/clang-built-in-typedefs*
  :short "A partial list of @('typedef') names built-in to both GCC and Clang."
  :long
  (xdoc::topstring
   (xdoc::p
    "Clang declares these names at file scope
     before the translation unit begins,
     as if by @('typedef') declarations.
     GCC also lets a @('typedef') or enumeration constant at file scope
     redeclare them with any type.
     We declare them at file scope,
     so a redefinition must be compatible with the type we give them.")
   (xdoc::p
    "@('__builtin_va_list') is described in "
    (xdoc::ahref
     "https://clang.llvm.org/docs/LanguageExtensions.html#variadic-function-builtins"
     "[CLE#variadic-function-builtins]")
    " as a predefined @('typedef') for the target-specific @('va_list') type.
     The other names do not appear to be documented,
     but are observed to behave like @('typedef')s in practice.")
   (xdoc::p
    "The compilers declare @('__int128_t') and @('__uint128_t')
     only on targets with 128-bit integers,
     and @('__builtin_ms_va_list') only on some targets, such as x86-64.
     We do not model the target, so we always include them.")
   (xdoc::p
    "The types of @('__int128_t') and @('__uint128_t')
     are @('__int128') and @('unsigned __int128'),
     which we approximate as the unknown arithmetic type.
     The @('va_list') types depend on the target,
     so we approximate them as the unknown built-in type."))
  (list (built-in-typedef "__int128_t" (type-unknown-arithmetic))
        (built-in-typedef "__uint128_t" (type-unknown-arithmetic))
        (built-in-typedef "__builtin_va_list" (type-unknown-builtin))
        (built-in-typedef "__builtin_ms_va_list" (type-unknown-builtin)))
  ///
  (assert-event (built-in-typedef-listp *gcc/clang-built-in-typedefs*))
  (assert-event (no-duplicatesp-equal
                 (built-in-typedef-list->name *gcc/clang-built-in-typedefs*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *gcc-built-in-typedefs*
  :short "A partial list of @('typedef') names
          built-in to GCC but not to Clang."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are declared like
     the ones in @(tsee *gcc/clang-built-in-typedefs*).
     GCC declares @('__builtin_sysv_va_list') on x86-64.
     The x86 back end declares @('__float80'), @('__float128'), and @('__bf16').
     Some other back ends declare some of these names in the same way.")
   (xdoc::p
    "We approximate the types of
     @('__float80'), @('__float128'), and @('__bf16')
     as the unknown arithmetic type."))
  (list (built-in-typedef "__builtin_sysv_va_list" (type-unknown-builtin))
        (built-in-typedef "__float80" (type-unknown-arithmetic))
        (built-in-typedef "__float128" (type-unknown-arithmetic))
        (built-in-typedef "__bf16" (type-unknown-arithmetic)))
  ///
  (assert-event (built-in-typedef-listp *gcc-built-in-typedefs*))
  (assert-event (no-duplicatesp-equal
                 (built-in-typedef-list->name *gcc-built-in-typedefs*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *clang-built-in-typedefs*
  :short "A partial list of @('typedef') names
          built-in to Clang but not to GCC."
  :long
  (xdoc::topstring
   (xdoc::p
    "Clang declares @('__NSConstantString') like
     the names in @(tsee *gcc/clang-built-in-typedefs*).
     It denotes a structure type used for constant string literals
     of Objective-C and of Apple's CoreFoundation library.
     The structure type is defined by the compiler,
     and is distinct from any structure type declared in the program,
     even one with the same tag @('__NSConstantString_tag'),
     so we approximate it as the unknown built-in type."))
  (list (built-in-typedef "__NSConstantString" (type-unknown-builtin)))
  ///
  (assert-event (built-in-typedef-listp *clang-built-in-typedefs*))
  (assert-event (no-duplicatesp-equal
                 (built-in-typedef-list->name *clang-built-in-typedefs*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *cheri-built-in-typedefs*
  :short "A partial list of @('typedef') names built-in to CHERI."
  :long
  (xdoc::topstring
   (xdoc::p
    "CHERI Clang declares @('__intcap_t') and @('__uintcap_t') like
     the names in @(tsee *gcc/clang-built-in-typedefs*).
     They denote the types @('__intcap') and @('unsigned __intcap'),
     which we approximate as the unknown arithmetic type."))
  (list (built-in-typedef "__intcap_t" (type-unknown-arithmetic))
        (built-in-typedef "__uintcap_t" (type-unknown-arithmetic)))
  ///
  (assert-event (built-in-typedef-listp *cheri-built-in-typedefs*))
  (assert-event (no-duplicatesp-equal
                 (built-in-typedef-list->name *cheri-built-in-typedefs*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define built-in-functions-for ((dialect c::dialectp))
  :returns (built-ins built-in-fun-listp)
  :short "List of built-ins functions according to the C dialect."
  (b* (((c::dialect dialect) dialect)
       (compiler-built-ins (cond (dialect.gcc *gcc-built-in-functions*)
                                 (dialect.clang *clang-built-in-functions*)
                                 (t nil))))
    (if dialect.cheri
        (append *cheri-built-in-functions* compiler-built-ins)
      compiler-built-ins))

  ///

  (more-returns
   (built-ins true-listp :rule-classes :type-prescription))

  (defret no-duplicatesp-equal-of-names-of-built-in-functions-for
    (no-duplicatesp-equal (built-in-fun-list->name built-ins))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define built-in-vars-for ((dialect c::dialectp))
  :returns (built-ins built-in-var-listp)
  :short "List of built-ins variables according to the C dialect."
  (if (c::dialect-gcc/clangp dialect)
      *gcc/clang-built-in-vars*
    nil)

  ///

  (more-returns
   (built-ins true-listp :rule-classes :type-prescription))

  (defret no-duplicatesp-equal-of-names-of-built-in-vars-for
    (no-duplicatesp-equal (built-in-var-list->name built-ins))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define built-in-typedefs-for ((dialect c::dialectp))
  :returns (built-ins built-in-typedef-listp)
  :short "List of built-in @('typedef') names according to the C dialect."
  (b* (((c::dialect dialect) dialect))
    (cond (dialect.gcc (append *gcc/clang-built-in-typedefs*
                               *gcc-built-in-typedefs*))
          (dialect.clang (append *gcc/clang-built-in-typedefs*
                                 *clang-built-in-typedefs*
                                 (and dialect.cheri
                                      *cheri-built-in-typedefs*)))
          (t nil)))

  ///

  (more-returns
   (built-ins true-listp :rule-classes :type-prescription))

  (defret no-duplicatesp-equal-of-names-of-built-in-typedefs-for
    (no-duplicatesp-equal (built-in-typedef-list->name built-ins))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define built-in-fun/var-names-for ((dialect c::dialectp))
  :returns (built-ins string-listp)
  :short "List of built-ins according to the C dialect."
  (append (built-in-var-list->name (built-in-vars-for dialect))
          (built-in-fun-list->name (built-in-functions-for dialect)))

  ///

  (more-returns
   (built-ins true-listp :rule-classes :type-prescription)
   (built-ins no-duplicatesp-equal
              :hints (("Goal" :in-theory (enable built-in-vars-for
                                                 built-in-functions-for))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define prefixed-built-in-identp ((ident identp) (dialect c::dialectp))
  :returns (yes/no booleanp)
  :short "Check if an identifier is treated as a built-in
          because of its @('__builtin_') prefix."
  :long
  (xdoc::topstring
   (xdoc::p
    "GCC and Clang have a very large number of built-ins
     whose names start with @('__builtin_').
     The tables of built-in functions list those
     of the compiler releases they were generated from
     (see @(see built-ins)),
     but other releases may have more.
     So in the GCC and Clang dialects
     we treat any such identifier that is not in scope
     as a built-in of unknown type.")
   (xdoc::p
    "Such identifiers are reserved [C17:7.1.3/1]."))
  (b* ((name (ident->unwrap ident)))
    (and (c::dialect-gcc/clangp dialect)
         (stringp name)
         (str::strprefixp "__builtin_" name)))
  :hooks (:fix))
