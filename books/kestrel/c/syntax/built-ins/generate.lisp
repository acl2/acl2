; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "../types")
(include-book "../../language/portable-ascii-identifiers")

(include-book "kestrel/file-io-light/read-file-into-line-list" :dir :system)
(include-book "kestrel/file-io-light/write-strings-to-file" :dir :system)
(include-book "kestrel/lists-light/group-def" :dir :system)
(include-book "std/strings/cat" :dir :system)
(include-book "std/strings/strprefixp" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator
  :parents (built-ins)
  :short "Generator of the tables of built-in functions
          of GCC, Clang, and the CHERI fork of Clang."
  :long
  (xdoc::topstring
   (xdoc::p
    "This generates the books
     @('clang.lisp'), @('gcc.lisp'), and @('cheri.lisp')
     in the directory of this book,
     from the tab-separated files written by the script @('prepare.sh')
     in the same directory;
     the comments at the start of that script describe those files.
     It is run in an ACL2 session on this book, as")
   (xdoc::codeblock
    "(generate-built-in-books \"<cache>/out/\" state)")
   (xdoc::p
    "where @('<cache>') is the cache directory of @('prepare.sh').")
   (xdoc::p
    "Each generated book defines a list of @(see built-in-fun)s
     for a subset of the built-in functions
     that the listed releases of the compiler declare implicitly in C.
     Built-in library functions, which must be declared before use,
     are not included.
     The list in @('cheri.lisp') has the built-ins
     of the listed commit of the CHERI fork of Clang
     that are not in @('clang.lisp').
     When releases or targets disagree on a built-in's type,
     the entry has unspecified parameters,
     and an unknown return type if the return types also disagree.")
   (xdoc::p
    "These functions are in program mode."))
  :order-subtopics t
  :default-parent t)

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-strings
  :parents (built-ins-generator)
  :short "String utilities."
  :order-subtopics t
  :default-parent t)

(define split-chars-at-tabs ((chars character-listp)
                             (field character-listp)
                             (fields string-listp))
  :returns (fields string-listp)
  :short "Split characters at tabs, keeping empty fields."
  :long
  (xdoc::topstring
   (xdoc::p
    "The field being read and the fields read so far
     are accumulated in reverse order."))
  (cond ((endp chars)
         (reverse (cons (acl2::implode (reverse field)) fields)))
        ((eql (first chars) #\Tab)
         (split-chars-at-tabs (rest chars)
                              nil
                              (cons (acl2::implode (reverse field)) fields)))
        (t (split-chars-at-tabs (rest chars)
                                (cons (first chars) field)
                                fields))))

(define split-at-tabs ((line stringp))
  :returns (fields string-listp)
  (split-chars-at-tabs (acl2::explode line) nil nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-tsv
  :parents (built-ins-generator)
  :short "Reading the tab-separated files written by @('prepare.sh')."
  :order-subtopics t
  :default-parent t)

(define tsv-rows ((lines string-listp) (rows true-list-listp))
  :returns (rows true-list-listp)
  :short "Split lines into rows of fields,
          skipping empty lines and comment lines (starting with @('#'))."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rows read so far are accumulated in reverse order."))
  (cond ((endp lines) (reverse rows))
        ((or (equal (first lines) "")
             (eql (char (first lines) 0) #\#))
         (tsv-rows (rest lines) rows))
        (t (tsv-rows (rest lines)
                     (cons (split-at-tabs (first lines)) rows)))))

(define read-tsv ((path stringp) state)
  :returns (mv erp (rows true-list-listp) state)
  (b* (((mv erp lines state)
        (acl2::read-file-into-line-list path nil state))
       ((when erp)
        (er soft 'read-tsv "Cannot read ~s0." path)))
    (acl2::value (tsv-rows lines nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-clang-types
  :parents (built-ins-generator)
  :short "Decoding Clang's type strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "Clang describes the type of a built-in function by a string
     consisting of the encodings of the return type and parameter types,
     optionally followed by @('.') for an ellipsis.
     The encoding is documented
     in @('clang/include/clang/Basic/Builtins.def').
     A type is encoded as optional prefix modifiers
     (e.g. @('U') for unsigned, @('L') for long),
     a base type (e.g. @('i') for @('int')),
     and optional suffix modifiers
     (@('*') for pointers, @('C'), @('D'), @('R') for qualifiers).")
   (xdoc::p
    "We map each type to a @(see type),
     approximating the ones we do not model precisely:
     types whose meaning depends on the target
     (e.g. @('size_t'), @('int64_t'), @('__int128'), @('_Float16'))
     become the unknown arithmetic type,
     vector types become the unknown built-in type,
     and types such as @('__builtin_va_list') and @('FILE')
     become the unknown type.
     Qualifiers are dropped, as our types do not have them.")
   (xdoc::p
    "The CHERI fork of Clang has an additional suffix modifier @('m');
     see @(tsee clang-parse-suffixes)."))
  :order-subtopics t
  :default-parent t)

(define clang-skip-digits ((chars character-listp))
  :returns (rest character-listp)
  (if (and (consp chars)
           (digit-char-p (first chars)))
      (clang-skip-digits (rest chars))
    chars))

(define clang-parse-modifiers ((chars character-listp)
                               (longs natp)
                               (signed booleanp)
                               (unsigned booleanp)
                               (target-dependent booleanp))
  :returns (mv (longs natp)
               (signed booleanp)
               (unsigned booleanp)
               (target-dependent booleanp)
               (rest character-listp))
  :short "Parse the prefix modifiers of a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('longs') counts the @('L') modifiers.
     @('target-dependent') records the @('N'), @('W') and @('Z') modifiers,
     whose meaning depends on the target.
     @('O') means @('long long') outside OpenCL.
     @('I') (requiring a constant argument) does not affect the type."))
  (if (endp chars)
      (mv longs signed unsigned target-dependent chars)
    (case (first chars)
      (#\I (clang-parse-modifiers (rest chars)
                                  longs signed unsigned target-dependent))
      (#\S (clang-parse-modifiers (rest chars)
                                  longs t unsigned target-dependent))
      (#\U (clang-parse-modifiers (rest chars)
                                  longs signed t target-dependent))
      (#\L (clang-parse-modifiers (rest chars)
                                  (1+ longs) signed unsigned target-dependent))
      (#\O (clang-parse-modifiers (rest chars)
                                  2 signed unsigned target-dependent))
      ((#\N #\W #\Z) (clang-parse-modifiers (rest chars)
                                            longs signed unsigned t))
      (otherwise (mv longs signed unsigned target-dependent chars)))))

(define clang-parse-base ((chars character-listp)
                          (longs natp)
                          (signed booleanp)
                          (unsigned booleanp)
                          (target-dependent booleanp)
                          (code stringp))
  :returns (mv (type typep) (rest character-listp))
  :short "Parse a base type, given its prefix modifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('code') is the whole type string, for error messages."))
  (if (endp chars)
      (prog2$ (er hard? 'clang-parse-base
                  "Missing base type in ~s0." code)
              (mv (type-unknown) chars))
    (b* ((char (first chars))
         (rest (rest chars)))
      (case char
        (#\v (mv (type-void) rest))
        (#\b (mv (type-bool) rest))
        (#\c (mv (cond (signed (type-schar))
                       (unsigned (type-uchar))
                       (t (type-char)))
                 rest))
        (#\s (mv (if unsigned (type-ushort) (type-sshort)) rest))
        (#\i (mv (cond (target-dependent (type-unknown-arithmetic))
                       ((= longs 0) (if unsigned (type-uint) (type-sint)))
                       ((= longs 1) (if unsigned (type-ulong) (type-slong)))
                       ((= longs 2) (if unsigned (type-ullong) (type-sllong)))
                       (t (type-unknown-arithmetic)))
                 rest))
        (#\f (mv (type-float) rest))
        (#\d (mv (case longs
                   (0 (type-double))
                   (1 (type-ldouble))
                   (otherwise (type-unknown-arithmetic)))
                 rest))
        ((#\h #\x #\y #\m #\z #\w #\Y #\p)
         (mv (type-unknown-arithmetic) rest))
        ((#\F #\G #\H #\M #\a #\A #\P #\J #\K)
         (mv (type-unknown) rest))
        ((#\V #\q #\E)
         (b* (((mv longs signed unsigned target-dependent rest)
               (clang-parse-modifiers (clang-skip-digits rest) 0 nil nil nil))
              ((mv & rest)
               (clang-parse-base
                rest longs signed unsigned target-dependent code)))
           (mv (type-unknown-builtin) rest)))
        (#\Q (mv (type-unknown-builtin) (if (consp rest) (rest rest) rest)))
        (#\X (b* (((mv longs signed unsigned target-dependent rest)
                   (clang-parse-modifiers rest 0 nil nil nil))
                  ((mv elem rest)
                   (clang-parse-base
                    rest longs signed unsigned target-dependent code)))
               (mv (type-case elem
                     :float (type-floatc)
                     :double (type-doublec)
                     :ldouble (type-ldoublec)
                     :otherwise (type-unknown-arithmetic))
                   rest)))
        (otherwise
         (prog2$ (er hard? 'clang-parse-base
                     "Unknown base type ~x0 in ~s1." char code)
                 (mv (type-unknown) rest)))))))

(define clang-parse-suffixes ((type typep)
                              (chars character-listp)
                              (cheri booleanp)
                              (code stringp))
  :returns (mv (type typep) (rest character-listp))
  :short "Parse the suffix modifiers of a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pointer may be followed by an address space number, which we skip.
     References (@('&')) only occur in C++ built-ins;
     we map them to the unknown type.")
   (xdoc::p
    "@('cheri') says whether the type is from the CHERI fork of Clang,
     where the suffix modifier @('m') makes the type a capability.
     A capability pointer is a pointer for us,
     as our types do not have capabilities.
     @('int') and @('unsigned int') become
     @('__intcap') and @('unsigned __intcap'),
     which are unknown arithmetic types for us.
     Outside the CHERI fork, @('m') is a base type."))
  (if (endp chars)
      (mv type chars)
    (case (first chars)
      (#\* (clang-parse-suffixes (type-pointer type)
                                 (clang-skip-digits (rest chars))
                                 cheri
                                 code))
      (#\& (clang-parse-suffixes (type-unknown)
                                 (clang-skip-digits (rest chars))
                                 cheri
                                 code))
      ((#\C #\D #\R) (clang-parse-suffixes type (rest chars) cheri code))
      (#\m (if cheri
               (clang-parse-suffixes
                (type-case type
                  :pointer type
                  :sint (type-unknown-arithmetic)
                  :uint (type-unknown-arithmetic)
                  :otherwise (prog2$ (er hard? 'clang-parse-suffixes
                                         "Modifier m on ~x0 in ~s1." type code)
                                     type))
                (rest chars)
                cheri
                code)
             (mv type chars)))
      (otherwise (mv type chars)))))

(define clang-parse-type ((chars character-listp)
                          (cheri booleanp)
                          (code stringp))
  :returns (mv (type typep) (rest character-listp))
  (b* (((mv longs signed unsigned target-dependent rest)
        (clang-parse-modifiers chars 0 nil nil nil))
       ((mv type rest)
        (clang-parse-base rest longs signed unsigned target-dependent code)))
    (clang-parse-suffixes type rest cheri code)))

(define clang-parse-types ((chars character-listp)
                           (cheri booleanp)
                           (code stringp)
                           (types type-listp))
  :returns (mv (types type-listp) (ellipsis booleanp))
  :short "Parse a sequence of types, optionally ending with an ellipsis."
  :long
  (xdoc::topstring
   (xdoc::p
    "The types parsed so far are accumulated in reverse order."))
  (cond ((endp chars) (mv (reverse types) nil))
        ((eql (first chars) #\.)
         (if (endp (rest chars))
             (mv (reverse types) t)
           (prog2$ (er hard? 'clang-parse-types
                       "Ellipsis not at the end of ~s0." code)
                   (mv (reverse types) t))))
        (t (b* (((mv type rest) (clang-parse-type chars cheri code)))
             (clang-parse-types rest cheri code (cons type types))))))

(define clang-function-type ((code stringp)
                             (custom-checked booleanp)
                             (cheri booleanp))
  :returns (type typep)
  :short "The function type of a Clang built-in."
  :long
  (xdoc::topstring
   (xdoc::p
    "A built-in with custom type checking has a type string
     that does not describe its actual parameters,
     and whose return type may be a placeholder:
     we give it unspecified parameters and an unknown return type.
     So we do for the few built-ins with an empty type string,
     which are library functions anyhow.")
   (xdoc::p
    "@('cheri') is as in @(tsee clang-parse-suffixes)."))
  (b* (((when custom-checked)
        (make-type-function :ret (type-unknown)
                            :params (type-params-unspecified)))
       ((mv types ellipsis)
        (clang-parse-types (acl2::explode code) cheri code nil))
       ((when (endp types))
        (make-type-function :ret (type-unknown)
                            :params (type-params-unspecified))))
    (make-type-function :ret (first types)
                        :params (make-type-params-prototype
                                 :params (rest types)
                                 :ellipsis ellipsis))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-clang
  :parents (built-ins-generator)
  :short "Reading the built-ins of a Clang release or of the CHERI fork."
  :order-subtopics t
  :default-parent t)

(defconst *clang-c-languages*
  '("ALL_LANGUAGES" "ALL_GNU_LANGUAGES" "GNU_LANG" "C23_LANG" "C2Y_LANG"))

(define clang-row-built-in ((row string-listp) (cheri booleanp))
  :returns (mv (keep booleanp) (name stringp) (type typep))
  :short "The built-in described by a row of a Clang file, if it is kept."
  :long
  (xdoc::topstring
   (xdoc::p
    "The row's fields are
     name, type string, attribute string, header, languages,
     target features, origin, and file.
     We keep a built-in if it is available in some C language
     and it may be used without a declaration,
     i.e. its attributes include
     neither @('f') (library function) nor @('h') (needs a header).
     The attribute @('t') means custom type checking.")
   (xdoc::p
    "@('cheri') says whether the row is from the CHERI fork of Clang."))
  (b* (((unless (>= (len row) 5))
        (prog2$ (er hard? 'clang-row-built-in "Malformed row ~x0." row)
                (mv nil "" (type-unknown))))
       (name (first row))
       (code (second row))
       (attrs (acl2::explode (third row)))
       (langs (fifth row))
       ((unless (and (member-equal langs *clang-c-languages*)
                     (not (member #\f attrs))
                     (not (member #\h attrs))))
        (mv nil name (type-unknown))))
    (mv t name (clang-function-type code (and (member #\t attrs) t) cheri))))

(define clang-rows-built-ins ((rows true-list-listp)
                              (cheri booleanp)
                              (built-ins alistp))
  :returns (built-ins alistp)
  :short "Add the kept built-ins of the given rows to an alist
          from names to function types (in reverse order)."
  (b* (((when (endp rows)) built-ins)
       ((mv keep name type) (clang-row-built-in (first rows) cheri)))
    (clang-rows-built-ins (rest rows)
                          cheri
                          (if keep
                              (acons name type built-ins)
                            built-ins))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-gcc
  :parents (built-ins-generator)
  :short "Reading the built-ins of a GCC release."
  :long
  (xdoc::topstring
   (xdoc::p
    "GCC names its types by enumerators.
     In @('gcc/builtin-types.def'),
     each primitive type (e.g. @('BT_SIZE')) is given by a C expression,
     each pointer type by its target, and
     each function type (e.g. @('BT_FN_INT_UINT')) by its components.
     We map the primitive types by name, via @(tsee *gcc-primitive-types*);
     any primitive type not listed there becomes the unknown type.
     The x86 built-ins use another set of types,
     from @('gcc/config/i386/i386-builtin-types.def'),
     whose primitive types are given by GCC tree nodes,
     which we map via @(tsee *gcc-tree-node-types*)."))
  :order-subtopics t
  :default-parent t)

;; The types of GCC's primitive types that are not arithmetic types whose size
;; or kind depends on the target. The others (e.g. BT_SIZE,
;; BT_UINT64, BT_FLOAT128, BT_I4, and the pointers to them) are
;; mapped to the unknown arithmetic type, or pointers to it, by
;; gcc-primitive-type.
(defconst *gcc-primitive-types*
  (list (cons "BT_VOID" (type-void))
        (cons "BT_BOOL" (type-bool))
        (cons "BT_INT" (type-sint))
        (cons "BT_UINT" (type-uint))
        (cons "BT_LONG" (type-slong))
        (cons "BT_ULONG" (type-ulong))
        (cons "BT_LONGLONG" (type-sllong))
        (cons "BT_ULONGLONG" (type-ullong))
        (cons "BT_INT8" (type-schar))
        (cons "BT_UINT8" (type-uchar))
        (cons "BT_INT16" (type-sshort))
        (cons "BT_FLOAT" (type-float))
        (cons "BT_DOUBLE" (type-double))
        (cons "BT_LONGDOUBLE" (type-ldouble))
        (cons "BT_COMPLEX_FLOAT" (type-floatc))
        (cons "BT_COMPLEX_DOUBLE" (type-doublec))
        (cons "BT_COMPLEX_LONGDOUBLE" (type-ldoublec))
        (cons "BT_PTR" (type-pointer (type-void)))
        (cons "BT_CONST_PTR" (type-pointer (type-void)))
        (cons "BT_VOLATILE_PTR" (type-pointer (type-void)))
        (cons "BT_CONST_VOLATILE_PTR" (type-pointer (type-void)))
        (cons "BT_STRING" (type-pointer (type-char)))
        (cons "BT_CONST_STRING" (type-pointer (type-char)))
        (cons "BT_PTR_CONST_STRING" (type-pointer (type-pointer (type-char))))
        (cons "BT_INT_PTR" (type-pointer (type-sint)))
        (cons "BT_FLOAT_PTR" (type-pointer (type-float)))
        (cons "BT_DOUBLE_PTR" (type-pointer (type-double)))
        (cons "BT_CONST_DOUBLE_PTR" (type-pointer (type-double)))
        (cons "BT_LONGDOUBLE_PTR" (type-pointer (type-ldouble)))
        (cons "BT_FILEPTR" (type-pointer (type-unknown)))
        (cons "BT_CONST_TM_PTR" (type-pointer (type-unknown)))
        (cons "BT_FENV_T_PTR" (type-pointer (type-unknown)))
        (cons "BT_CONST_FENV_T_PTR" (type-pointer (type-unknown)))
        (cons "BT_FEXCEPT_T_PTR" (type-pointer (type-unknown)))
        (cons "BT_CONST_FEXCEPT_T_PTR" (type-pointer (type-unknown)))
        (cons "BT_VALIST_REF" (type-unknown))
        (cons "BT_VALIST_ARG" (type-unknown))))

(define gcc-primitive-type ((name stringp))
  :returns (type typep)
  :short "The type of a GCC primitive type."
  :long
  (xdoc::topstring
   (xdoc::p
    "Besides the types in @(tsee *gcc-primitive-types*),
     we recognize by name the remaining integer, floating and complex types,
     whose size or kind depends on the target or the language,
     and map them to the unknown arithmetic type
     (or a pointer to it, for names ending in @('_PTR')).
     Anything else becomes the unknown type."))
  (b* ((pair (assoc-equal name *gcc-primitive-types*))
       ((when pair) (cdr pair))
       (arithmetic-prefixes '("BT_INT" "BT_UINT" "BT_SSIZE" "BT_SIZE"
                              "BT_CONST_SIZE" "BT_WORD" "BT_UNWINDWORD"
                              "BT_PTRMODE" "BT_PID" "BT_WINT" "BT_I"
                              "BT_FLOAT" "BT_BFLOAT" "BT_DFLOAT"
                              "BT_COMPLEX_"))
       ((unless (member-equal t (prefix-matches arithmetic-prefixes name)))
        (type-unknown))
       ((when (and (>= (length name) 4)
                   (equal (subseq name (- (length name) 4) (length name))
                          "_PTR")))
        (type-pointer (type-unknown-arithmetic))))
    (type-unknown-arithmetic))
  :prepwork
  ((define prefix-matches ((prefixes string-listp) (name stringp))
     :returns (matches boolean-listp)
     (if (endp prefixes)
         nil
       (cons (str::strprefixp (first prefixes) name)
             (prefix-matches (rest prefixes) name))))))

(define gcc-type-env ((rows true-list-listp) (env alistp) (fns alistp))
  :returns (mv (env alistp) (fns alistp))
  :short "Collect GCC's types from the rows of @('types.tsv')."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('env') maps primitive and pointer types to their @(see type)s.
     @('fns') maps function types to the rows describing them:
     kind (@('F') or @('V') for variadic), name, result, parameters.
     Rows are processed in order,
     since a pointer type refers to a type defined earlier."))
  (b* (((when (endp rows)) (mv env fns))
       (row (first rows))
       (kind (first row))
       (name (second row)))
    (cond ((equal kind "P")
           (gcc-type-env (rest rows)
                         (acons name (gcc-primitive-type name) env)
                         fns))
          ((equal kind "T")
           (gcc-type-env (rest rows)
                         (acons name
                                (type-pointer (gcc-env-type (third row) env))
                                env)
                         fns))
          (t (gcc-type-env (rest rows) env (acons name row fns)))))
  :prepwork
  ((define gcc-env-type ((name stringp) (env alistp))
     :returns (type typep)
     (b* ((pair (assoc-equal name env)))
       (if pair (cdr pair) (type-unknown))))))

(define gcc-env-types ((names string-listp) (env alistp))
  :returns (types type-listp)
  (if (endp names)
      nil
    (cons (gcc-env-type (first names) env)
          (gcc-env-types (rest names) env))))

(define gcc-function-type ((name stringp) (env alistp) (fns alistp))
  :returns (type typep)
  :short "The function type of a GCC built-in, given its type's name."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variadic function type without fixed parameters
     is GCC's encoding of a type-generic built-in:
     we give it unspecified parameters,
     and an unknown return type if the declared one is @('void'),
     which GCC uses as a placeholder."))
  (b* ((pair (assoc-equal name fns))
       ((unless pair)
        (make-type-function :ret (type-unknown)
                            :params (type-params-unspecified)))
       (row (cdr pair))
       (variadic (equal (first row) "V"))
       (ret (gcc-env-type (third row) env))
       (params (gcc-env-types (remove-equal "" (nthcdr 3 row)) env))
       ((when (and variadic (endp params)))
        (make-type-function :ret (if (type-case ret :void) (type-unknown) ret)
                            :params (type-params-unspecified))))
    (make-type-function :ret ret
                        :params (make-type-params-prototype
                                 :params params
                                 :ellipsis variadic))))

(define gcc-rows-built-ins ((rows true-list-listp)
                            (env alistp)
                            (fns alistp)
                            (built-ins alistp))
  :returns (built-ins alistp)
  :short "Add the built-ins of the rows of @('builtins.tsv')
          to an alist from names to function types (in reverse order)."
  :long
  (xdoc::topstring
   (xdoc::p
    "The row's fields are name, type, @('BOTH_P'), attributes, condition.
     We keep every built-in, whatever its condition:
     the conditions depend on the target or on compiler options,
     and we over-approximate.
     The condition is literally @('false') only for stubs
     (defined with @('DEF_BUILTIN_STUB')),
     which reserve a name that GCC's C++ code defines elsewhere,
     with a type that the table does not give;
     their type @('BT_LAST') is not a function type,
     so they get unspecified parameters and an unknown return type.
     The name is the one usable without a declaration;
     @('BOTH_P') says whether there is also a library function
     without the @('__builtin_') prefix, which we do not include."))
  (b* (((when (endp rows)) built-ins)
       (row (first rows)))
    (gcc-rows-built-ins (rest rows)
                        env
                        fns
                        (acons (first row)
                               (gcc-function-type (second row) env fns)
                               built-ins))))

;; The types of the GCC tree nodes for the standard C types. Other tree nodes
;; for integer and floating types (e.g. intSI_type_node,
;; float128_type_node) become the unknown arithmetic type.
(defconst *gcc-tree-node-types*
  (list (cons "void_type_node" (type-void))
        (cons "char_type_node" (type-char))
        (cons "signed_char_type_node" (type-schar))
        (cons "unsigned_char_type_node" (type-uchar))
        (cons "short_integer_type_node" (type-sshort))
        (cons "short_unsigned_type_node" (type-ushort))
        (cons "integer_type_node" (type-sint))
        (cons "unsigned_type_node" (type-uint))
        (cons "long_integer_type_node" (type-slong))
        (cons "long_unsigned_type_node" (type-ulong))
        (cons "long_long_integer_type_node" (type-sllong))
        (cons "long_long_unsigned_type_node" (type-ullong))
        (cons "float_type_node" (type-float))
        (cons "double_type_node" (type-double))
        (cons "long_double_type_node" (type-ldouble))))

(define gcc-tree-node-type ((node stringp))
  :returns (type typep)
  (b* ((pair (assoc-equal node *gcc-tree-node-types*)))
    (if pair (cdr pair) (type-unknown-arithmetic))))

(define i386-type-env ((rows true-list-listp) (env alistp) (fns alistp))
  :returns (mv (env alistp) (fns alistp))
  :short "Collect GCC's x86 types from the rows of @('i386-types.tsv')."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('env') maps primitive, vector and pointer types to @(see type)s.
     @('fns') maps the names of function types,
     such as @('V4SF_FTYPE_V4SF_V4SF'),
     to their return and parameter type names.
     A function type's name joins the type names with @('_FTYPE_') and @('_'),
     using @('VOID') when there are no parameters.
     An alias adds a suffix to the name of an existing function type."))
  (b* (((when (endp rows)) (mv env fns))
       (row (first rows))
       (macro (first row))
       (args (rest row)))
    (cond ((equal macro "DEF_PRIMITIVE_TYPE")
           (i386-type-env (rest rows)
                          (acons (first args)
                                 (gcc-tree-node-type (second args))
                                 env)
                          fns))
          ((equal macro "DEF_VECTOR_TYPE")
           (i386-type-env (rest rows)
                          (acons (first args) (type-unknown-builtin) env)
                          fns))
          ((equal macro "DEF_POINTER_TYPE")
           (i386-type-env (rest rows)
                          (acons (first args)
                                 (type-pointer
                                  (gcc-env-type (second args) env))
                                 env)
                          fns))
          ((equal macro "DEF_FUNCTION_TYPE")
           (b* ((ret (first args))
                (params (remove-equal "VOID" (rest args)))
                (name (concatenate 'string
                                   ret
                                   "_FTYPE_"
                                   (if (endp params)
                                       "VOID"
                                     (str::join params "_")))))
             (i386-type-env (rest rows)
                            env
                            (acons name (cons ret params) fns))))
          ((equal macro "DEF_FUNCTION_TYPE_ALIAS")
           (b* ((base (first args))
                (pair (assoc-equal base fns))
                ((unless pair)
                 (prog2$ (er hard? 'i386-type-env
                             "Alias of unknown function type ~s0." base)
                         (mv env fns))))
             (i386-type-env (rest rows)
                            env
                            (acons (concatenate 'string base "_" (second args))
                                   (cdr pair)
                                   fns))))
          (t (prog2$ (er hard? 'i386-type-env "Unknown row ~x0." row)
                     (mv env fns))))))

(define i386-rows-built-ins ((rows true-list-listp)
                             (env alistp)
                             (fns alistp)
                             (built-ins alistp))
  :returns (built-ins alistp)
  :short "Add the built-ins of the rows of @('i386-builtins.tsv')
          to an alist from names to function types (in reverse order)."
  :long
  (xdoc::topstring
   (xdoc::p
    "The row's fields are name, type, and origin.
     Built-ins whose type is not a function type name
     (e.g. the comparison built-ins, whose types GCC computes)
     get unspecified parameters and an unknown return type."))
  (b* (((when (endp rows)) built-ins)
       (row (first rows))
       (pair (assoc-equal (second row) fns))
       (type (if pair
                 (make-type-function
                  :ret (gcc-env-type (cadr pair) env)
                  :params (make-type-params-prototype
                           :params (gcc-env-types (cddr pair) env)
                           :ellipsis nil))
               (make-type-function :ret (type-unknown)
                                   :params (type-params-unspecified)))))
    (i386-rows-built-ins (rest rows)
                         env
                         fns
                         (acons (first row) type built-ins))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-merging
  :parents (built-ins-generator)
  :short "Merging the built-ins of several releases and targets."
  :order-subtopics t
  :default-parent t)

(define merge-built-ins ((built-ins alistp) (table alistp))
  :returns (table alistp)
  :short "Add built-ins to a fast alist
          from names to the lists of their distinct function types."
  :long
  (xdoc::topstring
   (xdoc::p
    "Built-ins whose names are not identifiers are skipped:
     GCC has a few internal ones that C code cannot name,
     e.g. with a trailing space, or named by a C expression."))
  (b* (((when (endp built-ins)) table)
       (name (car (first built-ins)))
       (type (cdr (first built-ins)))
       ((unless (c::paident-char-listp (acl2::explode name)))
        (merge-built-ins (rest built-ins) table))
       (types (cdr (hons-get name table))))
    (merge-built-ins (rest built-ins)
                     (if (member-equal type types)
                         table
                       (hons-acons name (cons type types) table)))))

(define remove-table-built-ins ((built-ins alistp) (table alistp))
  :returns (built-ins alistp)
  :short "Remove the built-ins whose names are in a fast alist."
  (cond ((endp built-ins) nil)
        ((hons-get (car (first built-ins)) table)
         (remove-table-built-ins (rest built-ins) table))
        (t (cons (first built-ins)
                 (remove-table-built-ins (rest built-ins) table)))))

(define merged-function-type ((types type-listp))
  :returns (type typep)
  :short "The function type of a built-in, given its distinct function types."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there is just one, it is the type.
     Otherwise, the parameters are unspecified,
     and the return type is the common one, if any, or else unknown."))
  (b* (((when (endp (rest types))) (first types))
       (rets (remove-duplicates-equal
              (strip-type-function-rets types))))
    (make-type-function :ret (if (endp (rest rets))
                                 (first rets)
                               (type-unknown))
                        :params (type-params-unspecified)))
  :prepwork
  ((define strip-type-function-rets ((types type-listp))
     :returns (rets type-listp)
     (if (endp types)
         nil
       (cons (type-function->ret (first types))
             (strip-type-function-rets (rest types)))))))

(define merged-built-ins ((names string-listp) (table alistp))
  :returns (built-ins alistp)
  (if (endp names)
      nil
    (cons (cons (first names)
                (merged-function-type (cdr (hons-get (first names) table))))
          (merged-built-ins (rest names) table))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-printing
  :parents (built-ins-generator)
  :short "Printing the generated books."
  :order-subtopics t
  :default-parent t)

(define type-to-string ((type typep))
  :returns (string stringp)
  :short "The constructor call that builds a type, as a string."
  :long
  (xdoc::topstring
   (xdoc::p
    "The types of built-ins are
     the void, arithmetic, pointer, and unknown types listed here."))
  (type-case
   type
   :void "(type-void)"
   :char "(type-char)"
   :schar "(type-schar)"
   :uchar "(type-uchar)"
   :sshort "(type-sshort)"
   :ushort "(type-ushort)"
   :sint "(type-sint)"
   :uint "(type-uint)"
   :slong "(type-slong)"
   :ulong "(type-ulong)"
   :sllong "(type-sllong)"
   :ullong "(type-ullong)"
   :float "(type-float)"
   :double "(type-double)"
   :ldouble "(type-ldouble)"
   :floatc "(type-floatc)"
   :doublec "(type-doublec)"
   :ldoublec "(type-ldoublec)"
   :bool "(type-bool)"
   :pointer (concatenate 'string
                         "(type-pointer " (type-to-string type.to) ")")
   :unknown "(type-unknown)"
   :unknown-builtin "(type-unknown-builtin)"
   :unknown-scalar "(type-unknown-scalar)"
   :unknown-arithmetic "(type-unknown-arithmetic)"
   :otherwise (prog2$ (er hard? 'type-to-string "Unexpected ~x0." type) "")))

(define types-to-strings ((types type-listp))
  :returns (strings string-listp)
  (if (endp types)
      nil
    (cons (type-to-string (first types))
          (types-to-strings (rest types)))))

(define indent-lines ((lines string-listp) (indent stringp))
  :returns (lines string-listp)
  (if (endp lines)
      nil
    (cons (concatenate 'string indent (first lines))
          (indent-lines (rest lines) indent))))

(define built-in-fun-lines ((name stringp) (type typep))
  :returns (lines string-listp)
  :short "The lines of the constructor call for a built-in function."
  :long
  (xdoc::topstring
   (xdoc::p
    "The lines are not indented as a whole;
     the caller indents them.
     The last line lacks a closing parenthesis for the call,
     which the caller adds."))
  (b* ((ret (type-to-string (type-function->ret type)))
       (params (type-function->params type))
       (head (concatenate 'string "(built-in-fun \"" name "\""))
       (pad "              ")
       (param-lines
        (type-params-case
         params
         :prototype
         (b* ((strings (types-to-strings params.params))
              (ellipsis (if params.ellipsis ":ellipsis t" ":ellipsis nil")))
           (if (endp strings)
               (list (concatenate 'string
                                  "(make-type-params-prototype :params nil "
                                  ellipsis
                                  ")"))
             (b* ((list-lines
                   (cons (concatenate 'string " :params (list " (first strings))
                         (indent-lines (rest strings) "               ")))
                  (list-lines
                   (append (butlast list-lines 1)
                           (list (concatenate 'string
                                              (car (last list-lines))
                                              ")")))))
               (append (list "(make-type-params-prototype")
                       list-lines
                       (list (concatenate 'string " " ellipsis ")"))))))
         :old-style
         (prog2$ (er hard? 'built-in-fun-lines "Unexpected ~x0." params)
                 nil)
         :unspecified (list "(type-params-unspecified)"))))
    (append (list head (concatenate 'string pad ret))
            (indent-lines param-lines pad))))

(define built-ins-lines ((built-ins alistp))
  :returns (lines string-listp)
  :short "The lines of the elements of the list of built-in functions."
  (if (endp built-ins)
      nil
    (b* ((lines (built-in-fun-lines (car (first built-ins))
                                    (cdr (first built-ins))))
         (last (concatenate 'string (car (last lines)) ")")))
      (append (append (butlast lines 1) (list last))
              (built-ins-lines (rest built-ins))))))

(define built-ins-sublists-lines ((sublists true-list-listp))
  :returns (lines string-listp)
  :short "The lines of the calls of @(tsee list$)
          that build the given lists of built-in functions."
  (b* (((when (endp sublists)) nil)
       (elements (indent-lines (built-ins-lines (first sublists)) " ")))
    (append (list "(list$")
            (butlast elements 1)
            (list (concatenate 'string (car (last elements)) ")"))
            (built-ins-sublists-lines (rest sublists)))))

(define write-built-ins-book ((path stringp)
                              (header string-listp)
                              (const stringp)
                              (built-ins alistp)
                              state)
  :returns (mv erp state)
  :short "Write a generated book."
  :long
  (xdoc::topstring
   (xdoc::p
    "The book starts with the comment lines in @('header'),
     and defines the constant named @('const')
     to the list of the given built-ins.")
   (xdoc::p
    "The constant is defined by a @(tsee make-event)
     whose expansion quotes the value of the list.
     So the constructor calls are evaluated when the book is certified,
     and the book's compiled file has the value, not code that builds it.
     Compiling code that builds a list of thousands of built-ins
     takes very much time and memory.")
   (xdoc::p
    "The list is built by appending lists of at most 250 built-ins,
     each built by a call of @(tsee list$).
     A call expands to a term nested as deeply as its number of arguments,
     so a single call with thousands of arguments
     may overflow the stack when it is translated.")
   (xdoc::p
    "We use @(tsee list$), not @(tsee list),
     since @('list') may not take that many arguments in GCL."))
  (b* ((sublists-lines
        (indent-lines (built-ins-sublists-lines (acl2::group 250 built-ins))
                      "      "))
       (definition
         (if (endp sublists-lines)
             (list (concatenate 'string "(defconst " const " nil)"))
           (append (list "(make-event"
                         (concatenate 'string " `(defconst " const)
                         "   ',(append")
                   (butlast sublists-lines 1)
                   (list (concatenate 'string
                                      (car (last sublists-lines))
                                      ")))")))))
       (lines (append
               header
               (list ""
                     ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;"
                     ""
                     "(in-package \"C$\")"
                     ""
                     "(include-book \"fixtypes\")"
                     ""
                     ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;"
                     "")
               definition
               (list ""
                     (concatenate 'string
                                  "(assert-event (built-in-fun-listp "
                                  const
                                  "))")
                     ""
                     (concatenate 'string
                                  "(assert-event (no-duplicatesp-equal "
                                  "(built-in-fun-list->name "
                                  const
                                  ")))")))))
    (acl2::write-strings-to-file (list (str::join lines (string #\Newline))
                                       (string #\Newline))
                                 path
                                 'write-built-ins-book
                                 state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ built-ins-generator-top
  :parents (built-ins-generator)
  :short "Generating the books."
  :order-subtopics t
  :default-parent t)

(define releases-of ((rows true-list-listp) (compiler stringp) (prefix stringp))
  :returns (versions string-listp)
  :short "The versions of a compiler's releases in @('releases.txt'),
          whose rows are a compiler name and a release tag.
          The tag minus @('prefix') is the version."
  (cond ((endp rows) nil)
        ((equal (first (first rows)) compiler)
         (cons (subseq (second (first rows))
                       (length prefix)
                       (length (second (first rows))))
               (releases-of (rest rows) compiler prefix)))
        (t (releases-of (rest rows) compiler prefix))))

(define clang-built-ins ((out stringp)
                         (versions string-listp)
                         (cheri booleanp)
                         (exclude alistp)
                         (table alistp)
                         state)
  :returns (mv erp (table alistp) state)
  :short "Merge the built-ins of the given Clang releases,
          or of the given commits of the CHERI fork if @('cheri') is @('t'),
          that are not in the fast alist @('exclude'),
          into @('table')."
  (b* (((when (endp versions)) (acl2::value table))
       ((er rows) (read-tsv (concatenate 'string
                                         out
                                         (if cheri "cheri/" "clang/")
                                         (first versions)
                                         ".tsv")
                            state))
       (built-ins (reverse (clang-rows-built-ins rows cheri nil)))
       (built-ins (remove-table-built-ins built-ins exclude)))
    (clang-built-ins out
                     (rest versions)
                     cheri
                     exclude
                     (merge-built-ins built-ins table)
                     state)))

(define gcc-built-ins ((out stringp) (versions string-listp) (table alistp) state)
  :returns (mv erp (table alistp) state)
  :short "Merge the built-ins of the given GCC releases into @('table')."
  (b* (((when (endp versions)) (acl2::value table))
       (dir (concatenate 'string out "gcc/" (first versions) "/"))
       ((er type-rows) (read-tsv (concatenate 'string dir "types.tsv") state))
       ((er rows) (read-tsv (concatenate 'string dir "builtins.tsv") state))
       ((er i386-type-rows)
        (read-tsv (concatenate 'string dir "i386-types.tsv") state))
       ((er i386-rows)
        (read-tsv (concatenate 'string dir "i386-builtins.tsv") state))
       ((mv env fns) (gcc-type-env type-rows nil nil))
       ((mv i386-env i386-fns) (i386-type-env i386-type-rows nil nil))
       (built-ins (reverse (gcc-rows-built-ins rows env fns nil)))
       (i386-built-ins
        (reverse (i386-rows-built-ins i386-rows i386-env i386-fns nil))))
    (gcc-built-ins out
                   (rest versions)
                   (merge-built-ins i386-built-ins
                                    (merge-built-ins built-ins table))
                   state)))

(define table-built-ins ((table alistp))
  :returns (built-ins alistp)
  :short "The merged built-ins of a table, sorted by name."
  (b* ((names (acl2::merge-sort-lexorder
               (strip-cars (fast-alist-fork table nil))))
       (built-ins (merged-built-ins names table)))
    (prog2$ (fast-alist-free table)
            built-ins)))

(define tags-comment-lines ((rows true-list-listp) (compiler stringp))
  :returns (lines string-listp)
  (cond ((endp rows) nil)
        ((equal (first (first rows)) compiler)
         (cons (concatenate 'string ";   " (second (first rows)))
               (tags-comment-lines (rest rows) compiler)))
        (t (tags-comment-lines (rest rows) compiler))))

(define generate-built-in-books ((out stringp) state)
  :returns (mv erp val state)
  :short "Generate @('clang.lisp'), @('gcc.lisp'), and @('cheri.lisp')
          from the files in @('out'),
          the @('out') directory of the cache of @('prepare.sh')
          (ending with a slash)."
  (b* (((er releases) (read-tsv (concatenate 'string out "releases.txt")
                                 state))
       ((er clang-table)
        (clang-built-ins out
                         (releases-of releases "clang" "llvmorg-")
                         nil
                         nil
                         nil
                         state))
       ((er cheri-table)
        (clang-built-ins out
                         (releases-of releases "cheri" "")
                         t
                         clang-table
                         nil
                         state))
       ((er gcc-table)
        (gcc-built-ins out
                       (releases-of releases "gcc" "releases/gcc-")
                       nil
                       state))
       (clang (table-built-ins clang-table))
       (cheri (table-built-ins cheri-table))
       (gcc (table-built-ins gcc-table))
       (dir (cbd))
       ((mv erp state)
        (write-built-ins-book
         (concatenate 'string dir "clang.lisp")
         (append
          (list "; C Library"
                ";"
                "; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)"
                ";"
                "; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2."
                ";"
                "; This file is generated by generate.lisp; do not edit it."
                ";"
                "; Its contents are derived from the tables of built-in functions"
                "; in clang/include/clang/Basic of the LLVM project"
                "; (https://github.com/llvm/llvm-project), at the release tags"
                ";")
          (tags-comment-lines releases "clang")
          (list ";"
                "; The LLVM project is licensed under the Apache License v2.0"
                "; with LLVM Exceptions (https://llvm.org/LICENSE.txt)."))
         "*clang-built-in-functions*"
         clang
         state))
       ((when erp) (mv erp nil state))
       ((mv erp state)
        (write-built-ins-book
         (concatenate 'string dir "gcc.lisp")
         (append
          (list "; C Library"
                ";"
                "; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)"
                ";"
                "; License: GNU General Public License, version 3 or later"
                "; (https://www.gnu.org/licenses/gpl-3.0.html),"
                "; because the contents of this file are derived from GCC,"
                "; Copyright (C) Free Software Foundation, Inc.,"
                "; which is licensed under those terms."
                ";"
                "; This file is generated by generate.lisp; do not edit it."
                ";"
                "; Its contents are derived from the tables of built-in functions"
                "; in gcc/*.def and gcc/config/i386 of GCC"
                "; (https://github.com/gcc-mirror/gcc), at the release tags"
                ";")
          (tags-comment-lines releases "gcc"))
         "*gcc-built-in-functions*"
         gcc
         state))
       ((when erp) (mv erp nil state))
       ((mv erp state)
        (write-built-ins-book
         (concatenate 'string dir "cheri.lisp")
         (append
          (list "; C Library"
                ";"
                "; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)"
                ";"
                "; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2."
                ";"
                "; This file is generated by generate.lisp; do not edit it."
                ";"
                "; Its contents are derived from the tables of built-in functions"
                "; in clang/include/clang/Basic of the CHERI fork"
                "; of the LLVM project (https://github.com/CTSRD-CHERI/llvm-project),"
                "; at the commit"
                ";")
          (tags-comment-lines releases "cheri")
          (list ";"
                "; It has the built-ins of the fork that are not in clang.lisp."
                ";"
                "; The LLVM project and its CHERI fork are licensed"
                "; under the Apache License v2.0 with LLVM Exceptions"
                "; (https://llvm.org/LICENSE.txt)."))
         "*cheri-built-in-functions*"
         cheri
         state))
       ((when erp) (mv erp nil state)))
    (acl2::value (list :clang (len clang) :gcc (len gcc) :cheri (len cheri)))))
