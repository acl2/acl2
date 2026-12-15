; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "../validator")
(include-book "../disambiguator")
(include-book "../parser")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; INPUT is an ACL2 string with the text to parse and validate.
;; DIALECT indicates the C dialect.
;; SHORT-BYTES is the number of bytes of shorts (default 2).
;; INT-BYTES is the number of bytes of ints (default 4).
;; LONG-BYTES is the number of bytes of longs (default 8).
;; LLONG-BYTES is the number of bytes of long longs (default 8).
;; PLAIN-CHAR-SIGNEDP is T if plain chars are signed, else NIL (the default).
;; STRICT-TYPES is NIL to accept incompatible types
;; where a composite type is constructed, else T (the default).
;; KEEP-GOING is T to continue past a failing unit, else NIL (the default).
;; Optional COND may be over variables AST.
;; TEST-VALID also checks that the validated AST is annotated.

(defconst *test-valid-allowed-options*
  '(:dialect
    :short-bytes
    :int-bytes
    :long-bytes
    :llong-bytes
    :plain-char-signedp
    :strict-types
    :keep-going
    :cond))

(defconst *test-valid-fail-allowed-options*
  '(:dialect
    :short-bytes
    :int-bytes
    :long-bytes
    :llong-bytes
    :plain-char-signedp
    :strict-types
    :cond))

(define make-dummy-filepath-filedata-map ((filepath-names string-listp) input)
  :returns (map filepath-filedata-mapp)
  (b* (((when (endp filepath-names))
        (raise "Too many translation units provided."))
       ((when (atom input))
        nil)
       ((unless (stringp (first input)))
        (raise "Not a string: ~x0" (first input)))
       (bytes (acl2::string=>nats (first input)))
       ((unless (byte-listp bytes))
        (raise "Internal error: converted string is not a byte list: ~x0"
               bytes)))
    (omap::update (filepath (first filepath-names))
                  (filedata bytes)
                  (make-dummy-filepath-filedata-map (rest filepath-names)
                                                    (rest input)))))

(define make-dummy-fileset (input)
  :returns (fileset fileset)
  (fileset (make-dummy-filepath-filedata-map
             '("test0" "test1" "test2" "test3" "test4" "test5" "test6" "test7")
             input)))

(defmacro test-valid (&rest args)
  (b* (((mv erp inputs options)
        (partition-rest-and-keyword-args args *test-valid-allowed-options*))
       ((when erp)
        (cw "The inputs must be a sequence of strings ~
             followed by the options ~&0."
            *test-valid-allowed-options*)
        `(mv t nil state))
       (short-bytes (or (cdr (assoc-eq :short-bytes options)) 2))
       (int-bytes (or (cdr (assoc-eq :int-bytes options)) 2))
       (long-bytes (or (cdr (assoc-eq :long-bytes options)) 4))
       (llong-bytes (or (cdr (assoc-eq :llong-bytes options)) 8))
       (plain-char-signedp (cdr (assoc-eq :plain-char-signedp options)))
       (dialect (or (cdr (assoc-eq :dialect options))
                    '(c::make-dialect :std (c::standard-c17))))
       (strict-types (b* ((option (assoc-eq :strict-types options)))
                       (if option (cdr option) t)))
       (keep-going (cdr (assoc-eq :keep-going options)))
       (cond (cdr (assoc-eq :cond options)))
       (bool-bytes 1)
       (float-bytes 4)
       (double-bytes 8)
       (ldouble-bytes 16)
       (pointer-bytes 8)
       (fileset (make-dummy-fileset inputs)))
    `(assert-event
       (b* ((ienv (make-ienv :dialect ,dialect
                             :bool-bytes ,bool-bytes
                             :short-bytes ,short-bytes
                             :int-bytes ,int-bytes
                             :long-bytes ,long-bytes
                             :llong-bytes ,llong-bytes
                             :float-bytes ,float-bytes
                             :double-bytes ,double-bytes
                             :ldouble-bytes ,ldouble-bytes
                             :pointer-bytes ,pointer-bytes
                             :plain-char-signedp ,plain-char-signedp))
            ((mv erp1 ast) (parse-fileset ',fileset ,dialect t ,keep-going))
            ((mv erp2 ast) (dimb-trans-ensemble ast ienv ,keep-going))
            ((mv erp3 ?ast)
             (valid-trans-ensemble ast ienv ,strict-types ,keep-going)))
         (cond (erp1 (cw "~%PARSER ERROR: ~@0~%" erp1))
               (erp2 (cw "~%DISAMBIGUATOR ERROR: ~@0~%" erp2))
               (erp3 (cw "~%VALIDATOR ERROR: ~@0~%" erp3))
               ((not (trans-ensemble-annop ast))
                (cw "~%VALIDATOR OUTPUT NOT ANNOTATED~%"))
               (t ,(or cond t)))))))

(defmacro test-valid-fail (&rest args)
  (b* (((mv erp inputs options)
        (partition-rest-and-keyword-args args
                                         *test-valid-fail-allowed-options*))
       ((when erp)
        (cw "The inputs must be a sequence of strings ~
             followed by the options ~&0."
            *test-valid-fail-allowed-options*)
        `(mv t nil state))
       (short-bytes (or (cdr (assoc-eq :short-bytes options)) 2))
       (int-bytes (or (cdr (assoc-eq :int-bytes options)) 2))
       (long-bytes (or (cdr (assoc-eq :long-bytes options)) 4))
       (llong-bytes (or (cdr (assoc-eq :llong-bytes options)) 8))
       (plain-char-signedp (cdr (assoc-eq :plain-char-signedp options)))
       (dialect (or (cdr (assoc-eq :dialect options))
                    '(c::make-dialect :std (c::standard-c17))))
       (strict-types (b* ((option (assoc-eq :strict-types options)))
                       (if option (cdr option) t)))
       (bool-bytes 1)
       (float-bytes 4)
       (double-bytes 8)
       (ldouble-bytes 16)
       (pointer-bytes 8)
       (fileset (make-dummy-fileset inputs)))
    `(assert-event
       (b* ((ienv (make-ienv :dialect ,dialect
                             :bool-bytes ,bool-bytes
                             :short-bytes ,short-bytes
                             :int-bytes ,int-bytes
                             :long-bytes ,long-bytes
                             :llong-bytes ,llong-bytes
                             :float-bytes ,float-bytes
                             :double-bytes ,double-bytes
                             :ldouble-bytes ,ldouble-bytes
                             :pointer-bytes ,pointer-bytes
                             :plain-char-signedp ,plain-char-signedp))
            ((mv erp1 ast) (parse-fileset ',fileset ,dialect t nil))
            ((mv erp2 ast) (dimb-trans-ensemble ast ienv nil))
            ((mv erp3 ?ast)
             (valid-trans-ensemble ast ienv ,strict-types nil)))
         (cond (erp1 (not (cw "~%PARSER ERROR: ~@0~%" erp1)))
               (erp2 (not (cw "~%DISAMBIGUATOR ERROR: ~@0~%" erp2)))
               (erp3 (not (cw "~%VALIDATOR ERROR: ~@0~%" erp3)))
               (t nil))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(test-valid
 "int x;
")

(test-valid-fail
 "int x;
  float x;
")

(test-valid
 "enum {a, b, c};
  int x = b;
")

(test-valid
 "int main(void) {
    return 0;
  }
")

(test-valid
 "int f(int x, int *p) {
    int y = __extension__ (int)*p;
    if (__extension__ !x)
      return __extension__ -y;
    return __extension__ p[x]++ + __extension__ sizeof(int);
  }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int f(int x) {
    return __extension__ __extension__ (int)-x;
  }
  int g(int x) {
    return __extension__ f(x);
  }
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid
 "void f();
")

(test-valid
 "void f() {}
")

(test-valid
 "_Bool b = 1;
")

(test-valid
 "_Bool b = ((void *) 0);
")

(test-valid
 "int a;
_Bool b = &a;
")

(test-valid
 "int * x = 0;
")

(test-valid
 "int * x;
void f() {
  x = 0;
}
")

(test-valid
 "int * x;
void f() {
  if (x == 0) {}
}
")

(test-valid
 "void f() {
  int a;
  if (0 < &a) {}
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int * x;
void f() {
  if (x) {}
}
")

(test-valid-fail
 "int * f() {
  int * x = 0;
  return 0 - x;
}
")

(test-valid
 "void f(void * x) {
  f(0);
}
")

;; As in assignment, GCC and Clang allow a function pointer
;; to be passed for a void pointer, but standard C does not.
(test-valid
 "void f(void * x);
void g(void) {
  f(g);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void f(void * x);
void g(void) {
  f(g);
}
")

(test-valid-fail
 "void f() {
  *0;
}
")

(test-valid
 "int x;
  void f() {
  int y = sizeof(x);
  }
"
 :cond (b* ((tunit (omap::head-val (trans-ensemble->units ast)))
            (items (trans-unit->items tunit))
            (item (cadr items))
            (edecl (trans-item-declon->declon item))
            (fundef (ext-declon-fundef->fundef edecl))
            (cstmt (fundef->body fundef))
            (items (comp-stmt->items cstmt))
            (item (car items))
            (declon (block-item-declon->declon item))
            (ideclors (declon-declon->declors declon))
            (ideclor (car ideclors))
            (initer (init-declor->initer? ideclor))
            (expr-sizeof (initer-single->expr initer))
            (expr-xp (expr-unary->arg expr-sizeof))
            (expr-x (expr-paren->inner expr-xp)))
         (and (expr-case expr-x :ident)
              (equal (var-vinfo->type (expr-ident->info expr-x))
                     (type-sint))
              (equal (var-vinfo->linkage (expr-ident->info expr-x))
                     (linkage-external)))))

(test-valid
 "typedef char x;
  void f() {
  int y = sizeof(x);
  }
")

(test-valid
 "typedef char x;
  void f(x);
")

(test-valid
 "void f(int(x));
")

(test-valid
 "typedef char x;
  void f(int(x));
")

(test-valid
 "void f(int *(x));
")

(test-valid
 "typedef char x;
  void f(int *(x));
")

(test-valid
 "int a;
  void f() {
  int b;
  a * b;
  }
")

(test-valid
 "typedef _Bool a;
  void f() {
  int b;
  a * c;
  }
")

(test-valid
 "void f() {
  int a(int);
  int b;
  int amb = (a)(b);
  }
")

(test-valid
 "void f() {
  typedef int a;
  int b;
  int amb = (a)(b);
  }
")

(test-valid
 "void f() {
  int a(int);
  int b;
  int amb = (a)(b);
  }
")

(test-valid
 "void f() {
  typedef int a;
  int b;
  int amb = (a)--++--++(b);
  }
")

(test-valid
 "void f() {
  int a;
  int b;
  int amb = (a)*b;
  }
")

(test-valid
 "void f() {
  typedef int a;
  int *b;
  int amb = (a)*b;
  }
")

(test-valid
 "void f() {
  int a;
  int b;
  int amb = (a)+b;
  }
")

(test-valid
 "void f() {
  typedef int a;
  int b;
  int amb = (a)+b;
  }
")

(test-valid
 "void f() {
  int a;
  int b;
  int c;
  int amb = (a)+b*c;
  }
")

(test-valid
 "void f() {
  typedef int a;
  int b;
  int c;
  int amb = (a)+b*c;
  }
")

(test-valid
 "void f() {
  int a;
  int b;
  int c;
  int amb = (a)&b;
  }
")

(test-valid
 "void f() {
  typedef int a;
  int b;
  int c;
  int amb = (a)&b;
  }
")

(test-valid
 "void f() {
  int a;
  int b;
  int c;
  int amb = (a)&b+c;
  }
")

(test-valid
 "void f() {
  typedef int a;
  int b;
  int c;
  int amb = (a)&b+c;
  }
")

(test-valid
 "unsigned int size_t;
  void foo() {
  for (size_t; ; ) {}
  }
")

(test-valid
 "typedef unsigned int size_t;
  void foo() {
  for (size_t i; ; ) {}
  }
")

(test-valid-fail
 "int myarray[];
  int foo () {
  int x = sizeof(myarray);
  }
")

(test-valid
 "int f (void);
  int foo () {
  int x = sizeof((0, f));
  }
")

(test-valid
 "int foo (int *a, int *b) {
 return (char *) (a) - b;
}
")

(test-valid
 "int foo (int a, int b, int c) {
 return a + (b) + c;
}
")

(test-valid
 "int foo (int a, int b, int c) {
  return (a) + (b) + c;
}
")

(test-valid
 "int foo (int a, int b, int c, int d) {
  return a + (b) + (c) + d;
}
")

(test-valid
 "int foo (int a, int b) {
  return ~ (a) + b;
}
")

(test-valid
 "static int f();
  extern int f();
")

(test-valid
  "struct my_struct { int x; };
struct my_struct foo(void);
void bar(void) {
  struct my_struct baz = foo();
}
")

(test-valid
  "void foo(void) {
struct my_struct { int x; };
struct my_struct bar(void);
  struct my_struct baz = bar();
}
")

(test-valid
  "struct my_struct { int x; };
void foo(void) {
  struct my_struct a;
  struct my_struct b;
  a = b;
}
")

(test-valid-fail
  "struct my_struct1 { int x; };
struct my_struct2 { _Bool y; };
void foo(void) {
  struct my_struct1 a;
  struct my_struct2 b;
  a = b;
}
")

(test-valid
  "struct my_struct { int x; };
void foo(void) {
  struct my_struct a;
  struct my_struct b = a;
}
")

(test-valid-fail
  "struct my_struct1 { int x; };
struct my_struct2 { _Bool y; };
void foo(void) {
  struct my_struct1 a;
  struct my_struct2 b = a;
}
")

(test-valid
 "typedef struct foo_s { int x; } foo_t;
typedef foo_t foo_t_alias;
foo_t_alias bar;
")

(test-valid
 "typedef int * foo;
foo bar;
int main(void) {
  *bar;
  return 0;
}
")

(test-valid
 "typedef unsigned int size_t;
void foo() {
  for (size_t i; ; ) {}
    typedef signed int size_t;
  }
")

(test-valid-fail
 "extern int f();
  static int f();
")

(test-valid-fail
 "int f();
  static int f();
")

(test-valid-fail
 "int x;
typedef int x;
")

(test-valid-fail
 "typedef int x;
int x;
")

(test-valid-fail
 "typedef int x;
typedef short x;
")

(test-valid
 "typedef unsigned short __uint16_t;
static __inline __uint16_t
__bswap_16 (__uint16_t __bsx)
{
  return 0;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "typedef unsigned char uint8_t;
static uint8_t g_2[2][1][1] = {{{0UL}},{{0UL}}};
")

(test-valid
 "__int128 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "unsigned __int128 x;
__int128 unsigned y;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__int128 x;
signed __int128 y;
__int128 signed z;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__int128 x;
__signed __int128 y;
__int128 __signed z;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__int128 x;
__signed__ __int128 y;
__int128 __signed__ z;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; Built-in typedef names.
;; They are declared in the file scope,
;; where they may be redefined compatibly as typedef names,
;; and they may be redeclared in inner scopes.

(test-valid
 "typedef __int128 __int128_t;
__int128_t x;
__uint128_t y;
__builtin_va_list v;
__builtin_ms_va_list m;
__builtin_sysv_va_list s;
__float80 a;
__float128 b;
__bf16 c;
long f(long z) {
  return (__int128_t) z + (__uint128_t) z;
}
void g(void) {
  int __int128_t = 1;
  int __float128 = __int128_t;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__int128_t x;
__uint128_t y;
__builtin_va_list v;
__builtin_ms_va_list m;
__NSConstantString n;
_Complex __float128 c;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid
 "__intcap_t x;
__uintcap_t y;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

(test-valid-fail
 "__float80 a;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
 "__intcap_t x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
 "unsigned __int128_t x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "_Complex __float128 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int __int128_t;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "void main(void) {
  int x = ({ int a = 0; a; });
  int y = ({ int a = 1; a; });
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "void g(void) {
  int a[3];
  typeof(({ a; })) p;
  int **q = &p;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int f(void);
void g(void) {
  int x = sizeof(({ f; }));
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void g(void) {
  int x = ({ { 1; } });
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "void g(void) {
  int x = ({ 1; ; });
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void g(void) {
  int x = ({ 1; L: ; });
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int foo (void);
int bar (void);
typeof(bar) foo;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int foo (void);
typeof(foo) bar;
int bar (void);
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int x;
typeof(x) y;
int y;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int x;
typeof(x) y;
double y;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int a[3];
typeof(a) b;
int b[3];
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int a[3];
typeof(a) b;
int *b;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "void f(int a[3], typeof(a) *b);
void f(int *a, int **b);
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void f(int a[3], typeof(a) *b);
void f(int *a, int (*b)[3]);
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "typeof(int *) p;
int *p;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "typeof(int *) p;
double *p;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "typeof(*1) x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "typeof(struct s { int m; }) x;
int g(void) {
  struct s y;
  return y.m;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int a[3];
typeof((0, a)) p;
int *p;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "_Thread_local int x;
")

(test-valid
 "_Thread_local int x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "thread_local int x;
")

(test-valid
 "thread_local int x;
"
 :dialect (c::make-dialect :std (c::standard-c23)))

(test-valid-fail
 "__thread int x;
")

(test-valid
 "__thread int x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "_Bool x;
")

(test-valid-fail
 "bool x;
")

(test-valid
 "bool x;
"
 :dialect (c::make-dialect :std (c::standard-c23)))

(test-valid
 "_Bool x;
"
 :dialect (c::make-dialect :std (c::standard-c23)))

(test-valid
 "_Complex double x;
double _Complex y;
")

(test-valid-fail
 "__complex__ double x;
")

(test-valid
 "__complex double x;
double __complex__ y;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__complex double x;
double __complex__ y;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
  "int foo(void) {
  int x;
  extern int x;
  return x;
}
")

(test-valid
  "int foo(void) {
  int x;
  {
    extern int x;
    return x;
  }
}
")

(test-valid-fail
  "int foo(void) {
  extern int x;
  return x;
}

static int x;
")

(test-valid
  "int foo(void) {
  static int x;
  return x;
}

extern int x;
")

(test-valid
  "static int x;

int foo(void) {
  extern int x;
  return x;
}
")

(test-valid-fail
  "static int x;

int * foo(void) {
  extern int * x;
  return * x;
}
")

(test-valid-fail
  "static int x;

int foo(void) {
  int x;
  {
    extern int x;
    return x;
  }
}
")

(test-valid
  "int foo(void) {
 extern int x;
 return x;
}

int bar(void) {
 extern int x;
 return x;
}
")

(test-valid-fail
  "int foo(void) {
 extern int x;
 return x;
}

int * bar(void) {
 extern int * x;
 return x;
}
")

(test-valid
  "int * foo(void) {
 extern int x;
 {
   int * x;
   {
     extern int x;
     return x;
   }
 }
}
")

(test-valid-fail
  "int * foo(void) {
 extern int x;
 {
   int x;
   {
     extern int * x;
     return x;
   }
 }
}
")

(test-valid
  "inline int foo(void) { return 0; }
"
  "int foo(void) { return 1; }
")

(test-valid
  "extern int x;
"
  "static int * x;
")

(test-valid-fail
  "extern int x;
"
  "extern int * x;
")

(test-valid-fail
  "int foo(void) {
 extern int x;
 return x;
}
"
  "extern int * x;
")

(test-valid-fail
  "static int foo(void);

void bar(void) {
  int foo;
  {
    extern int foo(void);
  }
}
")

(test-valid-fail
  "int foo(void) {
  return 0;
}
"
  "int foo;
")

(test-valid
  "int foo(void);

  int bar(short x) {
    int foo = x;
    {
      extern int foo(void);
    }
    return foo;
  }
"
  "static int bar = 0;

   extern int foo(void) {
  return bar;
}
"
  :cond (b* ((filepath-trans-unit-map (trans-ensemble->units ast))
             (tunit1 (omap::head-val filepath-trans-unit-map))
             (tunit2 (omap::head-val (omap::tail filepath-trans-unit-map)))
             (items1 (trans-unit->items tunit1))
             (foo-init1 (first (declon-declon->declors (ext-declon-declon->declon (trans-item-declon->declon (first items1))))))
             (foo-init1-uid (init-declor-vinfo->uid (init-declor->info foo-init1)))
             ;; (- (cw "foo-init1 uid: ~x0~%" foo-init1-uid))
             (bar-fundef (ext-declon-fundef->fundef (trans-item-declon->declon (second items1))))
             (bar-fundef-uid (type+uid-vinfo->uid (fundef->info bar-fundef)))
             ;; (- (cw "bar-fundef uid: ~x0~%" bar-fundef-uid))
             (bar-params (dirdeclor-function-params->params (declor->direct (fundef->declor bar-fundef))))
             (bar-param-declon (param-declon->declor (first bar-params)))
             (x-param-uid (type+uid-vinfo->uid (param-declor-nonabstract->info bar-param-declon)))
             ;; (- (cw "x-param uid: ~x0~%" x-param-uid))
             (bar-body-decl1 (first (comp-stmt->items (fundef->body bar-fundef))))
             (foo-init2 (first (declon-declon->declors (block-item-declon->declon bar-body-decl1))))
             (foo-init2-uid (init-declor-vinfo->uid (init-declor->info foo-init2)))
             ;; (- (cw "foo-init2 uid: ~x0~%" foo-init2-uid))
             (x-expr (initer-single->expr (init-declor->initer? foo-init2)))
             (x-expr-uid (var-vinfo->uid (expr-ident->info x-expr)))
             ;; (- (cw "x-expr uid: ~x0~%" x-expr-uid))
             (bar-body-decl2 (first (comp-stmt->items (stmt-compound->stmt (block-item-stmt->stmt (second (comp-stmt->items (fundef->body bar-fundef))))))))
             (foo-init3 (first (declon-declon->declors (block-item-declon->declon bar-body-decl2))))
             (foo-init3-uid (init-declor-vinfo->uid (init-declor->info foo-init3)))
             ;; (- (cw "foo-init3 uid: ~x0~%" foo-init3-uid))
             (bar-return-stmt (block-item-stmt->stmt (third (comp-stmt->items (fundef->body bar-fundef)))))
             (foo-expr-uid (var-vinfo->uid (expr-ident->info (stmt-return->expr? bar-return-stmt))))
             ;; (- (cw "foo-expr uid: ~x0~%" foo-expr-uid))
             (items2 (trans-unit->items tunit2))
             (bar-init (first (declon-declon->declors (ext-declon-declon->declon (trans-item-declon->declon (first items2))))))
             (bar-init-uid (init-declor-vinfo->uid (init-declor->info bar-init)))
             ;; (- (cw "bar-init uid: ~x0~%" bar-init-uid))
             (foo-fundef (ext-declon-fundef->fundef (trans-item-declon->declon (second items2))))
             (foo-fundef-uid (type+uid-vinfo->uid (fundef->info foo-fundef)))
             ;; (- (cw "foo-fundef uid: ~x0~%" foo-fundef-uid))
             (foo-return-stmt (block-item-stmt->stmt (first (comp-stmt->items (fundef->body foo-fundef)))))
             (bar-expr-uid (var-vinfo->uid (expr-ident->info (stmt-return->expr? foo-return-stmt))))
             ;; (- (cw "bar-expr uid: ~x0~%" bar-expr-uid))
             )
          (and (equal foo-init1-uid foo-init3-uid)
               (not (equal foo-init1-uid foo-init2-uid))
               (equal foo-init2-uid foo-expr-uid)
               (equal x-param-uid x-expr-uid)
               (not (equal x-param-uid foo-init1-uid))
               (not (equal bar-init-uid foo-init1-uid))
               (not (equal bar-init-uid foo-init2-uid))
               (not (equal bar-init-uid x-param-uid))
               (not (equal bar-init-uid bar-fundef-uid))
               (equal foo-fundef-uid foo-init1-uid)
               (equal bar-expr-uid bar-init-uid))))

(test-valid
  "static int foo = 0;

int internal_foo(void) {
  return foo;
}

extern int foo;
"
  "int foo;

int internal_foo(void);

int main(void) {
  foo = 42;
  return internal_foo();
}
"
  ;; Looking up "foo" in the first translation unit validation table should
  ;; show the first local UID of that translation unit.
  :cond (b* ((tunit-test0
               (cdr (omap::assoc (filepath "test0")
                                 (trans-ensemble->units ast))))
             (info? (trans-unit->info tunit-test0))
             ((unless (trans-unit-vinfop info?))
              nil)
             (table (trans-unit-vinfo->table-end info?))
             ((mv ord-info? currentp)
              (valid-lookup-ord (ident "foo") table)))
          (and ord-info?
               currentp
               (valid-ord-info-case
                 ord-info?
                 :objfun (equal ord-info?.uid
                                (uid-local 0 (filepath "test0")))
                 :otherwise nil))))

(test-valid
  "static void foo(void);

void foo(void) {
}
"
  ;; Looking up "foo" in the first translation unit validation table should
  ;; show the first local UID of that translation unit.
  :cond (b* ((tunit-test0
               (cdr (omap::assoc (filepath "test0")
                                 (trans-ensemble->units ast))))
             (info? (trans-unit->info tunit-test0))
             ((unless (trans-unit-vinfop info?))
              nil)
             (table (trans-unit-vinfo->table-end info?))
             ((mv ord-info? currentp)
              (valid-lookup-ord (ident "foo") table)))
          (and ord-info?
               currentp
               (valid-ord-info-case
                 ord-info?
                 :objfun (equal ord-info?.uid
                                (uid-local 0 (filepath "test0")))
                 :otherwise nil))))

(test-valid
  "static void foo(void);

static void foo(void) {
}
"
  ;; Looking up "foo" in the first translation unit validation table should
  ;; show the first local UID of that translation unit.
  :cond (b* ((tunit-test0
               (cdr (omap::assoc (filepath "test0")
                                 (trans-ensemble->units ast))))
             (info? (trans-unit->info tunit-test0))
             ((unless (trans-unit-vinfop info?))
              nil)
             (table (trans-unit-vinfo->table-end info?))
             ((mv ord-info? currentp)
              (valid-lookup-ord (ident "foo") table)))
          (and ord-info?
               currentp
               (valid-ord-info-case
                 ord-info?
                 :objfun (equal ord-info?.uid
                                (uid-local 0 (filepath "test0")))
                 :otherwise nil))))

(test-valid
  "void * x = &x;
"
)

(test-valid
  "void f() {
  (void)0;
}
")

(test-valid
  "void f();

void g() {
  (void)(f());
}
")

(test-valid-fail
  "int f;

void g() {
   f();
}
")

(test-valid
  "void foo() {
  int *a = 0;
  int **x = &a;
  unsigned int *y = (unsigned int *) *x;
  short z = *y;
}
")

(test-valid-fail
  "struct s { int a; };

void foo(struct my_struct * x) {
  int * y = *x;
}
")

(test-valid
  "struct my_struct { int a; };
struct my_struct x;
struct my_struct *y = &x;
")

(test-valid-fail
  "struct s { int a; };
struct t { int b; };

void foo(struct my_struct * x) {
  struct t * y = *x;
}
")

(test-valid
  "void foo (int **p) {
  int *sp = *p;
}
")

(test-valid
  "struct s { int a; };

void foo (struct s **p) {
  struct s *sp = *p;
}
")

(test-valid
  "struct s { int a; };

void foo () {
  struct s **p;
  struct s *sp = *p;
}
")

(test-valid
  "int a[10];

int foo () {
   int x = a[3];
   int y = 3[a];
   return x+y;
}
")

(test-valid
  "int a[10] = {[0] = 1, [1] = 2};
")

(test-valid
  "struct s { int a; };

void foo () {
  struct s p[][];
  struct s *sp = *p;
}
")

(test-valid-fail
  "struct s { int a; };

void foo () {
  struct s p[][];
  int *sp = *p;
}
")

(test-valid
  "char hello_world[] = \"Hello\" \" \" \"World!\";
")

(test-valid
  "char *hello_world = \"Hello\" \" \" \"World!\";
")

(test-valid
  "char hello_world[] = \"Hello\" u8\" \" \"World!\";
")

(test-valid
  "unsigned char hello_world[] = \"Hello World!\";
")

(test-valid
  "struct s { int x; };
   struct s arr[10] = {[0] = {.x = 1}, [1] = {.x = 2}};
")

(test-valid
  "struct s { int x; };
   struct s arr[10] = {{.x = 1}, {.x = 2}};
")

(test-valid
  "struct s { int x; };
   struct s arr[10] = {{.x = 1}, 42};
")

(test-valid
  "struct s { int x; };
   struct s arr[1][1] = {[0][0] = {.x = 1}};
")

(test-valid
  "int matrix[][] = {{1, 2, 3}, {4, 5, 6}};
")

(test-valid
  "int matrix[3][2] = {1, 2, 3, 4, 5, 6};
")

;; An initializer may not go past the end of an array of known length.
(test-valid
  "int a[2] = {1, 2};
int b[2] = {[1] = 1};
")

(test-valid-fail
  "int a[2] = {1, 2, 3};
")

(test-valid-fail
  "int a[2] = {[2] = 1};
")

(test-valid-fail
  "int matrix[3][2] = {1, 2, 3, 4, 5, 6, 7};
")

(test-valid
  "struct s { int x; int y; };
struct s arr[2] = {1, 2, 3, 4};
")

(test-valid-fail
  "struct s { int x; int y; };
struct s arr[2] = {1, 2, 3, 4, 5};
")

;; An array of unknown length takes as many elements as it is given.
(test-valid
  "int a[] = {1, 2, 3, [10] = 4, 5};
")

;; After a range designator, initialization continues after the range.
(test-valid
  "int a[4] = {[0 ... 2] = 1, 2};
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
  "int a[4] = {[0 ... 2] = 1, 2, 3};
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
  "int a[4] = {[2 ... 4] = 1};
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
  "char* str_arr[] = {\"Hello\", \" \", \"World!\"};
")

(test-valid
  "struct s { int x; int y; };
struct s arr[] = {1, [0].y = 2, {.x = 3, 4}, 5};
")

(test-valid
  "int foo(void) {
  return (int [1]) {[0] = 42}[0];
}
")

(test-valid
  "int foo(void) {
  return (int [1][1]) {42}[0][0];
}
")

;; An array of unknown size is completed by the compound literal's
;; initializer, so the compound literal has complete type and sizeof is valid.
(test-valid
  "int f(void) {
  return sizeof((int []) {1, 2});
}
")

(test-valid-fail
  "int f(void) {
  return sizeof(int []);
}
")

;; A braced initializer with a single element,
;; for a scalar or for a character array initialized by a string literal.
(test-valid
  "int b;
int *p = { &b };
char s[] = { \"abc\" };
")

(test-valid
  "int b;
void f(void) {
  int *p = (int *) { &b };
  char *s = (char []) { \"abc\" };
}
")

(test-valid
 "_Complex _Float128 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "_Float128 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__float80 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__float128 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__bf16 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "__bf16 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
 "_Complex __bf16 x;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid
 "void (*f(float x, double y))(int z) {
  return (void (*)(int))0;
}

void * g() {
  f(0.0, 0.0)(0);
}
")

(test-valid-fail
 "void (*f(float x, double y))(int z) {
  return (void (*)(int))0;
}

void * g() {
  f(0)(0.0, 0.0);
}
")

(test-valid-fail
 "int foo(int x, int y)
{
  return x+y;
}

int bar(void) {
  // Type error
  return foo(1, 2, 3);
}
")

(test-valid
 "int foo(int x, int y, ...)
{
  return x+y;
}

int bar(void) {
  return foo(1, 2, 3);
}
")

(test-valid
 "int foo(x, y)
  int x;
  int y;
{
  return x+y;
}

int bar(void) {
  // This call results in undefined behavior (too many arguments),
  // but it does not violate any constraints under the standard.
  return foo(1, 2, 3);
}
")

(test-valid-fail
 "typedef union
{
  int *x;
  double y;
} my_union_t;

int foo(my_union_t);

void bar() {
  int x;
  double y;
  foo(&x);
  foo(y);
}
")

(test-valid
 "typedef union __attribute__((transparent_union))
{
  int *x;
  double y;
} my_union_t;

int foo(my_union_t);

void bar() {
  int x;
  double y;
  foo(&x);
  foo(y);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "typedef union __attribute__((transparent_union))
{
  int *x;
} my_union_t;
")

(test-valid
 "typedef enum __attribute__((flag_enum, enum_extensibility(open))) {
  PERM_LOAD = 1,
  PERM_STORE = 2
} perms_t;

perms_t p = PERM_LOAD;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
 "typedef enum __attribute__((flag_enum, enum_extensibility(open))) {
  PERM_LOAD = 1,
  PERM_STORE = 2
} perms_t;
")

;; Example taken from [GCCM:6.11.6.1]
;; https://gcc.gnu.org/onlinedocs/gcc/Global-Register-Variables.html
(test-valid-fail
 "register int *foo asm (\"r12\");
")

(test-valid
 "register int *foo asm (\"r12\");
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "typedef int T;
void f(void) {
  int x, y = 1;
  __asm__ (\"mov %1, %0\" : \"=r\" (x) : \"r\" (y), \"i\" (sizeof (T)));
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void f(void) {
  int y = 1;
  __asm__ (\"mov %1, %0\" : \"=r\" (x) : \"r\" (y));
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void f(void) {
  int x;
  __asm__ (\"mov %1, %0\" : \"=r\" (x) : \"r\" (y));
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
  "typedef float _Float32;
")

(test-valid-fail
  "typedef float _Float32;
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
  "typedef float _Float16x;
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
  "typedef float _Float32;
"
  :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
  "typedef float _Float16;
"
  :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid
  "typedef __float128 _Float128;
"
  :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
  "typedef float __float128;
"
  :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid
  "int f(void) {
   void * foo;
   for (;;) {}
}

int g(void) {
   goto foo;
foo:
   return 0;
}
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
  "struct s {
  int x;
  float y;
  void * z;
};

void f(void) {
  struct s foo;
  int a = foo.x;
  float b = foo.y;
  void * c = foo.z;
}
")

(test-valid-fail
  "struct s {
  int x;
  float y;
  void * z;
};

void f(void) {
  struct s foo;
  int a = foo.x;
  struct s b = foo.y;
  void * c = foo.z;
}
")

(test-valid
  "struct s {
  struct {
    int x;
    float y;
  };
  void * z;
};

void f(void) {
  struct s foo;
  int a = foo.x;
  float b = foo.y;
  void * c = foo.z;
}
")

(test-valid-fail
  "struct s {
  struct {
    int x;
    float y;
  };
  void * z;
};

void f(void) {
  struct s foo;
  int a = foo.x;
  struct s b = foo.y;
  void * c = foo.z;
}
")

(test-valid
  "struct s {
  struct {
    int x;
    float y;
  };
  void * z;
};

struct s x;
"
  "struct s {
  struct {
    int x;
    float y;
  };
  void * z;
};

struct s x;
")

(test-valid-fail
  "struct s {
  int x;
  float y;
  void * z;
};

struct s x;
"
  "struct s {
  struct {
    int x;
    float y;
  };
  void * z;
};

struct s x;
")

(test-valid-fail
  "struct s {
  int x;
};

void f(struct s);

void g(void) {
  struct s {
    int x;
  };
  struct s x;
  f(x);
}
")

(test-valid
  "struct s {
  int x;
};

void f(struct s);

void g(void) {
  struct s {
    int x;
  };
  struct s x;
   f(x);
}
"
  :dialect (c::make-dialect :std (c::standard-c23)))

(test-valid
  "struct s;

struct s {
  int x;
};
")

(test-valid
  "void f(void) {
  struct s * a;
  struct s * b;
  struct s { int x; int y; };
}
")

(test-valid-fail
  "struct s { int x; };
struct s { int y; };
")

(test-valid
  "struct s { int x; };

void main(void) {
  struct s { int y; };
}
")

(test-valid-fail
  "struct s { int x; };
struct s { int x; };
")

(test-valid-fail
  "struct s { int x; };
union s { int x; };
")

(test-valid-fail
  "struct s { int x; };
union s foo;
")

(test-valid-fail
  "struct s;
union s * foo;
")

(test-valid-fail
  "struct s { int x; };

void f(void) {
  union s * foo;
}
")

(test-valid-fail
  "union s;

void f(void) {
  struct s * foo;
}
")

;; This example comes from [C17:6.2.7.1/16]
(test-valid
  "struct v {
  union {
    struct { int i, j; };
    struct { long k, l; } w;
  };
  int m;
} v1;

void main(void) {
  v1.i = 2;
  v1.w.k = 5;
}
")

;; This example comes from [C17:6.2.7.1/16]
(test-valid-fail
  "struct v {
  union {
    struct { int i, j; };
    struct { long k, l; } w;
  };
  int m;
} v1;

void main(void) {
  v1.k = 3;
}
")

(test-valid-fail
  "struct v {
  union {
    struct { int i, j; };
    struct foo { long k, l; } w;
  };
  int m;
} v1;

struct foo { int x; };

void main(void) {
  v1.i = 2;
  v1.w.k = 5;
}
")

(test-valid
  "struct s {
  struct foo { int x; } foo;
};

struct foo bar;
")

(test-valid
  "char str[32] = { \"hello\" };
")

(test-valid
  "struct foo_s {
  float x;
  int : 5;
  float y;
} foo = { 0.0, 1.0 };
")

(test-valid
  "struct foo_s { int x; };

void f(void) {
  struct foo_s foo;
  struct bar_s {
    float x;
    int : 5;
    struct foo_s y;
  } bar = { 0.0, foo };
}
")

(test-valid
  "char f(void) {
  return (char []){\"bar\"}[0];
}
")

(test-valid
  "int x;

void f(void) {
  x = (int){42};
}
")

(test-valid
  "struct foo_s { int x; };

struct bar_s {
  float x;
  int : 5;
  struct foo_s y;
};

int f(void) {
  struct foo_s foo;
  return (struct bar_s){ 0.0, foo }.y.x;
}
")

;; The anonymous struct in this example is in fact undefined behavior.
;; We allow it here, treating it as an unnamed member.
;; GCC and Clang both choose to reject the program.
(test-valid
  "struct foo_s { int x; };

struct bar_s {
  float x;
  struct {
    int : 5;
    int : 3;
  };
  struct foo_s y;
};

int f(void) {
  struct foo_s foo;
  return (struct bar_s){ 0.0, foo }.y.x;
}
")

;; Struct with two scalar members, undesignated list initializer.
(test-valid
  "struct s { int x; int y; } a = { 1, 2 };
")

;; Union initialized via its first member (no designator).
(test-valid
  "union u { int x; float y; } a = { 42 };
")

;; Union initialized via a named member designator.
(test-valid
  "union u { int x; float y; } a = { .y = 3.14f };
")

;; Flat list init of an array of structs (implicit subobject traversal).
(test-valid
  "struct s { int x; int y; };
struct s arr[2] = { 1, 2, 3, 4 };
")

;; Static-storage local variable initialized with a list.
(test-valid
  "void f(void) {
  static int a[2] = { 1, 2 };
}
")

;; Designator names a field that does not exist in the struct.
(test-valid-fail
  "struct s { int x; } a = { .y = 42 };
")

;; Scalar initialized with a list containing more than one element.
(test-valid-fail
  "int x = { 1, 2 };
")

;; Struct with one member initialized with a two-element list.
(test-valid-fail
  "struct s { int x; } a = { 1, 2 };
")

;; Struct with two members initialized with a one-element list.
(test-valid
  "struct s { int x; int y; } a = { 1 };
")

;; File-scope struct variable initialized from another struct object
;; (requires auto storage duration, but file scope is static).
(test-valid-fail
  "struct s { int x; };
struct s g;
struct s h = g;
")

;; Static-local struct initialized from a struct object
;; (same constraint as above).
(test-valid-fail
  "struct s { int x; };
void f(void) {
  struct s a;
  static struct s b = a;
}
")

(test-valid
  "struct myStruct {
  int a;
  int b : 4;
  union { int c; int d; };
  _Bool e;
  int : 4;
  unsigned long int f;
};

static struct myStruct my = { 1, 1, 1, 1, 1 };
"
  :cond (b* ((tunit (omap::head-val (trans-ensemble->units ast)))
             (items (trans-unit->items tunit))
             (my-declon (ext-declon-declon->declon
                          (trans-item-declon->declon (second items))))
             (my-init-declor (car (declon-declon->declors my-declon)))
             (initer (init-declor->initer? my-init-declor))
             (desiniters (initer-list->elems initer)))
          (and (equal (desiniter-vinfo->designors (desiniter->info (first desiniters)))
                      (list (designor-dot (ident "a"))))
               (equal (desiniter-vinfo->designors (desiniter->info (second desiniters)))
                      (list (designor-dot (ident "b"))))
               (equal (desiniter-vinfo->designors (desiniter->info (third desiniters)))
                      (list (designor-dot (ident "c"))))
               (equal (desiniter-vinfo->designors (desiniter->info (fourth desiniters)))
                      (list (designor-dot (ident "e"))))
               (equal (desiniter-vinfo->designors (desiniter->info (fifth desiniters)))
                      (list (designor-dot (ident "f")))))))

;; Designations recorded for positional initializers are relative to the
;; object initialized at the current brace level, not to the outermost object.
;; Here the inner brace's initializers are recorded as (.x) and (.z),
;; relative to the inner point object, rather than (.inner .x) and (.inner .z).
(test-valid
  "struct point { int x; int z; };
struct outer { struct point inner; int w; };
static struct outer o = { { 1, 2 }, 9 };
"
  :cond (b* ((tunit (omap::head-val (trans-ensemble->units ast)))
             (items (trans-unit->items tunit))
             (o-declon (ext-declon-declon->declon
                         (trans-item-declon->declon (third items))))
             (o-init-declor (car (declon-declon->declors o-declon)))
             (initer (init-declor->initer? o-init-declor))
             (desiniters (initer-list->elems initer))
             (inner-initer (desiniter->initer (first desiniters)))
             (inner-desiniters (initer-list->elems inner-initer)))
          (and (equal (desiniter-vinfo->designors
                        (desiniter->info (first desiniters)))
                      (list (designor-dot (ident "inner"))))
               (equal (desiniter-vinfo->designors
                        (desiniter->info (second desiniters)))
                      (list (designor-dot (ident "w"))))
               (equal (desiniter-vinfo->designors
                        (desiniter->info (first inner-desiniters)))
                      (list (designor-dot (ident "x"))))
               (equal (desiniter-vinfo->designors
                        (desiniter->info (second inner-desiniters)))
                      (list (designor-dot (ident "z")))))))

;; Valid null pointer constants
(test-valid
  "int * a = 0;
int * b = (void *)0;
int * c = (void *)(1 - 1);
int * d = 1 - 1;
")

;; Not a valid null pointer constant (expression does not evaluate to 0).
(test-valid-fail
  "int * x = 2 - 1;
")

;; Typedef UIDs.

;; A typedef redefined in the same scope, with a compatible type, reuses the
;; same UID as the original declaration.
(test-valid
  "typedef int T;
typedef int T;
"
  :cond (b* ((tunit (omap::head-val (trans-ensemble->units ast)))
             (items (trans-unit->items tunit))
             (declon1 (ext-declon-declon->declon
                        (trans-item-declon->declon (first items))))
             (declon2 (ext-declon-declon->declon
                        (trans-item-declon->declon (second items))))
             (info1 (init-declor->info
                      (first (declon-declon->declors declon1))))
             (info2 (init-declor->info
                      (first (declon-declon->declors declon2)))))
          (and (init-declor-vinfo->typedefp info1)
               (init-declor-vinfo->typedefp info2)
               (equal (init-declor-vinfo->uid info1)
                      (init-declor-vinfo->uid info2)))))

;; Distinct typedef names get distinct UIDs.
(test-valid
  "typedef int T;
typedef int U;
"
  :cond (b* ((tunit (omap::head-val (trans-ensemble->units ast)))
             (items (trans-unit->items tunit))
             (declon1 (ext-declon-declon->declon
                        (trans-item-declon->declon (first items))))
             (declon2 (ext-declon-declon->declon
                        (trans-item-declon->declon (second items))))
             (info1 (init-declor->info
                      (first (declon-declon->declors declon1))))
             (info2 (init-declor->info
                      (first (declon-declon->declors declon2)))))
          (not (equal (init-declor-vinfo->uid info1)
                      (init-declor-vinfo->uid info2)))))

;; A typedef name used as a type specifier is annotated with the UID of its
;; declaration.
(test-valid
  "typedef int T;
T x;
"
  :cond (b* ((tunit (omap::head-val (trans-ensemble->units ast)))
             (items (trans-unit->items tunit))
             (declon1 (ext-declon-declon->declon
                        (trans-item-declon->declon (first items))))
             (declon2 (ext-declon-declon->declon
                        (trans-item-declon->declon (second items))))
             (decl-uid (init-declor-vinfo->uid
                         (init-declor->info
                           (first (declon-declon->declors declon1)))))
             (tyspec (decl-spec-typespec->spec
                       (first (declon-declon->specs declon2))))
             (use-uid (type+uid-vinfo->uid
                        (type-spec-typedef->info tyspec))))
          (equal decl-uid use-uid)))

;; A typedef shadowed in an inner scope gets a fresh UID distinct from the
;; outer typedef, and uses within the inner scope refer to the inner UID.
(test-valid
  "typedef int T;
void f(void) {
  typedef int T;
  T x;
}
"
  :cond (b* ((tunit (omap::head-val (trans-ensemble->units ast)))
             (items (trans-unit->items tunit))
             (outer-declon (ext-declon-declon->declon
                             (trans-item-declon->declon (first items))))
             (outer-uid (init-declor-vinfo->uid
                          (init-declor->info
                            (first (declon-declon->declors outer-declon)))))
             (fundef (ext-declon-fundef->fundef
                       (trans-item-declon->declon (second items))))
             (block-items (comp-stmt->items (fundef->body fundef)))
             (inner-declon (block-item-declon->declon (first block-items)))
             (inner-uid (init-declor-vinfo->uid
                          (init-declor->info
                            (first (declon-declon->declors inner-declon)))))
             (use-declon (block-item-declon->declon (second block-items)))
             (use-tyspec (decl-spec-typespec->spec
                           (first (declon-declon->specs use-declon))))
             (use-uid (type+uid-vinfo->uid
                        (type-spec-typedef->info use-tyspec))))
          (and (not (equal outer-uid inner-uid))
               (equal inner-uid use-uid))))

(test-valid
  "int f();

void g(void) {
  f(3);
}
")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Array size expressions.

;; Standard C requires constant array sizes to be positive.
(test-valid-fail
  "int a[-1];
")

(test-valid-fail
  "int a[0];
")

(test-valid-fail
  "int a[0];
"
  :dialect (c::make-dialect :std (c::standard-c23)))

;; GCC and Clang accept zero-length arrays as extensions, but still reject
;; negative sizes.
(test-valid
  "int a[0];
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
  "int a[0];
"
  :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid-fail
  "int a[-1];
"
  :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
  "int a[-1];
"
  :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; Exercise an arithmetic integer constant expression.  The current ICE check
;; is conservative about evaluated arithmetic, but the declarations are
;; compatible whether or not it can determine the length precisely.
(test-valid
  "int a[2 + 3];
int a[5];
")

;; Exercise a variable length array whose bound is an ordinary identifier.
(test-valid
  "void f(int n) {
  int a[n];
}
")

;; Different constant lengths make declarations incompatible.
(test-valid-fail
  "int a[10];
int a[20];
")

;; An intervening incomplete declaration retains the prior known length in the
;; composite type.
(test-valid-fail
  "static int a[10];
extern int a[];
static int a[20];
")

;; The external information retains a composite across translation units.
(test-valid-fail
  "extern int a[];
"
  "extern int a[10];
"
  "extern int a[20];
")

;; An unspecified parameter list does not discard a prior prototype.
(test-valid-fail
  "static int f(int);
static int f();
static int f(double);
")

;; External function information also retains a prototype across translation
;; units.
(test-valid-fail
  "extern int f();
"
  "extern int f(int);
"
  "extern int f(double);
")

;; A function definition also retains the composite of its type with a prior
;; declaration.  Internal linkage ensures this is checked in the ordinary
;; identifier table rather than via the external information.
(test-valid-fail
  "static int f(int);
static int f(x)
  int x;
{
  return x;
}
static int f(double);
")

;; The precise kind is propagated to inner array layers.
(test-valid-fail
  "int a[2][3];
int a[2][4];
")

;; It is also propagated through abstract declarators.
(test-valid-fail
  "void f(int (*)[10]);
void f(int (*)[20]);
")

;; The precise kind is propagated through function and pointer types.
(test-valid-fail
  "int (*f(int))[10];
int (*f(int))[20];
")

;; Exercise the direct and abstract static array forms.
(test-valid
  "void g(int a[static 10], int b[const static 20]);
void h(int [static 10], int [const static 20]);
")

(test-valid
 "int f(double x) {
  return __builtin_isinf(x);
}
void * g(void) {
  return __builtin_frame_address(0);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; Arguments of built-in functions are checked against their prototypes.
(test-valid
 "void *f(void *p, const void *q) {
  return __builtin_memcpy(p, q, 4);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void *f(void *p) {
  return __builtin_memcpy(p, 5, 4);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; The built-in functions depend on the dialect:
;; __atomic_add_fetch_4 is built into GCC but not into Clang.
(test-valid
 "int f(int *p) {
  return __atomic_add_fetch_4(p, 1, 0);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int f(int *p) {
  return __atomic_add_fetch_4(p, 1, 0);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; Undeclared __builtin_ identifiers not in the built-in table
;; are built-ins of unknown type, usable as functions or objects.
(test-valid
 "int f(int x) {
  __builtin_ia32_emms();
  return __builtin_not_a_real_builtin(x, &x) + __builtin_not_a_real_object;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "void f(void) {
  __builtin_ia32_emms();
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; Without GCC or Clang extensions, they are not in scope.
(test-valid-fail
 "void f(void) {
  __builtin_ia32_emms();
}
")

;; Built-ins are not declared in any scope,
;; so a later declaration of the same name is not checked against them.
(test-valid
 "void f(void) {
  __builtin_not_a_real_builtin();
}
static int __builtin_not_a_real_builtin(void);
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; A declaration of the name of a built-in in the table
;; replaces the built-in where it is in scope.
(test-valid
 "int __builtin_memcpy(int);
int f(void) {
  return __builtin_memcpy(1);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; A declared __builtin_ identifier has its declared type.
(test-valid-fail
 "struct s { int a; };
struct s __builtin_my_own(void);
int f(void) {
  return __builtin_my_own() + 1;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; With Clang extensions, __builtin_bit_cast is a keyword,
;; and the first argument of its calls is a type name.
(test-valid
 "typedef float flt;
flt f(int x) {
  return __builtin_bit_cast(flt, x);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; With GCC extensions, it is an identifier,
;; and the first argument of its calls must be an expression.
(test-valid-fail
 "typedef float flt;
flt f(int x) {
  return __builtin_bit_cast(flt, x);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; Under :keep-going, a unit that fails disambiguation
;; does not discard the units disambiguated before it.
(test-valid
 "int a;
"
 "int i = sizeof(x);
"
 "int b;
"
 :keep-going t
 :cond (equal (omap::size (trans-ensemble->units ast)) 2))

;; Nor does a unit that fails validation discard
;; the information from the units validated before it.
(test-valid
 "int a;
"
 "int e = ~1.0;
"
 "int b;
"
 :keep-going t
 :cond (b* ((externals (trans-ensemble-vinfo->externals
                        (trans-ensemble->info ast))))
         (and (equal (omap::size (trans-ensemble->units ast)) 2)
              (tmap::lookup (ident "a") externals)
              (tmap::lookup (ident "b") externals))))

;; Both operands of a conditional expression may have void type [C17:6.5.15/3].
(test-valid
 "void f(int x) {
  x ? (void)0 : (void)0;
}
")

;; GCC and Clang also allow just one of the operands to have void type.
(test-valid
 "void f(int x) {
  x ? (void)0 : 0;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "void f(int x) {
  x ? (void)0 : 0;
}
")

;; The controlling expression of a selection or iteration statement
;; undergoes array-to-pointer and function-to-pointer conversion
;; [C17:6.3.2.1/3] [C17:6.3.2.1/4], so it may be an array or a function
;; designator [C17:6.8.4.1/1] [C17:6.8.5/2].
(test-valid
 "void f(void) {
  char a[8];
  if (a) {}
  if (a) {} else {}
  while (a) break;
  do break; while (a);
  for (; a; ) break;
  for (int i = 0; a; ) break;
}
")

(test-valid
 "void g(void);
void f(void) {
  if (g) {}
  if (g) {} else {}
  while (g) break;
  do break; while (g);
  for (; g; ) break;
  for (int i = 0; g; ) break;
}
")

(test-valid-fail
 "struct s { int m; };
void f(struct s x) {
  if (x) {}
}
")

;; A subscript designator requires an array
;; with a nonnegative index [C17:6.7.9/6].
(test-valid-fail
 "struct s { int m; };
struct s v = {[0] = 1};
")

(test-valid-fail
 "int a[3] = {[-1] = 1};
")

;; Positional initializers after a subscript designator
;; continue with the next subobject [C17:6.7.9/17].
(test-valid
 "struct t { int a[2]; int b; };
struct t x = {.a[1] = 1, 2};
int y[3] = {[1] = 2, 3};
")

;; In a function definition, only the innermost function declarator
;; gives the parameters of the function being defined.
;; An outer function declarator, whether with a parameter type list
;; or with an identifier list, is part of the return type.
(test-valid
 "int k(a, b) int a, b; {
  return a + b;
}
")

(test-valid
 "int (*h(a))(int) int a; {
  (void)a;
  return 0;
}
")

(test-valid
 "int (*g(a))() int a; {
  (void)a;
  return 0;
}
")

(test-valid
 "void (*f(int x))() {
  (void)x;
  return 0;
}
")

;; GCC and Clang allow comparing a pointer with a null pointer constant
;; using a relational operator, in either order.
(test-valid
 "int f(int * p) {
  return (p > 0) + (p <= 0) + (0 < p) + (0 >= p);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int f(int * p) {
  return p > 0;
}
")

;; The left operand of += and -= must be a modifiable lvalue [C17:6.5.16/2],
;; so it does not undergo array-to-pointer or function-to-pointer conversion.
;; Array parameters are adjusted to pointers [C17:6.7.6.3/7].
(test-valid-fail
 "void f(void) {
  int a[3];
  a += 1;
}
")

(test-valid-fail
 "void g(void);
void f(void) {
  g -= 1;
}
")

(test-valid
 "void f(int * p, int a[3]) {
  p += 1;
  a -= 1;
}
")

;; Declarations of the same tagged type in the same scope
;; must use the same kind of tag [C17:6.7.2.3/2].
(test-valid-fail
 "union s;
struct s { int m; };
")

(test-valid-fail
 "struct s;
union s { int m; };
")

(test-valid-fail
 "union s;
struct s {};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; A tag in an inner scope declares a distinct type [C17:6.7.2.3/5].
(test-valid
 "struct s;
void f(void) {
  union s { int m; } x;
}
")

;; GCC labels as values and computed goto.
(test-valid
 "int f(int n) {
  void * p = n ? &&a : &&b;
  goto *p;
 a: return 1;
 b: return 0;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; The elements of a UTF-8 string literal have type char in C17
;; [C17:6.4.5/6], but char8_t, i.e. unsigned char, in C23
;; [C23:6.4.5/6] [C23:7.30/3].
(test-valid
 "char * p = u8\"x\";
")

(test-valid
 "unsigned char * p = u8\"x\";
unsigned char * q = u8\"x\" u8\"y\";
"
 :dialect (c::make-dialect :std (c::standard-c23)))

(test-valid-fail
 "char * p = u8\"x\";
"
 :dialect (c::make-dialect :std (c::standard-c23)))

;; A cast type must be void or scalar [C17:6.5.4/2],
;; even if the type of the operand is unknown,
;; as for the generic selection below.
(test-valid-fail
 "struct S { int m; };
struct S v;
void f(void) {
  struct S t = (struct S) _Generic(1, default: v);
}
")

(test-valid-fail
 "union U { int i; double d; };
int x;
void f(void) {
  union U u = (union U) x;
}
")

(test-valid
 "int x;
void f(void) {
  (void) __atomic_load_n(&x, 0);
  long y = (long) __atomic_load_n(&x, 0);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; GCC and Clang allow casting a structure or union to its own type,
;; and casting to a union type from the type of one of its members.
(test-valid
 "struct S { int m; };
union U { int i; double d; };
struct S v;
int x;
void f(void) {
  struct S t = (struct S) v;
  struct S w = (struct S) _Generic(1, default: v);
  union U u = (union U) x;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "struct S { int m; };
int x;
void f(void) {
  struct S t = (struct S) x;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int x;
void f(void) {
  (int[2]) x;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; A declaration of the form "struct-or-union identifier ;"
;; declares the identifier as the tag of a new type in the current scope,
;; even if a tag with the same name is visible from an outer scope
;; [C17:6.7.2.3/7].
(test-valid
 "struct s { int a; };
void f(void) {
  struct s;
  struct s * p = 0;
  struct s { double d; };
  (void)p->d;
}
")

(test-valid
 "struct s { int a; };
void f(void) {
  union s;
  union s * p = 0;
  union s { double d; };
  (void)p->d;
}
")

;; In the same scope, it refers to the tag already declared there.
(test-valid
 "struct s;
struct s;
struct s { int m; };
struct s x;
")

(test-valid-fail
 "void f(void) {
  struct s;
  union s;
}
")

;; Without such a declaration, a visible tag from an outer scope is used
;; [C17:6.7.2.3/9].
(test-valid
 "struct s { int a; };
void f(void) {
  struct s * p = 0;
  (void)p->a;
}
")

;; With GCC extensions, a declaration with a type qualifier
;; is not a standalone tag declaration,
;; but one with attributes is.
(test-valid
 "struct s { int a; };
void f(void) {
  const struct s;
  struct s * p = 0;
  struct s { double d; };
  (void)p->a;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "struct s { int a; };
void f(void) {
  struct __attribute__((packed)) s;
  struct s * p = 0;
  struct s { double d; };
  (void)p->d;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "struct s { int a; };
void f(void) {
  struct s __attribute__((packed));
  struct s * p = 0;
  struct s { double d; };
  (void)p->d;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; With Clang extensions, a declaration is a standalone tag declaration
;; if the structure or union type specifier is the last specifier.
(test-valid
 "struct s { int a; };
void f(void) {
  const struct s;
  struct s * p = 0;
  struct s { double d; };
  (void)p->d;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid
 "struct s { int a; };
void f(void) {
  struct s const;
  struct s * p = 0;
  struct s { double d; };
  (void)p->a;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-valid
 "struct s { int a; };
void f(void) {
  struct s __attribute__((packed));
  struct s * p = 0;
  struct s { double d; };
  (void)p->a;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Multiple translation units.

;; Identifiers with internal linkage in different translation units
;; denote different entities [C17:6.2.2/3].
(test-valid
 "static int x;
"
 "static int x;
")

;; Structure types in different translation units are incompatible
;; if they differ in tag or members [C17:6.2.7/1].
(test-valid-fail
 "struct s { int a; };
extern struct s x;
"
 "struct t { int a; };
extern struct t x;
")

(test-valid-fail
 "struct s { int a; };
extern struct s x;
"
 "struct s { int b; };
extern struct s x;
")

(test-valid-fail
 "struct s { int a; };
extern struct s x;
"
 "struct s { long a; };
extern struct s x;
")

;; The composite type retained across translation units
;; may be a composite structure type.
(test-valid
 "struct s { int (*p)[]; };
extern struct s x;
"
 "struct s { int (*p)[10]; };
extern struct s x;
")

(test-valid-fail
 "struct s { int (*p)[]; };
extern struct s x;
"
 "struct s { int (*p)[10]; };
extern struct s x;
"
 "struct s { int (*p)[20]; };
extern struct s x;
")

;; The composite type is retained
;; whatever the order of the translation units.
(test-valid-fail
 "extern int a[10];
"
 "extern int a[];
"
 "extern int a[20];
")

(test-valid-fail
 "struct s { int (*p)[10]; };
extern struct s x;
"
 "struct s { int (*p)[]; };
extern struct s x;
"
 "struct s { int (*p)[20]; };
extern struct s x;
")

;; Without strict types,
;; incompatible types across translation units are accepted.
(test-valid
 "struct s { int a; int *p; };
extern struct s x;
"
 "struct s { int a; float *p; };
extern struct s x;
"
 :strict-types nil)

;; With strict types, they are rejected.
(test-valid-fail
 "struct s { int a; int *p; };
extern struct s x;
"
 "struct s { int a; float *p; };
extern struct s x;
")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Incompatible types within a translation unit.

;; Without strict types,
;; incompatible types are accepted where a composite type is constructed.
;; With strict types, they are rejected.

;; Redeclaration in the same scope [C17:6.7/4].
(test-valid
 "extern int a[10];
extern int a[20];
"
 :strict-types nil)

(test-valid-fail
 "extern int a[10];
extern int a[20];
")

;; Redeclaration of an identifier declared in a block [C17:6.2.7/2].
(test-valid
 "void f(void) {
  extern int x;
}
float x;
"
 :strict-types nil)

(test-valid-fail
 "void f(void) {
  extern int x;
}
float x;
")

;; Definition of a function declared before [C17:6.7/4].
(test-valid
 "int f(int);
int f(float a) { return 0; }
"
 :strict-types nil)

(test-valid-fail
 "int f(int);
int f(float a) { return 0; }
")

;; Structure operands of a conditional expression [C17:6.5.15/3].
(test-valid
 "struct s { int a; };
struct t { int a; };
void f(int c, struct s x, struct t y) {
  c ? x : y;
}
"
 :strict-types nil)

(test-valid-fail
 "struct s { int a; };
struct t { int a; };
void f(int c, struct s x, struct t y) {
  c ? x : y;
}
")

;; Pointer operands of a conditional expression [C17:6.5.15/3].
(test-valid
 "void f(int c, int *p, float *q) {
  c ? p : q;
}
"
 :strict-types nil)

(test-valid-fail
 "void f(int c, int *p, float *q) {
  c ? p : q;
}
")

;; Without strict types, a conflicting part is accepted
;; where its type must have a property, such as being arithmetic,
;; which the contradiction type has vacuously,
;; but rejected where its type must be compatible with another type.
(test-valid
 "int x;
float x;
void f(void) {
  x + 1;
}
"
 :strict-types nil)

(test-valid-fail
 "int x;
float x;
void f(void) {
  int *p = &x;
}
"
 :strict-types nil)

;; Likewise where its type must be an integer type.
(test-valid
 "int x;
float x;
void f(int *a) {
  a[x];
}
"
 :strict-types nil)

(test-valid
 "int x;
float x;
void f(void) {
  int b[x];
}
"
 :strict-types nil)

(test-valid
 "int x;
float x;
void f(void) {
  switch (x) {
  default: ;
  }
}
"
 :strict-types nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Vector types.

;; A vector_size attribute turns the base type into a vector type,
;; which we approximate as the unknown built-in type.
;; Unlike an int, a vector accepts a list of several initializers,
;; and it can be subscripted.

;; After a declarator.
(test-valid
 "typedef int v4si __attribute__((vector_size(16)));
v4si v = {1, 2, 3, 4};
int f(void) { return v[2]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "typedef int v4si __attribute__((vector_size(16)));
v4si v = {1, 2, 3, 4};
int f(void) { return v[2]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; After a declarator, the attribute applies only to that declarator.
(test-valid
 "int a = 0, v __attribute__((vector_size(16))) = {1, 2, 3, 4};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int a = {1, 2}, v __attribute__((vector_size(16)));
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; In the declaration specifiers, before or after the type specifier,
;; possibly with other attributes.
;; The attribute applies to all the declarators.
(test-valid
 "__attribute__((vector_size(16))) int v = {1, 2, 3, 4}, w = {5, 6, 7, 8};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int __attribute__((aligned(16), __vector_size__(16))) v = {1, 2, 3, 4};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; Other attributes do not change the type.
(test-valid-fail
 "int __attribute__((aligned(16))) v = {1, 2};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; After a parameter declarator.
(test-valid
 "int f(int v __attribute__((vector_size(16)))) { return v[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; After the structure declarators,
;; the attribute applies only to the last one.
(test-valid
 "struct s { int a, v __attribute__((vector_size(16))); };
int f(struct s x) { return x.v[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "struct s { int a, v __attribute__((vector_size(16))); };
int f(struct s x) { return x.a[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; In the specifiers and qualifiers of a structure declaration.
(test-valid
 "struct s { __attribute__((vector_size(16))) int v; };
int f(struct s x) { return x.v[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; In a type name.
(test-valid
 "int f(void) {
  return ((int __attribute__((vector_size(16)))){1, 2, 3, 4})[2];
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int f(void) {
  return ((int __attribute__((vector_size(16)))){1, 2, 3, 4})[2];
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; GCC applies the attribute to the base type,
;; keeping the pointer, array, and function types derived from it.
;; We check that a pointer is still a scalar,
;; that an array is still an array,
;; and that a function still has its parameters.
(test-valid
 "int *p __attribute__((vector_size(16)));
int f(void) { return (*p)[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int *p __attribute__((vector_size(16))) = {0, 0};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int a[3] __attribute__((vector_size(16)))
  = {{1, 2, 3, 4}, {5, 6, 7, 8}, {9, 10, 11, 12}};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int a[3] __attribute__((vector_size(16)));
void f(void) { a++; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int (*fp)(void) __attribute__((vector_size(16)));
int f(void) { return fp()[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int (*fp)(void) __attribute__((vector_size(16)));
int f(void) { return fp(1)[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; The same holds when the derived types come from a typedef name.
(test-valid
 "typedef int *ip;
ip __attribute__((vector_size(16))) p;
int f(void) { return (*p)[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "typedef int *ip;
ip __attribute__((vector_size(16))) p = {0, 0};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; After a * in a declarator,
;; including a declarator nested in another one.
(test-valid
 "int *__attribute__((vector_size(16))) p;
int f(void) { return (*p)[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid-fail
 "int *__attribute__((vector_size(16))) p = {0, 0};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-valid
 "int (*__attribute__((vector_size(16))) p)[3];
int f(void) { return (*p)[2][0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;; After a * in an abstract declarator.
(test-valid
 "int f(void *q) { return (*(int *__attribute__((vector_size(16))))q)[0]; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; CHERI extensions.

;; The __capability qualifier, after the * and before the type.
(test-valid
 "char * __capability p;
__capability char *q;
void f(void) { p = q; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

;; The __intcap type, alone or with signed or unsigned,
;; used together with the built-in typedef names.
(test-valid
 "__intcap a;
signed __intcap b;
unsigned __intcap c;
__intcap_t d;
__uintcap_t e;
int *p;
void f(void) { a = (__intcap) p; p = (int *) e; c = a & 0xf; }
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

;; __intcap combines only with signed and unsigned.
(test-valid-fail
 "long __intcap a;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

;; Without CHERI extensions, __intcap is an undeclared identifier.
(test-valid-fail
 "__intcap a;
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; The built-in functions that the CHERI fork of Clang adds,
;; including ones whose names do not start with __builtin_.
(test-valid
 "void *f(void * __capability p, __intcap *q) {
  __sync_fetch_and_add_cap(q, 1);
  p = __builtin_cheri_bounds_set(p, 8);
  return __builtin_cheri_global_data_get();
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

;; Without CHERI extensions, they are not built-ins.
(test-valid-fail
 "void f(long *q) {
  __sync_fetch_and_add_cap(q, 1);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

;; Their arguments are checked against their prototypes, if any.
(test-valid-fail
 "void *f(void) {
  return __builtin_cheri_global_data_get(0);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))
