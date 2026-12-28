; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../lexer")

; Tests of the lexer.
; Each test checks whether lexing succeeds,
; and if it succeeds, how many lexemes result;
; the theorems in the lexer book guarantee that
; successful results match the grammar and cover the input,
; so the counts (together with the failure tests)
; are a good behavioral fingerprint.
; Each test is made in the versions of Unicode
; of the two supported versions of Rust, 16.0.0 and 17.0.0,
; in which the inputs lex alike,
; except in the tests that name a version.

(defmacro test-lex-in (ver string n)
  `(assert-event
    (b* ((trees (lexemize-rust-from-string ,ver ,string)))
      (and (not (reserrp trees))
           (equal (len trees) ,n)))))

(defmacro test-lex (string n)
  `(progn (test-lex-in (unicode::version-v16.0.0) ,string ,n)
          (test-lex-in (unicode::version-v17.0.0) ,string ,n)))

(defmacro test-lex-fail-in (ver string)
  `(assert-event
    (b* ((trees (lexemize-rust-from-string ,ver ,string)))
      (reserrp trees))))

(defmacro test-lex-fail (string)
  `(progn (test-lex-fail-in (unicode::version-v16.0.0) ,string)
          (test-lex-fail-in (unicode::version-v17.0.0) ,string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Empty input.

(test-lex "" 0)

; Whitespace.

(test-lex " " 1)
(test-lex "
  " 1) ; spaces and line feed are one whitespace lexeme
(assert-event ; non-ASCII whitespace: LEFT-TO-RIGHT MARK, LINE SEPARATOR
 (b* ((trees (lexemize-rust (unicode::version-v16.0.0) (list #x200e #x2028))))
   (and (not (reserrp trees))
        (equal (len trees) 1))))

; Identifiers and keywords (all identifier-or-keyword lexemes here).

(test-lex "foo" 1)
(test-lex "foo bar" 3)
(test-lex "_a" 1)
(test-lex "_" 1) ; punctuation, not identifier
(test-lex "_ _a" 3)
(test-lex "fn" 1)
(test-lex "r#fn" 1)
(test-lex "r#union" 1)
(test-lex "r" 1)
(test-lex "rx" 1)

; Reserved prefixes [SC8].

(test-lex-fail "foo#bar")
(test-lex-fail "r#1") ; r would be an identifier followed by #
(test-lex-fail "r#_") ; likewise: a lone underscore is not an identifier
(test-lex "r#_a" 1) ; but _a is one
(test-lex "r #foo" 4) ; but with whitespace: r, ws, #, foo

; Comments, including the ////-related classification quirks.

(test-lex "// c" 1)
(test-lex "//" 1)
(test-lex "///" 1) ; outer line doc, empty content
(test-lex "///doc" 1)
(test-lex "//!doc" 1)
(test-lex "////plain" 1)
(test-lex "// c
x" 3) ; comment, whitespace (line feed), identifier
(test-lex "/**/" 1)
(test-lex "/* a */" 1)
(test-lex "/* a /* nested */ b */" 1)
(test-lex "/* a /* nested */ b */ c */" 6) ; comment, ws, c, ws, *, /
(test-lex-fail "/*")
(test-lex-fail "/* /* */")

; A "/*" inside a block comment opens a nested comment
; even when a "/" follows its "*": that "*/" does not close anything.

(test-lex-fail "/*/")
(test-lex-fail "/*/*/")
(test-lex-fail "/* xyz /*/")
(test-lex-fail "/* xyz /*/ */")
(test-lex-fail "/*/**/")
(test-lex "/*/ */" 1)
(test-lex "/**/*/" 3) ; comment, *, /

; The same holds in block doc comments.

(test-lex-fail "/*!/*/")
(test-lex-fail "/** /*/")
(test-lex-fail "/*! /*/ */")
(test-lex "/*! a /* b */ c */" 1)
(test-lex "/** a /* b */ c */" 1)

; Block doc comments: "/*!" begins an inner one, and "/**" an outer one
; unless a "*" or a "/" follows it.  Each is one lexeme, like a plain
; block comment; the tokenizer tests check which kind each one is.

(test-lex "/** doc */" 1)
(test-lex "/**a*/" 1)
(test-lex "/*! doc */" 1)
(test-lex "/*!*/" 1)
(test-lex "/***/" 1)
(test-lex "/****/" 1)
(test-lex "/*** not doc */" 1)
(test-lex "/***/ */" 4) ; comment, space, *, /
(test-lex "/**/ */" 4) ; comment, space, *, /
(test-lex "/** a */ b /*! c */" 5) ; doc, space, b, space, doc
(test-lex-fail "/**")
(test-lex-fail "/*!")
(test-lex-fail "/** a")
(test-lex-fail "/*! a /* b */")

; A doc comment, line or block, must not contain a carriage return [SC3];
; a plain comment may.  (A carriage return before a line feed
; does not reach the lexer.)

(defmacro test-lex-nats-in (ver nats n)
  `(assert-event
    (b* ((trees (lexemize-rust ,ver ,nats)))
      (and (not (reserrp trees))
           (equal (len trees) ,n)))))

(defmacro test-lex-nats (nats n)
  `(progn (test-lex-nats-in (unicode::version-v16.0.0) ,nats ,n)
          (test-lex-nats-in (unicode::version-v17.0.0) ,nats ,n)))

(defmacro test-lex-nats-fail-in (ver nats)
  `(assert-event (reserrp (lexemize-rust ,ver ,nats))))

(defmacro test-lex-nats-fail (nats)
  `(progn (test-lex-nats-fail-in (unicode::version-v16.0.0) ,nats)
          (test-lex-nats-fail-in (unicode::version-v17.0.0) ,nats)))

(test-lex-nats-fail (list #x2f #x2f #x2f #x61 #xd #x62)) ; ///a CR b
(test-lex-nats-fail (list #x2f #x2f #x21 #x61 #xd #x62)) ; //!a CR b
(test-lex-nats-fail (list #x2f #x2a #x2a #x20 #xd #x2a #x2f)) ; /** CR*/
(test-lex-nats-fail (list #x2f #x2a #x21 #xd #x2a #x2f)) ; /*! CR*/
(test-lex-nats-fail ; /** /* CR */ */, a nested comment in a doc comment
 (list #x2f #x2a #x2a #x20 #x2f #x2a #xd #x2a #x2f #x2a #x2f))
(test-lex-nats (list #x2f #x2f #x61 #xd #x62) 1) ; //a CR b
(test-lex-nats (list #x2f #x2f #x2f #x2f #xd) 1) ; //// CR
(test-lex-nats (list #x2f #x2a #xd #x2a #x2f) 1) ; /* CR*/
(test-lex-nats (list #x2f #x2a #x2a #x2a #xd #x2a #x2f) 1) ; /*** CR*/
(test-lex-nats (list #x2f #x2f #x2f #x61 #xa #xd #x62) 3) ; ///a LF CR b

; Non-ASCII characters in identifiers [SC4]:
; a character with the Unicode property XID_Start starts an identifier,
; and a character with the property XID_Continue continues one.

(test-lex-nats (list #xe9) 1) ; e with acute accent
(test-lex-nats (list #x61 #xe9 #x62) 1) ; the same between two letters
(test-lex-nats (list #x3b1 #x3b2) 1) ; Greek letters alpha and beta
(test-lex-nats (list #x4e2d #x6587) 1) ; two Chinese characters
(test-lex-nats (list #x1d49c) 1) ; a letter outside the first plane
(test-lex-nats (list #x61 #x301) 1) ; a combining mark continues an identifier
(test-lex-nats-fail (list #x301)) ; and does not start one
(test-lex-nats (list #x61 #x200d #x62) 1) ; so does the zero width joiner
(test-lex-nats-fail (list #x200d))
(test-lex-nats (list #x5f #xe9) 1) ; after an underscore
(test-lex-nats (list #x72 #x23 #xe9) 1) ; in a raw identifier
(test-lex-nats (list #x27 #xe9) 1) ; in a lifetime
(test-lex-nats (list #x31 #xe9) 1) ; in the suffix of an integer literal
(test-lex-nats (list #x30 #x78 #x31 #xe9) 1) ; of a hexadecimal literal
(test-lex-nats (list #x31 #x2e #x30 #xe9) 1) ; of a float literal
(test-lex-nats (list #x31 #x65 #x35 #xe9) 1) ; of one with an exponent
(test-lex-nats (list #x22 #x22 #xe9) 1) ; of a string literal
(test-lex-nats (list #x31 #x2e #xe9) 3) ; number, period, identifier [SC14]
(test-lex-nats (list #x61 #x2028 #x62) 3) ; whitespace ends an identifier
(test-lex-nats-fail (list #x1f600)) ; a character that no token has
(test-lex-nats-fail (list #x61 #x1f600)) ; also after an identifier
(test-lex-nats-fail (list #xe9 #x23)) ; a reserved prefix [SC8]
; U+088F, a letter that Unicode 17.0.0 added,
; is not a character of identifiers in Unicode 16.0.0 (rustc 1.87.0),
; and is one in Unicode 17.0.0 (rustc 1.100.0).

(test-lex-nats-fail-in (unicode::version-v16.0.0) (list #x88f))
(test-lex-nats-in (unicode::version-v17.0.0) (list #x88f) 1)
(test-lex-nats-fail-in (unicode::version-v16.0.0) (list #x61 #x88f))
(test-lex-nats-in (unicode::version-v17.0.0) (list #x61 #x88f) 1)
(test-lex-nats-fail-in (unicode::version-v16.0.0) (list #x27 #x88f))
(test-lex-nats-in (unicode::version-v17.0.0) (list #x27 #x88f) 1)

; A number literal with a radix prefix, followed by a character
; that can continue an identifier and cannot start a suffix,
; is a reserved form [SC7]:
; the longest lexeme there is the decimal literal 0 with a suffix.

(assert-event ; 0x1 and a combining mark: the function for the literal fails
 (b* (((mv tree &) (lex-integer-literal (unicode::version-v16.0.0) (list #x30 #x78 #x31 #x301))))
   (reserrp tree)))
(assert-event ; so does 0b1 and a combining mark
 (b* (((mv tree &) (lex-integer-literal (unicode::version-v16.0.0) (list #x30 #x62 #x31 #x301))))
   (reserrp tree)))
(test-lex-nats-fail (list #x30 #x78 #x31 #x301))
(test-lex-nats (list #x30 #x78 #x31 #x67 #x301) 1) ; 0x1g and the mark
(test-lex-nats (list #x31 #x67 #x301) 1) ; 1g and the mark
(test-lex-nats-fail (list #x31 #x301)) ; 1, then the mark starts no token
(assert-event ; but the function for the literal lexes the 1
 (b* (((mv tree rest) (lex-integer-literal (unicode::version-v16.0.0) (list #x31 #x301))))
   (and (not (reserrp tree))
        (equal rest (list #x301)))))

; Integer literals, including the [SC7] reserved forms.

(test-lex "0" 1)
(test-lex "123" 1)
(test-lex "123_456" 1)
(test-lex "1_" 1)
(test-lex "0b1_01" 1)
(test-lex "0b_1" 1)
(test-lex "0o77" 1)
(test-lex "0o_7" 1)
(test-lex "0xF_Fu32" 1)
(test-lex "1u8" 1)
(test-lex "1px" 1) ; any identifier-shaped suffix lexes
(test-lex "1_px" 1) ; an underscore after the digits belongs to the digits
(test-lex "0usize" 1)
(test-lex-fail "0b")
(test-lex-fail "0b_")
(test-lex-fail "0b12")
(test-lex-fail "0o8")
(test-lex-fail "0x")

; Float literals: a period, a fraction, an exponent, a suffix.

(test-lex "1.5" 1)
(test-lex "1." 1)
(test-lex "0." 1)
(test-lex "1e5" 1)
(test-lex "1E5" 1)
(test-lex "1e+5" 1)
(test-lex "1e-5" 1)
(test-lex "1.5e5" 1)
(test-lex "1_000.000_1" 1)
(test-lex "0_.5" 1)
(test-lex "1.5_" 1)
(test-lex "1e_1" 1) ; underscores before the first digit of the exponent
(test-lex "1e+_1_" 1)
(test-lex "1_e3" 1)
(test-lex "1.5f32" 1)
(test-lex "1.5_f32" 1)
(test-lex "1e5f64" 1)
(test-lex "1.5px" 1) ; any identifier-shaped suffix lexes
(test-lex "1e1e1" 1) ; after an exponent, a suffix may start with e
(test-lex "1f32" 1) ; an integer literal with suffix f32
(test-lex "0x1e5" 1) ; a hexadecimal integer literal
(test-lex "0x1.e" 3) ; 0x1, ., e

; A period after a number does not belong to it if
; a period, an underscore, or the start of an identifier follows [SC14].

(test-lex "1..2" 3)
(test-lex "1..=2" 3)
(test-lex "1...2" 3)
(test-lex "1.foo" 3)
(test-lex "1.e3" 3) ; 1, ., e3
(test-lex "1.E" 3)
(test-lex "1._" 3)
(test-lex "1._1" 3)
(test-lex "1.r#a" 3)
(test-lex "1.+2" 3) ; 1., +, 2
(test-lex "1.;" 2)
(test-lex "(1.)" 3)
(test-lex "1. e5" 3) ; 1., whitespace, e5
(test-lex "1.'a'" 2)
(test-lex "1.\"a\"" 2)
(test-lex "1.#" 2)

; A float literal ends where it can no longer continue.

(test-lex "1.1.1" 3) ; 1.1, ., 1
(test-lex "1.2.3.4" 3) ; 1.2, ., 3.4
(test-lex "1e1.1" 3) ; 1e1, ., 1
(test-lex "1.0..2.0" 3)
(test-lex "x.0.1" 3) ; x, ., 0.1 (rustc's parser splits the float literal)
(test-lex "1.0f32#" 2) ; a suffix is not a reserved prefix
(test-lex "1.0r#a" 3) ; 1.0 with suffix r, #, a
(test-lex "1.0r\"a\"" 2) ; 1.0 with suffix r, then a string literal

; An exponent without digits is a reserved form [SC7].

(test-lex-fail "1e")
(test-lex-fail "1E")
(test-lex-fail "0e")
(test-lex-fail "1e+")
(test-lex-fail "1e-")
(test-lex-fail "1e_")
(test-lex-fail "1e+_")
(test-lex-fail "1_e")
(test-lex-fail "2em")
(test-lex-fail "1else")
(test-lex-fail "1.0e")
(test-lex-fail "2.0em")
(test-lex-fail "1.0else")
(test-lex "1e1.e" 3) ; 1e1, ., e: this e does not follow a number

; So are a float literal with a radix prefix,
; and a literal with a radix prefix followed by a period of its own [SC7].
; (In a hexadecimal literal, e is a digit.)

(test-lex-fail "0b1e")
(test-lex-fail "0b1e5")
(test-lex-fail "0o7E1")
(test-lex-fail "0b1_e")
(test-lex-fail "0x1.5")
(test-lex-fail "0x1.")
(test-lex-fail "0b1.0")
(test-lex-fail "0o7.")
(test-lex-fail "0x1.8p1")
(test-lex "0x1p3" 1) ; 0x1 with suffix p3
(test-lex "0x1.." 2)
(test-lex "0o7._" 3)
(test-lex "0b1.a" 3)
(test-lex "0b1u8.0" 3) ; a period after a suffix is just a period
(test-lex "0x1u8." 2)

; Punctuation and maximal munch [SC1].

(test-lex "+" 1)
(test-lex "a+b" 3)
(test-lex "a += b" 5)
(test-lex ">>=" 1)
(test-lex ">> =" 3)
(test-lex "x >>= 1..=2" 7)
(test-lex "1..2" 3)
(test-lex "..." 1)
(test-lex ".. ." 3)
(test-lex "::" 1)
(test-lex ": :" 3)
(test-lex "->" 1)
(test-lex "<-" 1)
(test-lex "~" 1)
(test-lex "@" 1)
(test-lex "&&" 1)
(test-lex "& &" 3)
(test-lex "<<=" 1)

; Delimiters.

(test-lex "()" 2)
(test-lex "([{}])" 6)

; A small program.

(test-lex "fn main() {}" 8)
(test-lex "fn add(x: u32, y: u32) -> u32 { x + y }" 29)

; Character, byte, string, byte-string, and C-string literals,
; and their raw forms.

(test-lex "\"hello\"" 1)
(test-lex "'a'" 1)
(test-lex "b'x'" 1)
(test-lex "b\"x\"" 1)
(test-lex "c\"x\"" 1)
(test-lex "r\"x\"" 1)
(test-lex "br\"x\"" 1)
(test-lex "cr\"x\"" 1)
(test-lex "\"x\" \"y\"" 3)
(test-lex "println!(\"{}\", x);" 9)

; Suffixes on any literal.

(test-lex "\"a\"b" 1)
(test-lex "'a'_x" 1)
(test-lex "r#\"a\"#suffix" 1)

; A suffix is lexed greedily, before any reserved-prefix check:
; "a"foo"b" is a literal with suffix foo, then another literal
; (as rustc 1.87.0 lexes it).

(test-lex "\"a\"foo\"b\"" 2)
(test-lex "'a'b'c'" 2)
(test-lex "\"a\"r#b" 3) ; suffix r, then #, then b

; A lone underscore after a character or string literal
; is rejected [SC11]; a longer suffix starting with an underscore
; is fine, and integer digits absorb underscores.

(test-lex-fail "'a'_")
(test-lex-fail "b'a'_")
(test-lex-fail "\"Foo\"_")
(test-lex-fail "b\"x\"_")
(test-lex-fail "c\"x\"_")
(test-lex-fail "r\"x\"_")
(test-lex-fail "br#\"x\"#_")
(test-lex-fail "cr\"x\"_")
(test-lex "\"Foo\"__" 1)
(test-lex "\"Foo\" _" 3)
(test-lex "1_" 1)

; Escapes.

(test-lex "\"\\n\\r\\t\\\\\\0\\'\\\"\"" 1)
(test-lex "'\\x7F'" 1)
(test-lex-fail "'\\x80'") ; ASCII escapes go up to \x7F
(test-lex "b'\\x80'" 1) ; byte escapes take any byte
(test-lex "'\\u{10FFFF}'" 1)
(test-lex "'\\u{1_F6_00}'" 1)
(test-lex-fail "'\\u{D800}'") ; surrogate [SC9]
(test-lex-fail "'\\u{110000}'") ; beyond the Unicode range [SC9]
(test-lex-fail "'\\u{1234567}'") ; more than six digits
(test-lex-fail "\"\\q\"") ; unknown escape
(test-lex-fail "b'\\u{41}'") ; no unicode escapes in byte literals
(test-lex-fail "c\"\\0\"") ; no NUL in C strings
(test-lex-fail "c\"\\x00\"")
(test-lex-fail "c\"\\u{0}\"") ; [SC9]

; A string continuation (backslash before a line feed) and a multi-line
; string.

(test-lex "\"line\\
  more\"" 1)
(test-lex "\"two
lines\"" 1)

; A bare carriage return is not allowed in a string literal,
; except in the whitespace that a string continuation extends over
; (as rustc 1.87.0 lexes it).

(test-lex-fail (acl2::implode (list #\" (code-char 13) #\")))
(test-lex (acl2::implode (list #\" #\\ (code-char 10) (code-char 13)
                               #\x #\"))
          1)
(test-lex (acl2::implode (list #\b #\" #\\ (code-char 10) #\Space
                               (code-char 13) (code-char 10) (code-char 9)
                               #\x #\"))
          1)
(test-lex (acl2::implode (list #\c #\" #\\ (code-char 10) (code-char 13)
                               #\"))
          1)
(test-lex-fail (acl2::implode (list #\" #\\ (code-char 10) #\x
                                    (code-char 13) #\"))) ; after the run

; Raw strings end at the first double quote followed by as many "#" as
; opened them [SC10].

(test-lex "r#\"a\"b\"#" 1)
(test-lex "r##\"a\"#b\"##" 1)
(test-lex "r\"a\\nb\"" 1) ; no escapes in raw strings
(test-lex-fail "r#\"x\"") ; missing closing "#"
(test-lex-fail (acl2::implode (append (list #\r)
                                      (acl2::repeat 256 #\#)
                                      (list #\" #\")
                                      (acl2::repeat 256 #\#))))

; Malformed literals.

(test-lex-fail "\"unterminated")
(test-lex-fail "'ab'")
(test-lex-fail "''")

; Reserved prefixes [SC8], including a lone underscore.

(test-lex-fail "foo\"x\"")
(test-lex-fail "foo'x'")
(test-lex-fail "b#x")
(test-lex-fail "_#")
(test-lex-fail "_\"x\"")

; An identifier that starts with an underscore is a reserved prefix too,
; not a lone underscore followed by other tokens.

(test-lex-fail "_1#")
(test-lex-fail "_r#a") ; not _ followed by the raw identifier r#a
(test-lex-fail "_b\"x\"") ; not _ followed by a byte string
(test-lex "_1 #" 3)
(test-lex "_ #" 3)

; Lifetimes and labels, including raw lifetimes and keyword names
; (as rustc 1.87.0 lexes them).

(test-lex "'a" 1)
(test-lex "'_" 1)
(test-lex "'static" 1)
(test-lex "'fn" 1)
(test-lex "'_a" 1)
(test-lex "'__" 1)
(test-lex "'r" 1)
(test-lex "'r#a" 1)
(test-lex "'r#fn" 1)
(test-lex "'r#_a" 1)
(test-lex "'r#crate" 1) ; [SC5] is checked by the tokenizer
(test-lex "&'a str" 4)
(test-lex "'a: loop {}" 7)
(test-lex "'a #" 3)
(test-lex "'r#a#" 2) ; raw lifetimes are not reserved prefixes

; Where a character literal lexes, it is the longer lexeme.

(test-lex "'a'" 1)
(test-lex "'_'" 1)
(test-lex "'a'b'c'" 2) ; 'a' with suffix b, then 'c'

; A lifetime followed by a single quote is rejected [SC12].

(test-lex-fail "'ab'")
(test-lex-fail "'ab' '") ; not 'a followed by b' '
(test-lex-fail "'_a'")
(test-lex-fail "'r#a'")

; A lifetime other than a raw one followed by "#" is a reserved
; lifetime prefix [SC8], including 'r when no raw lifetime follows.

(test-lex-fail "'a#")
(test-lex-fail "'_#")
(test-lex-fail "'r#")
(test-lex-fail "'r#1")
(test-lex-fail "'r#_")

; No lifetime starts with a digit.

(test-lex-fail "'1")
(test-lex-fail "'1a")
