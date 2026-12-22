; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../token-tree-printer")

; Tests of the printer of tokens and token trees:
; the plain print of the tokens of a text;
; which texts are prints of which tokens;
; the tokens that are not printable, in one edition or in both;
; and token trees.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Abbreviations for the tests.

; The version of Rust of the tests:
; the lexer and the tokenizer do not depend on it.

(defconst *version* (rust::version-1.100.0))

; The code points of a string that holds UTF-8, and back.

(defun code-points (string)
  (b* ((text (utf-8-string-to-code-points string)))
    (if (reserrp text) nil text)))

(defun utf-8-string (text)
  (b* ((string (code-points-to-utf-8-string text)))
    (if (reserrp string) :not-scalar-values string)))

; The tokens of a string, without their spans, or :no-tokens.

(defun tokens-of (string edition)
  (b* ((tokens (text-tokens (code-points string) edition *version*)))
    (if (reserrp tokens)
        :no-tokens
      (token+span-list->token-list tokens))))

; The print of the tokens of a string, as a string;
; :no-tokens if the string does not tokenize,
; and :error if its tokens do not print.

(defun plain (string edition)
  (b* ((tokens (tokens-of string edition))
       ((when (equal tokens :no-tokens)) :no-tokens)
       (text (print-tokens tokens edition *version*)))
    (if (reserrp text) :error (utf-8-string text))))

(defmacro test-plain-2021 (string result)
  `(assert-event (equal (plain ,string (rust::edition-2021)) ,result)))

(defmacro test-plain-2024 (string result)
  `(assert-event (equal (plain ,string (rust::edition-2024)) ,result)))

(defmacro test-plain (string result)
  `(progn (test-plain-2021 ,string ,result)
          (test-plain-2024 ,string ,result)))

; The print of a list of tokens, as a string; or the info of the error.

(defun printed (tokens edition)
  (b* ((text (print-tokens tokens edition *version*)))
    (if (reserrp text)
        (cadr (car (fty::reserr->info text)))
      (utf-8-string text))))

(defmacro test-printed-2021 (tokens result)
  `(assert-event (equal (printed ,tokens (rust::edition-2021)) ,result)))

(defmacro test-printed-2024 (tokens result)
  `(assert-event (equal (printed ,tokens (rust::edition-2024)) ,result)))

(defmacro test-printed (tokens result)
  `(progn (test-printed-2021 ,tokens ,result)
          (test-printed-2024 ,tokens ,result)))

(defmacro test-unprintable (token)
  `(test-printed (list ,token) (list :unprintable-token ,token)))

; An identifier token whose name is its spelling.

(defmacro ident (name)
  `(token-ident ,name nil ,name))

; A string literal token, not raw, without a suffix.

(defmacro str (text)
  `(token-lit (lit-str (make-str-lit :kind (str-kind-plain)
                                     :raw nil
                                     :text ,text
                                     :suffix ""))))

; Whether a string is a print of a list of tokens.

(defmacro test-print-of (string tokens)
  `(assert-event (and (print-of-tokens-p (code-points ,string)
                                         ,tokens
                                         (rust::edition-2021)
                                         *version*)
                      (print-of-tokens-p (code-points ,string)
                                         ,tokens
                                         (rust::edition-2024)
                                         *version*))))

(defmacro test-not-print-of (string tokens)
  `(assert-event (and (not (print-of-tokens-p (code-points ,string)
                                              ,tokens
                                              (rust::edition-2021)
                                              *version*))
                      (not (print-of-tokens-p (code-points ,string)
                                              ,tokens
                                              (rust::edition-2024)
                                              *version*)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The plain print: a space between two tokens, and nothing at the ends.

(test-plain "" "")
(test-plain "x" "x")
(test-plain "fn main(){}" "fn main ( ) { }")
(test-plain "  fn   main ( )
{ }
" "fn main ( ) { }")
(test-plain "let x:u8=1+2;" "let x : u8 = 1 + 2 ;")
(test-plain "a::b::<C>::d" "a :: b :: < C > :: d")

; Comments are not tokens, and neither is a shebang.

(test-plain "a /* b */ c // d
e" "a c e")
(test-plain "#!/usr/bin/env run
fn main() {}" "fn main ( ) { }")

; An inner attribute at the start is tokens, and it is not printed as a shebang.

(test-plain "#![no_std]" "# ! [ no_std ]")

; The tokens that the lexer makes are printed as they are:
; two tokens stay two, and one stays one.

(test-plain "a>>b" "a >> b")
(test-plain "a> >b" "a > > b")
(test-plain "Vec<Vec<u8>>" "Vec < Vec < u8 >>")
(test-plain "a&&b" "a && b")
(test-plain "a& &b" "a & & b")
(test-plain "a..=b" "a ..= b")
(test-plain "a.. =b" "a .. = b")
(test-plain "a<-b" "a <- b")
(test-plain "a< -b" "a < - b")
(test-plain "|| x" "|| x")
(test-plain "| | x" "| | x")

; Literals.

(test-plain "1+0x7f_u8+0b1+0o7" "1 + 0x7f_u8 + 0b1 + 0o7")
(test-plain "1.0+2.5e-3f64+1." "1.0 + 2.5e-3f64 + 1.")
(test-plain "x.0.1" "x . 0.1")
(test-plain "1.e3" "1 . e3")
(test-plain "'a' b'a' '\\n' '\\u{1F600}'" "'a' b'a' '\\n' '\\u{1F600}'")
(test-plain "\"a b\"\"c\"" "\"a b\" \"c\"")
(test-plain "b\"a\" c\"a\" r\"a\" br#\"a\"b\"# cr##\"a\"##"
            "b\"a\" c\"a\" r\"a\" br#\"a\"b\"# cr##\"a\"##")
(test-plain "\"a
b\"" "\"a
b\"")
(test-plain "1u8 1.0f32 \"a\"suffix" "1u8 1.0f32 \"a\"suffix")

; Lifetimes and labels; a lifetime is not read with what follows it.

(test-plain "'a:loop{}" "'a : loop { }")
(test-plain "&'a T" "& 'a T")
(test-plain "'a 'b" "'a 'b")
(test-plain "'r#fn" "'r#fn")
(test-plain "'_" "'_")

; Identifiers: raw ones, and ones outside ASCII, whose spelling is kept.

(defconst *e-acute* ; U+00E9, in UTF-8
  (acl2::implode (list (code-char #xc3) (code-char #xa9))))

(defconst *e-combining-acute* ; "e" and U+0301, in UTF-8
  (acl2::implode (list #\e (code-char #xcc) (code-char #x81))))

(test-plain "r#fn r#x" "r#fn r#x")
(test-plain (str::cat "caf" *e-acute*) (str::cat "caf" *e-acute*))
(test-plain (str::cat "caf" *e-combining-acute*)
            (str::cat "caf" *e-combining-acute*))
(assert-event (equal (tokens-of *e-combining-acute* (rust::edition-2021))
                     (list (token-ident *e-acute* nil *e-combining-acute*))))

; A string literal with text outside ASCII.

(test-plain (str::cat "\"" *e-acute* "\"x") (str::cat "\"" *e-acute* "\"x"))

; A line feed follows a line doc comment, and not a block doc comment.

(test-plain "/// a
fn f() {}" "/// a
fn f ( ) { }")
(test-plain "//! a
//! b
fn f() {}" "//! a
//! b
fn f ( ) { }")
(test-plain "/// a" "/// a")
(test-plain "/** a */ fn f() {}" "/** a */ fn f ( ) { }")
(test-plain "/** a
    b */fn f() {}" "/** a
    b */ fn f ( ) { }")
(test-plain "/*! a */" "/*! a */")

; Comments with more slashes or stars are not doc comments.

(test-plain "//// a
x /*** b */ y /**/ z" "x y z")

; The edition: gen is a keyword in the edition 2024.

(test-plain "gen" "gen")
(assert-event (equal (tokens-of "gen" (rust::edition-2021))
                     (list (ident "gen"))))
(assert-event (equal (tokens-of "gen" (rust::edition-2024))
                     (list (token-keyword "gen"))))

; In the edition 2024, # is not followed immediately by a string literal;
; the plain print has a space there.

(test-plain-2021 "#\"a\"" "# \"a\"")
(test-plain-2024 "#\"a\"" :no-tokens)
(test-plain "# \"a\"" "# \"a\"")

; Texts that do not tokenize.

(test-plain "\"a" :no-tokens)
(test-plain "/* a" :no-tokens)
(test-plain "r#crate" :no-tokens)

; The plain print of a plain print is itself.

(defmacro test-plain-again (string)
  `(assert-event
    (and (equal (plain (plain ,string (rust::edition-2021))
                       (rust::edition-2021))
                (plain ,string (rust::edition-2021)))
         (equal (plain (plain ,string (rust::edition-2024))
                       (rust::edition-2024))
                (plain ,string (rust::edition-2024))))))

(test-plain-again "fn f<'a>(x:&'a Vec<Vec<u8>>)->u8{x[0][0]>>1}")
(test-plain-again "/// a
#[derive(Debug)] struct S<T>(T,T);")
(test-plain-again "m!{a=>b,$x:expr;'a'..='z'|\"s\"}")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Which texts are prints of which tokens.
; The whitespace and the comments of a text are free;
; its tokens are not.

(test-print-of "a b" (list (ident "a") (ident "b")))
(test-print-of "a/**/b" (list (ident "a") (ident "b")))
(test-print-of "
 a // c
 b
" (list (ident "a") (ident "b")))
(test-not-print-of "ab" (list (ident "a") (ident "b")))
(test-not-print-of "a" (list (ident "a") (ident "b")))
(test-not-print-of "a b c" (list (ident "a") (ident "b")))
(test-print-of "" nil)
(test-print-of " " nil)
(test-not-print-of "a" nil)

(test-print-of "a>>b" (list (ident "a") (token-punct ">>") (ident "b")))
(test-not-print-of "a> >b" (list (ident "a") (token-punct ">>") (ident "b")))
(test-print-of "a> >b"
               (list (ident "a") (token-punct ">") (token-punct ">")
                     (ident "b")))
(test-not-print-of "a>>b"
                   (list (ident "a") (token-punct ">") (token-punct ">")
                         (ident "b")))

; A text that does not tokenize is a print of nothing.

(test-not-print-of "\"a" nil)
(test-not-print-of "\"a" (list (str "a")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of tokens that are printed.

(test-printed nil "")
(test-printed (list (token-keyword "fn") (ident "f")
                    (token-open-delim (delim-paren))
                    (token-close-delim (delim-paren)))
              "fn f ( )")
(test-printed (list (token-punct ">") (token-punct ">")) "> >")
(test-printed (list (token-punct ">>")) ">>")
(test-printed (list (token-punct "#") (str "a")) "# \"a\"")
(test-printed (list (ident "b") (token-lit (lit-char (make-char-lit
                                                      :byte nil
                                                      :text "a"
                                                      :suffix ""))))
              "b 'a'")
(test-printed (list (token-doc-comment (doc-style-outer) nil " a")
                    (token-keyword "fn"))
              "/// a
fn")
(test-printed (list (token-doc-comment (doc-style-inner) t " a ")
                    (token-keyword "fn"))
              "/*! a */ fn")
(test-printed (list (token-lifetime "fn" nil "fn")) "'fn")
(test-printed (list (token-ident "fn" t "fn")) "r#fn")

; A list of tokens need not have balanced delimiters.

(test-printed (list (token-close-delim (delim-brace))
                    (token-open-delim (delim-bracket)))
              "} [")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens that are not printable: values of the fixtype of tokens
; that are the token of no text.

; An identifier named as a keyword, or with no name.

(test-unprintable (ident "fn"))
(test-unprintable (ident ""))
(test-unprintable (ident "a b"))
(test-unprintable (ident "1a"))

; An identifier whose name is not the NFC form of its spelling.

(test-unprintable (token-ident "a" nil "b"))
(test-unprintable (token-ident *e-combining-acute* nil *e-combining-acute*))
(test-printed (list (token-ident *e-acute* nil *e-combining-acute*))
              *e-combining-acute*)
(test-printed (list (token-ident *e-acute* nil *e-acute*)) *e-acute*)

; A token whose text is not valid UTF-8.

(test-unprintable (ident (acl2::implode (list (code-char #xff)))))

; A raw identifier that cannot be raw.

(test-unprintable (token-ident "crate" t "crate"))
(test-unprintable (token-ident "self" t "self"))

; A keyword token that is not a keyword.

(test-unprintable (token-keyword "foo"))

; Punctuation that is not punctuation, or that is two tokens.

(test-unprintable (token-punct "abc"))
(test-unprintable (token-punct ""))
(test-unprintable (token-punct ">>>"))
(test-unprintable (token-punct "("))

; Doc comments that are read otherwise.

(test-unprintable (token-doc-comment (doc-style-outer) nil "a
b"))
(test-unprintable (token-doc-comment (doc-style-outer) nil "/ a"))
(test-unprintable (token-doc-comment (doc-style-outer) t "*"))
(test-unprintable (token-doc-comment (doc-style-outer) t "* a "))
(test-unprintable (token-doc-comment (doc-style-outer) t " a */ b "))
(test-unprintable (token-doc-comment (doc-style-inner) t " /* a "))

; Literals whose text is not that of one literal.

(test-unprintable (str "a\"b"))
(test-unprintable (token-lit (lit-int (make-int-lit :radix (radix-dec)
                                                    :digits "1 2"
                                                    :suffix ""))))
(test-unprintable (token-lit (lit-int (make-int-lit :radix (radix-dec)
                                                    :digits ""
                                                    :suffix ""))))
(test-unprintable (token-lit (lit-char (make-char-lit :byte nil
                                                      :text "ab"
                                                      :suffix ""))))

; The error holds the first token that is not printable.

(test-printed (list (ident "a") (token-punct "abc") (ident "fn"))
              (list :unprintable-token (token-punct "abc")))

; Printable in one edition only.

(test-printed-2021 (list (ident "gen")) "gen")
(test-printed-2024 (list (ident "gen"))
                   (list :unprintable-token (ident "gen")))
(test-printed-2021 (list (token-keyword "gen"))
                   (list :unprintable-token (token-keyword "gen")))
(test-printed-2024 (list (token-keyword "gen")) "gen")
(test-printed (list (token-ident "gen" t "gen")) "r#gen")

(assert-event (token-printable-p (ident "gen") (rust::edition-2021) *version*))
(assert-event
 (not (token-printable-p (ident "gen") (rust::edition-2024) *version*)))
(assert-event (token-list-printable-p (list (ident "a") (token-punct ">>"))
                                      (rust::edition-2024)
                                      *version*))
(assert-event (not (token-list-printable-p (list (ident "a") (ident "fn"))
                                           (rust::edition-2024)
                                           *version*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Token trees.

; The token trees of a string, or :no-trees.

(defun trees-of (string edition)
  (b* ((tokens (text-tokens (code-points string) edition *version*))
       ((when (reserrp tokens)) :no-trees)
       (trees (build-token-trees tokens)))
    (if (reserrp trees) :no-trees trees)))

; The print of the token trees of a string, as a string.

(defun plain-trees (string edition)
  (b* ((trees (trees-of string edition))
       ((when (equal trees :no-trees)) :no-trees)
       (text (print-token-trees trees edition *version*)))
    (if (reserrp text) :error (utf-8-string text))))

(defmacro test-plain-trees (string result)
  `(assert-event
    (and (equal (plain-trees ,string (rust::edition-2021)) ,result)
         (equal (plain-trees ,string (rust::edition-2024)) ,result))))

(test-plain-trees "" "")
(test-plain-trees "f(a,[b;2]){c}" "f ( a , [ b ; 2 ] ) { c }")
(test-plain-trees "m!{(a)(b)}" "m ! { ( a ) ( b ) }")
(test-plain-trees "f(a" :no-trees)
(test-plain-trees "f(a]" :no-trees)

; A text is a print of its own token trees, whatever its layout,
; and so is the plain print of them.

(defmacro test-print-of-own-trees (string)
  `(assert-event
    (b* ((edition (rust::edition-2021))
         (trees (trees-of ,string edition)))
      (and (print-of-token-trees-p (code-points ,string)
                                   trees
                                   edition
                                   *version*)
           (print-of-token-trees-p (token-tree-list-plain-print trees)
                                   trees
                                   edition
                                   *version*)))))

(test-print-of-own-trees "fn f( x : u8 ) /* c */ { x>>1 }")
(test-print-of-own-trees "m!{(a)(b)}")
(test-print-of-own-trees "")

; A text with other tokens, or grouped otherwise, is not.

(assert-event
 (b* ((edition (rust::edition-2021)))
   (and (not (print-of-token-trees-p (code-points "f(b)")
                                     (trees-of "f(a)" edition)
                                     edition
                                     *version*))
        (not (print-of-token-trees-p (code-points "f[a]")
                                     (trees-of "f(a)" edition)
                                     edition
                                     *version*))
        (not (print-of-token-trees-p (code-points "f(a)(b)")
                                     (trees-of "f((a)(b))" edition)
                                     edition
                                     *version*)))))

; Token trees with a delimiter at a leaf are not well-formed,
; and are not printed.

(assert-event
 (b* ((trees (list (token-tree-leaf
                    (make-token+span :token (token-open-delim (delim-paren))
                                     :span (irr-span)))))
      (text (print-token-trees trees (rust::edition-2021) *version*)))
   (and (reserrp text)
        (not (print-of-token-trees-p (code-points "(")
                                     trees
                                     (rust::edition-2021)
                                     *version*)))))
