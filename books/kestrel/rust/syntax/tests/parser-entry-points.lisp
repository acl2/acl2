; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../parser-entry-points")

(include-book "std/testing/assert-bang-stobj" :dir :system)

; (depends-on "../../samples/aes_fixslice_encrypt.rs")

; Tests of the entry points of the parser:
; texts that parse, in one edition or in both;
; the error of each step, as it is shown, with its line and column;
; the lifetimes and labels whose names are reserved in an edition;
; the constructs that a version, in an edition, does not allow;
; and files.
; What is accepted and rejected here is what rustc 1.87.0 and 1.100.0 do
; with the same text in an item with the attribute #[cfg(any())],
; in both versions unless a test names one.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The result of parsing a string in an edition and a version:
; :ok, or the error as it is shown.

(defun parse-result (string edition version)
  (b* ((parsed (parse-utf-8-string string edition version "test.rs")))
    (if (reserrp parsed)
        (error-to-string parsed)
      :ok)))

(defmacro test-in (version edition string result)
  `(assert-event (equal (parse-result ,string ,edition ,version) ,result)))

(defmacro test-2021 (string result)
  `(progn (test-in (rust::version-1.87.0) (rust::edition-2021) ,string ,result)
          (test-in (rust::version-1.100.0) (rust::edition-2021)
                   ,string ,result)))

(defmacro test-2024 (string result)
  `(progn (test-in (rust::version-1.87.0) (rust::edition-2024) ,string ,result)
          (test-in (rust::version-1.100.0) (rust::edition-2024)
                   ,string ,result)))

(defmacro test-both (string result)
  `(progn (test-2021 ,string ,result)
          (test-2024 ,string ,result)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Texts that parse.

(test-both "fn main() {}" :ok)
(test-both "" :ok)
(test-both "// a comment
" :ok)
(test-both "#!/usr/bin/env run
fn main() {}
" :ok)

; A parsed source unit has the source unit,
; with its label, its edition, and its version,
; and the crate that the parser returns from its token trees.

(assert-event
 (b* ((parsed (parse-utf-8-string "struct S; fn f() {}"
                                  (rust::edition-2024)
                                  (rust::version-1.87.0)
                                  "test.rs"))
      ((when (reserrp parsed)) nil)
      ((parsed-unit parsed))
      (trees (source-unit-token-trees parsed.unit)))
   (and (equal (source-unit->label parsed.unit) "test.rs")
        (equal (source-unit->edition parsed.unit) (rust::edition-2024))
        (equal (source-unit->version parsed.unit) (rust::version-1.87.0))
        (source-unit-wfp parsed.unit)
        (not (reserrp trees))
        (equal parsed.crate (parse-crate trees))
        (equal (parse-source-unit parsed.unit) parsed.crate)
        (equal (len (crate->items parsed.crate)) 2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Errors of the input format, the lexer, and the tokenizer.

; Bytes that are not valid UTF-8: an error without a place.

(assert-event
 (b* ((parsed (parse-bytes '(#x66 #x6e #xff)
                           (rust::edition-2021)
                           (rust::version-1.100.0)
                           "test.rs")))
   (and (reserrp parsed)
        (equal (error-to-string parsed)
               "test.rs: text that is not valid UTF-8")
        (b* ((error (error->syntax-error parsed)))
          (and error
               (not (syntax-error->span error))
               (not (syntax-error->position error)))))))

; A text that does not lex: a string literal without its end,
; and a block comment without its end.

(test-both "fn f() { \"abc }" "test.rs:1:10: no token starts here")
(test-both "fn f() {}
/* a comment" "test.rs:2:1: no token starts here")

; A raw identifier and a raw lifetime whose names cannot be raw [SC5].

(test-both "fn f() { r#crate }"
           "test.rs:1:10: raw identifier or raw lifetime whose name cannot be raw")
(test-both "fn f<'r#self>() {}"
           "test.rs:1:6: raw identifier or raw lifetime whose name cannot be raw")

; A reserved guard, in the edition 2024 [SC15];
; in the edition 2021 the tokens are an error of the parser.

(test-2021 "fn f() { #\"a\"# }" "test.rs:1:10: expected expression, found `#`")
(test-2024 "fn f() { #\"a\"# }"
           "test.rs:1:10: reserved token: # before # or \", in the edition 2024")
(test-2021 "fn f() { ## }" "test.rs:1:10: expected expression, found `#`")
(test-2024 "fn f() { ## }"
           "test.rs:1:10: reserved token: # before # or \", in the edition 2024")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Delimiters that do not match.

(test-both "fn f() { (" "test.rs:1:10: unclosed delimiter `(`")
(test-both "fn f() {} }" "test.rs:1:11: unexpected closing delimiter `}`")
(test-both "fn f() { ( }"
           "test.rs:1:12: mismatched closing delimiter `}` for `(`")
(test-both "fn f() { [1, 2) }"
           "test.rs:1:15: mismatched closing delimiter `)` for `[`")
(test-both "fn f() {
    let x = (1;
}" "test.rs:3:1: mismatched closing delimiter `}` for `(`")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Errors of the parser.

; At a token.

(test-both "fn f() { a b }" "test.rs:1:12: expected ;, found `b`")
(test-both "fn f() { let x = ; }"
           "test.rs:1:18: expected expression, found `;`")

; At the closing delimiter of a group whose contents end too early.

(test-both "fn f() { a + }" "test.rs:1:14: expected expression, found `}`")
(test-both "fn f(x: ) {}" "test.rs:1:9: expected type, found `)`")
(test-both "fn f() {
    f(a +)
}" "test.rs:2:10: expected expression, found `)`")

; At the end of the last token, when the file ends too early:
; the whitespace and the comments after it do not move the place.

(test-both "fn f()" "test.rs:1:7: expected block, found the end of the file")
(test-both "fn f() // a comment

" "test.rs:1:7: expected block, found the end of the file")
(test-both "struct" "test.rs:1:7: expected identifier, found the end of the file")

; A column counts code points, from 1:
; the string literal below has one code point of two bytes
; before the place of the error.

(assert-event
 (b* ((parsed (parse-bytes (append (acl2::string=>nats "fn f() { \"")
                                   '(#xc3 #xa9)
                                   (acl2::string=>nats "\" +; }"))
                           (rust::edition-2021)
                           (rust::version-1.100.0)
                           "test.rs")))
   (and (reserrp parsed)
        (equal (error-to-string parsed)
               "test.rs:1:15: expected expression, found `;`"))))

; A carriage return before a line feed is not in the text,
; and neither is a byte order mark: they do not move the place.

(assert-event
 (b* ((parsed (parse-bytes (append '(#xef #xbb #xbf)
                                   (acl2::string=>nats "fn f() {")
                                   '(#xd #xa)
                                   (acl2::string=>nats "a + }"))
                           (rust::edition-2021)
                           (rust::version-1.100.0)
                           "test.rs")))
   (and (reserrp parsed)
        (equal (error-to-string parsed)
               "test.rs:2:5: expected expression, found `}`"))))

; A syntax error has the span of the place and the position of its start,
; with the column from 0.

(assert-event
 (b* ((parsed (parse-utf-8-string "fn f() {
    f(a +)
}" (rust::edition-2021) (rust::version-1.100.0) "test.rs"))
      ((unless (reserrp parsed)) nil)
      (error (error->syntax-error parsed))
      ((unless error) nil)
      ((syntax-error error)))
   (and (equal error.label "test.rs")
        (equal error.message "expected expression, found `)`")
        (equal error.span (make-span :start 18 :end 19))
        (equal error.position (make-position :line 2 :column 9)))))

; A token of more than 40 code points is cut in the message.

(test-both
 "fn f() { a \"0123456789012345678901234567890123456789012345678901234\" }"
 "test.rs:1:12: expected ;, found `\"012345678901234567890123456789012345678...`")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lifetimes and labels whose names are reserved [SC31].

; A lifetime whose name is a keyword of both editions,
; and one whose name is a keyword of the edition 2024 only.

(test-both
 "type T = &'fn u8;"
 "test.rs:1:11: `'fn`: the name of a lifetime or of a label cannot be a keyword")
(test-both
 "type T = &'try u8;"
 "test.rs:1:11: `'try`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "type T = &'gen u8;" :ok)
(test-2024
 "type T = &'gen u8;"
 "test.rs:1:11: `'gen`: the name of a lifetime or of a label cannot be a keyword")

; The lifetimes 'static and '_, a raw lifetime, and a weak keyword.

(test-both "type T = &'static u8;" :ok)
(test-both "type T = &'_ u8;" :ok)
(test-both "type T = &'r#fn u8;" :ok)
(test-both "type T = &'r#gen u8;" :ok)
(test-both "type T = &'union u8;" :ok)

; Each place of a lifetime: a generic parameter and its bound,
; a bound of a type parameter, a where clause, a generic argument,
; a use bound, a self parameter, the parameters after for,
; and a trait object type.

(test-2021 "fn f<'gen>() {}" :ok)
(test-2024
 "fn f<'gen>() {}"
 "test.rs:1:6: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f<'a: 'gen>() {}" :ok)
(test-2024
 "fn f<'a: 'gen>() {}"
 "test.rs:1:10: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f<T: 'gen>() {}" :ok)
(test-2024
 "fn f<T: 'gen>() {}"
 "test.rs:1:9: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f() where 'gen: 'a {}" :ok)
(test-2024
 "fn f() where 'gen: 'a {}"
 "test.rs:1:14: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "type T = S<'gen>;" :ok)
(test-2024
 "type T = S<'gen>;"
 "test.rs:1:12: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f() -> impl Sized + use<'gen> {}" :ok)
(test-2024
 "fn f() -> impl Sized + use<'gen> {}"
 "test.rs:1:28: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "impl S { fn f(&'gen self) {} }" :ok)
(test-2024
 "impl S { fn f(&'gen self) {} }"
 "test.rs:1:16: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "type T = for<'gen> fn();" :ok)
(test-2024
 "type T = for<'gen> fn();"
 "test.rs:1:14: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "type T = dyn A + 'gen;" :ok)
(test-2024
 "type T = dyn A + 'gen;"
 "test.rs:1:18: `'gen`: the name of a lifetime or of a label cannot be a keyword")

; Each place of a label: a loop, a block, break, and continue.

(test-both
 "fn f() { 'fn: loop {} }"
 "test.rs:1:10: `'fn`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f() { 'gen: loop {} }" :ok)
(test-2024
 "fn f() { 'gen: loop {} }"
 "test.rs:1:10: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f() { 'gen: {} }" :ok)
(test-2024
 "fn f() { 'gen: {} }"
 "test.rs:1:10: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f() { 'a: loop { break 'gen; } }" :ok)
(test-2024
 "fn f() { 'a: loop { break 'gen; } }"
 "test.rs:1:27: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-2021 "fn f() { 'a: loop { continue 'gen; } }" :ok)
(test-2024
 "fn f() { 'a: loop { continue 'gen; } }"
 "test.rs:1:30: `'gen`: the name of a lifetime or of a label cannot be a keyword")
(test-both "fn f() { 'r#gen: loop { break 'r#gen; } }" :ok)
(test-both "fn f() { 'union: loop {} }" :ok)

; The labels 'static and '_ are errors of the parser, in both editions.

(test-both
 "fn f() { 'static: loop {} }"
 "test.rs:1:10: expected label other than 'static and '_, found `'static`")
(test-both
 "fn f() { loop { break '_; } }"
 "test.rs:1:23: expected label other than 'static and '_, found `'_`")

; The lifetime tokens in the token trees of a macro invocation,
; of an attribute, and of a macro_rules! definition are not checked.

(test-both "m!('fn 'static: '_ 'gen);" :ok)
(test-both "#[a('fn)] fn f() {}" :ok)
(test-both "macro_rules! m { ('fn) => { 'gen }; }" :ok)

; The error is at the first reserved name in the text.

(test-2021
 "fn f<'a, 'gen>(x: &'try u8) {}"
 "test.rs:1:20: `'try`: the name of a lifetime or of a label cannot be a keyword")
(test-2024
 "fn f<'a, 'gen>(x: &'try u8) {}"
 "test.rs:1:10: `'gen`: the name of a lifetime or of a label cannot be a keyword")

; The reserved lifetimes of a crate, in each edition.

(assert-event
 (b* ((unit (source-unit-from-bytes
             (acl2::string=>nats "fn f<'gen>(x: &'gen u8, y: &'fn u8) {}")
             (rust::edition-2021)
             (rust::version-1.100.0)
             "test.rs"))
      ((when (reserrp unit)) nil)
      (trees (source-unit-token-trees unit))
      ((when (reserrp trees)) nil)
      (crate (parse-crate trees))
      ((when (reserrp crate)) nil))
   (and (equal (len (crate-reserved-lifetimes crate (rust::edition-2021))) 1)
        (equal (len (crate-reserved-lifetimes crate (rust::edition-2024))) 3))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Constructs that a version, in an edition, does not allow
; (see the tests of version restrictions for each construct).

; A let chain of more than one condition,
; which rustc 1.100.0 allows in the edition 2024 only.

(test-in (rust::version-1.87.0) (rust::edition-2024)
         "fn f() { if let x = a && b {} }"
         "test.rs:1:13: a let chain of more than one condition is not allowed by rustc 1.87.0 in the edition 2024")
(test-in (rust::version-1.100.0) (rust::edition-2021)
         "fn f() { if let x = a && b {} }"
         "test.rs:1:13: a let chain of more than one condition is not allowed by rustc 1.100.0 in the edition 2021")
(test-in (rust::version-1.100.0) (rust::edition-2024)
         "fn f() { if let x = a && b {} }"
         :ok)
(test-both "fn f() { if let x = a {} }" :ok)

; A construct that rustc 1.100.0 does not allow, in both editions.

(test-in (rust::version-1.87.0) (rust::edition-2021) "unsafe impl S {}" :ok)
(test-in (rust::version-1.100.0) (rust::edition-2021)
         "unsafe impl S {}"
         "test.rs:1:1: unsafe or ! on an inherent implementation is not allowed by rustc 1.100.0 in the edition 2021")
(test-in (rust::version-1.100.0) (rust::edition-2024)
         "unsafe impl S {}"
         "test.rs:1:1: unsafe or ! on an inherent implementation is not allowed by rustc 1.100.0 in the edition 2024")

; A construct that rustc 1.87.0 does not allow:
; it reports a missing + after impl and a lifetime before a keyword.

(test-in (rust::version-1.87.0) (rust::edition-2021)
         "fn f() -> impl 'a where T: Copy {}"
         "test.rs:1:11: a keyword or _ after impl and a lifetime is not allowed by rustc 1.87.0 in the edition 2021")
(test-in (rust::version-1.100.0) (rust::edition-2021)
         "fn f() -> impl 'a where T: Copy {}"
         :ok)

; The error is at the first construct in the text:
; the parameter ... is after the typeof type.

(test-in (rust::version-1.87.0) (rust::edition-2021)
         "fn f(x: typeof(a), ...) {}"
         :ok)
(test-in (rust::version-1.100.0) (rust::edition-2021)
         "fn f(x: typeof(a), ...) {}"
         "test.rs:1:9: a typeof type is not allowed by rustc 1.100.0 in the edition 2021")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Files.

; The sample file parses in both editions and both versions
; (each test names one of each):
; its crate has 38 items, and its source unit has the lexemes of the file
; (see the tests of source units).

(assert!-stobj
 (b* (((mv parsed state)
       (parse-file "../../samples/aes_fixslice_encrypt.rs"
                   (rust::edition-2021)
                   (rust::version-1.100.0)
                   state))
      ((when (reserrp parsed)) (mv nil state))
      ((parsed-unit parsed)))
   (mv (and (equal (source-unit->label parsed.unit)
                   "../../samples/aes_fixslice_encrypt.rs")
            (equal (len (source-unit->lexemes parsed.unit)) 9116)
            (equal (len (crate->items parsed.crate)) 38)
            (not (crate-reserved-lifetimes parsed.crate (rust::edition-2021))))
       state))
 state)

(assert!-stobj
 (b* (((mv parsed state)
       (parse-file "../../samples/aes_fixslice_encrypt.rs"
                   (rust::edition-2024)
                   (rust::version-1.87.0)
                   state)))
   (mv (and (not (reserrp parsed))
            (equal (len (crate->items (parsed-unit->crate parsed))) 38))
       state))
 state)

; A file that does not exist: an error without a place.

(assert!-stobj
 (b* (((mv parsed state)
       (parse-file "no-such-file.rs"
                   (rust::edition-2021)
                   (rust::version-1.100.0)
                   state)))
   (mv (and (reserrp parsed)
            (equal (error-to-string parsed)
                   "no-such-file.rs: file that cannot be read"))
       state))
 state)
