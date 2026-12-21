; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../printer")

(include-book "std/testing/assert-bang-stobj" :dir :system)

; (depends-on "../../samples/aes_fixslice_encrypt.rs")

; Tests of the printer of abstract syntax trees:
; the print of a crate alone, which has no layout;
; which texts are prints of which crates, and which parse to them;
; the round trips;
; the print of a parsed source unit, which is its text and its bytes;
; the crates that are not printed;
; and a file.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Abbreviations for the tests.

; The version of Rust of the tests, unless a test names one.

(defconst *version* (rust::version-1.100.0))

; The code points of a string of ASCII characters, and back.

(defun code-points (string)
  (acl2::string=>nats string))

(defun text-string (text)
  (if (reserrp text)
      (cadr (car (fty::reserr->info text)))
    (acl2::nats=>string text)))

; The parsed source unit of a string, and its crate,
; in an edition and a version, or in an edition and *version*.

(defun parsed-in (string edition version)
  (parse-utf-8-string string edition version "test.rs"))

(defun crate-in (string edition version)
  (b* ((parsed (parsed-in string edition version)))
    (if (reserrp parsed)
        (irr-crate)
      (parsed-unit->crate parsed))))

(defun parsed-of (string edition)
  (parsed-in string edition *version*))

(defun crate-of (string edition)
  (crate-in string edition *version*))

; The print of the crate of a string, as a string;
; or the info of the error.

(defun printed-crate (string edition)
  (text-string (print-crate (crate-of string edition) edition *version*)))

(defmacro test-crate-2021 (string result)
  `(assert-event
    (equal (printed-crate ,string (rust::edition-2021)) ,result)))

(defmacro test-crate-2024 (string result)
  `(assert-event
    (equal (printed-crate ,string (rust::edition-2024)) ,result)))

(defmacro test-crate (string result)
  `(progn (test-crate-2021 ,string ,result)
          (test-crate-2024 ,string ,result)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The print of a crate alone: its tokens, with a space between two of them.

(test-crate "" "")
(test-crate "fn main(){}" "fn main ( ) { }")
(test-crate "// a comment
fn main() {} /* another */" "fn main ( ) { }")
(test-crate "struct S<T>{x:T,}" "struct S < T > { x : T , }")
(test-crate "use a::{b,c as d};" "use a :: { b , c as d } ;")
(test-crate "#![no_std] #[inline] fn f(){}"
            "# ! [ no_std ] # [ inline ] fn f ( ) { }")

; A line feed follows a line doc comment.

(test-crate "//! a crate
/// a function
fn f() {}" "//! a crate
/// a function
fn f ( ) { }")

; The tokens of a tree are not always those of its text:
; two tokens of the tree may be one token of the text.
; The print has the tokens of the tree.

(test-crate "fn f(x:Vec<Vec<u8>>){}" "fn f ( x : Vec < Vec < u8 > > ) { }")
(test-crate "fn f(){x.0.1;}" "fn f ( ) { x . 0 . 1 ; }")
(test-crate "fn f(){a<<=b>>c;}" "fn f ( ) { a <<= b >> c ; }")
(test-crate "fn f(){a&&b;&&c;||d;}" "fn f ( ) { a && b ; && c ; || d ; }")

; The token trees that a tree holds are printed with their own tokens.

(test-crate "m!(a>>b,c> >d);" "m ! ( a >> b , c > > d ) ;")
(test-crate "#[a(b>>c,d> >e)] fn f(){}"
            "# [ a ( b >> c , d > > e ) ] fn f ( ) { }")
(test-crate "macro_rules! m{($x:expr)=>{$x>>1};}"
            "macro_rules ! m { ( $ x : expr ) => { $ x >> 1 } ; }")

; Parentheses are nodes of the tree, and so are optional tokens.

(test-crate "fn f(){((a))+(b*c);}" "fn f ( ) { ( ( a ) ) + ( b * c ) ; }")
(test-crate "fn f(){match x{|A=>{1},B=>2}}"
            "fn f ( ) { match x { | A => { 1 } , B => 2 } }")
(test-crate "fn f(a:u8,){g(a,);}" "fn f ( a : u8 , ) { g ( a , ) ; }")

; The node information of a crate has no part in its print.

(assert-event
 (b* ((crate (crate-of "fn f(x: u8) -> u8 { x + 1 }" (rust::edition-2021))))
   (and (not (equal (crate-erase-info crate) crate))
        (equal (print-crate (crate-erase-info crate)
                            (rust::edition-2021)
                            *version*)
               (print-crate crate (rust::edition-2021) *version*)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Which texts are prints of which crates, and which parse to them.

(defmacro test-print-of (string crate-string)
  `(assert-event
    (b* ((edition (rust::edition-2021))
         (text (code-points ,string))
         (crate (crate-of ,crate-string edition)))
      (and (print-of-crate-p text crate edition *version*)
           (parses-to-crate-p text crate edition *version*)))))

(defmacro test-not-print-of (string crate-string)
  `(assert-event
    (b* ((edition (rust::edition-2021))
         (text (code-points ,string))
         (crate (crate-of ,crate-string edition)))
      (and (not (print-of-crate-p text crate edition *version*))
           (not (parses-to-crate-p text crate edition *version*))))))

; A text is a print of its own crate, and parses to it,
; whatever its whitespace and its comments.

(test-print-of "fn f() {}" "fn f() {}")
(test-print-of "fn f ( ) { }" "fn f() {}")
(test-print-of "fn/**/f(// c
){}" "fn f() {}")
(test-print-of "" "")
(test-print-of "// c" "")

; The two > that end two lists of generic arguments
; are one token or two in the text.

(test-print-of "type T = Vec<Vec<u8>>;" "type T = Vec<Vec<u8> >;")
(test-print-of "type T = Vec<Vec<u8> >;" "type T = Vec<Vec<u8>>;")
(test-print-of "fn f() { x.0.1; }" "fn f() { x.0 .1; }")

; Other tokens, a token more or less, or another grouping, is another crate.

(test-not-print-of "fn g() {}" "fn f() {}")
(test-not-print-of "fn f() {} fn f() {}" "fn f() {}")
(test-not-print-of "fn f() { a + b * c; }" "fn f() { (a + b) * c; }")
(test-not-print-of "fn f() { a + (b * c); }" "fn f() { a + b * c; }")
(test-not-print-of "fn f(a: u8) {}" "fn f(a: u8,) {}")

; A text that does not parse is a print of no crate.

(test-not-print-of "fn f( {}" "fn f() {}")
(test-not-print-of "fn" "")

; In the input of a macro invocation, one token is not two.
; The text with >> does not parse to the crate with > >, nor the reverse,
; and neither text is a print of the crate of the other:
; the tokens that a crate holds are not glued.

(assert-event
 (b* ((edition (rust::edition-2021))
      (joined (code-points "m!(a >> b);"))
      (split (code-points "m!(a > > b);"))
      (crate-joined (crate-of "m!(a >> b);" edition))
      (crate-split (crate-of "m!(a > > b);" edition)))
   (and (not (equal (crate-erase-info crate-joined)
                    (crate-erase-info crate-split)))
        (parses-to-crate-p joined crate-joined edition *version*)
        (parses-to-crate-p split crate-split edition *version*)
        (not (parses-to-crate-p joined crate-split edition *version*))
        (not (parses-to-crate-p split crate-joined edition *version*))
        (print-of-crate-p joined crate-joined edition *version*)
        (print-of-crate-p split crate-split edition *version*)
        (not (print-of-crate-p split crate-joined edition *version*))
        (not (print-of-crate-p joined crate-split edition *version*)))))

; The same in the body of a macro definition and in the input of an attribute.

(test-not-print-of "macro_rules! m { ($x:expr) => { $x >> 1 }; }"
                   "macro_rules! m { ($x:expr) => { $x > > 1 }; }")
(test-not-print-of "#[a(b >> c)] fn f() {}" "#[a(b > > c)] fn f() {}")
(test-not-print-of "m!(0.1);" "m!(0 . 1);")

; Next to a held token tree, the tokens that the syntax makes still glue.

(test-print-of "type T = Vec<Vec<u8>>; m!(a > > b);"
               "type T = Vec<Vec<u8> >; m!(a > > b);")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The round trips of a crate alone, in both editions and both versions.
; The print of a crate parses to the crate, but for the node information;
; and the crate that it parses to has the same print.

(defun round-trips-p (string edition version)
  (b* ((crate (crate-in string edition version))
       (text (print-crate crate edition version))
       ((when (reserrp text)) nil)
       (parsed (parse-text text edition version))
       ((when (reserrp parsed)) nil)
       (crate1 (parsed-unit->crate parsed)))
    (and (print-of-crate-p text crate edition version)
         (parses-to-crate-p text crate edition version)
         (equal (crate-erase-info crate1) (crate-erase-info crate))
         (equal (print-crate crate1 edition version) text))))

(defmacro test-round-trips (string)
  `(assert-event
    (and (round-trips-p ,string (rust::edition-2021) (rust::version-1.87.0))
         (round-trips-p ,string (rust::edition-2024) (rust::version-1.87.0))
         (round-trips-p ,string (rust::edition-2021) (rust::version-1.100.0))
         (round-trips-p ,string (rust::edition-2024) (rust::version-1.100.0)))))

(test-round-trips "")
(test-round-trips "fn main() { println!(\"Hello, world!\"); }")
(test-round-trips "fn f<'a, T: 'a + Clone>(x: &'a Vec<Vec<T>>) -> Option<&'a T>
where T: PartialOrd { x.first()?.iter().max_by(|a, b| a.partial_cmp(b).unwrap()) }")
(test-round-trips "impl<T> S<T> { pub(crate) const fn new() -> Self { Self { x: 0 } } }")
(test-round-trips "/// doc
#[derive(Debug)] enum E { A = 1, B(u8), C { x: u8 } }")
(test-round-trips "fn f() { let x = if a { 1 } else { 2 }; x.0.1 as u8 >> 2; }")
(test-round-trips "fn f() { 'a: loop { break 'a; } for i in 0..=9 { continue; } }")
(test-round-trips "macro_rules! m { ($($x:tt)*) => { $($x)* }; } m!{ a >> b, c > > d }")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The print of a parsed source unit is its text,
; with its whitespace and its comments.

(defmacro test-unit (string)
  `(assert-event
    (b* ((parsed (parsed-of ,string (rust::edition-2021))))
      (and (not (reserrp parsed))
           (parsed-unit-text-is-print-p parsed)
           (equal (text-string (print-parsed-unit parsed)) ,string)
           (equal (print-parsed-unit-to-bytes parsed)
                  (code-points ,string))))))

(test-unit "")
(test-unit "fn main() {}")
(test-unit "// A comment.

fn  main( )   { /* b */ }
")
(test-unit "#!/usr/bin/env run
fn main() {}
")
(test-unit "type T = Vec<Vec<u8>>;")
(test-unit "m!(a >> b); m!(a > > b);")

; The bytes of a file come back:
; its byte order mark and its carriage returns too.

(assert-event
 (b* ((bytes (append (list #xef #xbb #xbf)
                     (code-points "fn f()")
                     (list 13 10)
                     (code-points "{} // c")
                     (list 13 10)))
      (parsed (parse-bytes bytes (rust::edition-2021) *version* "test.rs")))
   (and (not (reserrp parsed))
        (equal (text-string (print-parsed-unit parsed))
               "fn f()
{} // c
")
        (equal (print-parsed-unit-to-bytes parsed) bytes))))

; A crate whose node information was changed, and nothing else,
; is still printed as the text.

(assert-event
 (b* ((parsed (parsed-of "fn f() {} // c" (rust::edition-2021)))
      (crate (parsed-unit->crate parsed))
      (parsed1 (change-parsed-unit parsed :crate (crate-erase-info crate))))
   (and (not (equal (crate-erase-info crate) crate))
        (equal (text-string (print-parsed-unit parsed1)) "fn f() {} // c"))))

; A crate that was changed otherwise is printed alone:
; the text of the source unit is not a print of it.

(assert-event
 (b* ((edition (rust::edition-2021))
      (parsed (parsed-of "fn f() {} // c" edition))
      (parsed1 (change-parsed-unit parsed :crate (crate-of "fn g() {}" edition))))
   (and (not (parsed-unit-text-is-print-p parsed1))
        (equal (text-string (print-parsed-unit parsed1)) "fn g ( ) { }")
        (equal (print-parsed-unit-to-bytes parsed1)
               (code-points "fn g ( ) { }")))))

; The crate with two tokens in the input of a macro invocation
; is not printed as the text with one.

(assert-event
 (b* ((edition (rust::edition-2021))
      (parsed (parsed-of "m!(a>>b);" edition))
      (parsed1 (change-parsed-unit parsed
                                   :crate (crate-of "m!(a> >b);" edition))))
   (and (not (parsed-unit-text-is-print-p parsed1))
        (equal (text-string (print-parsed-unit parsed1))
               "m ! ( a > > b ) ;"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that are not printed.

; A crate that is not grammatical:
; an outer doc comment as an attribute of the crate.

(assert-event
 (b* ((crate (make-crate
              :info (irr-node-info)
              :attrs (list (make-attribute-doc-comment
                            :info (irr-node-info)
                            :style (doc-style-outer)
                            :block nil
                            :content " a"))
              :items nil)))
   (and (not (crate-grammaticalp crate))
        (equal (text-string (print-crate crate (rust::edition-2021) *version*))
               '(:not-grammatical)))))

; A lifetime or a label whose name is reserved in the edition:
; gen is a keyword in the edition 2024.

(test-crate-2021 "fn f<'gen>() {}" "fn f < 'gen > ( ) { }")

(assert-event
 (b* ((crate (crate-of "fn f<'gen>() {}" (rust::edition-2021)))
      (text (print-crate crate (rust::edition-2024) *version*)))
   (and (reserrp text)
        (equal (car (text-string text)) :reserved-lifetime))))

; A token that is not printable in the edition:
; the identifier gen, of a crate parsed in the edition 2021.

(test-crate-2021 "fn f(gen: u8) {}" "fn f ( gen : u8 ) { }")

(assert-event
 (b* ((crate (crate-of "fn f(gen: u8) {}" (rust::edition-2021))))
   (equal (text-string (print-crate crate (rust::edition-2024) *version*))
          (list :unprintable-token (token-ident "gen" nil "gen")))))

; A raw identifier is printed in both editions.

(assert-event
 (b* ((crate (crate-of "fn f(r#gen: u8) {}" (rust::edition-2021))))
   (and (equal (text-string (print-crate crate (rust::edition-2021) *version*))
               "fn f ( r#gen : u8 ) { }")
        (equal (text-string (print-crate crate (rust::edition-2024) *version*))
               "fn f ( r#gen : u8 ) { }"))))

; A construct that the version does not allow:
; the print does not parse, and the error holds the syntax error.
; The crate of unsafe impl S {}, which rustc 1.87.0 allows,
; is printed in that version, and not in rustc 1.100.0.

(assert-event
 (b* ((edition (rust::edition-2021))
      (crate (crate-in "unsafe impl S {}" edition (rust::version-1.87.0)))
      (text (print-crate crate edition (rust::version-1.100.0)))
      (info (text-string text)))
   (and (equal (text-string (print-crate crate edition (rust::version-1.87.0)))
               "unsafe impl S { }")
        (reserrp text)
        (equal (car info) :plain-print-does-not-parse)
        (syntax-errorp (cadr info))
        (equal (syntax-error->message (cadr info))
               "unsafe or ! on an inherent implementation is not allowed by rustc 1.100.0 in the edition 2021"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The bytes of a file that has a given text.

(assert-event (equal (text-to-file-bytes (code-points "fn f() {}"))
                     (code-points "fn f() {}")))
(assert-event (equal (text-to-file-bytes (list #xe9)) (list #xc3 #xa9)))
(assert-event (equal (text-to-file-bytes nil) nil))

; A carriage return that is not before a line feed stays.

(assert-event (equal (text-to-file-bytes (list 97 13 98 10))
                     (list 97 13 98 10)))

; Texts that no file is read as:
; one that starts with a byte order mark,
; one with a carriage return before a line feed,
; and one with a code point that is not a Unicode scalar value.

(assert-event (reserrp (text-to-file-bytes (list #xfeff 97))))
(assert-event (reserrp (text-to-file-bytes (list 97 13 10))))
(assert-event (reserrp (text-to-file-bytes (list #xd800))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A file.

; The sample file is printed as its own bytes;
; and its crate alone is printed, in both editions and both versions,
; as a text that parses to it.

(assert!-stobj
 (b* ((path "../../samples/aes_fixslice_encrypt.rs")
      (edition (rust::edition-2021))
      ((mv erp bytes state) (acl2::read-file-into-byte-list path state))
      ((when erp) (mv nil state))
      (parsed (parse-bytes bytes edition *version* path))
      ((when (reserrp parsed)) (mv nil state))
      (crate (parsed-unit->crate parsed))
      (text (print-crate crate edition *version*)))
   (mv (and (equal (len bytes) 24776)
            (parsed-unit-text-is-print-p parsed)
            (equal (print-parsed-unit-to-bytes parsed) bytes)
            (not (reserrp text))
            (equal (len text) 19560)
            (parses-to-crate-p text crate edition *version*)
            (equal (print-crate crate (rust::edition-2024) *version*) text)
            (equal (print-crate crate edition (rust::version-1.87.0)) text)
            (equal (print-crate-to-bytes crate edition *version*) text))
       state))
 state)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The bytes of a file with the print of a crate alone.
; The functions that write them to a file are not run here:
; a book that is being certified does not write files.

(assert-event
 (equal (print-crate-to-bytes (crate-of "fn  f( ) { } // c"
                                        (rust::edition-2021))
                              (rust::edition-2021)
                              *version*)
        (code-points "fn f ( ) { }")))

; A crate that is not printed has no bytes.

(assert-event
 (reserrp (print-crate-to-bytes (crate-of "fn f(gen: u8) {}"
                                          (rust::edition-2021))
                                (rust::edition-2024)
                                *version*)))
