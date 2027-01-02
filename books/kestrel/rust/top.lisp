; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "editions")
(include-book "versions")
(include-book "syntax/top")
(include-book "subsets/top")
(include-book "resolve/top")
(include-book "types/top")
(include-book "evaluation/top")
(include-book "borrows/top")
(include-book "mir/top")
(include-book "import/top")
(include-book "crates/regex/top")
(include-book "display/top")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc rust
  :parents (acl2::kestrel-books)
  :short "An ACL2 library for the Rust programming language."
  :long
  (xdoc::topstring
   (xdoc::p
    "This library aims at a deep embedding of Rust in ACL2:
     Rust programs are represented as ACL2 data at every stage of
     a pipeline that mirrors the Rust compiler's front half
     &mdash; lexing (with token trees), parsing,
     macro expansion, name resolution, desugaring,
     type and trait checking, and lowering to MIR
     (the compiler's mid-level intermediate representation) &mdash;
     together with an interpreter of MIR
     that plays the role that Miri plays for rustc.
     Since Rust has no normative specification,
     we follow a basket of references:
     the "
    (xdoc::ahref "https://rust-lang.github.io/fls/"
                 "Ferrocene Language Specification")
    ", the "
    (xdoc::ahref "https://doc.rust-lang.org/reference/"
                 "Rust Reference")
    " and the "
    (xdoc::ahref "https://github.com/rust-lang/rust"
                 "Rust compiler")
    " at the versions that we support (see below), "
    (xdoc::ahref "https://github.com/minirust/minirust"
                 "MiniRust")
    " as the model for the MIR semantics, and "
    (xdoc::ahref "https://github.com/rust-lang/miri"
                 "Miri")
    " as a planned testing oracle.
     For the syntax track, the testing oracle is rustc itself
     (see @(see rust$::differential-testing)).")
   (xdoc::p
    "The library is organized in two tracks,
     following the "
    (xdoc::seetopic "c::c" "C library")
    ":
     a tool-oriented syntax track in the @('\"RUST$\"') package
     (see @(see rust$::syntax-for-tools)),
     which aims at representing, parsing, and printing
     the full surface language;
     and a language-formalization track in the @('\"RUST\"') package,
     which gives static and dynamic semantics to
     growing subsets of the language.
     The supported editions are Rust 2021 and 2024
     (see @(see editions)), with 2024 the default,
     and the supported versions are those of rustc 1.87.0 and 1.100.0
     (see @(see versions)), with 1.100.0 the default.")
   (xdoc::p
    "This is work in progress.
     At this time of writing,
     the syntax track goes from the bytes of a source file
     to its abstract syntax tree and back
     (see @(see rust$::syntax-for-tools)).
     Its lexer and its parser read Rust
     as rustc 1.87.0 and 1.100.0 read it,
     without the syntax of unstable features.
     The lexer is proved to accept exactly the inputs
     that a declarative specification of lexing allows,
     and to split them into lexemes as the specification does;
     the specification is proved to allow
     at most one way to split an input.
     The parser is proved to terminate.
     The printers check each text that they return:
     it is a print of the tree,
     and it parses back to the tree, modulo node information,
     so that their round trips hold by construction.
     The lexer and the parser are tested against rustc
     (see @(see rust$::differential-testing));
     on generated inputs and on the source files of published crates,
     our trees, mapped to the shape of the trees of rustc 1.87.0
     and to that of rustc 1.100.0,
     are the trees that each version makes,
     and on those files the spans that we compute are rustc's.
     The formalization track formalizes a subset of MIR,
     with an interpreter that runs
     the MIR of an AES-128 implementation extracted from rustc
     (see @(see mir)).")
   (xdoc::p
    "Specifications of crates go under the directory @('crates'),
     one subdirectory for each crate.
     The first is for the crate @('regex') (see @(see regex-crate)):
     it has an abstract syntax of the patterns of the crate,
     their translation to regular expressions of the Unicode library,
     the methods of the crate that search a string,
     fixtypes that mirror the syntax trees
     that the crate makes of patterns,
     and a grammar of the patterns, the side conditions
     that say which tree of the grammar is that of a text, a parser,
     and the pattern of each tree of the grammar,
     which with the translation give what @('Regex::new') does
     with a text,
     all tested against the crate.")))
