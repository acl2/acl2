; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "positions")
(include-book "spans")
(include-book "node-information")
(include-book "keywords")
(include-book "tokens")
(include-book "token-trees")
(include-book "token-tree-operations")
(include-book "grammar")
(include-book "syntactic-grammar")
(include-book "extra-grammatical-restrictions")
(include-book "lexing-uniqueness")
(include-book "lexer")
(include-book "lexer-correctness")
(include-book "lexer-tree-completeness")
(include-book "lexer-maximal-munch")
(include-book "lexer-completeness")
(include-book "tokenizer")
(include-book "tokenizer-correctness")
(include-book "token-tree-builder")
(include-book "input-format")
(include-book "source-units")
(include-book "token-positions")
(include-book "text-direction-check")
(include-book "differential-testing")
(include-book "abstract-syntax-trees")
(include-book "abstract-syntax-operations")
(include-book "abstract-syntax-tokens")
(include-book "grammaticality")
(include-book "abstract-syntax-derivations")
(include-book "parser")
(include-book "reserved-lifetimes")
(include-book "version-restrictions")
(include-book "parser-entry-points")
(include-book "token-tree-printer")
(include-book "printer")
(include-book "rustc-abstract-syntax-trees")
(include-book "rustc-abstract-syntax-operations")
(include-book "rustc100-abstract-syntax-trees")
(include-book "rustc100-abstract-syntax-operations")
(include-book "rustc-abstract-syntax-mapping")
(include-book "rustc100-abstract-syntax-mapping")
(include-book "rustc-abstract-syntax-spans")
(include-book "rustc100-abstract-syntax-spans")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ syntax-for-tools
  :parents (rust::rust)
  :short "An ACL2 representation of Rust concrete syntax for tools."
  :long
  (xdoc::topstring
   (xdoc::p
    "This directory provides the tool-oriented syntax track
     of the Rust library, in the @('\"RUST$\"') package:
     lexing (including token trees, the currency of macro expansion),
     parsing, and printing of Rust source code,
     aiming at the full surface language.
     The language formalization track,
     in the @('\"RUST\"') package (see @(see rust::rust)),
     gives semantics to defined subsets.
     This two-track organization, and the @('$') package-name convention,
     follow the C library (see @(see c$::syntax-for-tools)).")
   (xdoc::p
    "This is work in progress.
     At this time of writing,
     the lexical grammar, lexer, and tokenizer cover
     whitespace, comments,
     identifiers, keywords, lifetimes,
     integer and float literals,
     character, byte, and string literals of all kinds
     (including raw strings and C strings),
     punctuation, and delimiters,
     in the editions 2021 and 2024,
     and in both versions of Rust that the library supports
     (see @(see rust::versions)):
     the characters of identifiers are those that
     Unicode 16.0.0 allows in rustc 1.87.0,
     and Unicode 17.0.0 in rustc 1.100.0.
     The lexer and the tokenizer are tested against rustc
     (see @(see differential-testing)),
     and @(see related-lexer-descriptions) relates our grammar
     to other descriptions of Rust's lexical structure.
     The side conditions of the lexical grammar
     have declarative specifications
     (see @(see extra-grammatical-restrictions));
     the lexer and the tokenizer are tested against them.
     The specification of lexing is proved to allow
     at most one way to split an input into lexemes
     (see @(see lexing-uniqueness)).
     The lexer is proved to satisfy its specification,
     maximal munch included:
     when it succeeds, its result is a lexing
     that the specification allows
     (see @(see lexer-correctness) and @(see lexer-maximal-munch)).
     It is also proved to succeed
     on every input that has such a lexing
     (see @(see lexer-completeness)):
     so the lexer and the specification accept the same inputs,
     and split them into lexemes in the same way.
     The tokenizer is proved to reject a correct lexing
     exactly when the lexing violates one of the two side conditions
     that are left to it,
     and to make keyword tokens of exactly the keywords of the edition
     (see @(see tokenizer-correctness)):
     so it succeeds on exactly the inputs
     that are lexically valid in the edition.
     The tokenizer gives each identifier token its name
     in Unicode Normalization Form C, as rustc does,
     and keeps its spelling;
     it does the same for lifetimes in rustc 1.100.0,
     and keeps their names as written in rustc 1.87.0.
     The token-tree builder groups the tokens into token trees,
     by matching delimiters;
     it is proved to invert the flattening of well-formed token trees.
     The input format covers what precedes lexing
     (UTF-8 decoding, the byte order mark,
     CRLF normalization, a leading shebang),
     from the bytes of a source file,
     which it is proved to keep in full.
     A source unit holds the text of a file
     with all its lexemes, whitespace and comments included;
     the spans of tokens are offsets into that text,
     and every source unit that is made is proved
     to give back its text from its lexemes.
     A separate check finds the comments and literals of a source unit
     that have characters that change the direction of text,
     as two lints of rustc do
     (see @(see text-direction-check));
     a source unit in which it finds nothing
     is proved to have none of these characters after a leading shebang.
     The abstract syntax covers the syntax rules
     of the Reference at 1.87.0,
     except that the conditions of @('if'), @('while'), and guards
     follow the Reference at 1.100.0, which has let chains;
     it has a fixtype or constructor named after each rule
     (see @(see abstract-syntax-trees)),
     and every node carries its node information
     (see @(see node-information)).
     The function from an abstract syntax tree to its token trees
     (see @(see abstract-syntax-tokens))
     and the predicates that say which trees are grammatical
     (see @(see grammaticality))
     specify parsing.
     The parser (see @(see parser)) covers
     paths, generic arguments and parameters, types, trait bounds,
     where clauses, attributes, patterns, expressions, blocks,
     statements, items of every kind, and crates,
     as the parsers of rustc 1.87.0 and 1.100.0 read them,
     without the syntax of unstable features;
     it is proved to terminate, and its guards are verified.
     It is tested against the specification:
     on each test, the tree that it returns is grammatical,
     its token trees glue to the input,
     with the token trees that it holds, such as the argument
     of a macro invocation, the same as in the input,
     and the parser returns the tree from its own token trees;
     and on thousands of generated types,
     the predicates hold exactly where the parser returns the type
     from its token trees.
     It is also compared with rustc's parser,
     on generated inputs and on source files of published crates
     (see @(see differential-testing)).
     The parser depends on neither the edition nor the version:
     the lifetimes and labels whose names are keywords of an edition
     are found on the tree that it returns
     (see @(see reserved-lifetimes)),
     and so are the constructs that a version, in an edition,
     does not allow (see @(see version-restrictions)).
     The entry points of the parser (see @(see parser-entry-points))
     go from a source file to its abstract syntax tree,
     or to an error with its line and column.
     The syntactic grammar (see @(tsee *syntactic-grammar*))
     transcribes the Reference's syntax rules for those constructs;
     the derivation of an abstract syntax tree in it
     (see @(see abstract-syntax-derivations))
     is checked to match the grammar on each test,
     and on each generated type that is grammatical.
     Printing starts from what a print is:
     a text is a print of tokens when it has those tokens,
     and a print of a crate when the crate is grammatical
     and its tokens glue to those of the text;
     both predicates can be run
     (see @(see token-tree-printer) and @(see printer)).
     The printers return a text only after checking that it is a print
     and that it parses to what was printed,
     so their round trips hold by construction:
     the print of a crate parses to the crate,
     and the crate that it parses to has the same print;
     a parsed source unit is printed as its text,
     with its whitespace and its comments,
     and as the bytes of its file.
     A crate alone is printed without layout,
     with a space between two tokens;
     a printer with layout is future work.
     The tree that rustc's own parser builds has other types
     than those of the Reference's grammar;
     fixtypes mirror those of rustc 1.87.0 and those of rustc 1.100.0,
     which differ
     (see @(see rustc-abstract-syntax-trees)
     and @(see rustc100-abstract-syntax-trees)),
     so that our trees can be mapped to the shape of each
     and compared with the trees that each version makes.
     The two mappings (see @(see rustc-abstract-syntax-mapping)
     and @(see rustc100-abstract-syntax-mapping))
     cover the whole abstract syntax:
     on every input of the differential tests that both parsers accept,
     in the editions 2021 and 2024,
     and on every source file of published crates that we parse,
     our tree, mapped, is the tree that rustc makes,
     in each version, modulo node information.
     With the positions of the tokens of a source unit
     (see @(see token-positions)),
     the spans of the tree of each version are computed too
     (see @(see rustc-abstract-syntax-spans)
     and @(see rustc100-abstract-syntax-spans)):
     on those files, every span of rustc's tree is computed,
     and is the span that rustc gives."))
  :order-subtopics t)
