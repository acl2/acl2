; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "grammar")

(include-book "std/util/defval" :dir :system)

; (depends-on "grammar/syntactic-grammar.abnf")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is separate from grammar.lisp,
; which the lexer and its proofs include,
; so that a change to the syntactic grammar
; does not require them to be certified again.

(abnf::defgrammar *syntactic-grammar*
  :parents (grammar)
  :short "The parsed syntactic grammar of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "The syntactic grammar transcribes the syntax rules
     of the Rust Reference at version 1.87.0,
     with the names of its rules,
     and those of the conditions of @('if'), @('while'), and guards
     at version 1.100.0,
     for the constructs that the parser covers at this time:
     paths, generic arguments and parameters, types, trait bounds,
     where clauses, attributes, patterns, expressions, blocks,
     statements, items, and crates.
     Where the Reference and rustc's parser differ,
     it follows rustc's parser.
     See the comments in @('grammar/syntactic-grammar.abnf')
     for the scope, the differences, and the side condition index;
     the side conditions are stated by the predicates of grammaticality
     (see @(see grammaticality)).")
   (xdoc::p
    "The syntactic grammar uses rules of the lexical grammar,
     for identifiers, lifetimes, literals, punctuation,
     and doc comments,
     so it is not closed by itself;
     together with the lexical grammar, it is
     (see @(tsee *grammar*))."))
  :file "grammar/syntactic-grammar.abnf"
  :untranslate t
  :well-formed t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *grammar*
  :parents (grammar)
  :short "The grammar of Rust:
          the lexical grammar and the syntactic grammar together."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules of the two grammars are put together,
     as in the Java library (see @(see java::grammar)).
     The result is "
    (xdoc::seetopic "abnf::well-formedness" "well-formed")
    " and "
    (xdoc::seetopic "abnf::closure" "closed")
    ", and it only "
    (xdoc::seetopic "abnf::in-terminal-set" "generates terminals")
    " that are Unicode scalar values.")
   (xdoc::p
    "The syntactic rules derive the tokens of a construct
     one after the other, without the whitespace and comments
     that separate them in a text:
     a tree of a syntactic rule has the tokens as leaves,
     and the string of the tree is that of the tokens, put together.
     That string need not lex as those tokens;
     which characters separate tokens is said by the lexical grammar."))
  (append *lexical-grammar* *syntactic-grammar*)
  ///

  (acl2::add-const-to-untranslate-preprocess *grammar*)

  (defruled rulelist-wfp-of-*grammar*
    (abnf::rulelist-wfp *grammar*))

  (defruled rulelist-closedp-of-*grammar*
    (abnf::rulelist-closedp *grammar*))

  (defruled unicode-scalar-values-only-*grammar*
    (abnf::rulelist-in-termset-p
     *grammar*
     (set::union (acl2::integers-from-to 0 #xD7FF)
                 (acl2::integers-from-to #xE000 #x10FFFF)))
    :enable (abnf::rule-in-termset-p
             abnf::repetition-in-termset-p
             abnf::element-in-termset-p
             abnf::num-val-in-termset-p
             abnf::char-val-in-termset-p
             abnf::char-insensitive-in-termset-p
             abnf::char-sensitive-in-termset-p
             set::list-in-of-union-2-left
             set::list-in-of-union-2-right)
    :disable ((:e acl2::integers-from-to)
              (:e set::union))))
