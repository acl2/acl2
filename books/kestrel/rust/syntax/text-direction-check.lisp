; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "source-units")

(include-book "kestrel/unicode/bidi-controls" :dir :system)

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/typed-lists-light/nat-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ text-direction-check
  :parents (syntax-for-tools)
  :short "A check for the characters that change the direction of text,
          in comments and literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "Unicode has nine explicit directional formatting characters,
     U+202A to U+202E and U+2066 to U+2069
     (see @(tsee unicode::bidi-explicit-formatting-p)).
     They are invisible, and they change the order in which
     the characters around them are displayed.
     With them, a source text can be made to look, to a reader,
     different from what the compiler sees:
     for example, code can be made to look like part of a comment,
     or of a string literal.")
   (xdoc::p
    "A Rust source text that lexes can have these characters
     only in comments and in literals,
     and in a shebang:
     they are not whitespace, and they are not characters of identifiers.
     rustc has two lints for them,
     @('text_direction_codepoint_in_comment')
     and @('text_direction_codepoint_in_literal'),
     which are errors unless they are allowed.
     The check here finds the same lexemes, from the lexemes of a source unit;
     it rejects nothing, and returns what it finds
     (see @(tsee source-unit-text-direction-findings)).")
   (xdoc::p
    "What rustc reports, we have observed by running rustc 1.87.0
     and rustc 1.100.0, in the editions 2021 and 2024,
     on each of the nine characters in each kind of lexeme.
     Both versions report a comment that is not a doc comment
     under the first lint.
     Both report under the second lint
     a character literal, a string literal, a raw string literal,
     a C string literal, a raw C string literal,
     and also a doc comment of any of the four kinds,
     which stands for an attribute with a string.
     (Byte literals and byte string literals have only ASCII characters.)
     Neither reports a shebang.
     The two versions differ on a literal that is
     among the tokens given to a macro
     and that is not in what the macro expands to:
     rustc 1.87.0 does not report it,
     and rustc 1.100.0 does.
     Our check is on the lexemes, so it reports every such literal,
     as rustc 1.100.0 does.")
   (xdoc::p
    "Neither lint is about the other characters
     that affect the direction of text:
     U+200E and U+200F (the left-to-right and right-to-left marks),
     which are whitespace in Rust,
     and U+061C (the Arabic letter mark),
     which may be in comments and literals.
     We do not report them either.")
   (xdoc::p
    "We have not proved that the other kinds of lexemes
     have none of the nine characters."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define text-direction-code-points-p ((nats nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has
          an explicit directional formatting character."
  (cond ((endp nats) nil)
        ((and (unicode::code-point-p (car nats))
              (unicode::bidi-explicit-formatting-p (car nats)
                                                   (unicode-version)))
         t)
        (t (text-direction-code-points-p (cdr nats))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lexeme-text-direction-lint ((lexeme lexemep))
  :returns (lint symbolp)
  :short "Which of the two lints of rustc, if any,
          applies to a kind of lexeme."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @(':comment') for a comment that is not a doc comment,
     @(':literal') for a doc comment and for
     a character literal or a string literal of any kind,
     and @('nil') for every other lexeme.
     See @(see text-direction-check) for
     what rustc reports under each lint."))
  (lexeme-case
   lexeme
   :whitespace nil
   :comment :comment
   :shebang nil
   :token (token-case
           lexeme.token
           :ident nil
           :keyword nil
           :lifetime nil
           :lit (lit-case lexeme.token.lit
                          :int nil
                          :float nil
                          :char :literal
                          :str :literal)
           :punct nil
           :open-delim nil
           :close-delim nil
           :doc-comment :literal))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod text-direction-finding
  :short "Fixtype of the findings of the text direction check."
  :long
  (xdoc::topstring
   (xdoc::p
    "A finding is a lexeme that has
     an explicit directional formatting character,
     given by its span,
     with a flag that says which of the two lints of rustc reports it:
     the one for comments if the flag is set,
     and the one for literals otherwise."))
  ((in-comment bool)
   (span span))
  :pred text-direction-finding-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist text-direction-finding-list
  :short "Fixtype of lists of findings of the text direction check."
  :elt-type text-direction-finding
  :true-listp t
  :elementp-of-nil nil
  :pred text-direction-finding-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lexeme+span-list-text-direction-findings
  ((lexemes lexeme+span-listp))
  :returns (findings text-direction-finding-listp)
  :short "The comments and literals, among lexemes with spans,
          that have an explicit directional formatting character."
  :long
  (xdoc::topstring
   (xdoc::p
    "The findings are in the order of the lexemes.
     Each lexeme to which a lint applies
     (see @(tsee lexeme-text-direction-lint))
     is a finding if its text has one of the characters."))
  (b* ((lexemes (lexeme+span-list-fix lexemes))
       ((when (endp lexemes)) nil)
       ((lexeme+span lexeme+span) (car lexemes))
       (lint (lexeme-text-direction-lint lexeme+span.lexeme))
       (findings (lexeme+span-list-text-direction-findings (cdr lexemes))))
    (if (and lint
             (text-direction-code-points-p
              (lexeme-code-points lexeme+span.lexeme)))
        (cons (make-text-direction-finding
               :in-comment (eq lint :comment)
               :span lexeme+span.span)
              findings)
      findings))
  :measure (len lexemes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define source-unit-text-direction-findings ((unit source-unitp))
  :returns (findings text-direction-finding-listp)
  :short "The comments and literals of a source unit
          that have an explicit directional formatting character."
  :long
  (xdoc::topstring
   (xdoc::p
    "A source unit with no findings is one that
     neither of the two lints of rustc reports
     (see @(see text-direction-check)).
     The spans of the findings are offsets into the text of the source unit."))
  (lexeme+span-list-text-direction-findings (source-unit->lexemes unit)))
