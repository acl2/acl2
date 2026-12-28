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

(local (include-book "tokenizer-correctness"))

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
    "The other kinds of lexemes have none of the nine characters.
     This is proved:
     a source unit with no findings has none of them
     after its shebang, if any
     (see @(tsee no-text-direction-code-points-when-no-findings))."))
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
     The spans of the findings are offsets into the text of the source unit.")
   (xdoc::p
    "A source unit with no findings
     has none of these characters after its shebang, if any:
     see @(tsee no-text-direction-code-points-when-no-findings)."))
  (lexeme+span-list-text-direction-findings (source-unit->lexemes unit)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A source unit with no findings has none of the characters,
; except in a shebang.

; The lexemes that the check does not look at, other than a shebang,
; have only plain characters
; (see plain-codes-p-of-tree->string-when-lexeme-plainp),
; and none of the nine characters is plain:
; none is an ASCII character, a character that can continue an identifier,
; or a whitespace character.

(defruledl member-equal-when-in-explicit-formatting-ranges
  (implies (and (natp c)
                (or (and (<= #x202a c) (<= c #x202e))
                    (and (<= #x2066 c) (<= c #x2069))))
           (member-equal c '(#x202a #x202b #x202c #x202d #x202e
                             #x2066 #x2067 #x2068 #x2069))))

; This holds in every version of Unicode:
; the proof looks the nine characters up
; in the tables of XID_Continue of each version.

(defruledl not-plain-code-p-when-explicit-formatting
  (implies (member-equal c '(#x202a #x202b #x202c #x202d #x202e
                             #x2066 #x2067 #x2068 #x2069))
           (not (plain-code-p ver c)))
  :enable (plain-code-p
           identifier-continue-code-p
           unicode::xid-continue-p
           unicode::xid-continue-ranges
           unicode::pattern-white-space-p-alt-def))

(defruledl not-text-direction-code-points-p-when-plain-codes-p
  (implies (and (plain-codes-p ver codes)
                (nat-listp codes))
           (not (text-direction-code-points-p codes)))
  :induct (len codes)
  :enable (text-direction-code-points-p
           plain-codes-p
           unicode::bidi-explicit-formatting-p-alt-def
           (:induction len))
  :hints ('(:use ((:instance member-equal-when-in-explicit-formatting-ranges
                             (c (car codes)))
                  (:instance not-plain-code-p-when-explicit-formatting
                             (c (car codes)))))))

(defruledl lexeme-plainp-when-no-lint
  (implies (and (not (lexeme-text-direction-lint lexeme))
                (not (equal (lexeme-kind lexeme) :shebang)))
           (lexeme-plainp lexeme))
  :enable (lexeme-text-direction-lint lexeme-plainp))

; So a lexeme CST whose lexeme is not a finding has none of the characters.

(defruledl lexeme-cst-p-when-lexeme-cst-okp
  (implies (lexeme-cst-okp ver tree)
           (lexeme-cst-p tree))
  :enable lexeme-cst-okp)

(defruledl nat-listp-of-tree->string-when-lexeme-cst-okp
  (implies (lexeme-cst-okp ver tree)
           (nat-listp (abnf::tree->string tree)))
  :enable (lexeme-cst-okp lexeme-cst-p cst-matchp$)
  :use (:instance nat-listp-of-tree->string-when-cst-matchp$
                  (elem (abnf::element-rulename (abnf::rulename "lexeme")))))

(defruledl no-text-direction-code-points-when-lexeme-not-finding
  (b* ((lexeme (abs-lexeme tree edition version)))
    (implies (and (lexeme-cst-okp ver tree)
                  (lexeme-cst-raw-name-okp tree)
                  (not (and (lexeme-text-direction-lint lexeme)
                            (text-direction-code-points-p
                             (lexeme-code-points lexeme)))))
             (not (text-direction-code-points-p (abnf::tree->string tree)))))
  :enable (lexeme-code-points-of-abs-lexeme
           lexeme-cst-p-when-lexeme-cst-okp
           nat-listp-of-tree->string-when-lexeme-cst-okp
           reserrp-of-abs-lexeme-when-lexeme-cst-p
           lexeme-kind-of-abs-lexeme-not-shebang
           lexeme-plainp-when-no-lint
           not-text-direction-code-points-p-when-plain-codes-p)
  :disable (abnf::tree->string)
  :use plain-codes-p-of-tree->string-when-lexeme-plainp)

; The lexemes of a correct lexing cover the input:
; if none is a finding, the input has none of the characters.

(defruledl text-direction-code-points-p-when-prefix-and-rest
  (implies (and (prefixp x y)
                (not (text-direction-code-points-p x))
                (not (text-direction-code-points-p (nthcdr (len x) y))))
           (not (text-direction-code-points-p y)))
  :induct (prefixp x y)
  :enable (prefixp text-direction-code-points-p len fix)
  :disable acl2::len-of-cdr
  :expand ((nthcdr (+ 1 (len (cdr x))) y)
           (nthcdr 0 y)))

(defruledl abs-symbols-to-nats-when-nat-listp
  (implies (nat-listp x)
           (equal (abs-symbols-to-nats x) x))
  :induct t
  :enable abs-symbols-to-nats)

(local
 (defun lexing-with-offset-induction (trees input offset)
   (declare (xargs :measure (len trees)))
   (b* ((trees (abnf::tree-list-fix trees))
        (input (nat-list-fix input))
        ((when (endp trees)) (list input offset))
        (string (abnf::tree->string (car trees))))
     (lexing-with-offset-induction (cdr trees)
                                   (nthcdr (len string) input)
                                   (+ (nfix offset) (len string))))))

(defruledl no-text-direction-code-points-when-no-findings-of-lexing
  (b* ((lexemes (lexeme-csts-to-lexemes trees offset edition version)))
    (implies (and (lexing-okp ver trees input)
                  (nat-listp input)
                  (natp offset)
                  (not (reserrp lexemes))
                  (not (lexeme+span-list-text-direction-findings lexemes)))
             (not (text-direction-code-points-p input))))
  :induct (lexing-with-offset-induction trees input offset)
  :enable (lexeme+span-list-text-direction-findings
           text-direction-code-points-p
           reserrp-of-abs-lexeme-when-lexeme-cst-p
           lexeme-cst-p-when-lexeme-cst-okp
           nat-listp-of-tree->string-when-lexeme-cst-okp
           abs-symbols-to-nats-when-nat-listp
           nfix)
  :disable (abnf::tree->string)
  :expand ((lexing-okp ver trees input)
           (lexeme-csts-to-lexemes trees offset edition version))
  :hints ('(:use ((:instance
                   no-text-direction-code-points-when-lexeme-not-finding
                   (tree (car (abnf::tree-list-fix trees))))
                  (:instance
                   text-direction-code-points-p-when-prefix-and-rest
                   (x (abnf::tree->string (car (abnf::tree-list-fix trees))))
                   (y input))))))

; The lexemes of a source unit are those of the text after the shebang,
; with the lexeme for the shebang before them, which is not looked at.

(defrule no-text-direction-code-points-when-no-findings
  :short "A source unit with no findings has none of
          the explicit directional formatting characters
          after its shebang, if any."
  :long
  (xdoc::topstring
   (xdoc::p
    "If @(tsee source-unit-from-source-text) makes a source unit
     for which @(tsee source-unit-text-direction-findings) finds nothing,
     then the text has none of the nine characters
     from where the shebang ends (see @(tsee shebang-length)),
     which is the start of the text if there is no shebang.")
   (xdoc::p
    "The check looks at comments and at character and string literals.
     The other lexemes, a shebang aside,
     have only ASCII characters, characters of identifiers,
     and whitespace characters
     (see @(tsee plain-codes-p-of-tree->string-when-lexeme-plainp)),
     and none of the nine characters is one of these.
     The lexemes cover the text after the shebang,
     because they are a correct lexing of it.")
   (xdoc::p
    "A shebang is not looked at, as rustc does not report it:
     it is a line for the operating system, and not Rust code."))
  (b* ((unit (source-unit-from-source-text source edition version label))
       (text (source-text->text source)))
    (implies (and (not (reserrp unit))
                  (not (source-unit-text-direction-findings unit)))
             (not (text-direction-code-points-p
                   (nthcdr (shebang-length text) text)))))
  :enable (source-unit-from-source-text
           source-unit-text-direction-findings
           lexeme+span-list-text-direction-findings
           lexeme-text-direction-lint)
  :use (:instance no-text-direction-code-points-when-no-findings-of-lexing
                  (ver (identifier-unicode-version version))
                  (trees (lexemize-rust
                          (identifier-unicode-version version)
                          (nthcdr (shebang-length (source-text->text source))
                                  (source-text->text source))))
                  (input (nthcdr (shebang-length (source-text->text source))
                                 (source-text->text source)))
                  (offset (shebang-length (source-text->text source)))))
