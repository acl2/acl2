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

(include-book "kestrel/fty/nat-list-result" :dir :system)

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/typed-lists-light/nat-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

; See lexer.lisp for why :no-function nil (fty::reserrf uses __function__).
(acl2::controlled-configuration :no-function nil)

; These rules bridge the fty::defresult idiom to the underlying types,
; as in tokenizer.lisp and source-units.lisp.
(local (in-theory (enable acl2::nat-listp-when-result-not-error
                          token+span-listp-when-result-not-error
                          source-unitp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ token-tree-printer
  :parents (syntax-for-tools)
  :short "Printing Rust tokens and token trees as text."
  :long
  (xdoc::topstring
   (xdoc::p
    "A text is a print of a list of tokens,
     in an edition and a version of Rust (see @(see rust::versions)),
     when the tokens of the text in that edition and that version
     are those tokens,
     whatever their spans (see @(tsee print-of-tokens-p)).
     The text is free in its whitespace and in its comments,
     which are not tokens, and in nothing else.
     A text is a print of token trees
     when it is a print of their tokens
     (see @(tsee print-of-token-trees-p)).")
   (xdoc::p
    "These two predicates say what printing is, and they can be run.
     They are stated with the lexer and the tokenizer,
     which the specification of lexing determines
     (see @(tsee tokenize-rust)), and with nothing of the parser.")
   (xdoc::p
    "The plain print of a list of tokens
     (see @(tsee token-list-plain-print))
     is the text of each token, with a space between two tokens,
     or a line feed in place of the space after a line doc comment.
     It is the simplest text that can be a print of the tokens;
     it has no layout, and a whole file is on one line
     but for its line doc comments.")
   (xdoc::p
    "Not every list of tokens has a print.
     The fixtype of tokens holds values that are the token of no text:
     an identifier token whose name is a keyword,
     a punctuation token that is not one of the language,
     a line doc comment whose content has a line feed.
     A token is printable in an edition and a version
     when it is the one token of its own text
     (see @(tsee token-printable-p)).
     The tokens that the tokenizer makes of a text are printable.")
   (xdoc::p
    "The printers of this book, @(tsee print-tokens)
     and @(tsee print-token-trees),
     return the plain print after checking that it is a print
     of what they were given, by lexing and tokenizing it.
     So what they return is a print by construction,
     and they return an error for tokens that are not printable.
     They do not rely on a theorem that
     the plain print of printable tokens is always a print of them."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define token+span-list->token-list ((tokens token+span-listp))
  :returns (bare token-listp)
  :short "The tokens of a list of tokens with spans, without the spans."
  (b* ((tokens (token+span-list-fix tokens))
       ((when (endp tokens)) nil))
    (cons (token+span->token (car tokens))
          (token+span-list->token-list (cdr tokens))))
  :measure (len tokens))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What printing is.

(define text-tokens ((text nat-listp)
                     (edition rust::editionp)
                     (version rust::versionp))
  :returns (tokens token+span-list-resultp)
  :short "Tokens of a text, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is that of a source file, as a list of code points:
     it is made into a source unit
     (see @(tsee source-unit-from-source-text)),
     so that a shebang at its start is not tokens,
     and the result is the tokens of the source unit, with their spans.
     It is an error if the lexer or the tokenizer rejects the text.")
   (xdoc::p
    "The text is taken as it is,
     as a source text without a byte order mark
     and without carriage returns removed (see @(tsee source-text))."))
  (b* ((source (make-source-text :text text :bom nil :crs nil))
       (unit (source-unit-from-source-text source edition version ""))
       ((when (reserrp unit)) (reserrf-push unit)))
    (source-unit-tokens unit)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define text-token-trees ((text nat-listp)
                          (edition rust::editionp)
                          (version rust::versionp))
  :returns (trees token-tree-list-resultp)
  :short "Token trees of a text, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tokens of the text (see @(tsee text-tokens))
     are grouped by their delimiters (see @(tsee build-token-trees)).
     It is an error if the text has no tokens
     in the edition and the version,
     or if their delimiters do not match."))
  (b* ((tokens (text-tokens text edition version))
       ((when (reserrp tokens)) (reserrf-push tokens)))
    (build-token-trees tokens)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-of-tokens-p ((text nat-listp)
                           (tokens token-listp)
                           (edition rust::editionp)
                           (version rust::versionp))
  :returns (yes/no booleanp)
  :short "Check if a text is a print of a list of tokens,
          in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text has tokens in the edition and the version
     (see @(tsee text-tokens)),
     and they are the given ones.
     The given tokens have no spans;
     those of the tokens of the text say where each one is printed."))
  (b* ((tokens1 (text-tokens text edition version)))
    (and (not (reserrp tokens1))
         (equal (token+span-list->token-list tokens1)
                (token-list-fix tokens)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-of-token-trees-p ((text nat-listp)
                                (trees token-tree-listp)
                                (edition rust::editionp)
                                (version rust::versionp))
  :returns (yes/no booleanp)
  :short "Check if a text is a print of token trees,
          in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The token trees are well-formed (see @(tsee token-tree-list-wfp)),
     and the text is a print of their tokens
     (see @(tsee token-tree-list->tokens)), whatever their spans.
     Well-formed token trees are determined by their tokens
     (see @(tsee build-token-trees-when-token-tree-list->tokens)),
     so the token trees of the text are the given ones
     but for the spans."))
  (and (token-tree-list-wfp trees)
       (print-of-tokens-p text
                          (token+span-list->token-list
                           (token-tree-list->tokens trees))
                          edition
                          version)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The plain print.

(define token-line-doc-comment-p ((token tokenp))
  :returns (yes/no booleanp)
  :short "Check if a token is a line doc comment."
  :long
  (xdoc::topstring
   (xdoc::p
    "A line doc comment ends at the end of its line,
     so what follows it in a text starts on the next line."))
  (token-case token
              :doc-comment (not token.block)
              :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define token-list-plain-print ((tokens token-listp))
  :returns (text nat-listp)
  :short "Plain print of a list of tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the code points of each token
     (see @(tsee token-code-points)), in order,
     with a space after each token but the last one;
     after a line doc comment, a line feed is in place of the space.
     Nothing follows the last token.")
   (xdoc::p
    "With a space between them,
     two tokens are not read as one, or as other tokens:
     the tokens @('>') and @('>') are printed as @('> >'),
     which is not the token @('>>').
     So the plain print of the tokens of a text gives the same tokens,
     not tokens that glue to them."))
  (b* ((tokens (token-list-fix tokens))
       ((when (endp tokens)) nil)
       (token (car tokens))
       (text (token-code-points token))
       ((when (endp (cdr tokens))) text))
    (append text
            (list (if (token-line-doc-comment-p token) 10 32))
            (token-list-plain-print (cdr tokens))))
  :measure (len tokens)

  ///

  (defret true-listp-of-token-list-plain-print
    (true-listp text)
    :rule-classes :type-prescription
    :hints (("Goal"
             :use nat-listp-of-token-list-plain-print
             :in-theory (disable nat-listp-of-token-list-plain-print
                                 token-list-plain-print)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define token-tree-list-plain-print ((trees token-tree-listp))
  :returns (text nat-listp)
  :short "Plain print of a list of token trees."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the plain print of their tokens
     (see @(tsee token-list-plain-print)),
     the delimiters of each group among them."))
  (token-list-plain-print
   (token+span-list->token-list (token-tree-list->tokens trees))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Printable tokens.

(define token-printable-p ((token tokenp)
                           (edition rust::editionp)
                           (version rust::versionp))
  :returns (yes/no booleanp)
  :short "Check if a token is printable, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the token is a print of the token alone:
     it has one token in the edition and the version,
     which is that token.")
   (xdoc::p
    "This depends on the edition:
     the identifier token @('gen') is printable in the edition 2021,
     and not in the edition 2024, where @('gen') is a keyword;
     the raw identifier token @('r#gen') is printable in both."))
  (print-of-tokens-p (token-code-points token) (list token) edition version))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define token-list-printable-p ((tokens token-listp)
                                (edition rust::editionp)
                                (version rust::versionp))
  :returns (yes/no booleanp)
  :short "Check if every token of a list is printable,
          in an edition and a version."
  (b* ((tokens (token-list-fix tokens)))
    (or (endp tokens)
        (and (token-printable-p (car tokens) edition version)
             (token-list-printable-p (cdr tokens) edition version))))
  :measure (len tokens))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define first-unprintable-token ((tokens token-listp)
                                 (edition rust::editionp)
                                 (version rust::versionp))
  :returns (mv (foundp booleanp) (token tokenp))
  :short "The first token of a list that is not printable,
          in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether there is one."))
  (b* ((tokens (token-list-fix tokens))
       ((when (endp tokens)) (mv nil (irr-token)))
       ((unless (token-printable-p (car tokens) edition version))
        (mv t (car tokens))))
    (first-unprintable-token (cdr tokens) edition version))
  :measure (len tokens)

  ///

  (defret foundp-of-first-unprintable-token
    (equal foundp
           (not (token-list-printable-p tokens edition version)))
    :hints (("Goal"
             :induct t
             :in-theory (enable token-list-printable-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The printers.

(define print-tokens ((tokens token-listp)
                      (edition rust::editionp)
                      (version rust::versionp))
  :returns (text acl2::nat-list-resultp)
  :short "Print a list of tokens, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the plain print of the tokens
     (see @(tsee token-list-plain-print)),
     if it is a print of them in the edition and the version
     (see @(tsee print-of-tokens-p)).
     Otherwise it is an error,
     which holds the first token that is not printable
     (see @(tsee token-printable-p)), if there is one."))
  (b* ((text (token-list-plain-print tokens))
       ((when (print-of-tokens-p text tokens edition version)) text)
       ((mv foundp token) (first-unprintable-token tokens edition version)))
    (if foundp
        (reserrf (list :unprintable-token token))
      (reserrf (list :plain-print-is-not-a-print))))

  ///

  (defret print-of-tokens-p-of-print-tokens
    (implies (not (reserrp text))
             (print-of-tokens-p text tokens edition version)))

  (std::defretd print-tokens-when-not-error
    (implies (not (reserrp text))
             (equal text
                    (token-list-plain-print tokens)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-token-trees ((trees token-tree-listp)
                           (edition rust::editionp)
                           (version rust::versionp))
  :returns (text acl2::nat-list-resultp)
  :short "Print a list of token trees, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the plain print of the token trees
     (see @(tsee token-tree-list-plain-print)),
     if they are well-formed
     and it is a print of them in the edition and the version
     (see @(tsee print-of-token-trees-p)).
     Otherwise it is an error (see @(tsee print-tokens))."))
  (b* (((unless (token-tree-list-wfp trees))
        (reserrf (list :ill-formed-token-trees)))
       (text (print-tokens (token+span-list->token-list
                            (token-tree-list->tokens trees))
                           edition
                           version))
       ((when (reserrp text)) (reserrf-push text)))
    text)

  ///

  (defret print-of-token-trees-p-of-print-token-trees
    (implies (not (reserrp text))
             (print-of-token-trees-p text trees edition version))
    :hints (("Goal" :in-theory (enable print-of-token-trees-p))))

  (std::defretd print-token-trees-when-not-error
    (implies (not (reserrp text))
             (equal text
                    (token-tree-list-plain-print trees)))
    :hints (("Goal"
             :in-theory (enable token-tree-list-plain-print)
             :use (:instance print-tokens-when-not-error
                             (tokens (token+span-list->token-list
                                      (token-tree-list->tokens trees))))))))
