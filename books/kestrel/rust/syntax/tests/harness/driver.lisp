; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../../tokenizer")
(include-book "../../token-tree-builder")
(include-book "../../extra-grammatical-restrictions")
(include-book "../../source-units")
(include-book "../../parser")
(include-book "../../reserved-lifetimes")
(include-book "../../abstract-syntax-derivations")
(include-book "../../printer")
(include-book "../../rustc-abstract-syntax-mapping")
(include-book "../../rustc100-abstract-syntax-mapping")
(include-book "../../rustc-abstract-syntax-spans")
(include-book "../../rustc100-abstract-syntax-spans")
(include-book "rustc-tree")
(include-book "rustc-tree-to-ast")
(include-book "rustc100-tree-to-ast")

(include-book "kestrel/file-io-light/read-objects-from-file" :dir :system)
(include-book "kestrel/file-io-light/write-objects-to-file" :dir :system)

; The ACL2 side of the differential tests of the input layer, the lexer,
; the tokenizer, the token-tree builder, the parser, and the printer
; (see the xdoc topic differential-testing, and README.md in this directory).
; Each entry point reads a file of test inputs
; written by to_acl2.py or by input_format.py,
; runs the front end on each input,
; and writes a file of results, or returns a summary,
; for the comparison scripts in this directory.
; The last three entry points check rustc's syntax tree itself,
; as two programs give it (see rustc-tree.lisp),
; turn it into a value of the fixtypes that mirror it
; (see rustc-tree-to-ast.lisp),
; and compare it with our parser's tree, mapped to rustc's shape
; (see rustc-abstract-syntax-mapping.lisp).
; The functions are not in the manual (:parents nil):
; they are tools for testing, not part of the library.

(local (in-theory (enable abnf::tree-listp-when-result-not-error
                          acl2::nat-listp-when-result-not-error
                          lexemep-when-result-not-error
                          token+span-listp-when-result-not-error
                          lexeme+span-listp-when-result-not-error
                          token-tree-listp-when-result-not-error
                          source-textp-when-result-not-error
                          source-unitp-when-result-not-error
                          typep-when-result-not-error
                          generic-paramsp-when-result-not-error
                          where-clausep-when-result-not-error
                          cratep-when-result-not-error
                          byte-listp-when-result-not-error
                          parsed-unitp-when-result-not-error)))

(defrulel nat-listp-of-nthcdr
  (implies (nat-listp x)
           (nat-listp (nthcdr n x)))
  :induct t
  :enable nthcdr)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Input and output.

; A test is ("id" cp1 cp2 ...): a name and the code points of the input.

(define rv-testp (x)
  :returns (yes/no booleanp)
  :parents nil
  (and (consp x)
       (stringp (car x))
       (nat-listp (cdr x))))

(std::deflist rv-test-listp (x)
  (rv-testp x)
  :parents nil
  :true-listp t
  :elementp-of-nil nil)

; Read the tests from a file, which holds them as a single list.
; If the file cannot be read, or does not hold a list of tests,
; print a message and return no tests.

(define rv-read-tests ((fname stringp) state)
  :returns (mv (tests rv-test-listp) state)
  :parents nil
  (b* (((mv erp objects state) (acl2::read-objects-from-file fname state))
       ((when erp)
        (prog2$ (cw "Cannot open ~x0.~%" fname)
                (mv nil state)))
       (tests (and (consp objects) (car objects)))
       ((unless (rv-test-listp tests))
        (prog2$ (cw "~x0 does not hold a list of tests.~%" fname)
                (mv nil state))))
    (mv tests state))
  ///

  (defrule state-p-of-rv-read-tests
    (implies (and (stringp fname)
                  (state-p state))
             (state-p (mv-nth 1 (rv-read-tests fname state))))))

; Write the results to a file, one object after the other.

(define rv-write ((results true-listp) (fname stringp) state)
  :returns state
  :parents nil
  (b* (((mv & state)
        (acl2::write-objects-to-file results fname 'rv-write state)))
    state))

; The code points of a test of to_acl2.py are those of a piece of a file,
; as written.  rustc reads the file with the input layer's steps,
; of which CRLF normalization applies to a piece that is not at the start.

(define rv-normalize ((nats nat-listp))
  :returns (new-nats nat-listp)
  :parents nil
  (b* (((mv new-nats &) (normalize-crlf nats)))
    new-nats))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Counting token trees as the macros of run_rustc.py do.
; rustc turns an outer doc comment into the tokens of #[doc = "..."]
; and an inner one into those of #![doc = "..."].

; Number of top-level token trees.

(define rv-tt-count ((trees token-tree-listp) (acc natp))
  :returns (count natp :hyp (natp acc))
  :parents nil
  (b* (((when (endp trees)) acc)
       (tree (car trees))
       (n (token-tree-case
           tree
           :leaf (b* ((tok (token+span->token tree.token)))
                   (token-case
                    tok
                    :doc-comment (if (equal tok.style (doc-style-outer)) 2 3)
                    :otherwise 1))
           :delimited 1)))
    (rv-tt-count (cdr trees) (+ acc n))))

; Number of tokens at all depths, a delimited group counting as one
; plus its contents (the --deep count of run_rustc.py):
; that is every token but the closing delimiters.
; This is for tokens that the token-tree builder accepts.

(define rv-deep-count ((tokens token+span-listp) (acc natp))
  :returns (count natp :hyp (natp acc))
  :parents nil
  (b* (((when (endp tokens)) acc)
       (tok (token+span->token (car tokens)))
       (n (token-case
           tok
           :close-delim 0
           :doc-comment (if (equal tok.style (doc-style-outer)) 5 6)
           :otherwise 1)))
    (rv-deep-count (cdr tokens) (+ acc n))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The probe of run_rustc.py puts each input between the parentheses
; of a macro invocation.  So rustc builds token trees from
; the opening parenthesis, the tokens of the input,
; and the closing parenthesis
; (the rest of the probe's file is balanced, and does not affect
; whether there is an error about delimiters, or which is the first).
; We give the token-tree builder the same tokens.

(define rv-probe-tokens ((tokens token+span-listp))
  :returns (probe-tokens token+span-listp)
  :parents nil
  (cons (make-token+span :token (token-open-delim (delim-paren))
                         :span (irr-span))
        (append (token+span-list-fix tokens)
                (list (make-token+span :token (token-close-delim (delim-paren))
                                       :span (irr-span))))))

; The kind of an error of the token-tree builder, named after
; rustc's three errors about delimiters.

(define rv-delim-error ((err reserrp))
  :parents nil
  (b* ((info (fty::reserr->info err))
       (frame (and (consp info) (car info)))
       (payload (and (consp frame) (consp (cdr frame)) (cadr frame)))
       (kind (and (consp payload) (car payload))))
    (case kind
      (:mismatched-closing-delimiter :mismatched)
      (:unclosed-delimiter :unclosed)
      (:unexpected-closing-delimiter :unexpected)
      (t :other))))

; Short inputs: (rv-go in out edition version state) writes, for each test,
; ("id" x), where x is one of the following.
; - :err if the lexer or tokenizer rejects the input.
; - :mismatched, :unclosed, or :unexpected if the token-tree builder
;   rejects the probe's tokens, with that kind of error.
; - :split if the builder accepts the probe's tokens,
;   but the input closes the probe's parenthesis before its end,
;   as ") (" does: the input is not the arguments of the macro,
;   and there is nothing to count
;   (rustc builds the token trees, and reports an error later).
; - Otherwise, the number of top-level token trees of the input.
; It returns the number of tests.

(define rv-run1 ((nats nat-listp)
                 (edition rust::editionp)
                 (version rust::versionp))
  :parents nil
  (b* ((nats (rv-normalize nats))
       (toks (tokenize-rust nats edition version))
       ((when (reserrp toks)) :err)
       (trees (build-token-trees (rv-probe-tokens toks)))
       ((when (reserrp trees)) (rv-delim-error trees))
       ((unless (and (consp trees) (not (consp (cdr trees))))) :split)
       (tree (car trees)))
    (token-tree-case tree
                     :leaf :split
                     :delimited (rv-tt-count tree.trees 0))))

(define rv-run ((tests rv-test-listp)
                (edition rust::editionp)
                (version rust::versionp)
                (acc true-listp))
  :returns (results true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp tests)
      (revappend acc nil)
    (rv-run (cdr tests)
            edition
            version
            (cons (list (caar tests) (rv-run1 (cdar tests) edition version))
                  acc)))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go ((in stringp)
               (out stringp)
               (edition rust::editionp)
               (version rust::versionp)
               state)
  :returns (mv (n natp) state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       (state (rv-write (rv-run tests edition version nil) out state)))
    (mv (len tests) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Whole files: (rv-go-files in out version state) writes, for each file,
; ("id" n) with the deep token count, ("id" :unbal),
; ("id" (:tokerr)) if only the tokenizer rejects the file, or
; ("id" (:lexerr before at)) with up to 20 code points before
; and 30 code points at the place where lexing stops.
; It returns the number of files.

(define rv-file1 ((nats nat-listp) (version rust::versionp))
  :parents nil
  (b* ((nats (rv-normalize nats))
       ((mv & rest) (lex-*-lexeme (identifier-unicode-version version) nats))
       ((when (consp rest))
        (b* ((pos (nfix (- (len nats) (len rest)))))
          (list :lexerr
                (take (min 20 pos) (nthcdr (nfix (- pos 20)) nats))
                (take (min 30 (len rest)) rest))))
       (toks (tokenize-rust nats (rust::edition-2021) version))
       ((when (reserrp toks)) (list :tokerr))
       ((when (reserrp (build-token-trees toks))) :unbal))
    (rv-deep-count toks 0)))

(define rv-files ((tests rv-test-listp)
                  (version rust::versionp)
                  (acc true-listp))
  :returns (results true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp tests)
      (revappend acc nil)
    (rv-files (cdr tests)
              version
              (cons (list (caar tests) (rv-file1 (cdar tests) version)) acc)))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-files ((in stringp) (out stringp) (version rust::versionp) state)
  :returns (mv (n natp) state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       (state (rv-write (rv-files tests version nil) out state)))
    (mv (len tests) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lexer against its specification: (rv-go-spec in version state)
; returns a list of the number of inputs that lex, and the ids of those
; among them whose lexeme CSTs violate an executable conjunct of lexing-okp,
; that is, every conjunct except maximal munch,
; in the version of Unicode of the version of Rust.
; There should be no such ids.

(define rv-spec-okp ((ver unicode::versionp)
                     (trees abnf::tree-listp)
                     (input nat-listp))
  :returns (yes/no booleanp)
  :parents nil
  (or (endp trees)
      (b* ((tree (car trees))
           (rest (nthcdr (len (abnf::tree->string tree)) input)))
        (and (lexeme-cst-okp ver tree)
             (lexeme-cst-doc-comment-cr-okp tree)
             (lexeme-cst-unicode-escapes-okp tree)
             (lexeme-cst-float-period-okp ver tree rest)
             (lexeme-cst-reserved-number-okp ver tree rest)
             (lexeme-cst-reserved-prefix-okp tree rest)
             (lexeme-cst-literal-underscore-okp tree rest)
             (lexeme-cst-lifetime-quote-okp tree rest)
             (lexeme-cst-unclosed-comment-okp tree rest)
             (rv-spec-okp ver (cdr trees) rest)))))

(define rv-spec ((ver unicode::versionp)
                 (tests rv-test-listp)
                 (n natp)
                 (bad true-listp))
  :returns (mv (n-lexed natp :hyp (natp n))
               (bad-ids true-listp :hyp (true-listp bad)))
  :parents nil
  (if (endp tests)
      (mv n (revappend bad nil))
    (b* ((nats (rv-normalize (cdar tests)))
         (trees (lexemize-rust ver nats)))
      (cond ((reserrp trees) (rv-spec ver (cdr tests) n bad))
            ((rv-spec-okp ver trees nats) (rv-spec ver (cdr tests) (1+ n) bad))
            (t (rv-spec ver (cdr tests) (1+ n) (cons (caar tests) bad))))))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-spec ((in stringp) (version rust::versionp) state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       ((mv n bad)
        (rv-spec (identifier-unicode-version version) tests 0 nil)))
    (mv (list n bad) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tokenizer against its specification:
; (rv-go-tokenization in edition version state) returns a list of
; the number of inputs that lex, the number of those that tokenize,
; and the ids of the inputs that lex
; on which the tokenizer and the specification differ.
; The tokenizer, applied to the lexer's CSTs, should fail
; exactly when tokenization-conditions-okp does not hold of them:
; a raw identifier or a raw lifetime with an excluded name [SC5],
; or, in edition 2024, a reserved guard [SC15].
; And the token that it makes of a lexeme should be a keyword token
; exactly when keyword-lexeme-cst-p holds of the lexeme [SC6].
; There should be no such ids.

(define rv-keywords-okp ((trees abnf::tree-listp)
                         (edition rust::editionp)
                         (version rust::versionp))
  :returns (yes/no booleanp)
  :parents nil
  (or (endp trees)
      (b* ((tree (car trees))
           (lexeme (abs-lexeme tree edition version)))
        (and (or (reserrp lexeme)
                 (iff (and (lexeme-case lexeme :token)
                           (token-case (lexeme-token->token lexeme)
                                       :keyword))
                      (keyword-lexeme-cst-p tree edition)))
             (rv-keywords-okp (cdr trees) edition version)))))

(define rv-tokenization ((tests rv-test-listp)
                         (edition rust::editionp)
                         (version rust::versionp)
                         (n-lexed natp)
                         (n-tokenized natp)
                         (bad true-listp))
  :returns (mv (n-lexed natp :hyp (natp n-lexed))
               (n-tokenized natp :hyp (natp n-tokenized))
               (bad-ids true-listp :hyp (true-listp bad)))
  :parents nil
  (if (endp tests)
      (mv n-lexed n-tokenized (revappend bad nil))
    (b* ((nats (rv-normalize (cdar tests)))
         (trees (lexemize-rust (identifier-unicode-version version) nats))
         ((when (reserrp trees))
          (rv-tokenization (cdr tests) edition version n-lexed n-tokenized bad))
         (tokenizes (not (reserrp (lexeme-csts-to-lexemes trees 0
                                                          edition version))))
         (okp (and (iff tokenizes
                        (tokenization-conditions-okp trees nats edition))
                   (rv-keywords-okp trees edition version))))
      (rv-tokenization (cdr tests)
                       edition
                       version
                       (1+ n-lexed)
                       (if tokenizes (1+ n-tokenized) n-tokenized)
                       (if okp bad (cons (caar tests) bad)))))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-tokenization ((in stringp)
                            (edition rust::editionp)
                            (version rust::versionp)
                            state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       ((mv n-lexed n-tokenized bad)
        (rv-tokenization tests edition version 0 0 nil)))
    (mv (list n-lexed n-tokenized bad) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Token boundaries: (rv-go-bounds in out version state) writes, for each test,
; ("id" :err), ("id" :unbal), or ("id" (start . end) ...) with the
; code-point offsets of each token in the input (end exclusive),
; which are the start and the end of its span,
; in edition 2024, the one that the Reference's rules correspond to.
; compare_bounds.py compares them with the tokens of the Reference's
; interpreter (reference-driver).  It returns the number of tests.

(define rv-bounds-aux ((tokens token+span-listp) (acc true-listp))
  :returns (bounds true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp tokens)
      (revappend acc nil)
    (b* ((span (token+span->span (car tokens))))
      (rv-bounds-aux (cdr tokens)
                     (cons (cons (span->start span) (span->end span))
                           acc)))))

(define rv-bounds1 ((nats nat-listp) (version rust::versionp))
  :parents nil
  (b* ((nats (rv-normalize nats))
       (toks (tokenize-rust nats (rust::edition-2024) version))
       ((when (reserrp toks)) :err)
       ((when (reserrp (build-token-trees toks))) :unbal))
    (rv-bounds-aux toks nil)))

(define rv-bounds ((tests rv-test-listp)
                   (version rust::versionp)
                   (acc true-listp))
  :returns (results true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp tests)
      (revappend acc nil)
    (rv-bounds (cdr tests)
               version
               (cons (cons (caar tests) (rv-bounds1 (cdar tests) version))
                     acc)))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-bounds ((in stringp) (out stringp) (version rust::versionp) state)
  :returns (mv (n natp) state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       (state (rv-write (rv-bounds tests version nil) out state)))
    (mv (len tests) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Kinds of lexemes: (rv-go-kinds in out edition version state) writes,
; for each test,
; ("id" . :err) if the lexer or the tokenizer rejects the input, or
; ("id" (kind start end suffix hashes) ...) with, for each lexeme,
; whitespace and comments included:
; its kind, named as rustc-lexer-driver names the kinds of rustc's tokens;
; the code-point offsets of its start and end in the input (end exclusive);
; for a literal, the offset where its suffix starts (its end if it has none);
; and for a raw string literal, its number of #.
; The last two are nil for the other lexemes.
; compare_kinds.py compares them with the tokens of rustc's lexer.
; It returns the number of tests.

; The number of code points of a string that holds UTF-8,
; as the strings in tokens do.

(define rv-code-point-length ((string stringp))
  :returns (n natp)
  :parents nil
  (b* ((nats (utf-8-string-to-code-points string)))
    (if (reserrp nats) 0 (len nats))))

(define rv-lit-kind ((lit litp))
  :parents nil
  (lit-case lit
            :int (b* ((radix (int-lit->radix lit.int)))
                   (radix-case radix
                               :dec :int-dec
                               :bin :int-bin
                               :oct :int-oct
                               :hex :int-hex))
            :float :float
            :char (if (char-lit->byte lit.char) :byte :char)
            :str (b* (((str-lit str) lit.str))
                   (str-kind-case str.kind
                                  :plain (if str.raw :raw-str :str)
                                  :byte (if str.raw :raw-byte-str :byte-str)
                                  :c (if str.raw :raw-c-str :c-str)))))

(define rv-lit-suffix ((lit litp))
  :returns (suffix stringp)
  :parents nil
  (lit-case lit
            :int (int-lit->suffix lit.int)
            :float (float-lit->suffix lit.float)
            :char (char-lit->suffix lit.char)
            :str (str-lit->suffix lit.str)))

(define rv-lexeme-kind ((lexeme lexemep))
  :parents nil
  (lexeme-case
   lexeme
   :token (b* ((tok lexeme.token))
            (token-case
             tok
             :ident (if tok.raw :raw-ident :ident)
             :keyword :keyword
             :lifetime (if tok.raw :raw-lifetime :lifetime)
             :lit (rv-lit-kind tok.lit)
             :punct :punct
             :open-delim :open-delim
             :close-delim :close-delim
             :doc-comment (if (doc-style-case tok.style :outer t :inner nil)
                              (if tok.block :doc-outer-block :doc-outer-line)
                            (if tok.block :doc-inner-block :doc-inner-line))))
   :whitespace :whitespace
   :comment (if lexeme.block :block-comment :line-comment)
   :shebang :shebang))

(define rv-kinds-aux ((lexemes lexeme+span-listp) (acc true-listp))
  :returns (kinds true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp lexemes)
      (revappend acc nil)
    (b* (((lexeme+span lexeme) (car lexemes))
         (start (span->start lexeme.span))
         (end (span->end lexeme.span))
         (lit (and (lexeme-case lexeme.lexeme :token)
                   (token-case (lexeme-token->token lexeme.lexeme) :lit)
                   (token-lit->lit (lexeme-token->token lexeme.lexeme))))
         (suffix (and lit (- end (rv-code-point-length (rv-lit-suffix lit)))))
         (hashes (and lit
                      (lit-case lit :str)
                      (str-lit->raw (lit-str->str lit)))))
      (rv-kinds-aux (cdr lexemes)
                    (cons (list (rv-lexeme-kind lexeme.lexeme) start end suffix hashes)
                          acc)))))

(define rv-kinds1 ((nats nat-listp)
                   (edition rust::editionp)
                   (version rust::versionp))
  :parents nil
  (b* ((nats (rv-normalize nats))
       (trees (lexemize-rust (identifier-unicode-version version) nats))
       ((when (reserrp trees)) :err)
       (lexemes (lexeme-csts-to-lexemes trees 0 edition version))
       ((when (reserrp lexemes)) :err))
    (rv-kinds-aux lexemes nil)))

(define rv-kinds ((tests rv-test-listp)
                  (edition rust::editionp)
                  (version rust::versionp)
                  (acc true-listp))
  :returns (results true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp tests)
      (revappend acc nil)
    (rv-kinds (cdr tests)
              edition
              version
              (cons (cons (caar tests) (rv-kinds1 (cdar tests) edition version))
                    acc)))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-kinds ((in stringp)
                     (out stringp)
                     (edition rust::editionp)
                     (version rust::versionp)
                     state)
  :returns (mv (n natp) state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       (state (rv-write (rv-kinds tests edition version nil) out state)))
    (mv (len tests) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Keywords: (rv-go-keywords in out version state) reads a list of words
; (strings in ASCII, written by keywords.py) and writes, for each word w,
; ("w" tok raw class tok raw class), for the editions 2021 and 2024:
; the kind of the token that the tokenizer makes of w
; (:keyword, :ident, :punct, or :other),
; or :err if it rejects w, or :not-one-token;
; the same for r#w, a raw identifier being :raw-ident;
; and the class of w in the keyword tables
; (:strict, :reserved, :weak, or nil).
; keywords.py compares them with rustc's table of symbols and with rustc.
; It returns the number of words.

(define rv-token-kind-of ((text stringp)
                          (edition rust::editionp)
                          (version rust::versionp))
  :parents nil
  (b* ((nats (utf-8-string-to-code-points text))
       ((when (reserrp nats)) :not-utf-8)
       (toks (tokenize-rust nats edition version))
       ((when (reserrp toks)) :err)
       ((unless (and (consp toks) (endp (cdr toks)))) :not-one-token)
       (tok (token+span->token (car toks))))
    (token-case tok
                :ident (if tok.raw :raw-ident :ident)
                :keyword :keyword
                :punct :punct
                :otherwise :other)))

(define rv-keyword-class ((word stringp) (edition rust::editionp))
  :parents nil
  (cond ((strict-keyword-p word edition) :strict)
        ((reserved-keyword-p word edition) :reserved)
        ((weak-keyword-p word) :weak)
        (t nil)))

(define rv-keywords1 ((word stringp)
                      (edition rust::editionp)
                      (version rust::versionp))
  :returns (results true-listp)
  :parents nil
  (list (rv-token-kind-of word edition version)
        (rv-token-kind-of (str::cat "r#" word) edition version)
        (rv-keyword-class word edition)))

(define rv-keywords ((words string-listp)
                     (version rust::versionp)
                     (acc true-listp))
  :returns (results true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp words)
      (revappend acc nil)
    (rv-keywords (cdr words)
                 version
                 (cons (cons (car words)
                             (append (rv-keywords1 (car words)
                                                   (rust::edition-2021)
                                                   version)
                                     (rv-keywords1 (car words)
                                                   (rust::edition-2024)
                                                   version)))
                       acc))))

(define rv-go-keywords ((in stringp)
                        (out stringp)
                        (version rust::versionp)
                        state)
  :returns (mv (n natp) state)
  :parents nil
  (b* (((mv erp objects state) (acl2::read-objects-from-file in state))
       (words (and (not erp) (consp objects) (car objects)))
       ((unless (string-listp words))
        (prog2$ (cw "~x0 does not hold a list of strings.~%" in)
                (mv 0 state)))
       (state (rv-write (rv-keywords words version nil) out state)))
    (mv (len words) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lexemes against the text: (rv-go-reprint in edition version state)
; returns
; a list of the number of inputs that lex and tokenize,
; and the ids of those among them whose lexemes, with their spans,
; do not tile the input (see lexeme+span-list-tiles-p):
; some lexeme does not give back, from its components,
; the code points at its span.
; There should be no such ids:
; that the lexemes tile the input is proved
; (see lexeme+span-list-tiles-p-of-lexeme-csts-to-lexemes);
; here the predicate is run, on inputs that are not whole files.

(define rv-reprint ((tests rv-test-listp)
                    (edition rust::editionp)
                    (version rust::versionp)
                    (n natp)
                    (bad true-listp))
  :returns (mv (n-tokenized natp :hyp (natp n))
               (bad-ids true-listp :hyp (true-listp bad)))
  :parents nil
  (if (endp tests)
      (mv n (revappend bad nil))
    (b* ((nats (rv-normalize (cdar tests)))
         (trees (lexemize-rust (identifier-unicode-version version) nats))
         ((when (reserrp trees)) (rv-reprint (cdr tests) edition version n bad))
         (lexemes (lexeme-csts-to-lexemes trees 0 edition version))
         ((when (reserrp lexemes))
          (rv-reprint (cdr tests) edition version n bad)))
      (rv-reprint (cdr tests)
                  edition
                  version
                  (1+ n)
                  (if (lexeme+span-list-tiles-p lexemes nats 0)
                      bad
                    (cons (caar tests) bad)))))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-reprint ((in stringp)
                       (edition rust::editionp)
                       (version rust::versionp)
                       state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       ((mv n bad) (rv-reprint tests edition version 0 nil)))
    (mv (list n bad) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The input layer: (rv-go-input in out edition version state) reads the tests
; of input_format.py, in which the naturals of a test are
; the bytes of a whole file, and writes, for each test, ("id" x n),
; where n is the length of the shebang that the file starts with
; (0 if it starts with none, or if x is :utf8),
; and x is one of the following.
; - :utf8 if the bytes are not valid UTF-8.
; - :err if the lexer or tokenizer rejects the file.
; - :reprint if the lexer and the tokenizer accept the file
;   but there is no source unit: the lexemes do not give back the text.
;   This should not happen.
; - :mismatched, :unclosed, or :unexpected if the token-tree builder
;   rejects the tokens of the file, with that kind of error.
; - :ok otherwise.
; It returns the number of tests.

(define rv-input1 ((bytes nat-listp)
                   (edition rust::editionp)
                   (version rust::versionp))
  :parents nil
  (b* (((unless (byte-listp bytes)) (list :not-bytes 0))
       (source (source-text-from-bytes bytes))
       ((when (reserrp source)) (list :utf8 0))
       (text (source-text->text source))
       (shebang (shebang-length text))
       (unit (source-unit-from-source-text source edition version "t"))
       ((when (reserrp unit))
        (b* ((trees (lexemize-rust (identifier-unicode-version version)
                                   (nthcdr shebang text)))
             ((when (reserrp trees)) (list :err shebang))
             (lexemes (lexeme-csts-to-lexemes trees shebang edition version))
             ((when (reserrp lexemes)) (list :err shebang)))
          (list :reprint shebang)))
       (trees (source-unit-token-trees unit))
       ((when (reserrp trees)) (list (rv-delim-error trees) shebang)))
    (list :ok shebang)))

(define rv-input ((tests rv-test-listp)
                  (edition rust::editionp)
                  (version rust::versionp)
                  (acc true-listp))
  :returns (results true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp tests)
      (revappend acc nil)
    (rv-input (cdr tests)
              edition
              version
              (cons (cons (caar tests)
                          (rv-input1 (cdar tests) edition version))
                    acc)))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-input ((in stringp)
                     (out stringp)
                     (edition rust::editionp)
                     (version rust::versionp)
                     state)
  :returns (mv (n natp) state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       (state (rv-write (rv-input tests edition version nil) out state)))
    (mv (len tests) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Parsing: (rv-go-parse in out edition version state) reads the tests
; that to_acl2.py makes of the inputs of gen_parse_tests.py,
; in which each test is ("id" place cp1 cp2 ...),
; and writes, for each test, ("id" x), where x is one of the following.
; - :lex if the lexer or the tokenizer rejects the input.
; - :print-tokens if the tokens of the input are not printed:
;   their plain print does not have them as its tokens (see print-tokens).
;   This should not happen.
; - :unbal if the token-tree builder rejects its tokens.
; - :parse if the parser returns an error, or does not use all the trees.
; - :glue, :grammatical, :reparse, :derivation, or :print
;   if the parser returns a tree on which that check fails.
;   The first four checks are those of the tests in tests/parser.lisp:
;   the tokens of the tree glue to the input,
;   and the token trees that it holds are those of the input
;   (see marked-token-tree-list-glues-p);
;   the tree is grammatical, followed by what follows it in the probe;
;   the parser returns the same tree, modulo node information,
;   from the tree's own token trees;
;   and the derivation of the tree matches the grammar,
;   with the tokens of the tree as its leaves.
;   The last one is that the token trees of the tree are printed
;   (see print-token-trees), and that the parser returns the same tree,
;   modulo node information, from the token trees of the text;
;   for a crate, it is that the crate is printed (see print-crate),
;   which checks that the text is a print of the crate and parses to it,
;   and it comes after the checks of reserved lifetimes and of the version,
;   since a crate that fails one is not printed.
;   This should not happen.
; - :reserved if the tree passes those checks and has a lifetime or a label
;   whose name is reserved in the edition (see reserved-lifetimes.lisp):
;   the input is rejected, as it is by the entry points of the parser.
; - :restricted if the tree passes those checks
;   and has a construct that the version, in the edition, does not allow
;   (see version-restrictions.lisp):
;   the input is rejected, as it is by the entry points of the parser.
; - :ok otherwise.
; - :place if the place is not one of those below.
; The place is where the probe of run_rustc_parse.py puts the input,
; so it says what the input is parsed as, and what follows it:
; for :type, a type, followed by ;
; for :type-no-bounds, a type where bounds are not allowed, followed by ;
; for :generic-params, generic parameters;
; for :where-clause, a where clause, followed by {};
; for :pattern, a pattern, followed by => {};
; for :pattern-no-top-alt, a pattern without alternatives at the top,
; followed by ;
; for :expression, an expression, followed by ;
; for :statements, the statements of a block, which are parsed,
; and checked, as a block in braces;
; for :items, the inner attributes and items of a module,
; which are parsed, and checked, as a crate;
; for :trait-items, :impl-items, and :extern-items,
; the items of a trait, of an implementation, and of an extern block,
; which are parsed, and checked, as a crate with that item.
; It returns the number of tests.

(define rv-parse-testp (x)
  :returns (yes/no booleanp)
  :parents nil
  (and (consp x)
       (stringp (car x))
       (consp (cdr x))
       (symbolp (cadr x))
       (nat-listp (cddr x))))

(std::deflist rv-parse-test-listp (x)
  (rv-parse-testp x)
  :parents nil
  :true-listp t
  :elementp-of-nil nil)

(define rv-read-parse-tests ((fname stringp) state)
  :returns (mv (tests rv-parse-test-listp) state)
  :parents nil
  (b* (((mv erp objects state) (acl2::read-objects-from-file fname state))
       ((when erp)
        (prog2$ (cw "Cannot open ~x0.~%" fname)
                (mv nil state)))
       (tests (and (consp objects) (car objects)))
       ((unless (rv-parse-test-listp tests))
        (prog2$ (cw "~x0 does not hold a list of tests of the parser.~%" fname)
                (mv nil state))))
    (mv tests state))
  ///

  (defrule state-p-of-rv-read-parse-tests
    (implies (and (stringp fname)
                  (state-p state))
             (state-p (mv-nth 1 (rv-read-parse-tests fname state))))))

; The token trees that follow the input in the probes.

(define rv-semicolon ()
  :returns (trees token-tree-listp)
  :parents nil
  (list (token-tree-leaf (make-token+span :token (token-punct ";")
                                          :span (irr-span)))))

(define rv-braces ()
  :returns (trees token-tree-listp)
  :parents nil
  (list (make-token-tree-delimited :delim (delim-brace)
                                   :open-span (irr-span)
                                   :trees nil
                                   :close-span (irr-span))))

(define rv-fat-arrow-braces ()
  :returns (trees token-tree-listp)
  :parents nil
  (cons (token-tree-leaf (make-token+span :token (token-punct "=>")
                                          :span (irr-span)))
        (rv-braces)))

; The code points of the texts of tokens, put together.

(define rv-token-codes ((tokens token+span-listp))
  :returns (codes nat-listp)
  :parents nil
  (if (endp tokens)
      nil
    (append (lexeme-code-points
             (lexeme-token (token+span->token (car tokens))))
            (rv-token-codes (cdr tokens)))))

; Whether a derivation matches a rule of the grammar,
; and its string is the code points of the tokens of the token trees.

(define rv-derivation-okp ((tree abnf::treep)
                           (rule stringp)
                           (trees token-tree-listp))
  :returns (yes/no booleanp)
  :parents nil
  (and (derivation-matches-p tree rule)
       (equal (abnf::tree->string tree)
              (rv-token-codes (token-tree-list->tokens trees)))))

; The token trees of the print of token trees:
; the token trees are printed (see print-token-trees),
; which checks that the text has their tokens,
; and the result is the token trees of the text, with their spans in it.
; The first result is nil if the token trees are not printed.

(define rv-printed-trees ((trees token-tree-listp)
                          (edition rust::editionp)
                          (version rust::versionp))
  :returns (mv (okp booleanp) (printed token-tree-listp))
  :parents nil
  (b* ((text (print-token-trees trees edition version))
       ((when (reserrp text)) (mv nil nil))
       (printed (text-token-trees text edition version))
       ((when (reserrp printed)) (mv nil nil)))
    (mv t printed)))

; The checks of the parsing of each kind of construct.
; The tokens are those of the input, whose token trees are the trees,
; for the check of the version (see impl-lifetime-restricted).

(define rv-parse-type ((trees token-tree-listp)
                       (allow-plus booleanp)
                       (follow token-tree-listp)
                       (edition rust::editionp)
                       (version rust::versionp)
                       (tokens token+span-listp))
  :parents nil
  (b* (((mv ty & rest) (parse-type allow-plus trees))
       ((when (or (reserrp ty) (consp rest))) :parse)
       (ty-trees (type-plain-token-trees ty))
       ((unless (marked-token-tree-list-glues-p (type-token-trees ty) trees))
        :glue)
       ((unless (type-grammaticalp ty allow-plus follow)) :grammatical)
       ((mv ty2 & rest2) (parse-type allow-plus ty-trees))
       ((unless (and (not (reserrp ty2))
                     (atom rest2)
                     (equal (type-erase-info ty2) (type-erase-info ty))))
        :reparse)
       ((unless (rv-derivation-okp (type-derivation ty allow-plus)
                                   (if allow-plus "type" "type-no-bounds")
                                   ty-trees))
        :derivation)
       ((mv okp printed) (rv-printed-trees ty-trees edition version))
       ((unless okp) :print)
       ((mv ty3 & rest3) (parse-type allow-plus printed))
       ((unless (and (not (reserrp ty3))
                     (atom rest3)
                     (equal (type-erase-info ty3) (type-erase-info ty))))
        :print)
       ((when (type-reserved-lifetimes ty edition)) :reserved)
       ((when (type-version-restrictions ty version edition tokens))
        :restricted))
    :ok))

(define rv-parse-generic-params ((trees token-tree-listp)
                                 (edition rust::editionp)
                                 (version rust::versionp)
                                 (tokens token+span-listp))
  :parents nil
  (b* (((mv params & rest) (parse-generic-params trees))
       ((when (or (reserrp params) (consp rest))) :parse)
       (params-trees (generic-params-plain-token-trees params))
       ((unless (marked-token-tree-list-glues-p
                 (generic-params-token-trees params)
                 trees))
        :glue)
       ((unless (generic-params-grammaticalp params)) :grammatical)
       ((mv params2 & rest2) (parse-generic-params params-trees))
       ((unless (and (not (reserrp params2))
                     (atom rest2)
                     (equal (generic-params-erase-info params2)
                            (generic-params-erase-info params))))
        :reparse)
       ((unless (rv-derivation-okp (generic-params-derivation params)
                                   "generic-params"
                                   params-trees))
        :derivation)
       ((mv okp printed) (rv-printed-trees params-trees edition version))
       ((unless okp) :print)
       ((mv params3 & rest3) (parse-generic-params printed))
       ((unless (and (not (reserrp params3))
                     (atom rest3)
                     (equal (generic-params-erase-info params3)
                            (generic-params-erase-info params))))
        :print)
       ((when (generic-params-reserved-lifetimes params edition)) :reserved)
       ((when (generic-params-version-restrictions params version edition
                                                   tokens))
        :restricted))
    :ok))

(define rv-parse-where-clause ((trees token-tree-listp)
                               (follow token-tree-listp)
                               (edition rust::editionp)
                               (version rust::versionp)
                               (tokens token+span-listp))
  :parents nil
  (b* (((mv clause & rest) (parse-where-clause trees))
       ((when (or (reserrp clause) (consp rest))) :parse)
       (clause-trees (where-clause-plain-token-trees clause))
       ((unless (marked-token-tree-list-glues-p
                 (where-clause-token-trees clause)
                 trees))
        :glue)
       ((unless (where-clause-grammaticalp clause follow)) :grammatical)
       ((mv clause2 & rest2) (parse-where-clause clause-trees))
       ((unless (and (not (reserrp clause2))
                     (atom rest2)
                     (equal (where-clause-erase-info clause2)
                            (where-clause-erase-info clause))))
        :reparse)
       ((unless (rv-derivation-okp (where-clause-derivation clause)
                                   "where-clause"
                                   clause-trees))
        :derivation)
       ((mv okp printed) (rv-printed-trees clause-trees edition version))
       ((unless okp) :print)
       ((mv clause3 & rest3) (parse-where-clause printed))
       ((unless (and (not (reserrp clause3))
                     (atom rest3)
                     (equal (where-clause-erase-info clause3)
                            (where-clause-erase-info clause))))
        :print)
       ((when (where-clause-reserved-lifetimes clause edition)) :reserved)
       ((when (where-clause-version-restrictions clause version edition
                                                 tokens))
        :restricted))
    :ok))

(define rv-parse-pattern ((trees token-tree-listp)
                          (follow token-tree-listp)
                          (edition rust::editionp)
                          (version rust::versionp)
                          (tokens token+span-listp))
  :parents nil
  (b* (((mv pattern & rest) (parse-pattern trees))
       ((when (or (reserrp pattern) (consp rest))) :parse)
       (pattern-trees (pattern-plain-token-trees pattern))
       ((unless (marked-token-tree-list-glues-p (pattern-token-trees pattern)
                                                trees))
        :glue)
       ((unless (pattern-grammaticalp pattern follow)) :grammatical)
       ((mv pattern2 & rest2) (parse-pattern pattern-trees))
       ((unless (and (not (reserrp pattern2))
                     (atom rest2)
                     (equal (pattern-erase-info pattern2)
                            (pattern-erase-info pattern))))
        :reparse)
       ((unless (rv-derivation-okp (pattern-derivation pattern)
                                   "pattern"
                                   pattern-trees))
        :derivation)
       ((mv okp printed) (rv-printed-trees pattern-trees edition version))
       ((unless okp) :print)
       ((mv pattern3 & rest3) (parse-pattern printed))
       ((unless (and (not (reserrp pattern3))
                     (atom rest3)
                     (equal (pattern-erase-info pattern3)
                            (pattern-erase-info pattern))))
        :print)
       ((when (pattern-reserved-lifetimes pattern edition)) :reserved)
       ((when (pattern-version-restrictions pattern version edition tokens))
        :restricted))
    :ok))

(define rv-parse-pattern-no-top-alt ((trees token-tree-listp)
                                     (follow token-tree-listp)
                                     (edition rust::editionp)
                                     (version rust::versionp)
                                     (tokens token+span-listp))
  :parents nil
  (b* (((mv pattern & rest) (parse-pattern-no-top-alt trees))
       ((when (or (reserrp pattern) (consp rest))) :parse)
       (pattern-trees (pattern-no-top-alt-plain-token-trees pattern))
       ((unless (marked-token-tree-list-glues-p
                 (pattern-no-top-alt-token-trees pattern)
                 trees))
        :glue)
       ((unless (pattern-no-top-alt-grammaticalp pattern follow)) :grammatical)
       ((mv pattern2 & rest2) (parse-pattern-no-top-alt pattern-trees))
       ((unless (and (not (reserrp pattern2))
                     (atom rest2)
                     (equal (pattern-no-top-alt-erase-info pattern2)
                            (pattern-no-top-alt-erase-info pattern))))
        :reparse)
       ((unless (rv-derivation-okp (pattern-no-top-alt-derivation pattern)
                                   "pattern-no-top-alt"
                                   pattern-trees))
        :derivation)
       ((mv okp printed) (rv-printed-trees pattern-trees edition version))
       ((unless okp) :print)
       ((mv pattern3 & rest3) (parse-pattern-no-top-alt printed))
       ((unless (and (not (reserrp pattern3))
                     (atom rest3)
                     (equal (pattern-no-top-alt-erase-info pattern3)
                            (pattern-no-top-alt-erase-info pattern))))
        :print)
       ((when (pattern-no-top-alt-reserved-lifetimes pattern edition))
        :reserved)
       ((when (pattern-no-top-alt-version-restrictions pattern version edition
                                                       tokens))
        :restricted))
    :ok))

(define rv-parse-expression ((trees token-tree-listp)
                             (follow token-tree-listp)
                             (edition rust::editionp)
                             (version rust::versionp)
                             (tokens token+span-listp))
  :parents nil
  (b* (((mv expr & rest) (parse-expression trees))
       ((when (or (reserrp expr) (consp rest))) :parse)
       (expr-trees (expression-plain-token-trees expr))
       ((unless (marked-token-tree-list-glues-p (expression-token-trees expr)
                                                trees))
        :glue)
       ((unless (expression-grammaticalp expr (top-position) (no-restrictions)
                                         follow))
        :grammatical)
       ((mv expr2 & rest2) (parse-expression expr-trees))
       ((unless (and (not (reserrp expr2))
                     (atom rest2)
                     (equal (expression-erase-info expr2)
                            (expression-erase-info expr))))
        :reparse)
       ((unless (rv-derivation-okp (expression-derivation expr)
                                   "expression"
                                   expr-trees))
        :derivation)
       ((mv okp printed) (rv-printed-trees expr-trees edition version))
       ((unless okp) :print)
       ((mv expr3 & rest3) (parse-expression printed))
       ((unless (and (not (reserrp expr3))
                     (atom rest3)
                     (equal (expression-erase-info expr3)
                            (expression-erase-info expr))))
        :print)
       ((when (expression-reserved-lifetimes expr edition)) :reserved)
       ((when (expression-version-restrictions expr version edition tokens))
        :restricted))
    :ok))

(define rv-parse-statements ((trees token-tree-listp)
                             (edition rust::editionp)
                             (version rust::versionp)
                             (tokens token+span-listp))
  :parents nil
  (b* ((input (list (make-token-tree-delimited :delim (delim-brace)
                                               :open-span (irr-span)
                                               :trees trees
                                               :close-span (irr-span))))
       ((mv block & rest) (parse-block-expression input))
       ((when (or (reserrp block) (consp rest))) :parse)
       (block-trees (block-expression-plain-token-trees block))
       ((unless (marked-token-tree-list-glues-p
                 (block-expression-token-trees block)
                 input))
        :glue)
       ((unless (block-expression-grammaticalp block)) :grammatical)
       ((mv block2 & rest2) (parse-block-expression block-trees))
       ((unless (and (not (reserrp block2))
                     (atom rest2)
                     (equal (block-expression-erase-info block2)
                            (block-expression-erase-info block))))
        :reparse)
       ((unless (rv-derivation-okp (block-expression-derivation block)
                                   "block-expression"
                                   block-trees))
        :derivation)
       ((mv okp printed) (rv-printed-trees block-trees edition version))
       ((unless okp) :print)
       ((mv block3 & rest3) (parse-block-expression printed))
       ((unless (and (not (reserrp block3))
                     (atom rest3)
                     (equal (block-expression-erase-info block3)
                            (block-expression-erase-info block))))
        :print)
       ((when (block-expression-reserved-lifetimes block edition)) :reserved)
       ((when (block-expression-version-restrictions block version edition
                                                     tokens))
        :restricted))
    :ok))

(define rv-parse-crate ((trees token-tree-listp)
                        (edition rust::editionp)
                        (version rust::versionp)
                        (tokens token+span-listp))
  :parents nil
  (b* ((crate (parse-crate trees))
       ((when (reserrp crate)) :parse)
       (crate-trees (crate-plain-token-trees crate))
       ((unless (marked-token-tree-list-glues-p (crate-token-trees crate)
                                                trees))
        :glue)
       ((unless (crate-grammaticalp crate)) :grammatical)
       (crate2 (parse-crate crate-trees))
       ((unless (and (not (reserrp crate2))
                     (equal (crate-erase-info crate2)
                            (crate-erase-info crate))))
        :reparse)
       ((unless (rv-derivation-okp (crate-derivation crate)
                                   "crate"
                                   crate-trees))
        :derivation)
       ((when (crate-reserved-lifetimes crate edition)) :reserved)
       ((when (crate-version-restrictions crate version edition tokens))
        :restricted)
       ((when (reserrp (print-crate crate edition version))) :print))
    :ok))

; The items of a trait, of an implementation, and of an extern block
; are parsed, and checked, as a crate with that item,
; whose group in braces holds the token trees of the input.

(define rv-parse-braced-items ((before stringp)
                               (trees token-tree-listp)
                               (edition rust::editionp)
                               (version rust::versionp)
                               (tokens token+span-listp))
  :parents nil
  (b* ((toks (tokenize-rust-from-string before edition version))
       ((when (reserrp toks)) :lex)
       (before-trees (build-token-trees toks))
       ((when (reserrp before-trees)) :unbal))
    (rv-parse-crate
     (append before-trees
             (list (make-token-tree-delimited :delim (delim-brace)
                                              :open-span (irr-span)
                                              :trees trees
                                              :close-span (irr-span))))
     edition
     version
     tokens)))

(define rv-parse1 ((place symbolp)
                   (nats nat-listp)
                   (edition rust::editionp)
                   (version rust::versionp))
  :parents nil
  (b* ((nats (rv-normalize nats))
       (toks (tokenize-rust nats edition version))
       ((when (reserrp toks)) :lex)
       ((when (reserrp (print-tokens (token+span-list->token-list toks)
                                     edition
                                     version)))
        :print-tokens)
       (trees (build-token-trees toks))
       ((when (reserrp trees)) :unbal))
    (case place
      (:type (rv-parse-type trees t (rv-semicolon) edition version toks))
      (:type-no-bounds
       (rv-parse-type trees nil (rv-semicolon) edition version toks))
      (:generic-params (rv-parse-generic-params trees edition version toks))
      (:where-clause
       (rv-parse-where-clause trees (rv-braces) edition version toks))
      (:pattern
       (rv-parse-pattern trees (rv-fat-arrow-braces) edition version toks))
      (:pattern-no-top-alt
       (rv-parse-pattern-no-top-alt trees (rv-semicolon) edition version toks))
      (:expression
       (rv-parse-expression trees (rv-semicolon) edition version toks))
      (:statements (rv-parse-statements trees edition version toks))
      (:items (rv-parse-crate trees edition version toks))
      (:trait-items
       (rv-parse-braced-items "trait T" trees edition version toks))
      (:impl-items
       (rv-parse-braced-items "impl T" trees edition version toks))
      (:extern-items
       (rv-parse-braced-items "extern \"C\"" trees edition version toks))
      (otherwise :place))))

(define rv-parse ((tests rv-parse-test-listp)
                  (edition rust::editionp)
                  (version rust::versionp)
                  (acc true-listp))
  :returns (results true-listp :hyp (true-listp acc))
  :parents nil
  (if (endp tests)
      (revappend acc nil)
    (rv-parse (cdr tests)
              edition
              version
              (cons (list (caar tests)
                          (rv-parse1 (cadar tests) (cddar tests)
                                     edition version))
                    acc)))
  :guard-hints (("Goal" :in-theory (enable rv-parse-testp))))

(define rv-go-parse ((in stringp)
                     (out stringp)
                     (edition rust::editionp)
                     (version rust::versionp)
                     state)
  :returns (mv (n natp) state)
  :parents nil
  (b* (((mv tests state) (rv-read-parse-tests in state))
       (state (rv-write (rv-parse tests edition version nil) out state)))
    (mv (len tests) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Printing whole files: (rv-go-print-files in edition version state) reads
; the tests that to_acl2.py makes of the whole files of gen_files.py,
; in which the naturals of a test are the code points of a file, as written,
; so that the bytes of the file are their encoding in UTF-8.
; It returns a list of the number of files,
; the number of those that parse in the edition and the version,
; and, for each file that parses and on which a check fails,
; its id with the name of the check.
; There should be no such ids.
; The checks, in order, are the following.
; - :not-print: the text of the file is a print of its crate
;   and parses to it (see parsed-unit-text-is-print-p).
; - :bytes: the parsed source unit is printed as the bytes of the file
;   (see print-parsed-unit-to-bytes).
; - :plain: the crate alone is printed (see print-crate),
;   which checks that its plain print is a print of it and parses to it.

(define rv-print-file1 ((nats nat-listp)
                        (edition rust::editionp)
                        (version rust::versionp))
  :parents nil
  (b* ((bytes (code-points-to-utf-8-bytes nats))
       ((when (reserrp bytes)) :utf8)
       (parsed (parse-bytes bytes edition version "t"))
       ((when (reserrp parsed)) :parse)
       ((unless (parsed-unit-text-is-print-p parsed)) :not-print)
       ((unless (equal (print-parsed-unit-to-bytes parsed) bytes)) :bytes)
       ((when (reserrp (print-crate (parsed-unit->crate parsed)
                                    edition
                                    version)))
        :plain))
    :ok))

(define rv-print-files ((tests rv-test-listp)
                        (edition rust::editionp)
                        (version rust::versionp)
                        (n natp)
                        (bad true-listp))
  :returns (mv (n-parsed natp :hyp (natp n))
               (bad-ids true-listp :hyp (true-listp bad)))
  :parents nil
  (if (endp tests)
      (mv n (revappend bad nil))
    (b* ((result (rv-print-file1 (cdar tests) edition version)))
      (cond ((member-eq result '(:utf8 :parse))
             (rv-print-files (cdr tests) edition version n bad))
            ((eq result :ok)
             (rv-print-files (cdr tests) edition version (1+ n) bad))
            (t (rv-print-files (cdr tests)
                               edition
                               version
                               (1+ n)
                               (cons (list (caar tests) result) bad))))))
  :guard-hints (("Goal" :in-theory (enable rv-testp))))

(define rv-go-print-files ((in stringp)
                           (edition rust::editionp)
                           (version rust::versionp)
                           state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv tests state) (rv-read-tests in state))
       ((mv n bad) (rv-print-files tests edition version 0 nil)))
    (mv (list (len tests) n bad) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; rustc's syntax tree: (rv-go-rustc-trees dir state) reads the directory
; that rustc_ast.py trees writes, in which each source text has a directory
; with the text (lib.rs), what rustc printed of its syntax tree (debug.txt),
; the reading of that by rustc_ast.py (debug.lsp),
; and what rustc-ast-driver wrote of the same tree (export.lsp);
; index.lsp lists the source texts, each with its id, its directory,
; and :both if both programs gave a tree.
; It returns a list of the number of source texts,
; the number of those with a tree from both programs,
; and, for each source text on which something is wrong,
; its id with what is wrong.
; There should be no such ids.
; For a source text with both trees, the checks, in order, are the following
; (see rustc-tree.lisp).
; - :source, :debug-txt, :debug-lsp, :export-lsp:
;   the file is there and has the form that it should have.
; - :print-back: debug.lsp, printed in the format of rustc's debug output,
;   is debug.txt, byte for byte (see rustc-debug-tree-prints-as).
; - (:disagree ...): the two trees agree (see rustc-trees-agree-on);
;   the list says where the first disagreement is, and what it is.
; A source text that only one program gave a tree for is listed with
; :debug-only or :export-only.

(define rv-rustc-tree1 ((dir stringp) state)
  :returns (mv result state)
  :parents nil
  (b* ((dir (str-fix dir))
       ((mv stext state) (source-text-from-file (str::cat dir "/lib.rs") state))
       ((when (reserrp stext)) (mv :source state))
       ((mv erp bytes state)
        (acl2::read-file-into-byte-list (str::cat dir "/debug.txt") state))
       ((unless (and (not erp) (byte-listp bytes))) (mv :debug-txt state))
       ((mv erp objects state)
        (acl2::read-objects-from-file (str::cat dir "/debug.lsp") state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :debug-lsp state))
       ((mv okp debug) (rustc-debug-tree-from-object (car objects)))
       ((unless okp) (mv :debug-lsp state))
       ((mv erp objects state)
        (acl2::read-objects-from-file (str::cat dir "/export.lsp") state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp state))
       ((unless (rustc-debug-tree-prints-as debug bytes))
        (mv :print-back state))
       (msg (rustc-trees-agree-on debug
                                  export
                                  (source-text->text stext)
                                  "lib.rs"))
       ((when msg) (mv (cons :disagree msg) state)))
    (mv :ok state)))

(define rv-rustc-trees ((entries true-listp)
                        (dir stringp)
                        (n natp)
                        (bad true-listp)
                        state)
  :returns (mv (n-both natp :hyp (natp n))
               (bad-ids true-listp :hyp (true-listp bad))
               state)
  :parents nil
  (b* (((when (endp entries)) (mv n (revappend bad nil) state))
       (entry (car entries))
       ((unless (and (consp entry)
                     (consp (cdr entry))
                     (stringp (cadr entry))
                     (consp (cddr entry))))
        (rv-rustc-trees (cdr entries)
                        dir
                        n
                        (cons (list entry :entry) bad)
                        state))
       (id (car entry))
       (status (caddr entry))
       ((when (eq status :neither))
        (rv-rustc-trees (cdr entries) dir n bad state))
       ((unless (eq status :both))
        (rv-rustc-trees (cdr entries) dir n (cons (list id status) bad) state))
       ((mv result state)
        (rv-rustc-tree1 (str::cat (str-fix dir) "/" (cadr entry)) state)))
    (rv-rustc-trees (cdr entries)
                    dir
                    (1+ n)
                    (if (eq result :ok) bad (cons (list id result) bad))
                    state)))

(define rv-go-rustc-trees ((dir stringp) state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv erp objects state)
        (acl2::read-objects-from-file (str::cat (str-fix dir) "/index.lsp")
                                      state))
       ((unless (and (not erp)
                     (consp objects)
                     (true-listp (car objects))))
        (mv :index state))
       (entries (car objects))
       ((mv n bad state) (rv-rustc-trees entries dir 0 nil state)))
    (mv (list (len entries) n bad) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; rustc's syntax tree as a value of the fixtypes that mirror it:
; (rv-go-rustc-conversion dir version state) reads the same directory as
; rv-go-rustc-trees, written with rustc and rustc-ast-driver of the version,
; and turns the tree that rustc-ast-driver wrote of each source text
; (export.lsp) into a value of rustc-crate for rustc 1.87.0
; (see rustc-tree-to-ast.lisp), or of rustc100-crate for rustc 1.100.0
; (see rustc100-tree-to-ast.lisp).
; Each value is then checked against the tree, name for name,
; as fty::defmake-self writes it (see rustc-make-self-agrees-on,
; in rustc-tree.lisp).
; It returns a list of the number of source texts,
; the number of trees turned into values that pass the check,
; and, for each tree that does not, the id of its source text with
; :export-lsp, if the file is not there or has not the form that it should
; have; with the error of the conversion: the places on the way
; to what is wrong, then a keyword that says what it is;
; or with :make-self and the first place where the value and the tree
; differ.
; The fixtypes leave out the syntax of unstable features, so a source text
; that has some gives the error :left-out-variant; there should be no other.

(define rv-rustc-convert-export ((export rustc-export-treep)
                                 (version rust::versionp))
  :returns result
  :parents nil
  (rust::version-case
   version
   :1.87.0 (b* (((mv erp crate) (rustc-crate-from-export-tree export))
                ((when erp) erp)
                (msg (rustc-make-self-agrees-on crate export)))
             (and msg (cons :make-self msg)))
   :1.100.0 (b* (((mv erp crate) (rustc100-crate-from-export-tree export))
                 ((when erp) erp)
                 (msg (rustc100-make-self-agrees-on crate export)))
              (and msg (cons :make-self msg)))))

(define rv-rustc-convert1 ((dir stringp) (version rust::versionp) state)
  :returns (mv result state)
  :parents nil
  (b* (((mv erp objects state)
        (acl2::read-objects-from-file (str::cat (str-fix dir) "/export.lsp")
                                      state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp state)))
    (mv (rv-rustc-convert-export export version) state)))

(define rv-rustc-conversions ((entries true-listp)
                              (dir stringp)
                              (version rust::versionp)
                              (n natp)
                              (bad true-listp)
                              state)
  :returns (mv (n-converted natp :hyp (natp n))
               (bad-ids true-listp :hyp (true-listp bad))
               state)
  :parents nil
  (b* (((when (endp entries)) (mv n (revappend bad nil) state))
       (entry (car entries))
       ((unless (and (consp entry)
                     (consp (cdr entry))
                     (stringp (cadr entry))
                     (consp (cddr entry))))
        (rv-rustc-conversions (cdr entries)
                              dir
                              version
                              n
                              (cons (list entry :entry) bad)
                              state))
       (id (car entry))
       ((unless (member-eq (caddr entry) '(:both :export-only)))
        (rv-rustc-conversions (cdr entries) dir version n bad state))
       ((mv result state)
        (rv-rustc-convert1 (str::cat (str-fix dir) "/" (cadr entry))
                           version
                           state)))
    (rv-rustc-conversions (cdr entries)
                          dir
                          version
                          (if result n (1+ n))
                          (if result (cons (list id result) bad) bad)
                          state)))

(define rv-go-rustc-conversion ((dir stringp) (version rust::versionp) state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv erp objects state)
        (acl2::read-objects-from-file (str::cat (str-fix dir) "/index.lsp")
                                      state))
       ((unless (and (not erp)
                     (consp objects)
                     (true-listp (car objects))))
        (mv :index state))
       (entries (car objects))
       ((mv n bad state)
        (rv-rustc-conversions entries dir version 0 nil state)))
    (mv (list (len entries) n bad) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Our trees against rustc's, through the mapping to rustc's shape
; (see rustc-abstract-syntax-mapping.lisp):
; (rv-go-rustc-probes dir edition version state) reads the directory that
; rustc_ast.py batches writes, in which probes.lsp lists source texts,
; each with the directory that rustc_ast.py trees gives it in dir/trees,
; written with rustc and rustc-ast-driver of the version,
; and its tests: short inputs, each the input of an item of the text,
; in order, written as rv-go-parse reads tests.
; So far the tests are types (the place :type),
; whose item is a type alias whose type is the input,
; types without bounds (:type-no-bounds),
; whose item is a type alias whose type is a raw pointer to the input,
; patterns (:pattern), whose item is a function whose body is
; a match expression with an arm whose pattern is the input,
; patterns without alternatives at the top (:pattern-no-top-alt),
; whose item is a function whose body is a let statement with the input,
; expressions (:expression), whose item is a constant whose expression
; is the input, statements (:statements), whose item is a function
; whose body has the input, compared with our block of the input,
; generic parameters (:generic-params) and where clauses (:where-clause),
; whose item is a function with the input after its name or its parameters,
; and items (:items), whose item is a module whose body has the input,
; compared with our crate of the input; and the items of a trait,
; of an implementation, and of an extern block
; (:trait-items, :impl-items, :extern-items), whose item is one of these
; with the input in its braces.
; In the last two kinds, the inner attributes of the input are those
; of rustc's item after its outer attribute, #[cfg(any())].
; For each test, our parser's tree of the input, mapped to the shape
; of the version (see rustc-abstract-syntax-mapping.lisp for 1.87.0
; and rustc100-abstract-syntax-mapping.lisp for 1.100.0),
; must be the input's tree in the tree that rustc-ast-driver wrote,
; modulo node information (see rustc-abstract-syntax-erasure).
; It returns a list of the number of tests,
; the number of those on which the two trees are the same,
; each error of the mapping with the number of tests that have it,
; and the tests on which something else is wrong, with what it is:
; :differ if the two trees differ;
; :lex, :unbal, or :parse if our side gives no tree,
; which should not happen, since both parsers accept the tests;
; or, for each test of a source text,
; :export-lsp, (:convert ...), :items, or :item if rustc's tree is not there,
; does not convert (see rustc-tree-to-ast.lisp and rustc100-tree-to-ast.lisp),
; does not have an item for each test,
; or the item of the test does not have the form of its probe.
; (rv-rustc-probe-trees dir id edition version state) gives the two trees
; of a test, to see how they differ.

(fty::defprod rv-probe
  :parents nil
  ((id string)
   (place symbol)
   (nats nat-list))
  :pred rv-probep)

(fty::deflist rv-probe-list
  :parents nil
  :elt-type rv-probe
  :true-listp t
  :elementp-of-nil nil
  :pred rv-probe-listp)

(fty::defprod rv-probe-file
  :parents nil
  ((dir string)
   (probes rv-probe-list))
  :pred rv-probe-filep)

(fty::deflist rv-probe-file-list
  :parents nil
  :elt-type rv-probe-file
  :true-listp t
  :elementp-of-nil nil
  :pred rv-probe-file-listp)

(fty::deftagsum rv-probe-result
  :parents nil
  (:same ())
  (:differ ())
  (:not-mapped ((error acl2::any)))
  (:failed ((what acl2::any)))
  :pred rv-probe-resultp)

(fty::defoption rv-probe-result-option
  rv-probe-result
  :parents nil
  :pred rv-probe-result-optionp)

(fty::defprod rv-probe-outcome
  :parents nil
  ((id string)
   (result rv-probe-result))
  :pred rv-probe-outcomep)

(fty::deflist rv-probe-outcome-list
  :parents nil
  :elt-type rv-probe-outcome
  :true-listp t
  :elementp-of-nil nil
  :pred rv-probe-outcome-listp)

; Reading probes.lsp, once, into the fixtypes above.

(define rv-probes-from-objects ((x true-listp))
  :returns (mv (okp booleanp) (probes rv-probe-listp))
  :parents nil
  (b* (((when (endp x)) (mv t nil))
       (test (car x))
       ((unless (rv-parse-testp test)) (mv nil nil))
       ((mv okp probes) (rv-probes-from-objects (cdr x))))
    (mv okp (cons (make-rv-probe :id (car test)
                                 :place (cadr test)
                                 :nats (cddr test))
                  probes)))
  :guard-hints (("Goal" :in-theory (enable rv-parse-testp))))

(define rv-probe-files-from-objects ((x true-listp))
  :returns (mv (okp booleanp) (files rv-probe-file-listp))
  :parents nil
  (b* (((when (endp x)) (mv t nil))
       (entry (car x))
       ((unless (and (consp entry)
                     (stringp (car entry))
                     (true-listp (cdr entry))))
        (mv nil nil))
       ((mv okp probes) (rv-probes-from-objects (cdr entry)))
       ((unless okp) (mv nil nil))
       ((mv okp files) (rv-probe-files-from-objects (cdr x))))
    (mv okp (cons (make-rv-probe-file :dir (car entry) :probes probes)
                  files))))

; What is compared: a type, a pattern, or an expression of rustc's shape,
; or the contents of a block: its inner attributes and its statements.

(fty::deftagsum rv-rustc-node
  :parents nil
  (:ty ((ty rustc-ty)))
  (:pat ((pat rustc-pat)))
  (:expr ((expr rustc-expr)))
  (:block-contents ((attrs rustc-attribute-list)
                    (stmts rustc-stmt-list)))
  (:item ((attrs rustc-attribute-list)
          (kind rustc-item-kind)))
  (:generic-params ((params rustc-generic-param-list)))
  (:where-clause ((clause rustc-where-clause)))
  :pred rv-rustc-nodep)

; Our item of the probe of the items of a trait, of an implementation,
; or of an extern block, whose group in braces holds the token trees of
; the input (as rv-parse-braced-items parses it), mapped to rustc's shape.

(define rv-probe-our-braced-item ((before stringp)
                                  (trees token-tree-listp)
                                  (edition rust::editionp))
  :returns (mv (failure rv-probe-result-optionp) (node rv-rustc-nodep))
  :parents nil
  (b* ((irr (rv-rustc-node-ty (irr-rustc-ty)))
       (toks (tokenize-rust-from-string before edition (rust::version-1.87.0)))
       ((when (reserrp toks)) (mv (rv-probe-result-failed :lex) irr))
       (before-trees (build-token-trees toks))
       ((when (reserrp before-trees)) (mv (rv-probe-result-failed :unbal) irr))
       (crate (parse-crate
               (append before-trees
                       (list (make-token-tree-delimited :delim (delim-brace)
                                                        :open-span (irr-span)
                                                        :trees trees
                                                        :close-span (irr-span))))))
       ((when (reserrp crate)) (mv (rv-probe-result-failed :parse) irr))
       (items (crate->items crate))
       ((unless (and (consp items) (not (consp (cdr items)))))
        (mv (rv-probe-result-failed :parse) irr))
       ((mv erp item) (item-to-rustc (car items)))
       ((when erp) (mv (rv-probe-result-not-mapped erp) irr))
       (item (rustc-item-erase-info item)))
    (mv nil (make-rv-rustc-node-item :attrs (rustc-item->attrs item)
                                     :kind (rustc-item->kind item)))))

; Our tree of the input of a test, mapped to rustc's shape,
; modulo node information, or what fails on the way.

(define rv-probe-ours ((probe rv-probep) (edition rust::editionp))
  :returns (mv (failure rv-probe-result-optionp) (node rv-rustc-nodep))
  :parents nil
  (b* (((rv-probe probe) probe)
       (irr (rv-rustc-node-ty (irr-rustc-ty)))
       (toks (tokenize-rust (rv-normalize probe.nats)
                            edition
                            (rust::version-1.87.0)))
       ((when (reserrp toks)) (mv (rv-probe-result-failed :lex) irr))
       (trees (build-token-trees toks))
       ((when (reserrp trees)) (mv (rv-probe-result-failed :unbal) irr)))
    (case probe.place
      ((:type :type-no-bounds)
       (b* (((mv ast & rest) (parse-type (eq probe.place :type) trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp ty) (type-to-rustc ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv-rustc-node-ty (rustc-ty-erase-info ty)))))
      (:pattern
       (b* (((mv ast & rest) (parse-pattern trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp pat) (pattern-to-rustc ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv-rustc-node-pat (rustc-pat-erase-info pat)))))
      (:pattern-no-top-alt
       (b* (((mv ast & rest) (parse-pattern-no-top-alt trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp pat) (pattern-no-top-alt-to-rustc ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv-rustc-node-pat (rustc-pat-erase-info pat)))))
      (:expression
       (b* (((mv ast & rest) (parse-expression trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp expr) (expression-to-rustc ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv-rustc-node-expr (rustc-expr-erase-info expr)))))
      (:statements
       (b* ((input (list (make-token-tree-delimited :delim (delim-brace)
                                                    :open-span (irr-span)
                                                    :trees trees
                                                    :close-span (irr-span))))
            ((mv ast & rest) (parse-block-expression input))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp block inner)
             (block-expression-to-rustc ast (rustc-block-check-mode-default)))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (make-rv-rustc-node-block-contents
                  :attrs (rustc-attribute-list-erase-info inner)
                  :stmts (rustc-stmt-list-erase-info
                          (rustc-block->stmts block))))))
      (:items
       (b* ((crate (parse-crate trees))
            ((when (reserrp crate)) (mv (rv-probe-result-failed :parse) irr))
            ((mv erp crate) (crate-to-rustc crate))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr))
            (crate (rustc-crate-erase-info crate)))
         (mv nil (make-rv-rustc-node-item
                  :attrs (rustc-crate->attrs crate)
                  :kind (rustc-item-kind-erase-info
                         (rustc-item-kind-mod
                          (rustc-safety-default)
                          (rustc-mod-kind-loaded
                           (rustc-crate->items crate)
                           (rustc-inline-yes)
                           (make-rustc-mod-spans
                            :inner-span (rustc-span-none)
                            :inject-use-span (rustc-span-none)))))))))
      (:generic-params
       (b* (((mv ast & rest) (parse-generic-params trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp params) (generic-params-to-rustc ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv-rustc-node-generic-params
                  (rustc-generic-param-list-erase-info params)))))
      (:where-clause
       (b* (((mv ast & rest) (parse-where-clause trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp clause) (where-clause-to-rustc ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv-rustc-node-where-clause
                  (rustc-where-clause-erase-info clause)))))
      (:trait-items (rv-probe-our-braced-item "trait T" trees edition))
      (:impl-items (rv-probe-our-braced-item "impl T" trees edition))
      (:extern-items
       (rv-probe-our-braced-item "extern \"C\"" trees edition))
      (otherwise (mv (rv-probe-result-failed :place) irr)))))

; rustc's tree of the input of a test, from the item of its probe,
; modulo node information, if the item has the form of the probe.

(define rv-probe-rustc-type ((item rustc-itemp) (place symbolp))
  :returns (mv (okp booleanp) (ty rustc-typ))
  :parents nil
  (b* ((irr (irr-rustc-ty))
       (kind (rustc-item->kind item))
       ((unless (rustc-item-kind-case kind :ty-alias)) (mv nil irr))
       (ty (rustc-ty-alias->ty (rustc-item-kind-ty-alias->a0 kind)))
       ((unless (rustc-ty-option-case ty :some)) (mv nil irr))
       (ty (rustc-ty-option-some->value ty))
       ((when (eq place :type)) (mv t (rustc-ty-erase-info ty)))
       (kind (rustc-ty->kind ty))
       ((unless (rustc-ty-kind-case kind :ptr)) (mv nil irr)))
    (mv t (rustc-ty-erase-info
           (rustc-mut-ty->ty (rustc-ty-kind-ptr->a0 kind))))))

; The one statement of the body of a function,
; which is the item of the probe of a pattern.

(define rv-probe-rustc-fn-stmt ((item rustc-itemp))
  :returns (mv (okp booleanp) (stmt rustc-stmtp))
  :parents nil
  (b* ((irr (irr-rustc-stmt))
       (kind (rustc-item->kind item))
       ((unless (rustc-item-kind-case kind :fn)) (mv nil irr))
       (body (rustc-fn->body (rustc-item-kind-fn->a0 kind)))
       ((unless (rustc-block-option-case body :some)) (mv nil irr))
       (stmts (rustc-block->stmts (rustc-block-option-some->value body)))
       ((unless (and (consp stmts) (not (consp (cdr stmts))))) (mv nil irr)))
    (mv t (rustc-stmt-fix (car stmts)))))

; For :pattern, the pattern of the one arm of a match expression;
; for :pattern-no-top-alt, the pattern of a let statement.

(define rv-probe-rustc-pattern ((item rustc-itemp) (place symbolp))
  :returns (mv (okp booleanp) (pat rustc-patp))
  :parents nil
  (b* ((irr (irr-rustc-pat))
       ((mv okp stmt) (rv-probe-rustc-fn-stmt item))
       ((unless okp) (mv nil irr))
       (kind (rustc-stmt->kind stmt))
       ((when (eq place :pattern-no-top-alt))
        (if (rustc-stmt-kind-case kind :let)
            (mv t (rustc-pat-erase-info
                   (rustc-local->pat (rustc-stmt-kind-let->a0 kind))))
          (mv nil irr)))
       ((unless (rustc-stmt-kind-case kind :expr)) (mv nil irr))
       (kind (rustc-expr->kind (rustc-stmt-kind-expr->a0 kind)))
       ((unless (rustc-expr-kind-case kind :match)) (mv nil irr))
       (arms (rustc-expr-kind-match->a1 kind))
       ((unless (and (consp arms) (not (consp (cdr arms))))) (mv nil irr)))
    (mv t (rustc-pat-erase-info (rustc-arm->pat (car arms))))))

; For :expression, the expression of a constant item.

(define rv-probe-rustc-expression ((item rustc-itemp))
  :returns (mv (okp booleanp) (expr rustc-exprp))
  :parents nil
  (b* ((irr (irr-rustc-expr))
       (kind (rustc-item->kind item))
       ((unless (rustc-item-kind-case kind :const)) (mv nil irr))
       (expr (rustc-const-item->expr (rustc-item-kind-const->a0 kind)))
       ((unless (rustc-expr-option-case expr :some)) (mv nil irr)))
    (mv t (rustc-expr-erase-info (rustc-expr-option-some->value expr)))))

; For :statements, the contents of the body of a function:
; rustc's parser puts the inner attributes of the body on the function,
; after its outer attribute, which is #[cfg(any())].

(define rv-probe-rustc-statements ((item rustc-itemp))
  :returns (mv (okp booleanp)
               (attrs rustc-attribute-listp)
               (stmts rustc-stmt-listp))
  :parents nil
  (b* ((kind (rustc-item->kind item))
       ((unless (rustc-item-kind-case kind :fn)) (mv nil nil nil))
       (body (rustc-fn->body (rustc-item-kind-fn->a0 kind)))
       ((unless (rustc-block-option-case body :some)) (mv nil nil nil))
       (attrs (rustc-item->attrs item))
       ((unless (consp attrs)) (mv nil nil nil)))
    (mv t
        (rustc-attribute-list-erase-info (cdr attrs))
        (rustc-stmt-list-erase-info
         (rustc-block->stmts (rustc-block-option-some->value body))))))

(define rv-probe-theirs ((item rustc-itemp) (place symbolp))
  :returns (mv (okp booleanp) (node rv-rustc-nodep))
  :parents nil
  (case place
    ((:type :type-no-bounds)
     (b* (((mv okp ty) (rv-probe-rustc-type item place)))
       (mv okp (rv-rustc-node-ty ty))))
    ((:pattern :pattern-no-top-alt)
     (b* (((mv okp pat) (rv-probe-rustc-pattern item place)))
       (mv okp (rv-rustc-node-pat pat))))
    (:expression
     (b* (((mv okp expr) (rv-probe-rustc-expression item)))
       (mv okp (rv-rustc-node-expr expr))))
    (:statements
     (b* (((mv okp attrs stmts) (rv-probe-rustc-statements item)))
       (mv okp (make-rv-rustc-node-block-contents :attrs attrs
                                                   :stmts stmts))))
    ((:generic-params :where-clause)
     (b* ((kind (rustc-item->kind (rustc-item-erase-info item)))
          ((unless (rustc-item-kind-case kind :fn))
           (mv nil (rv-rustc-node-ty (irr-rustc-ty))))
          (generics (rustc-fn->generics (rustc-item-kind-fn->a0 kind))))
       (mv t (if (eq place :generic-params)
                 (rv-rustc-node-generic-params (rustc-generics->params generics))
               (rv-rustc-node-where-clause
                (rustc-generics->where-clause generics))))))
    ((:items :trait-items :impl-items :extern-items)
     (b* ((item (rustc-item-erase-info item))
          (attrs (rustc-item->attrs item))
          ((unless (consp attrs))
           (mv nil (rv-rustc-node-ty (irr-rustc-ty)))))
       (mv t (make-rv-rustc-node-item :attrs (cdr attrs)
                                      :kind (rustc-item->kind item)))))
    (otherwise (mv nil (rv-rustc-node-ty (irr-rustc-ty))))))

(define rv-compare-probe ((probe rv-probep)
                          (item rustc-itemp)
                          (edition rust::editionp))
  :returns (result rv-probe-resultp)
  :parents nil
  (b* (((mv failure ours) (rv-probe-ours probe edition))
       ((when failure) (rv-probe-result-fix failure))
       ((mv okp theirs) (rv-probe-theirs item (rv-probe->place probe)))
       ((unless okp) (rv-probe-result-failed :item)))
    (if (equal ours theirs)
        (rv-probe-result-same)
      (rv-probe-result-differ))))

(define rv-compare-probes ((probes rv-probe-listp)
                           (items rustc-item-listp)
                           (edition rust::editionp)
                           (acc rv-probe-outcome-listp))
  :returns (outcomes rv-probe-outcome-listp)
  :parents nil
  (b* (((when (or (endp probes) (endp items)))
        (rv-probe-outcome-list-fix acc))
       (probe (car probes)))
    (rv-compare-probes (cdr probes)
                       (cdr items)
                       edition
                       (cons (make-rv-probe-outcome
                              :id (rv-probe->id probe)
                              :result (rv-compare-probe probe (car items) edition))
                             acc))))

(define rv-probes-failed ((probes rv-probe-listp)
                          what
                          (acc rv-probe-outcome-listp))
  :returns (outcomes rv-probe-outcome-listp)
  :parents nil
  (if (endp probes)
      (rv-probe-outcome-list-fix acc)
    (rv-probes-failed (cdr probes)
                      what
                      (cons (make-rv-probe-outcome
                             :id (rv-probe->id (car probes))
                             :result (rv-probe-result-failed what))
                            acc))))

; The items of rustc's tree of a source text of probes, if there.

(define rv-probe-file-items ((file rv-probe-filep) (dir stringp) state)
  :returns (mv failure (items rustc-item-listp) state)
  :parents nil
  (b* ((path (str::cat (str-fix dir)
                       "/trees/"
                       (rv-probe-file->dir file)
                       "/export.lsp"))
       ((mv erp objects state) (acl2::read-objects-from-file path state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp nil state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp nil state))
       ((mv erp crate) (rustc-crate-from-export-tree export))
       ((when erp) (mv (cons :convert erp) nil state))
       (items (rustc-crate->items crate))
       ((unless (equal (len items) (len (rv-probe-file->probes file))))
        (mv :items nil state)))
    (mv nil items state)))

; The same for rustc 1.100.0, whose tree has fixtypes of its own
; (see rustc100-abstract-syntax-mapping.lisp).
; The module of the probe of items is named m.

(fty::deftagsum rv100-rustc-node
  :parents nil
  (:ty ((ty rustc100-ty)))
  (:pat ((pat rustc100-pat)))
  (:expr ((expr rustc100-expr)))
  (:block-contents ((attrs rustc100-attribute-list)
                    (stmts rustc100-stmt-list)))
  (:item ((attrs rustc100-attribute-list)
          (kind rustc100-item-kind)))
  (:generic-params ((params rustc100-generic-param-list)))
  (:where-clause ((clause rustc100-where-clause)))
  :pred rv100-rustc-nodep)

(define rv100-probe-our-braced-item ((before stringp)
                                     (trees token-tree-listp)
                                     (edition rust::editionp))
  :returns (mv (failure rv-probe-result-optionp) (node rv100-rustc-nodep))
  :parents nil
  (b* ((irr (rv100-rustc-node-ty (irr-rustc100-ty)))
       (toks (tokenize-rust-from-string before
                                        edition
                                        (rust::version-1.100.0)))
       ((when (reserrp toks)) (mv (rv-probe-result-failed :lex) irr))
       (before-trees (build-token-trees toks))
       ((when (reserrp before-trees)) (mv (rv-probe-result-failed :unbal) irr))
       (crate (parse-crate
               (append before-trees
                       (list (make-token-tree-delimited :delim (delim-brace)
                                                        :open-span (irr-span)
                                                        :trees trees
                                                        :close-span (irr-span))))))
       ((when (reserrp crate)) (mv (rv-probe-result-failed :parse) irr))
       (items (crate->items crate))
       ((unless (and (consp items) (not (consp (cdr items)))))
        (mv (rv-probe-result-failed :parse) irr))
       ((mv erp item) (item-to-rustc100 (car items)))
       ((when erp) (mv (rv-probe-result-not-mapped erp) irr))
       (item (rustc100-item-erase-info item)))
    (mv nil (make-rv100-rustc-node-item :attrs (rustc100-item->attrs item)
                                        :kind (rustc100-item->kind item)))))

(define rv100-probe-ours ((probe rv-probep) (edition rust::editionp))
  :returns (mv (failure rv-probe-result-optionp) (node rv100-rustc-nodep))
  :parents nil
  (b* (((rv-probe probe) probe)
       (irr (rv100-rustc-node-ty (irr-rustc100-ty)))
       (toks (tokenize-rust (rv-normalize probe.nats)
                            edition
                            (rust::version-1.100.0)))
       ((when (reserrp toks)) (mv (rv-probe-result-failed :lex) irr))
       (trees (build-token-trees toks))
       ((when (reserrp trees)) (mv (rv-probe-result-failed :unbal) irr)))
    (case probe.place
      ((:type :type-no-bounds)
       (b* (((mv ast & rest) (parse-type (eq probe.place :type) trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp ty) (type-to-rustc100 ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv100-rustc-node-ty (rustc100-ty-erase-info ty)))))
      (:pattern
       (b* (((mv ast & rest) (parse-pattern trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp pat) (pattern-to-rustc100 ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv100-rustc-node-pat (rustc100-pat-erase-info pat)))))
      (:pattern-no-top-alt
       (b* (((mv ast & rest) (parse-pattern-no-top-alt trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp pat) (pattern-no-top-alt-to-rustc100 ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv100-rustc-node-pat (rustc100-pat-erase-info pat)))))
      (:expression
       (b* (((mv ast & rest) (parse-expression trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp expr) (expression-to-rustc100 ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv100-rustc-node-expr (rustc100-expr-erase-info expr)))))
      (:statements
       (b* ((input (list (make-token-tree-delimited :delim (delim-brace)
                                                    :open-span (irr-span)
                                                    :trees trees
                                                    :close-span (irr-span))))
            ((mv ast & rest) (parse-block-expression input))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp block inner)
             (block-expression-to-rustc100 ast (rustc100-block-check-mode-default)))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (make-rv100-rustc-node-block-contents
                  :attrs (rustc100-attribute-list-erase-info inner)
                  :stmts (rustc100-stmt-list-erase-info
                          (rustc100-block->stmts block))))))
      (:items
       (b* ((crate (parse-crate trees))
            ((when (reserrp crate)) (mv (rv-probe-result-failed :parse) irr))
            ((mv erp crate) (crate-to-rustc100 crate))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr))
            (crate (rustc100-crate-erase-info crate)))
         (mv nil (make-rv100-rustc-node-item
                  :attrs (rustc100-crate->attrs crate)
                  :kind (rustc100-item-kind-erase-info
                         (rustc100-item-kind-mod
                          (rustc100-safety-default)
                          (make-rustc100-ident :name (string=>nats "m")
                                               :span (rustc100-span-none))
                          (rustc100-mod-kind-loaded
                           (rustc100-crate->items crate)
                           (rustc100-inline-yes)
                           (make-rustc100-mod-spans
                            :inner-span (rustc100-span-none)
                            :inject-use-span (rustc100-span-none)))))))))
      (:generic-params
       (b* (((mv ast & rest) (parse-generic-params trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp params) (generic-params-to-rustc100 ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv100-rustc-node-generic-params
                  (rustc100-generic-param-list-erase-info params)))))
      (:where-clause
       (b* (((mv ast & rest) (parse-where-clause trees))
            ((when (or (reserrp ast) (consp rest)))
             (mv (rv-probe-result-failed :parse) irr))
            ((mv erp clause) (where-clause-to-rustc100 ast))
            ((when erp) (mv (rv-probe-result-not-mapped erp) irr)))
         (mv nil (rv100-rustc-node-where-clause
                  (rustc100-where-clause-erase-info clause)))))
      (:trait-items (rv100-probe-our-braced-item "trait T" trees edition))
      (:impl-items (rv100-probe-our-braced-item "impl T" trees edition))
      (:extern-items
       (rv100-probe-our-braced-item "extern \"C\"" trees edition))
      (otherwise (mv (rv-probe-result-failed :place) irr)))))

(define rv100-probe-rustc-type ((item rustc100-itemp) (place symbolp))
  :returns (mv (okp booleanp) (ty rustc100-typ))
  :parents nil
  (b* ((irr (irr-rustc100-ty))
       (kind (rustc100-item->kind item))
       ((unless (rustc100-item-kind-case kind :ty-alias)) (mv nil irr))
       (ty (rustc100-ty-alias->ty (rustc100-item-kind-ty-alias->a0 kind)))
       ((unless (rustc100-ty-option-case ty :some)) (mv nil irr))
       (ty (rustc100-ty-option-some->value ty))
       ((when (eq place :type)) (mv t (rustc100-ty-erase-info ty)))
       (kind (rustc100-ty->kind ty))
       ((unless (rustc100-ty-kind-case kind :ptr)) (mv nil irr)))
    (mv t (rustc100-ty-erase-info
           (rustc100-mut-ty->ty (rustc100-ty-kind-ptr->a0 kind))))))

(define rv100-probe-rustc-fn-stmt ((item rustc100-itemp))
  :returns (mv (okp booleanp) (stmt rustc100-stmtp))
  :parents nil
  (b* ((irr (irr-rustc100-stmt))
       (kind (rustc100-item->kind item))
       ((unless (rustc100-item-kind-case kind :fn)) (mv nil irr))
       (body (rustc100-fn->body (rustc100-item-kind-fn->a0 kind)))
       ((unless (rustc100-block-option-case body :some)) (mv nil irr))
       (stmts (rustc100-block->stmts (rustc100-block-option-some->value body)))
       ((unless (and (consp stmts) (not (consp (cdr stmts))))) (mv nil irr)))
    (mv t (rustc100-stmt-fix (car stmts)))))

(define rv100-probe-rustc-pattern ((item rustc100-itemp) (place symbolp))
  :returns (mv (okp booleanp) (pat rustc100-patp))
  :parents nil
  (b* ((irr (irr-rustc100-pat))
       ((mv okp stmt) (rv100-probe-rustc-fn-stmt item))
       ((unless okp) (mv nil irr))
       (kind (rustc100-stmt->kind stmt))
       ((when (eq place :pattern-no-top-alt))
        (if (rustc100-stmt-kind-case kind :let)
            (mv t (rustc100-pat-erase-info
                   (rustc100-local->pat (rustc100-stmt-kind-let->a0 kind))))
          (mv nil irr)))
       ((unless (rustc100-stmt-kind-case kind :expr)) (mv nil irr))
       (kind (rustc100-expr->kind (rustc100-stmt-kind-expr->a0 kind)))
       ((unless (rustc100-expr-kind-case kind :match)) (mv nil irr))
       (arms (rustc100-expr-kind-match->a1 kind))
       ((unless (and (consp arms) (not (consp (cdr arms))))) (mv nil irr)))
    (mv t (rustc100-pat-erase-info (rustc100-arm->pat (car arms))))))

(define rv100-probe-rustc-expression ((item rustc100-itemp))
  :returns (mv (okp booleanp) (expr rustc100-exprp))
  :parents nil
  (b* ((irr (irr-rustc100-expr))
       (kind (rustc100-item->kind item))
       ((unless (rustc100-item-kind-case kind :const)) (mv nil irr))
       (expr (rustc100-const-item->body (rustc100-item-kind-const->a0 kind)))
       ((unless (rustc100-expr-option-case expr :some)) (mv nil irr)))
    (mv t (rustc100-expr-erase-info (rustc100-expr-option-some->value expr)))))

(define rv100-probe-rustc-statements ((item rustc100-itemp))
  :returns (mv (okp booleanp)
               (attrs rustc100-attribute-listp)
               (stmts rustc100-stmt-listp))
  :parents nil
  (b* ((kind (rustc100-item->kind item))
       ((unless (rustc100-item-kind-case kind :fn)) (mv nil nil nil))
       (body (rustc100-fn->body (rustc100-item-kind-fn->a0 kind)))
       ((unless (rustc100-block-option-case body :some)) (mv nil nil nil))
       (attrs (rustc100-item->attrs item))
       ((unless (consp attrs)) (mv nil nil nil)))
    (mv t
        (rustc100-attribute-list-erase-info (cdr attrs))
        (rustc100-stmt-list-erase-info
         (rustc100-block->stmts (rustc100-block-option-some->value body))))))

(define rv100-probe-theirs ((item rustc100-itemp) (place symbolp))
  :returns (mv (okp booleanp) (node rv100-rustc-nodep))
  :parents nil
  (case place
    ((:type :type-no-bounds)
     (b* (((mv okp ty) (rv100-probe-rustc-type item place)))
       (mv okp (rv100-rustc-node-ty ty))))
    ((:pattern :pattern-no-top-alt)
     (b* (((mv okp pat) (rv100-probe-rustc-pattern item place)))
       (mv okp (rv100-rustc-node-pat pat))))
    (:expression
     (b* (((mv okp expr) (rv100-probe-rustc-expression item)))
       (mv okp (rv100-rustc-node-expr expr))))
    (:statements
     (b* (((mv okp attrs stmts) (rv100-probe-rustc-statements item)))
       (mv okp (make-rv100-rustc-node-block-contents :attrs attrs
                                                     :stmts stmts))))
    ((:generic-params :where-clause)
     (b* ((kind (rustc100-item->kind (rustc100-item-erase-info item)))
          ((unless (rustc100-item-kind-case kind :fn))
           (mv nil (rv100-rustc-node-ty (irr-rustc100-ty))))
          (generics (rustc100-fn->generics (rustc100-item-kind-fn->a0 kind))))
       (mv t (if (eq place :generic-params)
                 (rv100-rustc-node-generic-params
                  (rustc100-generics->params generics))
               (rv100-rustc-node-where-clause
                (rustc100-generics->where-clause generics))))))
    ((:items :trait-items :impl-items :extern-items)
     (b* ((item (rustc100-item-erase-info item))
          (attrs (rustc100-item->attrs item))
          ((unless (consp attrs))
           (mv nil (rv100-rustc-node-ty (irr-rustc100-ty)))))
       (mv t (make-rv100-rustc-node-item :attrs (cdr attrs)
                                         :kind (rustc100-item->kind item)))))
    (otherwise (mv nil (rv100-rustc-node-ty (irr-rustc100-ty))))))

(define rv100-compare-probe ((probe rv-probep)
                             (item rustc100-itemp)
                             (edition rust::editionp))
  :returns (result rv-probe-resultp)
  :parents nil
  (b* (((mv failure ours) (rv100-probe-ours probe edition))
       ((when failure) (rv-probe-result-fix failure))
       ((mv okp theirs) (rv100-probe-theirs item (rv-probe->place probe)))
       ((unless okp) (rv-probe-result-failed :item)))
    (if (equal ours theirs)
        (rv-probe-result-same)
      (rv-probe-result-differ))))

(define rv100-compare-probes ((probes rv-probe-listp)
                              (items rustc100-item-listp)
                              (edition rust::editionp)
                              (acc rv-probe-outcome-listp))
  :returns (outcomes rv-probe-outcome-listp)
  :parents nil
  (b* (((when (or (endp probes) (endp items)))
        (rv-probe-outcome-list-fix acc))
       (probe (car probes)))
    (rv100-compare-probes (cdr probes)
                          (cdr items)
                          edition
                          (cons (make-rv-probe-outcome
                                 :id (rv-probe->id probe)
                                 :result (rv100-compare-probe probe
                                                              (car items)
                                                              edition))
                                acc))))

(define rv100-probe-file-items ((file rv-probe-filep) (dir stringp) state)
  :returns (mv failure (items rustc100-item-listp) state)
  :parents nil
  (b* ((path (str::cat (str-fix dir)
                       "/trees/"
                       (rv-probe-file->dir file)
                       "/export.lsp"))
       ((mv erp objects state) (acl2::read-objects-from-file path state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp nil state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp nil state))
       ((mv erp crate) (rustc100-crate-from-export-tree export))
       ((when erp) (mv (cons :convert erp) nil state))
       (items (rustc100-crate->items crate))
       ((unless (equal (len items) (len (rv-probe-file->probes file))))
        (mv :items nil state)))
    (mv nil items state)))

; The outcomes of the tests of a source text of probes,
; against the tree of rustc of the version.

(define rv-compare-probe-file ((file rv-probe-filep)
                               (dir stringp)
                               (edition rust::editionp)
                               (version rust::versionp)
                               (acc rv-probe-outcome-listp)
                               state)
  :returns (mv (outcomes rv-probe-outcome-listp) state)
  :parents nil
  (b* ((probes (rv-probe-file->probes file)))
    (rust::version-case
     version
     :1.87.0 (b* (((mv failure items state) (rv-probe-file-items file dir state)))
               (mv (if failure
                       (rv-probes-failed probes failure acc)
                     (rv-compare-probes probes items edition acc))
                   state))
     :1.100.0 (b* (((mv failure items state)
                    (rv100-probe-file-items file dir state)))
                (mv (if failure
                        (rv-probes-failed probes failure acc)
                      (rv100-compare-probes probes items edition acc))
                    state)))))

(define rv-compare-probe-files ((files rv-probe-file-listp)
                                (dir stringp)
                                (edition rust::editionp)
                                (version rust::versionp)
                                (acc rv-probe-outcome-listp)
                                state)
  :returns (mv (outcomes rv-probe-outcome-listp) state)
  :parents nil
  (b* (((when (endp files)) (mv (rv-probe-outcome-list-fix acc) state))
       ((mv acc state)
        (rv-compare-probe-file (car files) dir edition version acc state)))
    (rv-compare-probe-files (cdr files) dir edition version acc state)))

; The summary of the outcomes: how many are the same,
; the errors of the mapping with how many tests have each,
; and the other tests with what is wrong.

(define rv-count-error (error (counts alistp))
  :returns (new-counts alistp :hyp (alistp counts))
  :parents nil
  (put-assoc-equal error
                   (1+ (nfix (cdr (assoc-equal error counts))))
                   counts))

(define rv-probe-summary ((outcomes rv-probe-outcome-listp)
                          (same natp)
                          (not-mapped alistp)
                          (bad true-listp))
  :returns (mv (same natp)
               (not-mapped alistp :hyp (alistp not-mapped))
               (bad true-listp :hyp (true-listp bad)))
  :parents nil
  (b* (((when (endp outcomes)) (mv (lnfix same) not-mapped (rev bad)))
       ((rv-probe-outcome outcome) (car outcomes))
       (result outcome.result))
    (rv-probe-result-case
     result
     :same (rv-probe-summary (cdr outcomes) (1+ (lnfix same)) not-mapped bad)
     :not-mapped (rv-probe-summary (cdr outcomes)
                                   same
                                   (rv-count-error result.error not-mapped)
                                   bad)
     :differ (rv-probe-summary (cdr outcomes)
                               same
                               not-mapped
                               (cons (list outcome.id :differ) bad))
     :failed (rv-probe-summary (cdr outcomes)
                               same
                               not-mapped
                               (cons (list outcome.id result.what) bad)))))

(define rv-read-probe-files ((dir stringp) state)
  :returns (mv (okp booleanp) (files rv-probe-file-listp) state)
  :parents nil
  (b* (((mv erp objects state)
        (acl2::read-objects-from-file (str::cat (str-fix dir) "/probes.lsp")
                                      state))
       ((unless (and (not erp)
                     (consp objects)
                     (true-listp (car objects))))
        (mv nil nil state))
       ((mv okp files) (rv-probe-files-from-objects (car objects))))
    (mv okp files state)))

(define rv-go-rustc-probes ((dir stringp)
                            (edition rust::editionp)
                            (version rust::versionp)
                            state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv okp files state) (rv-read-probe-files dir state))
       ((unless okp) (mv :probes-lsp state))
       ((mv outcomes state)
        (rv-compare-probe-files files dir edition version nil state))
       ((mv same not-mapped bad) (rv-probe-summary outcomes 0 nil nil)))
    (mv (list (len outcomes) same not-mapped bad) state)))

; The two trees of a test, ours mapped to rustc's shape, and rustc's,
; modulo node information.

(define rv-probe-index ((id stringp) (probes rv-probe-listp) (i natp))
  :returns (mv (found booleanp) (index natp) (probe rv-probep))
  :parents nil
  (cond ((endp probes) (mv nil 0 (make-rv-probe :id "" :place nil :nats nil)))
        ((equal (rv-probe->id (car probes)) (str-fix id))
         (mv t (lnfix i) (rv-probe-fix (car probes))))
        (t (rv-probe-index id (cdr probes) (1+ (lnfix i))))))

(define rv-find-probe ((id stringp) (files rv-probe-file-listp))
  :returns (mv (file rv-probe-filep) (index natp) (probe rv-probep))
  :parents nil
  (b* (((when (endp files))
        (mv (make-rv-probe-file :dir "" :probes nil)
            0
            (make-rv-probe :id "" :place nil :nats nil)))
       (file (car files))
       ((mv found index probe)
        (rv-probe-index id (rv-probe-file->probes file) 0))
       ((unless found) (rv-find-probe id (cdr files))))
    (mv (rv-probe-file-fix file) index probe)))

(define rv-item-at ((index natp) (items rustc-item-listp))
  :returns (mv (okp booleanp) (item rustc-itemp))
  :parents nil
  (cond ((endp items) (mv nil (irr-rustc-item)))
        ((zp index) (mv t (rustc-item-fix (car items))))
        (t (rv-item-at (1- index) (cdr items)))))

(define rv100-item-at ((index natp) (items rustc100-item-listp))
  :returns (mv (okp booleanp) (item rustc100-itemp))
  :parents nil
  (cond ((endp items) (mv nil (irr-rustc100-item)))
        ((zp index) (mv t (rustc100-item-fix (car items))))
        (t (rv100-item-at (1- index) (cdr items)))))

(define rv-rustc-probe-trees ((dir stringp)
                              (id stringp)
                              (edition rust::editionp)
                              (version rust::versionp)
                              state)
  :returns (mv trees state)
  :parents nil
  (b* (((mv okp files state) (rv-read-probe-files dir state))
       ((unless okp) (mv :probes-lsp state))
       ((mv file index probe) (rv-find-probe id files)))
    (rust::version-case
     version
     :1.87.0
     (b* (((mv failure items state) (rv-probe-file-items file dir state))
          ((when failure) (mv failure state))
          ((mv failure ours) (rv-probe-ours probe edition))
          ((mv found item) (rv-item-at index items))
          ((mv okp theirs)
           (if found
               (rv-probe-theirs item (rv-probe->place probe))
             (mv nil (rv-rustc-node-ty (irr-rustc-ty))))))
       (mv (list :ours (or failure ours) :rustc (if okp theirs :item))
           state))
     :1.100.0
     (b* (((mv failure items state) (rv100-probe-file-items file dir state))
          ((when failure) (mv failure state))
          ((mv failure ours) (rv100-probe-ours probe edition))
          ((mv found item) (rv100-item-at index items))
          ((mv okp theirs)
           (if found
               (rv100-probe-theirs item (rv-probe->place probe))
             (mv nil (rv100-rustc-node-ty (irr-rustc100-ty))))))
       (mv (list :ours (or failure ours) :rustc (if okp theirs :item))
           state)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Our trees of whole files against rustc's:
; (rv-go-rustc-files dir edition version state) reads the same directory as
; rv-go-rustc-trees, written with rustc and rustc-ast-driver of the version,
; and for each source text that rustc parses,
; parses the text (lib.rs) as a source file of the version,
; maps its crate to the shape of the version
; (see rustc-abstract-syntax-mapping.lisp for 1.87.0
; and rustc100-abstract-syntax-mapping.lisp for 1.100.0),
; and compares it, modulo node information,
; with the crate that rustc-ast-driver wrote (export.lsp), converted.
; It returns a list of the number of source texts,
; the number on which the two crates are the same,
; and, for each other source text, its id with what is wrong:
; :differ if the two crates differ;
; :source or :parse if our side gives no crate
; (we reject the syntax of unstable features, which rustc's parser accepts);
; (:not-mapped ...) with the error of the mapping;
; or :export-lsp or (:convert ...) if rustc's tree is not there
; or does not convert.
; (rv-rustc-file-crates dir edition state) gives the two crates of a
; source text for 1.87.0, to see how they differ,
; and (rv100-rustc-file-crates dir edition state) for 1.100.0.

(define rv-rustc-file-crates ((dir stringp) (edition rust::editionp) state)
  :returns (mv failure
               (ours rustc-cratep)
               (theirs rustc-cratep)
               state)
  :parents nil
  (b* ((dir (str-fix dir))
       (irr (irr-rustc-crate))
       ((mv erp bytes state)
        (acl2::read-file-into-byte-list (str::cat dir "/lib.rs") state))
       ((unless (and (not erp) (byte-listp bytes)))
        (mv :source irr irr state))
       (parsed (parse-bytes bytes edition (rust::version-1.87.0) "t"))
       ((when (reserrp parsed)) (mv :parse irr irr state))
       ((mv erp ours) (crate-to-rustc (parsed-unit->crate parsed)))
       ((when erp) (mv (list :not-mapped erp) irr irr state))
       ((mv erp objects state)
        (acl2::read-objects-from-file (str::cat dir "/export.lsp") state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp irr irr state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp irr irr state))
       ((mv erp theirs) (rustc-crate-from-export-tree export))
       ((when erp) (mv (cons :convert erp) irr irr state)))
    (mv nil
        (rustc-crate-erase-info ours)
        (rustc-crate-erase-info theirs)
        state)))

(define rv100-rustc-file-crates ((dir stringp) (edition rust::editionp) state)
  :returns (mv failure
               (ours rustc100-cratep)
               (theirs rustc100-cratep)
               state)
  :parents nil
  (b* ((dir (str-fix dir))
       (irr (irr-rustc100-crate))
       ((mv erp bytes state)
        (acl2::read-file-into-byte-list (str::cat dir "/lib.rs") state))
       ((unless (and (not erp) (byte-listp bytes)))
        (mv :source irr irr state))
       (parsed (parse-bytes bytes edition (rust::version-1.100.0) "t"))
       ((when (reserrp parsed)) (mv :parse irr irr state))
       ((mv erp ours) (crate-to-rustc100 (parsed-unit->crate parsed)))
       ((when erp) (mv (list :not-mapped erp) irr irr state))
       ((mv erp objects state)
        (acl2::read-objects-from-file (str::cat dir "/export.lsp") state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp irr irr state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp irr irr state))
       ((mv erp theirs) (rustc100-crate-from-export-tree export))
       ((when erp) (mv (cons :convert erp) irr irr state)))
    (mv nil
        (rustc100-crate-erase-info ours)
        (rustc100-crate-erase-info theirs)
        state)))

; What is wrong with our crate of a source text against rustc's crate
; of the version: :differ, or what rv-rustc-file-crates gives,
; or nil if the two are the same.

(define rv-rustc-file-failure ((dir stringp)
                               (edition rust::editionp)
                               (version rust::versionp)
                               state)
  :returns (mv failure state)
  :parents nil
  (rust::version-case
   version
   :1.87.0 (b* (((mv failure ours theirs state)
                 (rv-rustc-file-crates dir edition state)))
             (mv (or failure (and (not (equal ours theirs)) :differ)) state))
   :1.100.0 (b* (((mv failure ours theirs state)
                  (rv100-rustc-file-crates dir edition state)))
              (mv (or failure (and (not (equal ours theirs)) :differ)) state))))

(define rv-rustc-files ((entries true-listp)
                        (dir stringp)
                        (edition rust::editionp)
                        (version rust::versionp)
                        (n natp)
                        (bad true-listp)
                        state)
  :returns (mv (n-same natp :hyp (natp n))
               (bad-ids true-listp :hyp (true-listp bad))
               state)
  :parents nil
  (b* (((when (endp entries)) (mv n (revappend bad nil) state))
       (entry (car entries))
       ((unless (and (consp entry)
                     (consp (cdr entry))
                     (stringp (cadr entry))
                     (consp (cddr entry))))
        (rv-rustc-files (cdr entries)
                        dir
                        edition
                        version
                        n
                        (cons (list entry :entry) bad)
                        state))
       (id (car entry))
       ((unless (member-eq (caddr entry) '(:both :export-only)))
        (rv-rustc-files (cdr entries) dir edition version n bad state))
       ((mv failure state)
        (rv-rustc-file-failure (str::cat (str-fix dir) "/" (cadr entry))
                               edition
                               version
                               state))
       ((when failure)
        (rv-rustc-files (cdr entries)
                        dir
                        edition
                        version
                        n
                        (cons (list id failure) bad)
                        state)))
    (rv-rustc-files (cdr entries) dir edition version (1+ n) bad state)))

(define rv-go-rustc-files ((dir stringp)
                           (edition rust::editionp)
                           (version rust::versionp)
                           state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv erp objects state)
        (acl2::read-objects-from-file (str::cat (str-fix dir) "/index.lsp")
                                      state))
       ((unless (and (not erp)
                     (consp objects)
                     (true-listp (car objects))))
        (mv :index state))
       (entries (car objects))
       ((mv n bad state)
        (rv-rustc-files entries dir edition version 0 nil state)))
    (mv (list (len entries) n bad) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The spans of our trees of whole files against rustc's:
; (rv-go-rustc-spans dir edition version state) reads the same directory as
; rv-go-rustc-files, and for each source text whose two crates are the same
; modulo node information, compares their spans one by one
; (see rustc-abstract-syntax-span-collection
; and rustc100-abstract-syntax-span-collection):
; ours are those of rustc-abstract-syntax-spans.lisp for 1.87.0
; and rustc100-abstract-syntax-spans.lisp for 1.100.0,
; and rustc's offsets of bytes become offsets of code points.
; It returns a list of the number of source texts,
; the number of those compared,
; the number of the spans of rustc's tree that ours has the same,
; the number that ours has otherwise,
; the number where ours is :none,
; and, for each source text where some span differs, or that is not compared,
; its id with the number of spans that differ, or with what is wrong.

; The offset in code points of each character of UTF-8 bytes,
; and of the end of the bytes, from its offset in bytes:
; a fast alist, to be freed.
; The offsets are those of the text after CR LF becomes LF,
; as rustc's offsets and ours are.

(define rv-code-point-table ((bytes byte-listp)
                             (offset natp)
                             (count natp)
                             table)
  :parents nil
  (b* (((when (endp bytes)) (hons-acons (lnfix offset) (lnfix count) table))
       ((when (and (equal (car bytes) 13)
                   (consp (cdr bytes))
                   (equal (cadr bytes) 10)))
        (rv-code-point-table (cdr bytes) offset count table))
       ((when (equal (logand (car bytes) #xc0) #x80))
        (rv-code-point-table (cdr bytes) (1+ (lnfix offset)) count table)))
    (rv-code-point-table (cdr bytes)
                         (1+ (lnfix offset))
                         (1+ (lnfix count))
                         (hons-acons (lnfix offset) (lnfix count) table))))

(define rv-span-to-code-points ((span rustc-spanp) table)
  :returns (new-span rustc-spanp)
  :parents nil
  (b* (((unless (rustc-span-case span :offsets)) (rustc-span-fix span))
       (lo (rustc-span-offsets->lo span))
       (hi (rustc-span-offsets->hi span))
       (lo-pair (hons-get lo table))
       (hi-pair (hons-get hi table)))
    (make-rustc-span-offsets :lo (if (and lo-pair (natp (cdr lo-pair)))
                                     (cdr lo-pair)
                                   lo)
                             :hi (if (and hi-pair (natp (cdr hi-pair)))
                                     (cdr hi-pair)
                                   hi))))

(define rv-compare-spans ((ours rustc-span-listp)
                          (theirs rustc-span-listp)
                          table
                          (same natp)
                          (differ natp)
                          (none-ours natp))
  :returns (mv (same natp) (differ natp) (none-ours natp))
  :parents nil
  (b* ((same (lnfix same))
       (differ (lnfix differ))
       (none-ours (lnfix none-ours))
       ((when (or (endp ours) (endp theirs))) (mv same differ none-ours))
       ;; The empty span at the start of the text is rustc's dummy span,
       ;; which rustc-ast-driver writes as no span.
       (our (if (equal (rustc-span-fix (car ours))
                       (make-rustc-span-offsets :lo 0 :hi 0))
                (rustc-span-none)
              (rustc-span-fix (car ours))))
       (their (rv-span-to-code-points (car theirs) table))
       ((mv same differ none-ours)
        (cond ((and (rustc-span-case their :none)
                    (rustc-span-case our :none))
               (mv same differ none-ours))
              ((equal our their) (mv (1+ same) differ none-ours))
              ((rustc-span-case our :none) (mv same differ (1+ none-ours)))
              (t (mv same (1+ differ) none-ours)))))
    (rv-compare-spans (cdr ours) (cdr theirs) table same differ none-ours)))

(define rv-rustc-file-spans ((dir stringp) (edition rust::editionp) state)
  :returns (mv failure
               (same natp)
               (differ natp)
               (none-ours natp)
               state)
  :parents nil
  (b* ((dir (str-fix dir))
       ((mv erp bytes state)
        (acl2::read-file-into-byte-list (str::cat dir "/lib.rs") state))
       ((unless (and (not erp) (byte-listp bytes)))
        (mv :source 0 0 0 state))
       (parsed (parse-bytes bytes edition (rust::version-1.87.0) "t"))
       ((when (reserrp parsed)) (mv :parse 0 0 0 state))
       ((mv erp ours) (crate-to-rustc-with-spans
                       (parsed-unit->crate parsed)
                       (parsed-unit->unit parsed)))
       ((when erp) (mv (list :not-mapped erp) 0 0 0 state))
       ((mv erp objects state)
        (acl2::read-objects-from-file (str::cat dir "/export.lsp") state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp 0 0 0 state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp 0 0 0 state))
       ((mv erp theirs) (rustc-crate-from-export-tree export))
       ((when erp) (mv (cons :convert erp) 0 0 0 state))
       ((unless (equal (rustc-crate-erase-info ours)
                       (rustc-crate-erase-info theirs)))
        (mv :differ 0 0 0 state))
       (table (rv-code-point-table bytes 0 0 nil))
       ((mv same differ none-ours)
        (rv-compare-spans (rustc-crate-collect-spans ours)
                          (rustc-crate-collect-spans theirs)
                          table
                          0
                          0
                          0)))
    (prog2$ (fast-alist-free table)
            (mv nil same differ none-ours state))))

; The same for rustc 1.100.0, whose spans are compared
; as spans of the fixtype of rustc 1.87.0, which have the same form.

(define rv100-span-to-rustc ((span rustc100-spanp))
  :returns (new-span rustc-spanp)
  :parents nil
  (rustc100-span-case span
                      :none (rustc-span-none)
                      :offsets (make-rustc-span-offsets :lo span.lo
                                                        :hi span.hi)))

(define rv100-span-list-to-rustc ((spans rustc100-span-listp))
  :returns (new-spans rustc-span-listp)
  :parents nil
  (if (endp spans)
      nil
    (cons (rv100-span-to-rustc (car spans))
          (rv100-span-list-to-rustc (cdr spans)))))

(define rv100-rustc-file-spans ((dir stringp) (edition rust::editionp) state)
  :returns (mv failure
               (same natp)
               (differ natp)
               (none-ours natp)
               state)
  :parents nil
  (b* ((dir (str-fix dir))
       ((mv erp bytes state)
        (acl2::read-file-into-byte-list (str::cat dir "/lib.rs") state))
       ((unless (and (not erp) (byte-listp bytes)))
        (mv :source 0 0 0 state))
       (parsed (parse-bytes bytes edition (rust::version-1.100.0) "t"))
       ((when (reserrp parsed)) (mv :parse 0 0 0 state))
       ((mv erp ours) (crate-to-rustc100-with-spans
                       (parsed-unit->crate parsed)
                       (parsed-unit->unit parsed)))
       ((when erp) (mv (list :not-mapped erp) 0 0 0 state))
       ((mv erp objects state)
        (acl2::read-objects-from-file (str::cat dir "/export.lsp") state))
       ((unless (and (not erp) (consp objects) (atom (cdr objects))))
        (mv :export-lsp 0 0 0 state))
       ((mv okp export) (rustc-export-tree-from-object (car objects)))
       ((unless okp) (mv :export-lsp 0 0 0 state))
       ((mv erp theirs) (rustc100-crate-from-export-tree export))
       ((when erp) (mv (cons :convert erp) 0 0 0 state))
       ((unless (equal (rustc100-crate-erase-info ours)
                       (rustc100-crate-erase-info theirs)))
        (mv :differ 0 0 0 state))
       (table (rv-code-point-table bytes 0 0 nil))
       ((mv same differ none-ours)
        (rv-compare-spans
         (rv100-span-list-to-rustc (rustc100-crate-collect-spans ours))
         (rv100-span-list-to-rustc (rustc100-crate-collect-spans theirs))
         table
         0
         0
         0)))
    (prog2$ (fast-alist-free table)
            (mv nil same differ none-ours state))))

(define rv-rustc-file-spans-of-version ((dir stringp)
                                        (edition rust::editionp)
                                        (version rust::versionp)
                                        state)
  :returns (mv failure
               (same natp)
               (differ natp)
               (none-ours natp)
               state)
  :parents nil
  (rust::version-case version
                      :1.87.0 (rv-rustc-file-spans dir edition state)
                      :1.100.0 (rv100-rustc-file-spans dir edition state)))

(define rv-rustc-spans ((entries true-listp)
                        (dir stringp)
                        (edition rust::editionp)
                        (version rust::versionp)
                        (n natp)
                        (same natp)
                        (differ natp)
                        (none-ours natp)
                        (bad true-listp)
                        state)
  :returns (mv n same differ none-ours bad state)
  :parents nil
  (b* ((n (lnfix n))
       (same (lnfix same))
       (differ (lnfix differ))
       (none-ours (lnfix none-ours))
       ((when (endp entries))
        (mv n same differ none-ours (revappend bad nil) state))
       (entry (car entries))
       ((unless (and (consp entry)
                     (consp (cdr entry))
                     (stringp (cadr entry))
                     (consp (cddr entry))))
        (rv-rustc-spans (cdr entries) dir edition version n same differ
                        none-ours (cons (list entry :entry) bad) state))
       (id (car entry))
       ((unless (member-eq (caddr entry) '(:both :export-only)))
        (rv-rustc-spans (cdr entries) dir edition version n same differ
                        none-ours bad state))
       ((mv failure file-same file-differ file-none state)
        (rv-rustc-file-spans-of-version
         (str::cat (str-fix dir) "/" (cadr entry))
         edition
         version
         state))
       ((when failure)
        (rv-rustc-spans (cdr entries) dir edition version n same differ
                        none-ours (cons (list id failure) bad) state)))
    (rv-rustc-spans (cdr entries)
                    dir
                    edition
                    version
                    (1+ n)
                    (+ same (lnfix file-same))
                    (+ differ (lnfix file-differ))
                    (+ none-ours (lnfix file-none))
                    (if (zp file-differ) bad (cons (list id file-differ) bad))
                    state)))

(define rv-go-rustc-spans ((dir stringp)
                           (edition rust::editionp)
                           (version rust::versionp)
                           state)
  :returns (mv summary state)
  :parents nil
  (b* (((mv erp objects state)
        (acl2::read-objects-from-file (str::cat (str-fix dir) "/index.lsp")
                                      state))
       ((unless (and (not erp)
                     (consp objects)
                     (true-listp (car objects))))
        (mv :index state))
       (entries (car objects))
       ((mv n same differ none-ours bad state)
        (rv-rustc-spans entries dir edition version 0 0 0 0 nil state)))
    (mv (list (len entries) n same differ none-ours bad) state)))
