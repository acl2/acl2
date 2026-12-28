; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "spans")
(include-book "keywords")

(include-book "std/strings/cat" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ tokens
  :parents (syntax-for-tools)
  :short "Rust tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "We introduce fixtypes for Rust tokens
     ["
    (xdoc::ahref "https://doc.rust-lang.org/1.87.0/reference/tokens.html"
                 "Reference: Tokens; rustc 1.87.0")
    "],
     the output of the lexer and the input of the parser
     (via token trees, introduced separately).
     Since keyword classification is edition-dependent
     (see @(see keywords)),
     and lexing is edition-parameterized anyway,
     keywords are a token kind of their own,
     separate from identifiers;
     weak keywords are lexed as identifiers.")
   (xdoc::p
    "Following rustc's lexer, literal tokens store
     their content as written
     (e.g. digits with any @('_') separators, escapes undecoded)
     together with any suffix;
     decoding and validation happen in later phases.
     This choice preserves the information needed
     to reprint tokens exactly as read.")
   (xdoc::p
    "The delimiters @('( )'), @('[ ]'), and @('{ }')
     are their own token kinds, distinct from punctuation,
     because they are structural in token trees.
     The lone underscore @('_') is a punctuation token
     ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.87.0/reference/tokens.html#punctuation"
     "Reference: Punctuation")
    "],
     not an identifier.
     Doc comments are tokens
     (they turn into attributes during parsing),
     while non-doc comments and whitespace are trivia:
     they appear only in the lexeme layer,
     which the lexer produces
     and which supports exact reprinting of source text."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *punctuation*
  :short "The punctuation tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the 47 punctuation tokens of
     ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.87.0/reference/tokens.html#punctuation"
     "Reference: Punctuation")
    "],
     including the lone underscore @('_'),
     and including @('<-') and @('~'),
     which are currently unused by the language but are lexed as tokens.")
   (xdoc::p
    "The value of a @(':punct') token is expected to be
     one of these strings;
     see @(tsee punctuationp).
     Note that the lexer applies maximal munch,
     e.g. @('>>=') lexes as one token,
     and that the parser may later split tokens like @('>>')
     when closing nested generic argument lists."))
  (list "+" "-" "*" "/" "%" "^" "!" "&" "|"
        "&&" "||" "<<" ">>"
        "+=" "-=" "*=" "/=" "%=" "^=" "&=" "|=" "<<=" ">>="
        "=" "==" "!=" ">" "<" ">=" "<="
        "@" "_" "." ".." "..." "..="
        "," ";" ":" "::"
        "->" "=>" "<-"
        "#" "$" "?" "~"))

(assert-event (string-listp *punctuation*))
(assert-event (equal (len *punctuation*) 47))
(assert-event (no-duplicatesp-equal *punctuation*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define punctuationp ((string stringp))
  :returns (yes/no booleanp)
  :short "Check if a string is a punctuation token."
  (and (member-equal (str-fix string) *punctuation*) t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum delim
  :short "Fixtype of delimiters."
  :long
  (xdoc::topstring
   (xdoc::p
    "Parentheses, square brackets, and curly braces
     ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.87.0/reference/tokens.html#delimiters"
     "Reference: Delimiters")
    "].
     A delimiter kind, together with an opening/closing indication,
     forms a delimiter token; see @(tsee token).
     In token trees, a matched pair of delimiter tokens
     becomes a delimited group."))
  (:paren ())
  (:bracket ())
  (:brace ())
  :pred delimp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-delim
  :short "A delimiter witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type delimp
  :body (delim-paren))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum radix
  :short "Fixtype of radixes of integer literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "Decimal (no prefix), binary (@('0b')),
     octal (@('0o')), and hexadecimal (@('0x'))."))
  (:dec ())
  (:bin ())
  (:oct ())
  (:hex ())
  :pred radixp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod int-lit
  :short "Fixtype of integer literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "An integer literal consists of a radix,
     the digits as written
     (without the radix prefix, and
     possibly containing @('_') separators),
     and a suffix.")
   (xdoc::p
    "The suffix is the identifier-shaped text
     immediately following the digits,
     as written; the empty string means no suffix.
     At the lexical level any such suffix is accepted
     (e.g. @('1px') lexes as the integer 1 with suffix @('\"px\"'));
     only later phases restrict suffixes
     to the standard ones (@('u8'), ..., @('usize'),
     @('i8'), ..., @('isize'), and,
     via type inference reinterpretation, @('f32') and @('f64')).")
   (xdoc::p
    "The numeric value of the literal is not stored;
     it is computed by later phases from the digits.
     Keeping the digits as written supports exact reprinting."))
  ((radix radix)
   (digits string)
   (suffix string))
  :pred int-litp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-int-lit
  :short "An integer-literal witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type int-litp
  :body (make-int-lit :radix (radix-dec) :digits "" :suffix ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod float-lit
  :short "Fixtype of float literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "A float literal consists of
     the text of its number, as written,
     and a suffix, as written
     (the empty string means no suffix).
     The text has the integer digits,
     then possibly a period, possibly followed by fraction digits,
     then possibly an exponent, with its letter, optional sign, and digits;
     the digits may contain @('_') separators.
     Examples are @('\"2.\"'), @('\"0.5\"'),
     @('\"1e10\"'), and @('\"1_000.0E-3\"').")
   (xdoc::p
    "As for integer literals,
     any identifier-shaped suffix is accepted at the lexical level
     (e.g. @('1.5px'), or @('1e2e3') with suffix @('\"e3\"')),
     only later phases restrict suffixes
     to the standard ones (@('f32') and @('f64')),
     and the value of the literal is not stored:
     it is computed by later phases from the text.
     An integer literal with a float suffix, like @('1f32'),
     is an integer literal token (see @(tsee int-lit))."))
  ((text string)
   (suffix string))
  :pred float-litp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-float-lit
  :short "A float-literal witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type float-litp
  :body (make-float-lit :text "" :suffix ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod char-lit
  :short "Fixtype of character and byte literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character literal, or a byte literal (with the @('b') prefix),
     consists of the text between the quotes, as written,
     and a suffix, as written
     (the empty string means no suffix).
     Escapes are not processed:
     as for integer literals,
     the value of the literal is computed by later phases,
     and keeping the text as written supports exact reprinting."))
  ((byte bool)
   (text string)
   (suffix string))
  :pred char-litp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-char-lit
  :short "A character-literal witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type char-litp
  :body (make-char-lit :byte nil :text "" :suffix ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum str-kind
  :short "Fixtype of kinds of string literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "Plain string literals, byte string literals (prefix @('b')),
     and C string literals (prefix @('c'))."))
  (:plain ())
  (:byte ())
  (:c ())
  :pred str-kindp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-str-kind
  :short "A string-literal-kind witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type str-kindp
  :body (str-kind-plain))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod str-lit
  :short "Fixtype of string literals, of all kinds, raw or not."
  :long
  (xdoc::topstring
   (xdoc::p
    "A string literal consists of its kind,
     whether it is raw,
     the text between the double quotes, as written,
     and a suffix, as written
     (the empty string means no suffix).")
   (xdoc::p
    "The @('raw') component is @('nil') for a non-raw literal,
     and for a raw literal the number of @('#') delimiting it,
     e.g. 0 for @('r\"...\"') and 2 for @('r##\"...\"##').
     The text of a non-raw literal is as written,
     with escapes unprocessed;
     the text of a raw literal has no escapes."))
  ((kind str-kind)
   (raw acl2::maybe-natp)
   (text string)
   (suffix string))
  :pred str-litp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-str-lit
  :short "A string-literal witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type str-litp
  :body (make-str-lit :kind (str-kind-plain) :raw nil :text "" :suffix ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum lit
  :short "Fixtype of literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "Integer literals, float literals, character and byte literals,
     and string literals of all kinds."))
  (:int ((int int-lit)))
  (:float ((float float-lit)))
  (:char ((char char-lit)))
  (:str ((str str-lit)))
  :pred litp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-lit
  :short "A literal witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type litp
  :body (lit-int (irr-int-lit)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum doc-style
  :short "Fixtype of doc comment styles."
  :long
  (xdoc::topstring
   (xdoc::p
    "Outer doc comments (@('///') and @('/** */'))
     document the item that follows them;
     inner doc comments (@('//!') and @('/*! */'))
     document the enclosing item."))
  (:outer ())
  (:inner ())
  :pred doc-stylep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum token
  :short "Fixtype of tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier token stores its name
     (without the @('r#') prefix if raw),
     whether it is raw,
     and its spelling.
     The name is in Unicode Normalization Form C (NFC):
     two identifiers are the same identifier
     when their names are equal.
     The spelling is the identifier as it is written in the source text
     (also without the @('r#') prefix),
     of which the name is the NFC form;
     the two are equal for an identifier in ASCII,
     and for most others.
     The text of the token is made from the spelling
     (see @(tsee token-text)).
     Weak keywords and the path segment keywords used as names
     are identifier tokens;
     strict and reserved keywords are keyword tokens
     (classified per edition at lexing time; see @(see keywords)).
     A side condition on lexing is that
     a raw identifier must not be
     @('crate'), @('self'), @('super'), or @('Self').")
   (xdoc::p
    "A lifetime token stores its name
     without the leading @('''),
     and without the @('r#') prefix if raw
     (raw lifetimes such as @(''r#fn') were added in rustc 1.83);
     whether it is raw;
     and its spelling, as for an identifier.
     The anonymous lifetime @(''_') has name @('\"_\"').
     Whether the name is normalized depends on the version of Rust:
     rustc 1.87.0 does not normalize the names of lifetimes and labels,
     so there the name is the spelling;
     rustc 1.100.0 normalizes them as it does identifiers,
     so there the name is the NFC form of the spelling.
     The two are equal for a lifetime in ASCII,
     and for most others.")
   (xdoc::p
    "A punctuation token stores its text,
     expected to satisfy @(tsee punctuationp).")
   (xdoc::p
    "A doc comment token stores its style,
     whether it is block-form,
     and its content text
     (between the opening and closing markers, exclusive)."))
  (:ident ((name string)
           (raw bool)
           (spelling string)))
  (:keyword ((name string)))
  (:lifetime ((name string)
              (raw bool)
              (spelling string)))
  (:lit ((lit lit)))
  (:punct ((value string)))
  (:open-delim ((delim delim)))
  (:close-delim ((delim delim)))
  (:doc-comment ((style doc-style)
                 (block bool)
                 (content string)))
  :pred tokenp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-token
  :short "A token witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type tokenp
  :body (token-ident "" nil ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist token-list
  :short "Fixtype of lists of tokens."
  :elt-type token
  :true-listp t
  :elementp-of-nil nil
  :pred token-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod token+span
  :short "Fixtype of tokens with spans."
  ((token token)
   (span span))
  :pred token+span-p)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-token+span
  :short "A token-with-span witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type token+span-p
  :body (make-token+span :token (irr-token) :span (irr-span)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist token+span-list
  :short "Fixtype of lists of tokens with spans."
  :elt-type token+span
  :true-listp t
  :elementp-of-nil nil
  :pred token+span-listp)

;;;;;;;;;;;;;;;;;;;;

(defrule token+span-listp-of-append
  (implies (and (token+span-listp x)
                (token+span-listp y))
           (token+span-listp (append x y)))
  :induct t
  :enable binary-append)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum lexeme
  :short "Fixtype of lexemes."
  :long
  (xdoc::topstring
   (xdoc::p
    "A lexeme is a token or trivia:
     whitespace, a non-doc comment, or a shebang.
     The lexer produces lexemes;
     tokenization filters out the trivia.
     Keeping the trivia, with its text,
     supports exact reprinting of source files.")
   (xdoc::p
    "A whitespace lexeme stores its text as written.
     A comment lexeme stores whether it is block-form
     and its content text
     (between the opening and closing markers, exclusive);
     nested block comments are a single comment lexeme.")
   (xdoc::p
    "A shebang lexeme stores the text after the @('#!').
     A shebang is not a lexeme of the lexical grammar,
     and the lexer does not produce one:
     it starts after the shebang (see @(tsee shebang-length)).
     There is a lexeme for it so that the lexemes of a source unit
     cover all of its text (see @(see source-units));
     a source unit has at most one, the first of its lexemes."))
  (:token ((token token)))
  (:whitespace ((content string)))
  (:comment ((block bool)
             (content string)))
  (:shebang ((content string)))
  :pred lexemep)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-lexeme
  :short "A lexeme witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type lexemep
  :body (lexeme-whitespace ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist lexeme-list
  :short "Fixtype of lists of lexemes."
  :elt-type lexeme
  :true-listp t
  :elementp-of-nil nil
  :pred lexeme-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod lexeme+span
  :short "Fixtype of lexemes with spans."
  ((lexeme lexeme)
   (span span))
  :pred lexeme+span-p)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-lexeme+span
  :short "A lexeme-with-span witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type lexeme+span-p
  :body (make-lexeme+span :lexeme (irr-lexeme) :span (irr-span)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist lexeme+span-list
  :short "Fixtype of lists of lexemes with spans."
  :elt-type lexeme+span
  :true-listp t
  :elementp-of-nil nil
  :pred lexeme+span-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Basic checks that the fixtypes fit together as intended.

(assert-event (tokenp (token-ident "foo" nil "foo")))
(assert-event (tokenp (token-ident "union" nil "union"))) ; weak keyword
(assert-event (tokenp (token-keyword "fn")))
(assert-event (tokenp (token-lifetime "a" nil "a")))
(assert-event (tokenp (token-lifetime "_" nil "_")))
(assert-event (punctuationp "->"))
(assert-event (punctuationp "_"))
(assert-event (not (punctuationp "**")))
(assert-event (tokenp (token-punct "->")))
(assert-event (tokenp (token-lit (lit-int (make-int-lit :radix (radix-hex)
                                                        :digits "7f_ff"
                                                        :suffix "u16")))))
(assert-event (tokenp (token-lit (lit-float (make-float-lit :text "1_000.0E-3"
                                                            :suffix "f64")))))
(assert-event (tokenp (token-open-delim (delim-brace))))
(assert-event (lexemep (lexeme-comment t " nested /* ok */ ")))
(assert-event (token+span-listp (list (make-token+span
                                       :token (token-keyword "fn")
                                       :span (irr-span)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The text of tokens and of lexemes.

; For the guards of str::cat with more than two strings,
; and of the string of the "#" characters of a raw literal.
(local (include-book "std/typed-lists/character-listp" :dir :system))
(local (in-theory (enable string-listp)))

(define int-lit-text ((lit int-litp))
  :returns (text stringp)
  :short "Text of an integer literal."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the radix prefix, if any, the digits, and the suffix."))
  (b* (((int-lit lit)))
    (str::cat (radix-case lit.radix :dec "" :bin "0b" :oct "0o" :hex "0x")
              lit.digits
              lit.suffix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define float-lit-text ((lit float-litp))
  :returns (text stringp)
  :short "Text of a float literal."
  (b* (((float-lit lit)))
    (str::cat lit.text lit.suffix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define char-lit-text ((lit char-litp))
  :returns (text stringp)
  :short "Text of a character or byte literal."
  (b* (((char-lit lit)))
    (str::cat (if lit.byte "b'" "'") lit.text "'" lit.suffix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define str-lit-text ((lit str-litp))
  :returns (text stringp)
  :short "Text of a string literal, of any kind, raw or not."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the prefix of the kind, if any;
     for a raw literal, @('r') and its @('#') characters;
     the text between double quotes;
     for a raw literal, its @('#') characters again;
     and the suffix."))
  (b* (((str-lit lit))
       (prefix (str-kind-case lit.kind :plain "" :byte "b" :c "c"))
       ((unless lit.raw)
        (str::cat prefix "\"" lit.text "\"" lit.suffix))
       (hashes (acl2::implode (make-list lit.raw :initial-element #\#))))
    (str::cat prefix "r" hashes "\"" lit.text "\"" hashes lit.suffix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lit-text ((lit litp))
  :returns (text stringp)
  :short "Text of a literal."
  (lit-case lit
            :int (int-lit-text lit.int)
            :float (float-lit-text lit.float)
            :char (char-lit-text lit.char)
            :str (str-lit-text lit.str)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define token-text ((token tokenp))
  :returns (text stringp)
  :short "Text of a token."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the token as it is written in a source text,
     computed from the components of the token alone.
     The text of an identifier is its spelling, not its name,
     which is the spelling in Normalization Form C,
     and so is the text of a lifetime,
     whose name may be the spelling in Normalization Form C too.
     The text of a raw identifier starts with @('r#'),
     and that of a lifetime with a single quote, or with @(''r#') if raw.
     A doc comment has its markers:
     @('///') or @('//!') for a line doc comment,
     and for a block doc comment
     @('/**') or @('/*!'), and @('*/') at the end.")
   (xdoc::p
    "Like the text in the components of tokens,
     the result is a string that holds UTF-8.")
   (xdoc::p
    "The token that the tokenizer makes of a lexeme CST
     has the text of the CST:
     see @(tsee lexeme-text-of-abs-lexeme)."))
  (token-case
   token
   :ident (if token.raw (str::cat "r#" token.spelling) token.spelling)
   :keyword token.name
   :lifetime (str::cat (if token.raw "'r#" "'") token.spelling)
   :lit (lit-text token.lit)
   :punct token.value
   :open-delim (delim-case token.delim :paren "(" :bracket "[" :brace "{")
   :close-delim (delim-case token.delim :paren ")" :bracket "]" :brace "}")
   :doc-comment (b* ((outer (doc-style-case token.style :outer t :inner nil)))
                  (if token.block
                      (str::cat (if outer "/**" "/*!") token.content "*/")
                    (str::cat (if outer "///" "//!") token.content)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lexeme-text ((lexeme lexemep))
  :returns (text stringp)
  :short "Text of a lexeme."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the lexeme as it is written in a source text,
     computed from the components of the lexeme alone
     (see @(tsee token-text) for tokens).
     A comment has its markers:
     @('//') for a line comment,
     and @('/*') and @('*/') for a block comment.
     A shebang starts with @('#!')."))
  (lexeme-case
   lexeme
   :token (token-text lexeme.token)
   :whitespace lexeme.content
   :comment (if lexeme.block
                (str::cat "/*" lexeme.content "*/")
              (str::cat "//" lexeme.content))
   :shebang (str::cat "#!" lexeme.content)))
