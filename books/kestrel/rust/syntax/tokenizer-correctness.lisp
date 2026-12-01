; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "tokenizer")
(include-book "input-format")
(include-book "lexer-completeness")

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/typed-lists-light/nat-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ tokenizer-correctness
  :parents (tokenizer)
  :short "Theorems that the tokenizer satisfies its specification."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tokenizer turns the lexeme CSTs of the lexer
     into lexemes and tokens (see @(see tokenizer)).
     Its specification is in @(see extra-grammatical-restrictions):
     the tokenizer rejects a correct lexing exactly when
     the lexing does not satisfy @(tsee tokenization-conditions-okp),
     that is, the side conditions [SC5] and, in edition 2024, [SC15];
     and it makes a keyword token exactly of the lexemes
     that satisfy @(tsee keyword-lexeme-cst-p) [SC6].")
   (xdoc::p
    "The abstraction functions can fail in many places:
     where a tree does not have the shape
     that the function for its kind expects,
     where a character has no encoding in UTF-8,
     where the text of a punctuation token is not a known one.
     We prove that none of these happens on a lexeme CST,
     for any tree that matches the rule @('lexeme'),
     not only for the trees that the lexer builds:
     see @(tsee reserrp-of-abs-lexeme-when-lexeme-cst-p).
     The proofs open the matching of a tree against its rule,
     as those in @(see lexer-tree-completeness) do.")
   (xdoc::p
    "The theorem about a list of lexemes is
     @(tsee reserrp-of-lexeme-csts-to-lexemes-when-lexing-okp),
     and the one about keywords is
     @(tsee keyword-lexeme-cst-p-is-keyword-token-of-abs-lexeme).")
   (xdoc::p
    "The lexeme that the tokenizer makes of a lexeme CST
     keeps the text of the CST:
     see @(tsee lexeme-text-of-abs-lexeme).
     So the lexemes of a source unit give back its text
     (see @(see source-units)).")
   (xdoc::p
    "A lexeme other than a comment or a character or string literal
     has only ASCII characters, characters of identifiers, and whitespace:
     see @(tsee plain-codes-p-of-tree->string-when-lexeme-plainp).")
   (xdoc::p
    "The tokenizer decides keywords and the excluded raw names
     on the spelling of an identifier, and rustc on its name,
     which is the spelling in Normalization Form C.
     The decisions are the same:
     see @(tsee keyword-p-of-identifier-name) and
     @(tsee member-equal-of-identifier-name-and-excluded-names).")
   (xdoc::p
    "With the theorems about the lexer
     (see @(see lexer-correctness), @(see lexer-maximal-munch),
     and @(see lexer-completeness)),
     these give the two theorems about @(tsee tokenize-rust):
     @(tsee lexing-in-edition-okp-of-lexemize-rust) and
     @(tsee tokenize-rust-succeeds-when-lexing-in-edition-okp).
     So the tokenizer succeeds on exactly the inputs
     that are lexically valid in the edition:
     those that have a lexing
     that satisfies @(tsee lexing-in-edition-okp)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; General facts.

; The string of a terminated tree has no rule names to discard.

(defruledl abs-symbols-to-nats-when-nat-listp
  (implies (nat-listp x)
           (equal (abs-symbols-to-nats x) x))
  :induct t
  :enable abs-symbols-to-nats)

; Unicode scalar values have an encoding.

(defruledl code-points-to-utf-8-string-when-scalar-values
  (implies (unicode::scalar-value-listp nats)
           (and (stringp (code-points-to-utf-8-string nats))
                (not (reserrp (code-points-to-utf-8-string nats)))))
  :enable (code-points-to-utf-8-string
           unicode::nat-listp-when-code-point-listp
           acl2::not-reserrp-when-stringp))

; The parts of a list of scalar values that the tokenizer takes.

(defruledl scalar-value-listp-of-nthcdr
  (implies (unicode::scalar-value-listp x)
           (unicode::scalar-value-listp (nthcdr n x)))
  :induct (nthcdr n x)
  :enable nthcdr)

(defruledl scalar-value-listp-of-butlast
  (implies (unicode::scalar-value-listp x)
           (unicode::scalar-value-listp (butlast x n)))
  :enable (butlast nfix fix))

; A tree that matches a rule name is a tree for that rule.

(defruledl rulename-when-cst-matchp$
  (implies (and (cst-matchp$ tree elem)
                (abnf::element-case elem :rulename))
           (and (equal (abnf::tree-kind tree) :nonleaf)
                (equal (abnf::tree-nonleaf->rulename? tree)
                       (abnf::element-rulename->get elem))))
  :enable cst-matchp$
  :expand ((abnf::tree-match-element-p tree elem *lexical-grammar*)
           (abnf::tree-terminatedp tree)))

(defruledl check-tree-nonleaf?-when-cst-matchp$
  (implies (and (cst-matchp$ tree elem)
                (abnf::element-case elem :rulename))
           (equal (abnf::check-tree-nonleaf? tree)
                  (abnf::rulename->get (abnf::element-rulename->get elem))))
  :enable abnf::check-tree-nonleaf?
  :use rulename-when-cst-matchp$)

; The rules that the proofs about the abstraction functions share.

(local
 (deftheory abs-facts
   '(abs-symbols-to-nats-when-nat-listp
     code-points-to-utf-8-string-when-scalar-values
     nat-listp-of-tree->string-when-cst-matchp$
     scalar-value-listp-of-tree->string-when-cst-matchp$
     check-tree-nonleaf?-when-cst-matchp$
     scalar-value-listp-of-nthcdr
     scalar-value-listp-of-butlast
     not-reserrp-when-lexemep
     not-reserrp-when-tokenp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Whitespace and comments.

(defruledl abs-whitespace-succeeds
  (implies (cst-matchp tree "whitespace")
           (not (reserrp (abs-whitespace tree))))
  :enable (abs-whitespace
           abs-facts
           check-tree-utilities)
  :use (:instance rulename-when-cst-matchp$
                  (elem (abnf::element-rulename
                         (abnf::rulename "whitespace")))))

; A tree for a comment holds a tree for one of the six kinds.

(defrulel comment-facts
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (cst-matchp tree "comment")
             (and (equal (abnf::check-tree-nonleaf-1-1 tree "comment") sub)
                  (not (reserrp sub))
                  (or (cst-matchp sub "line-comment")
                      (cst-matchp sub "outer-line-doc")
                      (cst-matchp sub "inner-line-doc")
                      (cst-matchp sub "block-comment")
                      (cst-matchp sub "outer-block-doc")
                      (cst-matchp sub "inner-block-doc")))))
  :rule-classes nil
  :enable (tree-matching
           check-tree-utilities)
  :disable (abnf::tree->string)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; A block comment has its opening and closing markers,
; so it is at least as long as the tokenizer requires.

(defruledl shape-of-tree->string-when-block-comment
  (implies (cst-matchp tree "block-comment")
           (b* ((string (abnf::tree->string tree)))
             (and (prefixp (list #x2f #x2a) string)
                  (<= 4 (len string)))))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl shape-of-tree->string-when-outer-block-doc
  (implies (cst-matchp tree "outer-block-doc")
           (b* ((string (abnf::tree->string tree)))
             (and (prefixp (list #x2f #x2a #x2a) string)
                  (<= 5 (len string)))))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl shape-of-tree->string-when-inner-block-doc
  (implies (cst-matchp tree "inner-block-doc")
           (b* ((string (abnf::tree->string tree)))
             (and (prefixp (list #x2f #x2a #x21) string)
                  (<= 5 (len string)))))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl abs-comment-succeeds
  (implies (cst-matchp tree "comment")
           (not (reserrp (abs-comment tree))))
  :enable (abs-comment
           abs-facts
           start-of-tree->string-when-line-comment
           start-of-tree->string-when-outer-line-doc
           start-of-tree->string-when-inner-line-doc
           shape-of-tree->string-when-block-comment
           shape-of-tree->string-when-outer-block-doc
           shape-of-tree->string-when-inner-block-doc)
  :use comment-facts)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers and lifetimes.

(defruledl check-tree-nonleaf-when-cst-matchp$
  (implies (and (cst-matchp$ tree elem)
                (abnf::element-case elem :rulename)
                (stringp name)
                (equal (abnf::element-rulename->get elem)
                       (abnf::rulename name)))
           (equal (abnf::check-tree-nonleaf tree name)
                  (abnf::tree-nonleaf->branches tree)))
  :enable abnf::check-tree-nonleaf
  :use rulename-when-cst-matchp$)

(defruledl abs-identifier-or-keyword-succeeds
  (implies (cst-matchp tree "identifier-or-keyword")
           (not (reserrp (abs-identifier-or-keyword tree edition))))
  :enable (abs-identifier-or-keyword
           identifier-name
           abs-facts
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp))

; The tokenizer compares the encoding of a name with the excluded names,
; which are strings [SC5].
; That is the same as comparing the name with their code points,
; since decoding inverts encoding.

(defruledl equal-of-code-points-to-utf-8-string-and-constant
  (implies (and (syntaxp (quotep string))
                (unicode::scalar-value-listp x)
                (stringp string))
           (equal (equal (code-points-to-utf-8-string x) string)
                  (and (equal x (utf-8-string-to-code-points string))
                       (equal (code-points-to-utf-8-string
                               (utf-8-string-to-code-points string))
                              string))))
  :enable (code-points-to-utf-8-string-when-scalar-values
           unicode::nat-listp-when-code-point-listp)
  :disable (utf-8-string-to-code-points-of-code-points-to-utf-8-string)
  :use (:instance utf-8-string-to-code-points-of-code-points-to-utf-8-string
                  (text x)))

; The abstraction of a raw identifier, and of a lifetime,
; fails exactly on the excluded names [SC5].

(defruledl reserrp-of-abs-raw-identifier
  (implies (cst-matchp tree "raw-identifier")
           (equal (reserrp (abs-raw-identifier tree))
                  (and (member-equal (nthcdr 2 (abnf::tree->string tree))
                                     (list (string=>nats "crate")
                                           (string=>nats "self")
                                           (string=>nats "super")
                                           (string=>nats "Self")))
                       t)))
  :enable (abs-raw-identifier
           identifier-name
           abs-facts
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp
           equal-of-code-points-to-utf-8-string-and-constant)
  :use start-of-tree->string-when-raw-identifier)

(defruledl reserrp-of-abs-lifetime-token
  (implies (cst-matchp tree "lifetime-token")
           (equal (reserrp (abs-lifetime-token tree))
                  (and (prefixp (list #x27 #x72 #x23) (abnf::tree->string tree))
                       (member-equal (nthcdr 3 (abnf::tree->string tree))
                                     (list (string=>nats "crate")
                                           (string=>nats "self")
                                           (string=>nats "super")
                                           (string=>nats "Self")))
                       t)))
  :enable (abs-lifetime-token
           abs-facts
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp
           equal-of-code-points-to-utf-8-string-and-constant))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals.

; The proofs for the literals open the matching of the tree for the literal
; against its rule, and use these facts about the trees within it,
; each of which matches a rule name.

(local
 (defmacro def-tree-facts (rule)
   `(defruledl ,(acl2::packn-pos
                 (list 'tree-facts-when- (acl2::string-upcase rule))
                 'abs-token)
      (implies (cst-matchp tree ,rule)
               (and (equal (abnf::check-tree-nonleaf? tree) ,rule)
                    (equal (abnf::tree-kind tree) :nonleaf)
                    (equal (abnf::tree-nonleaf->rulename? tree)
                           (abnf::rulename ,rule))
                    (nat-listp (abnf::tree->string tree))
                    (unicode::scalar-value-listp (abnf::tree->string tree))))
      :enable abs-facts
      :use (:instance rulename-when-cst-matchp$
                      (elem (abnf::element-rulename (abnf::rulename ,rule)))))))

(local
 (progn
   (def-tree-facts "dec-literal")
   (def-tree-facts "bin-literal")
   (def-tree-facts "oct-literal")
   (def-tree-facts "hex-literal")
   (def-tree-facts "suffix-no-e")
   (def-tree-facts "suffix-no-hex-digit")
   (def-tree-facts "suffix-no-underscore")
   (def-tree-facts "suffix")))

; The utilities for trees with two, three, four, and five branches.

(local
 (deftheory check-tree-utilities-2-3-4-5
   '(abnf::check-tree-nonleaf-2
     abnf::check-tree-nonleaf-3
     abnf::check-tree-nonleaf-4
     abnf::check-tree-nonleaf-5
     abnf::check-tree-list-list-2
     abnf::check-tree-list-list-3
     abnf::check-tree-list-list-4
     abnf::check-tree-list-list-5
     abnf::not-reserrp-when-tree-list-tuple2p
     abnf::not-reserrp-when-tree-list-tuple3p
     abnf::not-reserrp-when-tree-list-tuple4p
     abnf::not-reserrp-when-tree-list-tuple5p)))

; The optional suffix of a literal.

(local
 (defmacro def-abs-suffix-succeeds (fn hyp facts)
   `(defruledl ,(acl2::packn-pos (list fn '-succeeds) fn)
      (implies ,hyp
               (not (reserrp (,fn tree))))
      :enable (,fn
               abs-facts
               tree-matching
               inline-groups
               check-tree-utilities
               ,@facts
               acl2::not-reserrp-when-stringp)
      :disable (abnf::tree->string
                abnf::check-tree-nonleaf?)
      :expand ((:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)))))

(local
 (progn
   (def-abs-suffix-succeeds abs-integer-literal-suffix
     (or (cst-matchp tree "[ suffix-no-e ]")
         (cst-matchp tree "[ suffix-no-hex-digit ]"))
     (tree-facts-when-suffix-no-e
      tree-facts-when-suffix-no-hex-digit))
   (def-abs-suffix-succeeds abs-float-literal-suffix
     (or (cst-matchp tree "[ suffix-no-e ]")
         (cst-matchp tree "[ suffix-no-underscore ]"))
     (tree-facts-when-suffix-no-e
      tree-facts-when-suffix-no-underscore))
   (def-abs-suffix-succeeds abs-literal-suffix
     (cst-matchp tree "[ suffix ]")
     (tree-facts-when-suffix
      abnf::not-reserrp-when-tree-list-listp))))

; Integer literals.

(defruledl abs-integer-literal-radix+digits-succeeds
  (implies (or (cst-matchp tree "dec-literal")
               (cst-matchp tree "bin-literal")
               (cst-matchp tree "oct-literal")
               (cst-matchp tree "hex-literal"))
           (b* (((mv & digits) (abs-integer-literal-radix+digits tree)))
             (and (not (reserrp digits))
                  (unicode::scalar-value-listp digits))))
  :enable (abs-integer-literal-radix+digits
           abs-facts
           tree-facts-when-dec-literal
           tree-facts-when-bin-literal
           tree-facts-when-oct-literal
           tree-facts-when-hex-literal
           start-of-tree->string-when-bin-literal
           start-of-tree->string-when-oct-literal
           start-of-tree->string-when-hex-literal
           acl2::not-reserrp-when-nat-listp))

(defruledl abs-integer-literal-succeeds
  (implies (cst-matchp tree "integer-literal")
           (not (reserrp (abs-integer-literal tree))))
  :enable (abs-integer-literal
           abs-facts
           tree-matching
           inline-groups
           check-tree-utilities
           check-tree-utilities-2-3-4-5
           abs-integer-literal-radix+digits-succeeds
           abs-integer-literal-suffix-succeeds)
  :disable (abnf::tree->string)
  :use ((:instance rulename-when-cst-matchp$
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))
                   (elem (abnf::element-rulename
                          (abnf::rulename "hex-literal")))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; Float literals.

(defruledl abs-float-literal-succeeds
  (implies (cst-matchp tree "float-literal")
           (not (reserrp (abs-float-literal tree))))
  :enable (abs-float-literal
           abs-facts
           tree-matching
           inline-groups
           check-tree-utilities
           check-tree-utilities-2-3-4-5
           abs-float-literal-suffix-succeeds)
  :disable (abnf::tree->string)
  :use ((:instance scalar-value-listp-of-tree->string-when-cst-matchp$
                   (elem (abnf::element-rulename
                          (abnf::rulename "float-literal"))))
        (:instance nat-listp-of-tree->string-when-cst-matchp$
                   (elem (abnf::element-rulename
                          (abnf::rulename "float-literal")))))
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; Character and string literals.
; The text of the token is the string of some of the branches,
; which are part of the string of the tree.

(local
 (defmacro def-abs-token-succeeds-when-literal (rule call &key enable)
   `(defruledl ,(acl2::packn-pos
                 (list 'abs-token-succeeds-when- (acl2::string-upcase rule))
                 'abs-token)
      (implies (cst-matchp tree ,rule)
               (not (reserrp ,call)))
      :enable (,(car call)
               abs-facts
               tree-matching
               check-tree-utilities
               check-tree-utilities-2-3-4-5
               abs-literal-suffix-succeeds
               ,@enable)
      :disable (abnf::tree->string)
      :use ((:instance scalar-value-listp-of-tree->string-when-cst-matchp$
                       (elem (abnf::element-rulename (abnf::rulename ,rule))))
            (:instance nat-listp-of-tree->string-when-cst-matchp$
                       (elem (abnf::element-rulename (abnf::rulename ,rule)))))
      :expand ((abnf::tree->string tree)
               (:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)))))

(local
 (progn
   (def-abs-token-succeeds-when-literal "char-literal"
     (abs-char-literal tree "char-literal" byte))
   (def-abs-token-succeeds-when-literal "byte-literal"
     (abs-char-literal tree "byte-literal" byte))
   (def-abs-token-succeeds-when-literal "string-literal"
     (abs-string-literal tree))
   (def-abs-token-succeeds-when-literal "byte-string-literal"
     (abs-prefixed-string-literal tree "byte-string-literal" kind))
   (def-abs-token-succeeds-when-literal "c-string-literal"
     (abs-prefixed-string-literal tree "c-string-literal" kind))
   (def-abs-token-succeeds-when-literal "raw-string-literal"
     (abs-raw-string-literal tree "raw-string-literal" kind)
     :enable (abs-raw-content-nats))
   (def-abs-token-succeeds-when-literal "raw-byte-string-literal"
     (abs-raw-string-literal tree "raw-byte-string-literal" kind)
     :enable (abs-raw-content-nats))
   (def-abs-token-succeeds-when-literal "raw-c-string-literal"
     (abs-raw-string-literal tree "raw-c-string-literal" kind)
     :enable (abs-raw-content-nats))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Punctuation and delimiters.
; The string of the tree is one of those that the rule lists,
; each of which the tokenizer knows.

(defruledl abs-punctuation-succeeds
  (implies (cst-matchp tree "punctuation")
           (not (reserrp (abs-punctuation tree))))
  :enable (abs-punctuation
           abs-facts
           tree-matching
           check-tree-utilities)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl abs-delimiter-succeeds
  (implies (cst-matchp tree "delimiter")
           (not (reserrp (abs-delimiter tree))))
  :enable (abs-delimiter
           abs-facts
           tree-matching
           check-tree-utilities)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens and lexemes.

; A tree for a token holds a tree for one of the fifteen kinds,
; and has its string.

(defrulel token-facts
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (cst-matchp tree "token")
             (and (equal (abnf::check-tree-nonleaf-1-1 tree "token") sub)
                  (not (reserrp sub))
                  (equal (abnf::tree->string tree)
                         (abnf::tree->string sub))
                  (or (cst-matchp sub "identifier-or-keyword")
                      (cst-matchp sub "raw-identifier")
                      (cst-matchp sub "lifetime-token")
                      (cst-matchp sub "char-literal")
                      (cst-matchp sub "byte-literal")
                      (cst-matchp sub "string-literal")
                      (cst-matchp sub "byte-string-literal")
                      (cst-matchp sub "c-string-literal")
                      (cst-matchp sub "raw-string-literal")
                      (cst-matchp sub "raw-byte-string-literal")
                      (cst-matchp sub "raw-c-string-literal")
                      (cst-matchp sub "integer-literal")
                      (cst-matchp sub "float-literal")
                      (cst-matchp sub "punctuation")
                      (cst-matchp sub "delimiter")))))
  :rule-classes nil
  :enable (tree-matching
           check-tree-utilities)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The abstraction of a token fails only on
; a raw identifier or a raw lifetime with an excluded name [SC5].

(defruledl reserrp-of-abs-token
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree))))
       (string (abnf::tree->string tree))
       (names (list (string=>nats "crate")
                    (string=>nats "self")
                    (string=>nats "super")
                    (string=>nats "Self"))))
    (implies (cst-matchp tree "token")
             (equal (reserrp (abs-token tree edition))
                    (or (and (equal (abnf::check-tree-nonleaf? sub)
                                    "raw-identifier")
                             (member-equal (nthcdr 2 string) names)
                             t)
                        (and (equal (abnf::check-tree-nonleaf? sub)
                                    "lifetime-token")
                             (prefixp (list #x27 #x72 #x23) string)
                             (member-equal (nthcdr 3 string) names)
                             t)))))
  :enable (abs-token
           abs-facts
           abs-identifier-or-keyword-succeeds
           reserrp-of-abs-raw-identifier
           reserrp-of-abs-lifetime-token
           abs-integer-literal-succeeds
           abs-float-literal-succeeds
           abs-token-succeeds-when-char-literal
           abs-token-succeeds-when-byte-literal
           abs-token-succeeds-when-string-literal
           abs-token-succeeds-when-byte-string-literal
           abs-token-succeeds-when-c-string-literal
           abs-token-succeeds-when-raw-string-literal
           abs-token-succeeds-when-raw-byte-string-literal
           abs-token-succeeds-when-raw-c-string-literal
           abs-punctuation-succeeds
           abs-delimiter-succeeds)
  :disable (abnf::tree->string)
  :use token-facts)

; A tree for a lexeme holds whitespace, a comment, or a token,
; and has the string of that subtree.

(defrulel lexeme-facts
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (cst-matchp tree "lexeme")
             (and (equal (abnf::check-tree-nonleaf-1-1 tree "lexeme") sub)
                  (not (reserrp sub))
                  (equal (abnf::tree->string tree)
                         (abnf::tree->string sub))
                  (or (cst-matchp sub "whitespace")
                      (cst-matchp sub "comment")
                      (cst-matchp sub "token")))))
  :rule-classes nil
  :enable (tree-matching
           check-tree-utilities)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl reserrp-of-abs-lexeme
  (b* ((sub1 (car (car (abnf::tree-nonleaf->branches tree))))
       (sub2 (car (car (abnf::tree-nonleaf->branches sub1))))
       (string (abnf::tree->string tree))
       (names (list (string=>nats "crate")
                    (string=>nats "self")
                    (string=>nats "super")
                    (string=>nats "Self"))))
    (implies (cst-matchp tree "lexeme")
             (equal (reserrp (abs-lexeme tree edition))
                    (and (equal (abnf::check-tree-nonleaf? sub1) "token")
                         (or (and (equal (abnf::check-tree-nonleaf? sub2)
                                         "raw-identifier")
                                  (member-equal (nthcdr 2 string) names)
                                  t)
                             (and (equal (abnf::check-tree-nonleaf? sub2)
                                         "lifetime-token")
                                  (prefixp (list #x27 #x72 #x23) string)
                                  (member-equal (nthcdr 3 string) names)
                                  t))))))
  :enable (abs-lexeme
           abs-facts
           abs-whitespace-succeeds
           abs-comment-succeeds
           reserrp-of-abs-token)
  :disable (abnf::tree->string)
  :use lexeme-facts)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The excluded names [SC5].

; The specification states [SC5] on the string of a lexeme CST
; (see lexeme-cst-raw-name-okp):
; the string must not be r# or 'r# followed by an excluded name.
; The tokenizer looks at the name of a raw identifier and of a lifetime.
; The two agree because no other kind of lexeme has such a string:
; only the string of a raw identifier starts with r#
; and goes on with a character other than a double quote and "#";
; and only the string of a lifetime starts with 'r#.

(local
 (defmacro raw-identifier-start-p (s)
   `(and (equal (car ,s) #x72)
         (equal (cadr ,s) #x23)
         (not (member-equal (caddr ,s) '(#x22 #x23))))))

(local
 (defmacro raw-lifetime-start-p (s)
   `(and (equal (car ,s) #x27)
         (equal (cadr ,s) #x72)
         (equal (caddr ,s) #x23))))

(defruledl first-of-tree->string-when-whitespace
  (implies (cst-matchp tree "whitespace")
           (and (not (equal (car (abnf::tree->string tree)) #x72))
                (not (equal (car (abnf::tree->string tree)) #x27))))
  :enable (tree-matching
           unicode::pattern-white-space-p-alt-def)
  :use (:instance pattern-white-space-p-when-whitespace-char
                  (tree (car (car (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl first-of-tree->string-when-comment
  (implies (cst-matchp tree "comment")
           (equal (car (abnf::tree->string tree)) #x2f))
  :enable (tree-matching
           start-of-tree->string-when-line-comment
           start-of-tree->string-when-outer-line-doc
           start-of-tree->string-when-inner-line-doc
           start-of-tree->string-when-block-comment
           start-of-tree->string-when-outer-block-doc
           start-of-tree->string-when-inner-block-doc)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrulel start-of-tree->string-by-token-kind
  (b* ((s (abnf::tree->string tree)))
    (and (implies (or (cst-matchp tree "identifier-or-keyword")
                      (cst-matchp tree "lifetime-token")
                      (cst-matchp tree "char-literal")
                      (cst-matchp tree "byte-literal")
                      (cst-matchp tree "string-literal")
                      (cst-matchp tree "byte-string-literal")
                      (cst-matchp tree "c-string-literal")
                      (cst-matchp tree "raw-string-literal")
                      (cst-matchp tree "raw-byte-string-literal")
                      (cst-matchp tree "raw-c-string-literal")
                      (cst-matchp tree "integer-literal")
                      (cst-matchp tree "float-literal")
                      (cst-matchp tree "punctuation")
                      (cst-matchp tree "delimiter"))
                  (not (raw-identifier-start-p s)))
         (implies (or (cst-matchp tree "identifier-or-keyword")
                      (cst-matchp tree "raw-identifier")
                      (cst-matchp tree "char-literal")
                      (cst-matchp tree "byte-literal")
                      (cst-matchp tree "string-literal")
                      (cst-matchp tree "byte-string-literal")
                      (cst-matchp tree "c-string-literal")
                      (cst-matchp tree "raw-string-literal")
                      (cst-matchp tree "raw-byte-string-literal")
                      (cst-matchp tree "raw-c-string-literal")
                      (cst-matchp tree "integer-literal")
                      (cst-matchp tree "float-literal")
                      (cst-matchp tree "punctuation")
                      (cst-matchp tree "delimiter"))
                  (not (raw-lifetime-start-p s)))
         (implies (cst-matchp tree "raw-identifier")
                  (and (equal (car s) #x72)
                       (equal (cadr s) #x23)))
         (implies (cst-matchp tree "lifetime-token")
                  (equal (car s) #x27))))
  :rule-classes nil
  :enable (identifier-like-codes-p-when-identifier-or-keyword
           start-of-tree->string-when-lifetime-token
           start-of-tree->string-when-byte-literal
           first-of-tree->string-when-string-literal
           start-of-tree->string-when-byte-string-literal
           start-of-tree->string-when-c-string-literal
           start-of-tree->string-when-raw-string-literal
           start-of-tree->string-when-raw-byte-string-literal
           start-of-tree->string-when-raw-c-string-literal
           first-of-tree->string-when-integer-literal
           first-of-tree->string-when-float-literal
           punctuation-start-code-p)
  :use (start-of-tree->string-when-char-literal
        third-of-tree->string-when-raw-string-literal
        first-of-tree->string-when-delimiter
        start-of-tree->string-when-raw-identifier
        first-of-tree->string-when-identifier-or-keyword-is-start
        punctuation-start-code-p-of-first-when-punctuation
        (:instance start-of-identifier-like-codes
                   (i (abnf::tree->string tree)))))

(defruledl reserrp-of-abs-lexeme-when-lexeme
  (implies (cst-matchp tree "lexeme")
           (equal (reserrp (abs-lexeme tree edition))
                  (not (lexeme-cst-raw-name-okp tree))))
  :enable (reserrp-of-abs-lexeme
           lexeme-cst-raw-name-okp
           abs-facts
           first-of-tree->string-when-whitespace
           first-of-tree->string-when-comment
           nthcdr)
  :disable (abnf::tree->string)
  :use (lexeme-facts
        (:instance token-facts
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance start-of-tree->string-by-token-kind
                   (tree (car (car (abnf::tree-nonleaf->branches
                                    (car (car (abnf::tree-nonleaf->branches
                                               tree))))))))))

(defruledl cst-matchp-of-lexeme-when-lexeme-cst-p
  (implies (lexeme-cst-p tree)
           (cst-matchp tree "lexeme"))
  :enable (lexeme-cst-p cst-matchp$))

(defruled reserrp-of-abs-lexeme-when-lexeme-cst-p
  :short "The abstraction of a lexeme CST fails exactly on
          a raw identifier or a raw lifetime with an excluded name [SC5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "On a lexeme CST, @(tsee abs-lexeme) fails
     exactly when @(tsee lexeme-cst-raw-name-okp) does not hold.
     So none of the other ways in which
     the abstraction functions can fail happens on a lexeme CST:
     the tree has the shape that the function for its kind expects,
     its characters have an encoding in UTF-8,
     and the text of a punctuation token or of a delimiter
     is one that the tokenizer knows.")
   (xdoc::p
    "The specification states [SC5] on the string of the CST,
     and the tokenizer checks the name
     of a raw identifier and of a raw lifetime.
     The two agree because only a raw identifier
     has a string that starts with @('r#') and goes on
     with a character other than a double quote and @('#'),
     and only a lifetime has a string that starts with @(''r#'):
     this is proved from how the strings of
     the other kinds of lexemes start."))
  (implies (lexeme-cst-p tree)
           (equal (reserrp (abs-lexeme tree edition))
                  (not (lexeme-cst-raw-name-okp tree))))
  :enable (reserrp-of-abs-lexeme-when-lexeme
           cst-matchp-of-lexeme-when-lexeme-cst-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lexemes of a lexing.

; The tokenizer goes through the lexeme CSTs with the offset of each.
; On a correct lexing, each step fails exactly when
; the lexeme and the next one start a reserved guard, in edition 2024 [SC15],
; or the abstraction of the lexeme fails [SC5]:
; the lexemes of a correct lexing are not empty.

(defruledl lexeme-cst-p-when-lexeme-cst-okp
  (implies (lexeme-cst-okp tree)
           (lexeme-cst-p tree))
  :enable lexeme-cst-okp)

(defruledl nat-listp-of-tree->string-when-lexeme-cst-okp
  (implies (lexeme-cst-okp tree)
           (nat-listp (abnf::tree->string tree)))
  :enable (lexeme-cst-p-when-lexeme-cst-okp
           cst-matchp-of-lexeme-when-lexeme-cst-p)
  :use (:instance nat-listp-of-tree->string-when-cst-matchp$
                  (elem (abnf::element-rulename (abnf::rulename "lexeme")))))

(defruledl reserrp-of-lexeme-csts-to-lexemes-when-not-consp
  (implies (not (consp trees))
           (not (reserrp (lexeme-csts-to-lexemes trees offset edition))))
  :expand (lexeme-csts-to-lexemes trees offset edition))

(defruledl reserrp-of-lexeme-csts-to-lexemes-when-consp
  (implies (and (consp trees)
                (consp (abnf::tree->string (car trees)))
                (nat-listp (abnf::tree->string (car trees))))
           (equal (reserrp (lexeme-csts-to-lexemes trees offset edition))
                  (or (and (consp (cdr trees))
                           (lexeme-csts-reserved-guard-p
                            (car trees) (cadr trees) edition))
                      (reserrp (abs-lexeme (car trees) edition))
                      (reserrp (lexeme-csts-to-lexemes
                                (cdr trees)
                                (+ (nfix offset)
                                   (len (abnf::tree->string (car trees))))
                                edition)))))
  :expand (lexeme-csts-to-lexemes trees offset edition)
  :enable (abs-symbols-to-nats-when-nat-listp
           not-reserrp-when-lexeme+span-listp
           lexeme+span-listp-when-result-not-error
           lexemep-when-result-not-error)
  :disable (abnf::tree->string))

; The input of a correct lexing starts with the first lexeme, if any:
; so the input after a lexeme starts as the next lexeme does,
; which is how the specification and the tokenizer state [SC15].

(defruledl first-lexeme-when-lexing-okp
  (implies (and (lexing-okp trees input)
                (nat-listp input))
           (and (implies (consp trees)
                         (and (consp input)
                              (consp (abnf::tree->string (car trees)))
                              (nat-listp (abnf::tree->string (car trees)))
                              (equal (car (abnf::tree->string (car trees)))
                                     (car input))))
                (implies (not (consp trees))
                         (not (consp input)))))
  :expand (lexing-okp trees input)
  :enable (prefixp
           nat-listp-of-tree->string-when-lexeme-cst-okp))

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

(defruledl reserrp-of-lexeme-csts-to-lexemes-when-lexing-okp-lemma
  (implies (and (lexing-okp trees input)
                (nat-listp input))
           (equal (reserrp (lexeme-csts-to-lexemes trees offset edition))
                  (not (tokenization-conditions-okp trees input edition))))
  :induct (lexing-with-offset-induction trees input offset)
  :enable (tokenization-conditions-okp
           lexeme-csts-reserved-guard-p
           lexeme-cst-reserved-guard-okp
           pound-lexeme-cst-p
           lexeme-cst-p-when-lexeme-cst-okp
           nat-listp-of-tree->string-when-lexeme-cst-okp
           reserrp-of-abs-lexeme-when-lexeme-cst-p
           abs-symbols-to-nats-when-nat-listp
           reserrp-of-lexeme-csts-to-lexemes-when-consp
           reserrp-of-lexeme-csts-to-lexemes-when-not-consp)
  :disable (abnf::tree->string)
  :expand ((lexing-okp trees input)
           (lexeme-cst-list-raw-names-okp trees)
           (:free (input) (lexeme-cst-list-reserved-guards-okp trees input)))
  :hints ('(:use ((:instance
                   first-lexeme-when-lexing-okp
                   (trees (cdr (abnf::tree-list-fix trees)))
                   (input (nthcdr (len (abnf::tree->string
                                        (car (abnf::tree-list-fix trees))))
                                  input)))))))

(defruled reserrp-of-lexeme-csts-to-lexemes-when-lexing-okp
  :short "On a correct lexing, the tokenizer fails exactly when
          the conditions that tokenization checks do not hold
          [SC5] [SC15]."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a list of lexeme CSTs satisfies the specification
     @(tsee lexing-okp) for an input,
     then @(tsee lexeme-csts-to-lexemes) fails on that list
     exactly when @(tsee tokenization-conditions-okp) does not hold:
     when a lexeme is a raw identifier or a raw lifetime
     with an excluded name [SC5]
     (see @(tsee reserrp-of-abs-lexeme-when-lexeme-cst-p)),
     or, in edition 2024, when a @('#') is immediately followed by
     another @('#') or by a double quote [SC15].")
   (xdoc::p
    "The specification states [SC15] on a lexeme
     and the input that follows it,
     and the tokenizer checks a lexeme and the next one.
     The two agree because the input after a lexeme of a correct lexing
     starts with the next lexeme, which is not empty;
     and after the last lexeme there is no input."))
  (implies (lexing-okp trees input)
           (equal (reserrp (lexeme-csts-to-lexemes trees offset edition))
                  (not (tokenization-conditions-okp trees input edition))))
  :use (:instance reserrp-of-lexeme-csts-to-lexemes-when-lexing-okp-lemma
                  (input (nat-list-fix input))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tokenizer.

(defruled reserrp-of-tokenize-rust
  :short "The tokenizer fails exactly when the lexer fails,
          or the lexemes of the lexer do not satisfy
          the conditions that tokenization checks [SC5] [SC15]."
  (equal (reserrp (tokenize-rust input edition))
         (or (reserrp (lexemize-rust input))
             (not (tokenization-conditions-okp
                   (lexemize-rust input) input edition))))
  :enable (tokenize-rust
           reserrp-of-lexeme-csts-to-lexemes-when-lexing-okp
           not-reserrp-when-token+span-listp)
  :use (:instance reserrp-of-lexeme-csts-to-lexemes-when-lexing-okp
                  (trees (lexemize-rust input))
                  (offset 0)))

(defrule lexing-in-edition-okp-of-lexemize-rust
  :short "When the tokenizer succeeds, the lexemes of the lexer
          are a correct lexing of the input in the edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "If @(tsee tokenize-rust) does not fail,
     the lexeme CSTs that it gets from @(tsee lexemize-rust)
     satisfy @(tsee lexing-in-edition-okp):
     they are a correct lexing of the input
     (see @(tsee lexing-okp-of-lexemize-rust)),
     and they satisfy the conditions that tokenization checks
     (see @(tsee reserrp-of-tokenize-rust))."))
  (implies (not (reserrp (tokenize-rust input edition)))
           (lexing-in-edition-okp (lexemize-rust input) input edition))
  :enable (lexing-in-edition-okp
           reserrp-of-tokenize-rust))

; The conditions that tokenization checks are about
; the strings of the lexemes:
; so they hold of the lexemes of the lexer
; if they hold of any correct lexing of the input,
; which has the same strings.

(local
 (defun two-lexings-induction (trees1 trees2 input)
   (declare (xargs :measure (len trees1)))
   (b* ((trees1 (abnf::tree-list-fix trees1))
        (trees2 (abnf::tree-list-fix trees2))
        (input (nat-list-fix input))
        ((when (or (endp trees1) (endp trees2))) (list input)))
     (two-lexings-induction (cdr trees1)
                            (cdr trees2)
                            (nthcdr (len (abnf::tree->string (car trees1)))
                                    input)))))

(defruledl lexeme-cst-list-raw-names-okp-when-same-strings
  (implies (equal (lexeme-cst-list->strings trees1)
                  (lexeme-cst-list->strings trees2))
           (equal (lexeme-cst-list-raw-names-okp trees1)
                  (lexeme-cst-list-raw-names-okp trees2)))
  :induct (two-lexings-induction trees1 trees2 input)
  :enable (lexeme-cst-raw-name-okp)
  :disable (abnf::tree->string)
  :expand ((lexeme-cst-list->strings trees1)
           (lexeme-cst-list->strings trees2)
           (lexeme-cst-list-raw-names-okp trees1)
           (lexeme-cst-list-raw-names-okp trees2)))

(defruledl lexeme-cst-list-reserved-guards-okp-when-same-strings
  (implies (equal (lexeme-cst-list->strings trees1)
                  (lexeme-cst-list->strings trees2))
           (equal (lexeme-cst-list-reserved-guards-okp trees1 input)
                  (lexeme-cst-list-reserved-guards-okp trees2 input)))
  :induct (two-lexings-induction trees1 trees2 input)
  :enable (lexeme-cst-reserved-guard-okp
           pound-lexeme-cst-p)
  :disable (abnf::tree->string)
  :expand ((lexeme-cst-list->strings trees1)
           (lexeme-cst-list->strings trees2)
           (lexeme-cst-list-reserved-guards-okp trees1 input)
           (lexeme-cst-list-reserved-guards-okp trees2 input)))

(defrule tokenize-rust-succeeds-when-lexing-in-edition-okp
  :short "The tokenizer succeeds on every input
          that has a correct lexing in the edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "If some list of lexeme CSTs satisfies the specification
     @(tsee lexing-in-edition-okp) for an input and an edition,
     then @(tsee tokenize-rust) does not fail on them.
     The lexer succeeds on the input,
     and its lexemes have the strings of the given ones
     (see @(tsee lexemize-rust-succeeds-when-lexing-okp) and
     @(tsee lexeme-cst-list->strings-of-lexemize-rust-when-lexing-okp));
     the conditions that tokenization checks
     are about those strings only;
     and the tokenizer fails on nothing else
     (see @(tsee reserrp-of-tokenize-rust)).")
   (xdoc::p
    "With @(tsee lexing-in-edition-okp-of-lexemize-rust),
     this gives that the tokenizer succeeds on exactly the inputs
     that are lexically valid in the edition:
     those that have a lexing
     that satisfies @(tsee lexing-in-edition-okp)."))
  (implies (lexing-in-edition-okp trees input edition)
           (not (reserrp (tokenize-rust input edition))))
  :enable (lexing-in-edition-okp
           reserrp-of-tokenize-rust
           tokenization-conditions-okp)
  :disable (lexemize-rust-succeeds-when-lexing-okp
            lexeme-cst-list->strings-of-lexemize-rust-when-lexing-okp)
  :use (lexemize-rust-succeeds-when-lexing-okp
        lexeme-cst-list->strings-of-lexemize-rust-when-lexing-okp
        (:instance lexeme-cst-list-raw-names-okp-when-same-strings
                   (trees1 (lexemize-rust input))
                   (trees2 trees))
        (:instance lexeme-cst-list-reserved-guards-okp-when-same-strings
                   (trees1 (lexemize-rust input))
                   (trees2 trees))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Keywords [SC6].

; The specification says which lexemes are keywords
; by the text of the CST as characters with the codes of the code points
; (see keyword-lexeme-cst-p),
; and the tokenizer looks at the UTF-8 encoding of the text.
; The two agree on keywords, which are in ASCII:
; a string is a given keyword exactly when
; its code points are those of the keyword, in both readings.

(defruledl equal-of-nats=>string-and-constant
  (implies (and (syntaxp (quotep string))
                (acl2::unsigned-byte-listp 8 x)
                (stringp string))
           (equal (equal (nats=>string x) string)
                  (equal x (string=>nats string))))
  :use ((:instance acl2::string=>nats-of-nats=>string (nats x))
        (:instance acl2::nats=>string-of-string=>nats (string string)))
  :disable (acl2::string=>nats-of-nats=>string
            acl2::nats=>string-of-string=>nats))

(defruledl keyword-p-of-code-points-to-utf-8-string
  (implies (unicode::scalar-value-listp s)
           (equal (keyword-p (code-points-to-utf-8-string s) edition)
                  (and (acl2::unsigned-byte-listp 8 s)
                       (keyword-p (nats=>string s) edition))))
  :enable (keyword-p
           strict-keyword-p
           reserved-keyword-p
           strict-keywords
           reserved-keywords
           code-points-to-utf-8-string-when-scalar-values
           equal-of-code-points-to-utf-8-string-and-constant
           equal-of-nats=>string-and-constant))

(defruledl keyword-of-abs-identifier-or-keyword
  (implies (cst-matchp tree "identifier-or-keyword")
           (equal (equal (token-kind (abs-identifier-or-keyword tree edition))
                         :keyword)
                  (and (acl2::unsigned-byte-listp 8 (abnf::tree->string tree))
                       (keyword-p (nats=>string (abnf::tree->string tree))
                                  edition))))
  :enable (abs-identifier-or-keyword
           identifier-name
           abs-facts
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp
           keyword-p-of-code-points-to-utf-8-string))

; The other abstraction functions do not make keyword tokens.

(local
 (defmacro def-not-keyword-of-abs (fn &rest args)
   `(defruledl ,(acl2::packn-pos (list 'not-keyword-of- fn) fn)
      (implies (not (reserrp (,fn ,@args)))
               (not (equal (token-kind (,fn ,@args)) :keyword)))
      :enable ,fn)))

(local
 (progn
   (def-not-keyword-of-abs abs-raw-identifier tree)
   (def-not-keyword-of-abs abs-lifetime-token tree)
   (def-not-keyword-of-abs abs-integer-literal tree)
   (def-not-keyword-of-abs abs-float-literal tree)
   (def-not-keyword-of-abs abs-char-literal tree rulename byte)
   (def-not-keyword-of-abs abs-string-literal tree)
   (def-not-keyword-of-abs abs-prefixed-string-literal tree rulename kind)
   (def-not-keyword-of-abs abs-raw-string-literal tree rulename kind)
   (def-not-keyword-of-abs abs-punctuation tree)
   (def-not-keyword-of-abs abs-delimiter tree)))

(defruledl not-keyword-of-abs-whitespace
  (implies (not (reserrp (abs-whitespace tree)))
           (not (equal (lexeme-kind (abs-whitespace tree)) :token)))
  :enable abs-whitespace)

(defruledl not-keyword-of-abs-comment
  (implies (not (reserrp (abs-comment tree)))
           (not (and (equal (lexeme-kind (abs-comment tree)) :token)
                     (equal (token-kind (lexeme-token->token
                                         (abs-comment tree)))
                            :keyword))))
  :enable abs-comment)

(defruledl keyword-of-abs-token
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree))))
       (string (abnf::tree->string tree)))
    (implies (and (cst-matchp tree "token")
                  (not (reserrp (abs-token tree edition))))
             (equal (equal (token-kind (abs-token tree edition)) :keyword)
                    (and (equal (abnf::check-tree-nonleaf? sub)
                                "identifier-or-keyword")
                         (acl2::unsigned-byte-listp 8 string)
                         (keyword-p (nats=>string string) edition)))))
  :enable (abs-token
           abs-facts
           keyword-of-abs-identifier-or-keyword
           not-keyword-of-abs-raw-identifier
           not-keyword-of-abs-lifetime-token
           not-keyword-of-abs-integer-literal
           not-keyword-of-abs-float-literal
           not-keyword-of-abs-char-literal
           not-keyword-of-abs-string-literal
           not-keyword-of-abs-prefixed-string-literal
           not-keyword-of-abs-raw-string-literal
           not-keyword-of-abs-punctuation
           not-keyword-of-abs-delimiter)
  :disable (abnf::tree->string)
  :use token-facts)

(defruledl keyword-of-abs-lexeme-when-lexeme
  (implies (and (cst-matchp tree "lexeme")
                (not (reserrp (abs-lexeme tree edition))))
           (equal (and (equal (lexeme-kind (abs-lexeme tree edition)) :token)
                       (equal (token-kind (lexeme-token->token
                                           (abs-lexeme tree edition)))
                              :keyword))
                  (keyword-lexeme-cst-p tree edition)))
  :enable (abs-lexeme
           keyword-lexeme-cst-p
           identifier-or-keyword-lexeme-cst-p
           abs-facts
           rulename-when-cst-matchp$
           abnf::check-tree-nonleaf
           abnf::check-tree-nonleaf-1
           abnf::check-tree-nonleaf-1-1
           abnf::not-reserrp-when-tree-list-listp
           keyword-of-abs-token
           not-keyword-of-abs-whitespace
           not-keyword-of-abs-comment)
  :disable (abnf::tree->string)
  :use (lexeme-facts
        (:instance token-facts
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))))

(defruled keyword-lexeme-cst-p-is-keyword-token-of-abs-lexeme
  :short "The abstraction of a lexeme CST is a keyword token
          exactly when the CST is a keyword lexeme of the edition [SC6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "On a lexeme CST that satisfies [SC5]
     (see @(tsee reserrp-of-abs-lexeme-when-lexeme-cst-p)),
     the lexeme that @(tsee abs-lexeme) returns is a keyword token
     exactly when @(tsee keyword-lexeme-cst-p) holds
     of the CST and the edition.
     So the tokenizer classifies the lexemes
     as the specification says:
     the token of an identifier-or-keyword lexeme is a keyword token
     if its text is a strict or reserved keyword of the edition,
     and an identifier token otherwise;
     and no other lexeme gives a keyword token.")
   (xdoc::p
    "The specification reads the text of the CST
     as characters with the codes of its code points,
     and the tokenizer reads its UTF-8 encoding.
     The two agree on keywords, which are in ASCII."))
  (implies (and (lexeme-cst-p tree)
                (lexeme-cst-raw-name-okp tree))
           (equal (keyword-lexeme-cst-p tree edition)
                  (b* ((lexeme (abs-lexeme tree edition)))
                    (and (lexeme-case lexeme :token)
                         (token-case (lexeme-token->token lexeme)
                                     :keyword)))))
  :enable (cst-matchp-of-lexeme-when-lexeme-cst-p
           reserrp-of-abs-lexeme-when-lexeme)
  :use keyword-of-abs-lexeme-when-lexeme)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The text of lexemes.

; The lexeme that the tokenizer makes of a lexeme CST keeps the text:
; its text (see lexeme-text) is the encoding of the string of the CST.
; The text of a lexeme is the concatenation of
; fixed strings (markers, prefixes, quotes) and of its components,
; which are the encodings of parts of the string of the CST.
; The proofs turn the concatenation into the encoding of one list
; (the encoding of an append is the concatenation of the encodings),
; and show that the list is the string of the CST:
; from how the string starts, where the tokenizer takes a prefix off it;
; or from the matching of the tree against its rule,
; where the components are the strings of branches.

(local (include-book "kestrel/lists-light/butlast" :dir :system))
(local (include-book "kestrel/lists-light/take" :dir :system))

; The rules that turn a concatenation into one encoding
; (see code-points-to-utf-8-string-of-append).
; A fixed string is the encoding of its code points.

(defruledl string-append-of-code-points-to-utf-8-string-and-same
  (implies (and (unicode::scalar-value-listp x)
                (unicode::scalar-value-listp y))
           (equal (string-append (code-points-to-utf-8-string x)
                                 (code-points-to-utf-8-string y))
                  (code-points-to-utf-8-string (append x y))))
  :enable code-points-to-utf-8-string-of-append
  :disable string-append)

(defruledl string-append-of-constant-and-code-points-to-utf-8-string
  (implies (and (syntaxp (quotep string))
                (unicode::scalar-value-listp
                 (utf-8-string-to-code-points string))
                (equal (code-points-to-utf-8-string
                        (utf-8-string-to-code-points string))
                       string)
                (unicode::scalar-value-listp y))
           (and (equal (string-append string (code-points-to-utf-8-string y))
                       (code-points-to-utf-8-string
                        (append (utf-8-string-to-code-points string) y)))
                (equal (string-append (code-points-to-utf-8-string y) string)
                       (code-points-to-utf-8-string
                        (append y (utf-8-string-to-code-points string))))))
  :enable code-points-to-utf-8-string-of-append
  :disable string-append)

(defruledl string-append-lst-of-cons
  (equal (string-append-lst (cons a x))
         (string-append a (string-append-lst x)))
  :enable string-append-lst
  :disable string-append)

(local
 (deftheory text-pull
   '(string-append-of-code-points-to-utf-8-string-and-same
     string-append-of-constant-and-code-points-to-utf-8-string
     string-append-lst-of-cons)))

; Lists: a list is a prefix of it followed by the rest;
; and what the tokenizer takes off the end of a list.

(local
 (defun two-lists-induction (a c)
   (if (or (atom a) (atom c))
       (list a c)
     (two-lists-induction (cdr a) (cdr c)))))

(defruledl nthcdr-of-1+-len
  (implies (consp y)
           (equal (nthcdr (+ 1 (len x)) y)
                  (nthcdr (len x) (cdr y))))
  :enable (nthcdr zp fix)
  :expand ((nthcdr (+ 1 (len x)) y)))

(defruledl append-of-prefix-and-nthcdr
  (implies (and (prefixp p s)
                (true-listp p)
                (equal n (len p)))
           (equal (append p (nthcdr n s))
                  s))
  :induct (two-lists-induction p s)
  :enable (prefixp append len nthcdr-of-1+-len)
  :disable acl2::len-of-cdr)

(defruledl cons-of-car-and-cdr-when-car
  (implies (and (consp s)
                (equal (car s) a))
           (equal (cons a (cdr s))
                  s)))

(defruledl list*-of-two-and-nthcdr-2
  (implies (and (consp s)
                (consp (cdr s))
                (equal (car s) a)
                (equal (cadr s) b))
           (and (equal (list* a b (nthcdr 2 s))
                       s)
                (equal (list* a b (append (nthcdr 2 s) x))
                       (append s x))))
  :enable (nthcdr append))

(defruledl butlast-of-append-when-short
  (implies (<= (nfix n) (len b))
           (equal (butlast (append a b) n)
                  (append a (butlast b n))))
  :enable (butlast nfix fix))

; Whitespace and comments.

(defruledl lexeme-text-of-abs-whitespace
  (implies (cst-matchp tree "whitespace")
           (equal (lexeme-text (abs-whitespace tree))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-whitespace
           lexeme-text
           abs-facts
           check-tree-utilities)
  :use (:instance rulename-when-cst-matchp$
                  (elem (abnf::element-rulename
                         (abnf::rulename "whitespace")))))

; A block comment is its opening marker,
; what the tokenizer keeps as its content, and its closing marker.

(local
 (defmacro def-text-shape-when-block-comment (rule marker)
   `(defruledl ,(acl2::packn-pos
                 (list 'text-shape-when- (acl2::string-upcase rule))
                 'abs-token)
      (implies (cst-matchp tree ,rule)
               (b* ((s (abnf::tree->string tree)))
                 (equal (append (list ,@marker)
                                (append (butlast (nthcdr ,(len marker) s) 2)
                                        (list #x2a #x2f)))
                        s)))
      :enable (tree-matching
               butlast-of-append-when-short)
      :expand ((:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)))))

(local
 (progn
   (def-text-shape-when-block-comment "block-comment" (#x2f #x2a))
   (def-text-shape-when-block-comment "outer-block-doc" (#x2f #x2a #x2a))
   (def-text-shape-when-block-comment "inner-block-doc" (#x2f #x2a #x21))))

(defruledl lexeme-text-of-abs-comment-lemma
  (implies (cst-matchp tree "comment")
           (equal (lexeme-text (abs-comment tree))
                  (code-points-to-utf-8-string
                   (abnf::tree->string
                    (car (car (abnf::tree-nonleaf->branches tree)))))))
  :enable (abs-comment
           lexeme-text
           token-text
           abs-facts
           text-pull
           append-of-prefix-and-nthcdr
           start-of-tree->string-when-line-comment
           start-of-tree->string-when-outer-line-doc
           start-of-tree->string-when-inner-line-doc
           shape-of-tree->string-when-block-comment
           shape-of-tree->string-when-outer-block-doc
           shape-of-tree->string-when-inner-block-doc)
  :disable (abnf::tree->string string-append)
  :use (comment-facts
        (:instance text-shape-when-block-comment
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance text-shape-when-outer-block-doc
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance text-shape-when-inner-block-doc
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))))

(defrulel tree->string-when-comment
  (implies (cst-matchp tree "comment")
           (equal (abnf::tree->string tree)
                  (abnf::tree->string
                   (car (car (abnf::tree-nonleaf->branches tree))))))
  :rule-classes nil
  :enable tree-matching
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lexeme-text-of-abs-comment
  (implies (cst-matchp tree "comment")
           (equal (lexeme-text (abs-comment tree))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable lexeme-text-of-abs-comment-lemma
  :disable (abnf::tree->string)
  :use tree->string-when-comment)

; Identifiers and lifetimes.

(defruledl token-text-of-abs-identifier-or-keyword
  (implies (cst-matchp tree "identifier-or-keyword")
           (equal (token-text (abs-identifier-or-keyword tree edition))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-identifier-or-keyword
           identifier-name
           token-text
           abs-facts
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp))

(defruledl token-text-of-abs-raw-identifier
  (implies (and (cst-matchp tree "raw-identifier")
                (not (reserrp (abs-raw-identifier tree))))
           (equal (token-text (abs-raw-identifier tree))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-raw-identifier
           identifier-name
           token-text
           abs-facts
           text-pull
           append-of-prefix-and-nthcdr
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp)
  :disable string-append
  :use start-of-tree->string-when-raw-identifier)

(defruledl token-text-of-abs-lifetime-token
  (implies (and (cst-matchp tree "lifetime-token")
                (not (reserrp (abs-lifetime-token tree))))
           (equal (token-text (abs-lifetime-token tree))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-lifetime-token
           token-text
           abs-facts
           text-pull
           append-of-prefix-and-nthcdr
           cons-of-car-and-cdr-when-car
           start-of-tree->string-when-lifetime-token
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp)
  :disable string-append)

; The suffix of a literal is the encoding of the string of its tree,
; which is empty if there is no suffix.

(local
 (defmacro def-abs-suffix-value (fn hyp facts)
   `(defruledl ,(acl2::packn-pos (list fn '-value) fn)
      (implies ,hyp
               (equal (,fn tree)
                      (code-points-to-utf-8-string (abnf::tree->string tree))))
      :enable (,fn
               abs-facts
               tree-matching
               inline-groups
               check-tree-utilities
               ,@facts)
      :disable (abnf::tree->string
                abnf::check-tree-nonleaf?)
      :expand ((abnf::tree->string tree)
               (:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)))))

(local
 (progn
   (def-abs-suffix-value abs-integer-literal-suffix
     (or (cst-matchp tree "[ suffix-no-e ]")
         (cst-matchp tree "[ suffix-no-hex-digit ]"))
     (tree-facts-when-suffix-no-e
      tree-facts-when-suffix-no-hex-digit))
   (def-abs-suffix-value abs-float-literal-suffix
     (or (cst-matchp tree "[ suffix-no-e ]")
         (cst-matchp tree "[ suffix-no-underscore ]"))
     (tree-facts-when-suffix-no-e
      tree-facts-when-suffix-no-underscore))
   (def-abs-suffix-value abs-literal-suffix
     (cst-matchp tree "[ suffix ]")
     (tree-facts-when-suffix
      abnf::not-reserrp-when-tree-list-listp))))

; Character and string literals, and float literals.

(defruledl tree->string-when-dquote
  (implies (cst-matchp tree "dquote")
           (equal (abnf::tree->string tree)
                  (list #x22)))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(local
 (defmacro def-token-text-when-literal (rule call &key enable)
   `(defruledl ,(acl2::packn-pos
                 (list 'token-text-when- (acl2::string-upcase rule))
                 'abs-token)
      (implies (cst-matchp tree ,rule)
               (equal (token-text ,call)
                      (code-points-to-utf-8-string (abnf::tree->string tree))))
      :enable (,(car call)
               token-text
               lit-text
               float-lit-text
               char-lit-text
               str-lit-text
               abs-facts
               text-pull
               tree-matching
               check-tree-utilities
               check-tree-utilities-2-3-4-5
               abs-literal-suffix-succeeds
               abs-literal-suffix-value
               ,@enable)
      :disable (string-append)
      :use ((:instance scalar-value-listp-of-tree->string-when-cst-matchp$
                       (elem (abnf::element-rulename (abnf::rulename ,rule))))
            (:instance nat-listp-of-tree->string-when-cst-matchp$
                       (elem (abnf::element-rulename (abnf::rulename ,rule)))))
      :expand ((abnf::tree->string tree)
               (:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)))))

(local
 (progn
   (def-token-text-when-literal "char-literal"
     (abs-char-literal tree "char-literal" nil))
   (def-token-text-when-literal "byte-literal"
     (abs-char-literal tree "byte-literal" t))
   (def-token-text-when-literal "string-literal"
     (abs-string-literal tree)
     :enable (tree->string-when-dquote))
   (def-token-text-when-literal "byte-string-literal"
     (abs-prefixed-string-literal tree "byte-string-literal" (str-kind-byte))
     :enable (tree->string-when-dquote))
   (def-token-text-when-literal "c-string-literal"
     (abs-prefixed-string-literal tree "c-string-literal" (str-kind-c))
     :enable (tree->string-when-dquote))
   (def-token-text-when-literal "float-literal"
     (abs-float-literal tree)
     :enable (inline-groups
              abs-float-literal-suffix-succeeds
              abs-float-literal-suffix-value))))

; Integer literals: the radix prefix and the digits
; give back the text of the literal in its radix.

(defruledl int-lit-text-of-abs-integer-literal-radix+digits
  (implies (and (or (cst-matchp tree "dec-literal")
                    (cst-matchp tree "bin-literal")
                    (cst-matchp tree "oct-literal")
                    (cst-matchp tree "hex-literal"))
                (unicode::scalar-value-listp sfx))
           (b* (((mv radix digits) (abs-integer-literal-radix+digits tree)))
             (equal (int-lit-text
                     (int-lit radix
                              (code-points-to-utf-8-string digits)
                              (code-points-to-utf-8-string sfx)))
                    (code-points-to-utf-8-string
                     (append (abnf::tree->string tree) sfx)))))
  :enable (abs-integer-literal-radix+digits
           int-lit-text
           abs-facts
           text-pull
           list*-of-two-and-nthcdr-2
           tree-facts-when-dec-literal
           tree-facts-when-bin-literal
           tree-facts-when-oct-literal
           tree-facts-when-hex-literal
           start-of-tree->string-when-bin-literal
           start-of-tree->string-when-oct-literal
           start-of-tree->string-when-hex-literal)
  :disable (abnf::tree->string string-append))

(defruledl token-text-when-integer-literal
  (implies (cst-matchp tree "integer-literal")
           (equal (token-text (abs-integer-literal tree))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-integer-literal
           token-text
           lit-text
           abs-facts
           tree-matching
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           check-tree-utilities
           check-tree-utilities-2-3-4-5
           int-lit-text-of-abs-integer-literal-radix+digits
           abs-integer-literal-radix+digits-succeeds
           abs-integer-literal-suffix-succeeds
           abs-integer-literal-suffix-value)
  :disable (abnf::tree->string string-append)
  :use ((:instance scalar-value-listp-of-tree->string-when-cst-matchp$
                   (elem (abnf::element-rulename
                          (abnf::rulename "integer-literal"))))
        (:instance nat-listp-of-tree->string-when-cst-matchp$
                   (elem (abnf::element-rulename
                          (abnf::rulename "integer-literal"))))
        (:instance rulename-when-cst-matchp$
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))
                   (elem (abnf::element-rulename
                          (abnf::rulename "hex-literal")))))
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; Raw literals.
; The tokenizer keeps the number k of "#" and the body.
; The string of the tree for the content is
; k "#", a double quote, the body, a double quote, and k "#"
; (see tree->string-when-raw-content, in lexer-completeness).

(defruledl nats=>chars-of-ustring=>utf8-of-repeat-hash
  (equal (acl2::nats=>chars (acl2::ustring=>utf8 (acl2::repeat n #x23)))
         (acl2::repeat n #\#))
  :induct (acl2::repeat n #x23)
  :enable (acl2::repeat acl2::ustring=>utf8))

(defruledl implode-of-repeat-of-hash
  (equal (acl2::implode (acl2::repeat n #\#))
         (code-points-to-utf-8-string (acl2::repeat n #x23)))
  :enable (code-points-to-utf-8-string
           nats=>string
           nats=>chars-of-ustring=>utf8-of-repeat-hash))

(defrulel raw-text-reassemble
  (implies (equal (append r (cons q (append tx (cons q r)))) s)
           (equal (append r (cons q (append tx (cons q (append r x)))))
                  (append s x)))
  :rule-classes nil)

(local
 (defmacro def-token-text-when-raw-literal (rule kind)
   `(defruledl ,(acl2::packn-pos
                 (list 'token-text-when- (acl2::string-upcase rule))
                 'abs-token)
      (implies (cst-matchp tree ,rule)
               (equal (token-text (abs-raw-string-literal tree ,rule ,kind))
                      (code-points-to-utf-8-string (abnf::tree->string tree))))
      :enable (abs-raw-string-literal
               abs-raw-content-nats
               token-text
               lit-text
               str-lit-text
               abs-facts
               text-pull
               implode-of-repeat-of-hash
               tree-matching
               tree->string-when-leafterm
               check-tree-utilities
               check-tree-utilities-2-3-4-5
               abs-literal-suffix-succeeds
               abs-literal-suffix-value)
      :disable (abnf::tree->string string-append)
      :use ((:instance scalar-value-listp-of-tree->string-when-cst-matchp$
                       (elem (abnf::element-rulename (abnf::rulename ,rule))))
            (:instance nat-listp-of-tree->string-when-cst-matchp$
                       (elem (abnf::element-rulename (abnf::rulename ,rule))))
            (:instance tree->string-when-raw-content
                       (tree (car (cadr (abnf::tree-nonleaf->branches tree)))))
            (:instance
             raw-text-reassemble
             (s (abnf::tree->string
                 (car (cadr (abnf::tree-nonleaf->branches tree)))))
             (r (acl2::repeat
                 (count-leading-hashes
                  (abnf::tree->string
                   (car (cadr (abnf::tree-nonleaf->branches tree)))))
                 #x23))
             (q #x22)
             (tx (b* ((s (abnf::tree->string
                          (car (cadr (abnf::tree-nonleaf->branches tree)))))
                      (k (count-leading-hashes s)))
                   (butlast (nthcdr (+ 1 k) s) (+ 1 k))))
             (x (abnf::tree->string
                 (car (caddr (abnf::tree-nonleaf->branches tree)))))))
      :expand ((abnf::tree->string tree)
               (:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)))))

(local
 (progn
   (def-token-text-when-raw-literal "raw-string-literal"
     (str-kind-plain))
   (def-token-text-when-raw-literal "raw-byte-string-literal"
     (str-kind-byte))
   (def-token-text-when-raw-literal "raw-c-string-literal"
     (str-kind-c))))

; Punctuation and delimiters.

(defruledl token-text-of-abs-punctuation
  (implies (cst-matchp tree "punctuation")
           (equal (token-text (abs-punctuation tree))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-punctuation
           token-text
           abs-facts
           check-tree-nonleaf-when-cst-matchp$
           abnf::not-reserrp-when-tree-list-listp
           abs-punctuation-succeeds)
  :use abs-punctuation-succeeds)

(defruledl token-text-of-abs-delimiter
  (implies (cst-matchp tree "delimiter")
           (equal (token-text (abs-delimiter tree))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-delimiter
           token-text
           abs-facts
           tree-matching
           check-tree-utilities)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; Tokens and lexemes.
; The function for tokens gives the kind of a string literal as a constant,
; so the theorems for those literals are restated for any term for the kind.

(local
 (defmacro def-token-text-when-literal-of-kind (rule fn kind)
   `(defruledl ,(acl2::packn-pos
                 (list 'token-text-when- (acl2::string-upcase rule) '-of-kind)
                 'abs-token)
      (implies (and (cst-matchp tree ,rule)
                    (equal kind ,kind))
               (equal (token-text (,fn tree ,rule kind))
                      (code-points-to-utf-8-string (abnf::tree->string tree))))
      :use ,(acl2::packn-pos
             (list 'token-text-when- (acl2::string-upcase rule))
             'abs-token))))

(local
 (progn
   (def-token-text-when-literal-of-kind "byte-string-literal"
     abs-prefixed-string-literal (str-kind-byte))
   (def-token-text-when-literal-of-kind "c-string-literal"
     abs-prefixed-string-literal (str-kind-c))
   (def-token-text-when-literal-of-kind "raw-string-literal"
     abs-raw-string-literal (str-kind-plain))
   (def-token-text-when-literal-of-kind "raw-byte-string-literal"
     abs-raw-string-literal (str-kind-byte))
   (def-token-text-when-literal-of-kind "raw-c-string-literal"
     abs-raw-string-literal (str-kind-c))))

(defruledl token-text-of-abs-token
  (implies (and (cst-matchp tree "token")
                (not (reserrp (abs-token tree edition))))
           (equal (token-text (abs-token tree edition))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-token
           abs-facts
           token-text-of-abs-identifier-or-keyword
           token-text-of-abs-raw-identifier
           token-text-of-abs-lifetime-token
           token-text-when-integer-literal
           token-text-when-float-literal
           token-text-when-char-literal
           token-text-when-byte-literal
           token-text-when-string-literal
           token-text-when-byte-string-literal-of-kind
           token-text-when-c-string-literal-of-kind
           token-text-when-raw-string-literal-of-kind
           token-text-when-raw-byte-string-literal-of-kind
           token-text-when-raw-c-string-literal-of-kind
           token-text-of-abs-punctuation
           token-text-of-abs-delimiter)
  :disable (abnf::tree->string)
  :use token-facts)

(defruledl lexeme-text-of-abs-lexeme-when-lexeme
  (implies (and (cst-matchp tree "lexeme")
                (not (reserrp (abs-lexeme tree edition))))
           (equal (lexeme-text (abs-lexeme tree edition))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (abs-lexeme
           lexeme-text
           abs-facts
           lexeme-text-of-abs-whitespace
           lexeme-text-of-abs-comment
           token-text-of-abs-token)
  :disable (abnf::tree->string)
  :use lexeme-facts)

(defruled lexeme-text-of-abs-lexeme
  :short "The lexeme that the tokenizer makes of a lexeme CST
          has the text of the CST."
  :long
  (xdoc::topstring
   (xdoc::p
    "On a lexeme CST that satisfies [SC5]
     (see @(tsee reserrp-of-abs-lexeme-when-lexeme-cst-p)),
     the text of the lexeme that @(tsee abs-lexeme) returns
     (see @(tsee lexeme-text))
     is the UTF-8 encoding of the string of the CST.
     So the lexeme and token fixtypes lose nothing of the source text:
     what the tokenizer leaves out of the components of a lexeme
     (the markers of a comment, the prefix and the quotes of a literal,
     the @('#') characters of a raw literal, the radix prefix)
     is determined by the kind of the lexeme and by the other components.")
   (xdoc::p
    "This is why the lexemes of a source unit give back its text
     (see @(see source-units))."))
  (implies (and (lexeme-cst-p tree)
                (lexeme-cst-raw-name-okp tree))
           (equal (lexeme-text (abs-lexeme tree edition))
                  (code-points-to-utf-8-string (abnf::tree->string tree))))
  :enable (cst-matchp-of-lexeme-when-lexeme-cst-p
           reserrp-of-abs-lexeme-when-lexeme
           lexeme-text-of-abs-lexeme-when-lexeme))

; The tokenizer makes no shebang lexeme:
; a shebang is not a lexeme of the grammar
; (see source-units for where it is made).

(defruled lexeme-kind-of-abs-lexeme-not-shebang
  (implies (not (reserrp (abs-lexeme tree edition)))
           (not (equal (lexeme-kind (abs-lexeme tree edition)) :shebang)))
  :enable (abs-lexeme abs-whitespace abs-comment))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters of lexemes.

(define plain-code-p ((code natp))
  :returns (yes/no booleanp)
  :short "Check if a character is an ASCII character,
          a character that can continue an identifier,
          or a whitespace character."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the characters that a Rust source text can have
     outside comments, character literals and string literals
     (and a shebang):
     see @(tsee plain-codes-p-of-tree->string-when-lexeme-plainp).
     The characters that can continue an identifier
     are those with the Unicode property @('XID_Continue')
     (see @(tsee identifier-continue-code-p)),
     and the whitespace characters are those with
     the property @('Pattern_White_Space')
     (see @(tsee pattern-white-space-p-when-whitespace-char)),
     in the version of Unicode given by @(tsee unicode-version)."))
  (b* ((code (nfix code)))
    (or (< code #x80)
        (identifier-continue-code-p code)
        (and (<= code #x10ffff)
             (unicode::pattern-white-space-p code (unicode-version)))))
  :guard-hints (("Goal" :in-theory (enable unicode::code-point-p))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plain-codes-p (codes)
  :guard (nat-listp codes)
  :returns (yes/no booleanp)
  :short "Check if all the characters of a list are plain
          (see @(tsee plain-code-p))."
  (or (atom codes)
      (and (plain-code-p (car codes))
           (plain-codes-p (cdr codes))))
  :guard-hints (("Goal" :in-theory (enable nat-listp)))

  ///

  (defruled plain-codes-p-of-append
    (equal (plain-codes-p (append x y))
           (and (plain-codes-p x)
                (plain-codes-p y)))
    :induct (len x)
    :enable (append (:induction len)))

  (defruled plain-codes-p-of-cons
    (equal (plain-codes-p (cons x y))
           (and (plain-code-p x)
                (plain-codes-p y))))

  (defruled plain-codes-p-of-nil
    (plain-codes-p nil))

  (defruled plain-codes-p-when-identifier-continue-codes-p
    (implies (identifier-continue-codes-p codes)
             (plain-codes-p codes))
    :induct (len codes)
    :enable (identifier-continue-codes-p plain-code-p (:induction len))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lexeme-plainp ((lexeme lexemep))
  :returns (yes/no booleanp)
  :short "Check if a lexeme is of a kind that has only plain characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are whitespace, identifiers, keywords, lifetimes,
     integer and float literals, punctuation, and delimiters:
     every lexeme other than a comment, a doc comment,
     a character or string literal of any kind, and a shebang.
     See @(tsee plain-codes-p-of-tree->string-when-lexeme-plainp)."))
  (lexeme-case
   lexeme
   :whitespace t
   :comment nil
   :shebang nil
   :token (token-case
           lexeme.token
           :ident t
           :keyword t
           :lifetime t
           :lit (lit-case lexeme.token.lit
                          :int t
                          :float t
                          :char nil
                          :str nil)
           :punct t
           :open-delim t
           :close-delim t
           :doc-comment nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters of the trees for the kinds of lexemes
; that have only plain characters.
; Identifiers, lifetimes, and the suffixes of number literals
; have characters that can continue an identifier,
; by the side condition [SC4] on the tree;
; the rest of these trees is ASCII, or whitespace.

(local
 (progn
   (def-identifier-continue-codes-when-tree-match "identifier-start"
     :sc4 t
     :enable (identifier-continue-codes-p-when-ascii-letter
              identifier-continue-codes-p-when-non-ascii-identifier-start))
   (def-identifier-continue-codes-when-tree-match "identifier-or-keyword"
     :sc4 t
     :enable (identifier-continue-codes-p-when-identifier-start
              identifier-continue-codes-p-when-identifier-continue
              identifier-continue-codes-p-when-identifier-continue-list
              identifier-continue-codes-p-of-cons-of-code))
   (def-identifier-continue-codes-when-tree-match "suffix-no-underscore"
     :sc4 t
     :enable (identifier-continue-codes-p-when-identifier-start
              identifier-continue-codes-p-when-identifier-continue-list))))

(local
 (defmacro def-plain-codes-when-tree-match (rule &key sc4 enable)
   `(defruledl ,(acl2::packn-pos
                 (list 'plain-codes-p-when- (acl2::string-upcase rule))
                 'abs-token)
      (implies (and (cst-matchp tree ,rule)
                    ,@(and sc4 '((cst-identifier-chars-okp tree))))
               (plain-codes-p (abnf::tree->string tree)))
      :enable (tree-matching
               plain-codes-p-of-append
               plain-codes-p-of-cons
               plain-codes-p-of-nil
               plain-codes-p-when-identifier-continue-codes-p
               (:e plain-code-p)
               ,@(and sc4 '(identifier-chars-of-subtrees))
               ,@enable)
      :expand ((:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)))))

(defruledl plain-codes-p-when-identifier-or-keyword
  (implies (and (cst-matchp tree "identifier-or-keyword")
                (cst-identifier-chars-okp tree))
           (plain-codes-p (abnf::tree->string tree)))
  :enable (plain-codes-p-when-identifier-continue-codes-p
           identifier-continue-codes-p-when-identifier-or-keyword))

(local
 (progn
   (def-plain-codes-when-tree-match "raw-identifier"
     :sc4 t
     :enable (identifier-continue-codes-p-when-identifier-or-keyword))
   (def-plain-codes-when-tree-match "raw-lifetime"
     :sc4 t
     :enable (identifier-continue-codes-p-when-identifier-or-keyword))
   (def-plain-codes-when-tree-match "lifetime-token"
     :sc4 t
     :enable (identifier-continue-codes-p-when-identifier-or-keyword
              plain-codes-p-when-raw-lifetime))
   (def-plain-codes-when-tree-match "whitespace-char")))

(defruledl plain-codes-p-when-whitespace-char-list
  (implies (cst-list-elem-matchp trees "whitespace-char")
           (plain-codes-p (abnf::tree-list->string trees)))
  :induct (len trees)
  :enable (tree-matching
           plain-codes-p-of-append
           plain-codes-p-of-nil
           plain-codes-p-when-whitespace-char
           (:induction len))
  :disable tree-matching-openers)

(local
 (progn
   (def-plain-codes-when-tree-match "whitespace"
     :enable (plain-codes-p-when-whitespace-char
              plain-codes-p-when-whitespace-char-list))
   (def-plain-codes-when-tree-match "float-exponent"
     :enable (inline-groups
              identifier-continue-codes-p-when-dec-digit
              identifier-continue-codes-p-when-underscore-list
              identifier-continue-codes-p-when-dec-item-list))
   (def-plain-codes-when-tree-match "float-literal"
     :sc4 t
     :enable (inline-groups
              identifier-continue-codes-p-when-dec-literal
              identifier-continue-codes-p-when-suffix-no-e
              identifier-continue-codes-p-when-suffix-no-underscore
              plain-codes-p-when-float-exponent))
   (def-plain-codes-when-tree-match "punctuation")
   (def-plain-codes-when-tree-match "delimiter")))

(defruledl plain-codes-p-when-integer-literal
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp tree))
           (plain-codes-p (abnf::tree->string tree)))
  :enable (tree-matching
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           plain-codes-p-of-append
           plain-codes-p-of-nil
           plain-codes-p-when-identifier-continue-codes-p
           identifier-chars-of-subtrees
           identifier-continue-codes-p-when-dec-literal
           identifier-continue-codes-p-when-bin-literal
           identifier-continue-codes-p-when-oct-literal
           identifier-continue-codes-p-when-hex-literal
           identifier-continue-codes-p-when-option-suffix-no-e
           identifier-continue-codes-p-when-option-suffix-no-hex-digit)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The other kinds of lexemes are not of a kind with only plain characters.

(local
 (defmacro def-not-lexeme-plainp-of-abs (fn &rest args)
   `(defruledl ,(acl2::packn-pos (list 'not-lexeme-plainp-of- fn) fn)
      (implies (not (reserrp (,fn ,@args)))
               (not (lexeme-plainp (lexeme-token (,fn ,@args)))))
      :enable (,fn lexeme-plainp))))

(local
 (progn
   (def-not-lexeme-plainp-of-abs abs-char-literal tree rulename byte)
   (def-not-lexeme-plainp-of-abs abs-string-literal tree)
   (def-not-lexeme-plainp-of-abs abs-prefixed-string-literal
     tree rulename kind)
   (def-not-lexeme-plainp-of-abs abs-raw-string-literal tree rulename kind)))

(defruledl not-lexeme-plainp-of-abs-comment
  (implies (not (reserrp (abs-comment tree)))
           (not (lexeme-plainp (abs-comment tree))))
  :enable (abs-comment lexeme-plainp))

; The side condition [SC4] on a tree for a token or for a lexeme
; holds of the tree within it.

(defruledl cst-identifier-chars-okp-of-subtree-when-token-or-lexeme
  (implies (and (or (cst-matchp tree "token")
                    (cst-matchp tree "lexeme"))
                (cst-identifier-chars-okp tree))
           (cst-identifier-chars-okp
            (car (car (abnf::tree-nonleaf->branches tree)))))
  :enable (tree-matching
           identifier-chars-of-subtrees)
  :disable (abnf::tree->string)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl plain-codes-p-when-token-and-lexeme-plainp
  (implies (and (cst-matchp tree "token")
                (cst-identifier-chars-okp tree)
                (not (reserrp (abs-token tree edition)))
                (lexeme-plainp (lexeme-token (abs-token tree edition))))
           (plain-codes-p (abnf::tree->string tree)))
  :enable (abs-token
           abs-facts
           plain-codes-p-when-identifier-or-keyword
           plain-codes-p-when-raw-identifier
           plain-codes-p-when-lifetime-token
           plain-codes-p-when-integer-literal
           plain-codes-p-when-float-literal
           plain-codes-p-when-punctuation
           plain-codes-p-when-delimiter
           not-lexeme-plainp-of-abs-char-literal
           not-lexeme-plainp-of-abs-string-literal
           not-lexeme-plainp-of-abs-prefixed-string-literal
           not-lexeme-plainp-of-abs-raw-string-literal)
  :disable (abnf::tree->string)
  :use (token-facts
        cst-identifier-chars-okp-of-subtree-when-token-or-lexeme))

(defruledl plain-codes-p-when-lexeme-and-lexeme-plainp
  (implies (and (cst-matchp tree "lexeme")
                (cst-identifier-chars-okp tree)
                (not (reserrp (abs-lexeme tree edition)))
                (lexeme-plainp (abs-lexeme tree edition)))
           (plain-codes-p (abnf::tree->string tree)))
  :enable (abs-lexeme
           abs-facts
           plain-codes-p-when-whitespace
           not-lexeme-plainp-of-abs-comment
           plain-codes-p-when-token-and-lexeme-plainp)
  :disable (abnf::tree->string)
  :use (lexeme-facts
        cst-identifier-chars-okp-of-subtree-when-token-or-lexeme))

(defruled plain-codes-p-of-tree->string-when-lexeme-plainp
  :short "A lexeme CST of which the tokenizer makes
          whitespace, an identifier, a keyword, a lifetime,
          a number literal, punctuation, or a delimiter
          has only plain characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a valid lexeme CST (see @(tsee lexeme-cst-okp)),
     which satisfies [SC5],
     gives a lexeme of one of these kinds (see @(tsee lexeme-plainp)),
     then every character of its string is
     an ASCII character, a character that can continue an identifier,
     or a whitespace character (see @(tsee plain-code-p)).
     So any other character of a source text that lexes
     is in a comment, in a character or string literal,
     or in a shebang.")
   (xdoc::p
    "This uses the side condition [SC4],
     which is part of the validity of a lexeme CST:
     the grammar alone lets an identifier
     have any non-ASCII character.")
   (xdoc::p
    "The check for the characters that change the direction of text
     rests on this theorem (see @(see text-direction-check)):
     none of those characters is plain."))
  (implies (and (lexeme-cst-okp tree)
                (lexeme-cst-raw-name-okp tree)
                (lexeme-plainp (abs-lexeme tree edition)))
           (plain-codes-p (abnf::tree->string tree)))
  :enable (lexeme-cst-okp
           cst-matchp-of-lexeme-when-lexeme-cst-p
           reserrp-of-abs-lexeme-when-lexeme)
  :disable (abnf::tree->string)
  :use plain-codes-p-when-lexeme-and-lexeme-plainp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The spelling of an identifier and its name.

; The tokenizer decides on the spelling of an identifier
; whether it is a keyword [SC6],
; and whether a raw identifier has an excluded name [SC5];
; rustc decides on the name, which is the spelling in NFC.
; The decisions are the same:
; a keyword and an excluded name are in ASCII,
; without a semicolon, a grave accent, or the letter K,
; and a text whose NFC is such a word is that word
; (see unicode::nfc-with-ascii-result).

(local (include-book "kestrel/unicode/normalization-members" :dir :system))

(defruledl equal-of-nfc-and-ascii-constant
  (implies (and (syntaxp (quotep k))
                (unicode::code-point-listp s)
                (unicode::code-point-listp k)
                (unicode::code-points-below-p k #x80)
                (not (member-equal #x3b k))
                (not (member-equal #x60 k))
                (not (member-equal #x4b k)))
           (equal (equal (unicode::nfc s ver) k)
                  (equal s k)))
  :use ((:instance unicode::nfc-when-ascii-result
                   (unicode::cps s)
                   (unicode::ver ver))
        (:instance unicode::nfc-when-all-below-a0
                   (unicode::cps k)
                   (unicode::ver ver))
        (:instance unicode::code-points-below-p-when-below-smaller
                   (unicode::cps k)
                   (unicode::bound1 #x80)
                   (unicode::bound2 #xa0)))
  :disable (unicode::nfc-when-all-below-a0))

(defruled keyword-p-of-identifier-name
  :short "The name of an identifier is a keyword
          exactly when its spelling is."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is the spelling in Normalization Form C
     (see @(tsee identifier-name)).
     The tokenizer decides on the spelling
     whether an identifier-or-keyword lexeme is a keyword [SC6]
     (see @(tsee abs-identifier-or-keyword)),
     and rustc decides on the name.
     This theorem says that the two decisions are the same,
     in each edition.")
   (xdoc::p
    "Every keyword is in ASCII and has
     no semicolon, no grave accent, and no letter @('K').
     A text whose NFC is such a word is that word:
     see @(see unicode::nfc-with-ascii-result).
     (The three characters are the ones that NFC brings in
     from non-ASCII characters;
     U+212A, the Kelvin sign, becomes @('K').)"))
  (implies (unicode::scalar-value-listp nats)
           (equal (keyword-p (identifier-name nats) edition)
                  (keyword-p (code-points-to-utf-8-string nats) edition)))
  :enable (identifier-name
           keyword-p
           strict-keyword-p
           reserved-keyword-p
           strict-keywords
           reserved-keywords
           code-points-to-utf-8-string-when-scalar-values
           equal-of-code-points-to-utf-8-string-and-constant
           equal-of-nfc-and-ascii-constant
           unicode::nat-listp-when-code-point-listp))

(defruled member-equal-of-identifier-name-and-excluded-names
  :short "The name of an identifier is one of the names
          that a raw identifier cannot have
          exactly when its spelling is [SC5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tokenizer rejects a raw identifier whose spelling is
     @('crate'), @('self'), @('super'), or @('Self')
     (see @(tsee abs-raw-identifier)),
     and rustc one whose name is.
     The two are the same,
     as for keywords (see @(tsee keyword-p-of-identifier-name)).
     (The names of lifetimes are not normalized:
     see @(tsee abs-lifetime-token).)"))
  (implies (unicode::scalar-value-listp nats)
           (iff (member-equal (identifier-name nats)
                              (list "crate" "self" "super" "Self"))
                (member-equal (code-points-to-utf-8-string nats)
                              (list "crate" "self" "super" "Self"))))
  :enable (identifier-name
           code-points-to-utf-8-string-when-scalar-values
           equal-of-code-points-to-utf-8-string-and-constant
           equal-of-nfc-and-ascii-constant
           unicode::nat-listp-when-code-point-listp))
