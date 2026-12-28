; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "lexer-tree-completeness")

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/typed-lists-light/nat-listp" :dir :system))
(local (include-book "kestrel/unicode/property-relations" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ lexer-maximal-munch
  :parents (lexer-correctness)
  :short "The lexer satisfies maximal munch [SC1],
          and so its specification."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems in @(see lexer-correctness) say that
     the lexemes that the lexer returns satisfy
     every part of the specification @(tsee lexing-okp)
     other than maximal munch,
     which is the condition @(tsee lexeme-cst-maximal-p) on each lexeme:
     no valid lexeme CST covers the string of the lexeme
     and more of the input after it.
     This book proves that condition
     (@(tsee lexeme-cst-maximal-p-of-lex-lexeme)),
     and with it the theorem that the result of the lexer
     satisfies the specification
     (@(tsee lexing-okp-of-lexemize-rust)).")
   (xdoc::p
    "Maximal munch follows from this property of @(tsee lex-lexeme):
     on an input that consists of the string of a valid lexeme CST
     followed by any remaining input,
     the function, if it does not fail, leaves at most the remaining input.
     The lexeme that it returns is then at least as long as
     the string of that CST.
     The property is proved by cases on the kind of lexeme that the CST is.
     Each case rests on
     the order in which the lexer tries the kinds of lexemes,
     and on the theorem in @(see lexer-tree-completeness)
     for the function that lexes that kind.")
   (xdoc::p
    "The lexer chooses the kind of a lexeme from its first characters,
     and its choice may differ from the kind of the CST.
     If the CST is the line comment @('//')
     and the remaining input starts with @('!'),
     the lexer lexes an inner line doc comment, which is longer.
     If the CST is the identifier @('b')
     and the remaining input starts with @(''x''),
     the lexer lexes a byte literal, which is longer.
     If the CST is the lifetime @(''a')
     and the remaining input starts with a single quote,
     the lexer lexes a character literal, which is longer.
     So each case shows that the lexeme that the lexer chooses,
     when it is not of the kind of the CST,
     is at least as long as the string of the CST,
     or that the lexer fails.")
   (xdoc::p
    "The side conditions that say which trees are lexemes
     are what makes the property hold;
     they are the conjuncts of @(tsee lexeme-cst-okp),
     and [SC14], which depends on the remaining input.
     For block comments, the case rests on [SC2],
     which the rules for block comments state:
     the string of a CST for a block comment
     is one complete block comment
     (see @(tsee block-comment-string-p-of-tree->string-when-block-comment)),
     and the lexer takes exactly that comment.
     For identifiers, and for everything that has the form of one,
     it rests on [SC4]: the lexer takes a non-ASCII character
     only if it has the Unicode property that its place requires.
     For raw literals and for string continuations,
     on [SC10] and [SC13].
     For a float literal that ends with its period, on [SC14]:
     the lexer takes the period only if
     what follows leaves the period to the literal.")
   (xdoc::p
    "One case is about the reserved forms of numbers [SC7].
     Text like @('0x1g') is the hexadecimal literal @('0x1')
     with the suffix @('g'),
     and it is also the decimal literal @('0')
     with a suffix that starts with @('x'),
     which the specification rejects as a reserved form.
     Both readings have the same length,
     except when the text goes on with a character
     that can continue an identifier and cannot start a suffix,
     such as a combining mark:
     the second reading extends over that character, and the first does not.
     The lexer fails there
     (see @(tsee lex-integer-literal)),
     so that every lexeme that it returns is maximal.")
   (xdoc::p
    "The last part of this book is about the tree that the lexer returns.
     On the string of a valid lexeme CST followed by any remaining input,
     if the lexer takes exactly that string, it returns that CST
     (@(tsee lex-lexeme-tree-when-lexeme-cst-okp)).
     The proof goes through the same cases:
     where the lexer may choose a lexeme of another kind than the CST,
     that lexeme is longer than the string of the CST.
     The theorem has one hypothesis beyond the ones of the property above,
     which is the first clause of [SC7]:
     a decimal literal with a suffix does not start with a radix prefix.
     From this theorem, the lexemes that the lexer returns
     are the only lexing of the input that satisfies the specification
     (see @(tsee lexemize-rust-when-lexing-okp))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Whitespace.

; The lexer tries whitespace first,
; and takes all the whitespace that it finds.

(defruledl lex-lexeme-when-whitespace
  (implies (cst-matchp tree "whitespace")
           (<= (len (mv-nth 1 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-lexeme
           lex-whitespace-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Line comments: the lexing functions.

; On an input that starts with //,
; the lexer chooses among the three kinds of line comments
; by the characters that follow:
; //! starts an inner line doc comment;
; /// starts an outer line doc comment, unless a fourth / follows;
; anything else starts a plain line comment.
; The first three theorems say, for each kind,
; that the lexer then leaves what the function for that kind leaves.
; Whitespace does not start with a "/",
; and the lexer looks for a comment before it lexes a token.

(local
 (deftheory lexeme-to-comment
   '(lex-lexeme
     lex-comment
     lex-whitespace
     lex-whitespace-char
     abnf::parse-next
     abnf::not-reserrp-when-treep)))

(defruledl lex-lexeme-when-inner-line-doc-ahead
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f #x21) input)
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (and (not (reserrp (mv-nth 0 (lex-inner-line-doc input))))
                (equal (mv-nth 1 (lex-lexeme ver input))
                       (mv-nth 1 (lex-inner-line-doc input)))))
  :enable lexeme-to-comment)

(defruledl lex-lexeme-when-outer-line-doc-ahead
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f #x2f) input)
                (not (prefixp '(#x2f #x2f #x2f #x2f) input))
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (and (not (reserrp (mv-nth 0 (lex-outer-line-doc input))))
                (equal (mv-nth 1 (lex-lexeme ver input))
                       (mv-nth 1 (lex-outer-line-doc input)))))
  :enable lexeme-to-comment)

(defruledl lex-lexeme-when-line-comment-ahead
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f) input)
                (not (prefixp '(#x2f #x2f #x21) input))
                (or (not (prefixp '(#x2f #x2f #x2f) input))
                    (prefixp '(#x2f #x2f #x2f #x2f) input))
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (and (not (reserrp (mv-nth 0 (lex-line-comment input))))
                (equal (mv-nth 1 (lex-lexeme ver input))
                       (mv-nth 1 (lex-line-comment input)))))
  :enable lexeme-to-comment)

(local
 (deftheory lexeme-line-comment-choice
   '(lex-lexeme-when-inner-line-doc-ahead
     lex-lexeme-when-outer-line-doc-ahead
     lex-lexeme-when-line-comment-ahead)))

; Each kind of line comment takes at least its opening characters:
; three for the doc comments, two for a plain line comment,
; and four for a plain line comment that starts with ////.

(defruledl len-of-lex-inner-line-doc-bound
  (b* (((mv tree rest-input) (lex-inner-line-doc input)))
    (implies (and (nat-listp input)
                  (not (reserrp tree)))
             (<= (+ 3 (len rest-input)) (len input))))
  :rule-classes :linear
  :enable (lex-inner-line-doc
           parse-ichars-when-caseless-chars
           nfix))

(defruledl len-of-lex-outer-line-doc-bound
  (b* (((mv tree rest-input) (lex-outer-line-doc input)))
    (implies (and (nat-listp input)
                  (not (reserrp tree)))
             (<= (+ 3 (len rest-input)) (len input))))
  :rule-classes :linear
  :enable (lex-outer-line-doc
           parse-ichars-when-caseless-chars
           nfix))

(defruledl len-of-lex-line-comment-bound
  (b* (((mv tree rest-input) (lex-line-comment input)))
    (implies (and (nat-listp input)
                  (not (reserrp tree)))
             (<= (+ 2 (len rest-input)) (len input))))
  :rule-classes :linear
  :enable (lex-line-comment
           parse-ichars-when-caseless-chars
           nfix))

(defruledl len-of-lex-line-comment-bound-when-four-slashes
  (b* (((mv tree rest-input) (lex-line-comment input)))
    (implies (and (nat-listp input)
                  (prefixp '(#x2f #x2f #x2f #x2f) input)
                  (not (reserrp tree)))
             (<= (+ 4 (len rest-input)) (len input))))
  :rule-classes :linear
  :enable (lex-line-comment
           lex-not-slash-bang-lf-when-slash
           parse-ichars-when-caseless-chars
           nthcdr
           nfix))

; So, whichever kind the lexer chooses,
; it takes at least two characters of an input that starts with //,
; and at least three of an input that starts with ///.

(defruledl len-of-lex-lexeme-bound-when-two-slashes
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f) input)
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (<= (+ 2 (len (mv-nth 1 (lex-lexeme ver input))))
               (len input)))
  :rule-classes :linear
  :cases ((prefixp '(#x2f #x2f #x21) input)
          (and (prefixp '(#x2f #x2f #x2f) input)
               (not (prefixp '(#x2f #x2f #x2f #x2f) input))))
  :enable (lexeme-line-comment-choice
           len-of-lex-inner-line-doc-bound
           len-of-lex-outer-line-doc-bound
           len-of-lex-line-comment-bound))

(defruledl len-of-lex-lexeme-bound-when-three-slashes
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f #x2f) input)
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (<= (+ 3 (len (mv-nth 1 (lex-lexeme ver input))))
               (len input)))
  :rule-classes :linear
  :cases ((prefixp '(#x2f #x2f #x2f #x2f) input))
  :enable (lexeme-line-comment-choice
           len-of-lex-outer-line-doc-bound
           len-of-lex-line-comment-bound-when-four-slashes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Line comments: the trees.

; For a tree of each kind of line comment, followed by any remaining input.
; The start of the string of the tree
; (see start-of-tree->string-when-line-comment and its companions)
; says which kind the lexer chooses.
; Where the lexer chooses the kind of the tree,
; the theorem for the function of that kind applies.
; The lexer chooses another kind only when
; the string of the tree is just the opening characters,
; // or ///, and the remaining input starts with ! or /;
; then the lexer takes at least those opening characters.
; (The tests on the start of the input are opened into
; tests on its first characters,
; which the rules about the first characters of an append reduce to
; the first characters of the string of the tree.)

(defruledl lex-lexeme-when-line-comment
  (implies (and (cst-matchp tree "line-comment")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :cases ((consp (cddr (abnf::tree->string tree))))
  :enable (cst-matchp$
           lexeme-line-comment-choice
           start-of-tree->string-when-line-comment
           lex-line-comment-when-tree-match
           len-of-lex-lexeme-bound-when-two-slashes)
  :disable acl2::prefixp-of-append-arg2)

(defruledl lex-lexeme-when-outer-line-doc
  (implies (and (cst-matchp tree "outer-line-doc")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :cases ((consp (cdddr (abnf::tree->string tree))))
  :enable (cst-matchp$
           lexeme-line-comment-choice
           start-of-tree->string-when-outer-line-doc
           lex-outer-line-doc-when-tree-match
           len-of-lex-lexeme-bound-when-three-slashes)
  :disable acl2::prefixp-of-append-arg2)

(defruledl lex-lexeme-when-inner-line-doc
  (implies (and (cst-matchp tree "inner-line-doc")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (cst-matchp$
           lexeme-line-comment-choice
           start-of-tree->string-when-inner-line-doc
           lex-inner-line-doc-when-tree-match)
  :disable acl2::prefixp-of-append-arg2)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comments.

; A comment is of one of six kinds.
; The three kinds of line comments are above.
; The string of a tree for any of the three kinds of block comments
; is one complete block comment [SC2].
; On an input that starts with a complete block comment,
; the lexer takes exactly that comment.

(defruledl lex-lexeme-when-comment
  (implies (and (cst-matchp tree "comment")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (tree-matching
           lex-lexeme-when-line-comment
           lex-lexeme-when-outer-line-doc
           lex-lexeme-when-inner-line-doc
           block-comment-string-p-of-tree->string-when-block-comment
           block-comment-string-p-of-tree->string-when-outer-block-doc
           block-comment-string-p-of-tree->string-when-inner-block-doc
           rest-input-of-lex-lexeme-when-block-comment-string-p)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens: the function that lexes a token.

; The lexer chooses the kind of a token from its first characters.
; For each kind of token, on the string of a tree of that kind
; followed by any remaining input,
; the function for tokens, if it does not fail,
; leaves at most the remaining input.
; Each proof follows the choice that the function makes
; on the first characters of that string,
; which the rule for the kind fixes,
; and uses the theorem for the function that lexes the kind.
; Where the function may choose a token of another kind,
; that token is at least as long as the string of the tree.

; The rules about prefixes that split into cases are disabled
; in these proofs, which only follow the tests that the function makes.

(local
 (deftheory prefix-splitters
   '(acl2::prefixp-of-cons-left
     acl2::prefixp-of-cons-right
     acl2::prefixp-of-append-arg2
     acl2::len-of-cdr)))

; String literals: the only tokens that start with a double quote.

(def-first-of-tree->string "string-literal" (equal first #x22)
  :enable (first-of-tree->string-when-dquote))

(defruledl lex-token-when-string-literal
  (implies (and (cst-matchp tree "string-literal")
                (cst-identifier-chars-okp ver tree)
                (string-continues-maximal-p
                 (cadr (abnf::tree-nonleaf->branches tree)))
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           abnf::parse-next
           lex-string-literal-when-tree-match
           first-of-tree->string-when-string-literal
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable prefix-splitters)

; Delimiters: the tree is one of six characters.

(def-lex-when-tree-match lex-token "delimiter" :at-most
  :name lex-token-when-delimiter
  :ver t
  :enable (lex-delimiter abnf::parse-next)
  :disable (prefix-splitters))

; Punctuation.
; An underscore may also start an identifier,
; which the function looks for first: it is longer than the underscore.
; The other first characters of punctuation start nothing else.

(defund punctuation-start-code-p (code)
  (declare (xargs :guard t))
  (and (natp code)
       (member-equal code '(#x2b #x2d #x2a #x2f #x25 #x5e #x21 #x26 #x7c
                            #x3c #x3e #x3d #x40 #x5f #x2e #x2c #x3b #x3a
                            #x23 #x24 #x3f #x7e))
       t))

(defruled punctuation-start-code-p-of-first-when-punctuation
  (implies (cst-matchp tree "punctuation")
           (and (consp (abnf::tree->string tree))
                (punctuation-start-code-p (car (abnf::tree->string tree)))))
  :enable (tree-matching (:e punctuation-start-code-p))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl len-of-tree->string-when-punctuation-and-underscore
  (implies (and (cst-matchp tree "punctuation")
                (equal (car (abnf::tree->string tree)) #x5f))
           (equal (len (abnf::tree->string tree)) 1))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-token-when-punctuation
  (implies (and (cst-matchp tree "punctuation")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           lex-token-identifier-or-keyword
           abnf::parse-next
           lex-punctuation-when-tree-match
           punctuation-start-code-p
           prefixp-of-cons-and-append-when-first-differs
           nat-listp-of-tree->string-when-cst-matchp$)
  :use (punctuation-start-code-p-of-first-when-punctuation
        len-of-tree->string-when-punctuation-and-underscore
        (:instance len-of-lex-identifier-or-keyword-<
                   (input (append (abnf::tree->string tree) rest))))
  :disable (prefix-splitters
            len-of-lex-identifier-or-keyword-<))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Number literals.

; A digit starts a number literal.
; The function looks ahead, past the first digits:
; an exponent letter, or a period that belongs to the number,
; makes it lex a float literal, and anything else an integer literal.

; On the string of a tree for a float literal, the test is true,
; for each of the shapes of a float literal;
; for the shape that ends with the period, by [SC14].

(defruledl float-literal-ahead-p-of-dec-literal-and-period
  (implies (and (cst-matchp d "dec-literal")
                (number-period-follower-okp ver rest)
                (nat-listp rest))
           (float-literal-ahead-p ver (append (abnf::tree->string d)
                                          (append '(#x2e) rest))))
  :enable (float-literal-ahead-p
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           nat-listp-of-tree->string-when-cst-matchp$))

(defruledl float-literal-ahead-p-of-dec-literal-period-and-dec-literal
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp d2 "dec-literal")
                (nat-listp rest))
           (float-literal-ahead-p
            ver (append (abnf::tree->string d)
                    (append '(#x2e)
                            (append (abnf::tree->string d2)
                                    rest)))))
  :enable (float-literal-ahead-p
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           number-period-follower-okp
           identifier-start-code-p-when-ascii
           nat-listp-of-tree->string-when-cst-matchp$)
  :use (:instance start-of-tree->string-when-dec-literal (tree d2)))

(defruledl float-literal-ahead-p-of-dec-literal-and-exponent
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp e "float-exponent")
                (nat-listp rest))
           (float-literal-ahead-p ver (append (abnf::tree->string d)
                                          (append (abnf::tree->string e)
                                                  rest))))
  :enable (float-literal-ahead-p
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-code-p-of-first-when-float-exponent
           not-dec-digit/underscore-code-p-when-exponent-letter-code-p
           nat-listp-of-tree->string-when-cst-matchp$))

(defruled float-literal-ahead-p-when-float-literal
  (implies (and (cst-matchp tree "float-literal")
                (nat-listp rest)
                (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                         (number-period-follower-okp ver rest)))
           (float-literal-ahead-p ver (append (abnf::tree->string tree) rest)))
  :enable (tree-matching
           tree->string-when-no-rulename
           tree->string-when-leafterm
           not-tree-match-element-p-of-rulename-when-leafterm
           car-of-last-of-append-when-consp
           float-literal-ahead-p-of-dec-literal-and-period
           float-literal-ahead-p-of-dec-literal-period-and-dec-literal
           float-literal-ahead-p-of-dec-literal-and-exponent)
  :disable (abnf::tree->string
            acl2::last-of-append
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((abnf::tree->string tree)
           (abnf::tree-terminatedp tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (cadr (abnf::tree-nonleaf->branches tree)))
             element rules))))

(def-first-of-tree->string "float-literal" (natp first)
  :linear (and (<= #x30 first) (<= first #x39))
  :enable (start-of-tree->string-when-dec-literal))

(defruledl lex-token-when-float-literal
  (implies (and (cst-matchp tree "float-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                         (number-period-follower-okp ver rest))
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           abnf::parse-next
           nfix
           lex-float-literal-when-tree-match
           float-literal-ahead-p-when-float-literal
           first-of-tree->string-when-float-literal
           prefixp-of-cons-and-append-when-first-differs
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable prefix-splitters)

; On the string of a tree for an integer literal,
; the test is false if the literal has a radix prefix,
; or a suffix (which starts with no exponent letter and no period).
; If it is true, the tree is a decimal literal without a suffix,
; and the float literal that the function lexes
; starts with a decimal literal that covers the string of the tree:
; it is at least as long.

(defruledl not-float-literal-ahead-p-when-radix-prefix
  (implies (and (consp input)
                (equal (car input) #x30)
                (consp (cdr input))
                (member-equal (cadr input) '(#x62 #x6f #x78)))
           (not (float-literal-ahead-p ver input)))
  :enable (float-literal-ahead-p
           lex-dec-literal
           lex-dec-digit
           abnf::parse-next
           lex-*-dec-digit/underscore-when-not-item
           (:e dec-digit/underscore-code-p)
           exponent-letter-ahead-p
           number-period-ahead-p
           prefixp
           nfix)
  :expand ((nat-list-fix input)
           (nat-list-fix (cdr input))))

(defmacro def-not-float-literal-ahead-p-of-radix-literal (rule)
  `(defruled ,(acl2::packn-pos (list 'not-float-literal-ahead-p-of-
                                     (acl2::string-upcase rule))
                               'lex-token)
     (implies (cst-matchp h ,rule)
              (not (float-literal-ahead-p
                    ver (append (abnf::tree->string h) y))))
     :enable (,(acl2::packn-pos (list 'start-of-tree->string-when-
                                      (acl2::string-upcase rule))
                                'lex-whitespace-char))
     :use (:instance not-float-literal-ahead-p-when-radix-prefix
                     (input (append (abnf::tree->string h) y)))))

(def-not-float-literal-ahead-p-of-radix-literal "bin-literal")
(def-not-float-literal-ahead-p-of-radix-literal "oct-literal")
(def-not-float-literal-ahead-p-of-radix-literal "hex-literal")

(defruledl len-of-lex-float-literal-bound
  (implies (not (reserrp (mv-nth 0 (lex-float-literal ver input))))
           (<= (len (mv-nth 1 (lex-float-literal ver input)))
               (len (mv-nth 1 (lex-dec-literal input)))))
  :rule-classes :linear
  :enable (lex-float-literal
           parse-ichars-when-caseless-chars
           nthcdr))

(defruledl len-of-lex-float-literal-of-dec-literal-and-suffix-no-e
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp x "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (float-literal-ahead-p
                 ver (append (abnf::tree->string d)
                         (append (abnf::tree->string x) rest)))
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append (abnf::tree->string d)
                                         (append (abnf::tree->string x)
                                                 rest)))))))
           (<= (len (mv-nth 1 (lex-float-literal
                               ver (append (abnf::tree->string d)
                                       (append (abnf::tree->string x)
                                               rest)))))
               (len rest)))
  :rule-classes :linear
  :cases ((consp (abnf::tree->string x)))
  :enable (float-literal-ahead-p
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           not-dec-digit/underscore-when-option-suffix-no-e
           not-exponent-letter-when-option-suffix-no-e
           exponent-letter-ahead-p-of-append-when-consp
           number-period-ahead-p-is-period-and-follower-okp
           identifier-continue-code-p-when-ascii
           nat-listp-of-tree->string-when-cst-matchp$)
  :expand ((identifier-continue-codes-p ver (abnf::tree->string x)))
  :use ((:instance len-of-lex-float-literal-bound
                   (input (append (abnf::tree->string d)
                                  (append (abnf::tree->string x) rest))))
        (:instance len-of-lex-*-dec-digit/underscore-<= (input rest))
        (:instance identifier-continue-codes-p-when-option-suffix-no-e
                   (tree x))))

(local
 (def-lex-when-tree-match lex-float-literal "integer-literal" :at-most-if-ok
   :name lex-float-literal-when-integer-literal
   :sc4 t
   :hyp (and (nat-listp rest)
             (float-literal-ahead-p
              ver (append (abnf::tree->string tree) rest)))
   :enable (tree-match-element-p-of-group
            tree->string-when-no-rulename
            not-tree-match-element-p-of-rulename-when-leafterm
            not-float-literal-ahead-p-of-bin-literal
            not-float-literal-ahead-p-of-oct-literal
            not-float-literal-ahead-p-of-hex-literal
            len-of-lex-float-literal-of-dec-literal-and-suffix-no-e)
   :disable (lex-float-literal abnf::tree->string)
   :expand ((abnf::tree->string tree))))

(defruled first-of-tree->string-when-integer-literal
  (implies (cst-matchp tree "integer-literal")
           (and (consp (abnf::tree->string tree))
                (natp (car (abnf::tree->string tree)))
                (<= #x30 (car (abnf::tree->string tree)))
                (<= (car (abnf::tree->string tree)) #x39)))
  :rule-classes
  ((:rewrite
    :corollary (implies (cst-matchp tree "integer-literal")
                        (and (consp (abnf::tree->string tree))
                             (natp (car (abnf::tree->string tree))))))
   (:linear
    :corollary (implies (cst-matchp tree "integer-literal")
                        (and (<= #x30 (car (abnf::tree->string tree)))
                             (<= (car (abnf::tree->string tree)) #x39)))))
  :enable (tree-matching
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           start-of-tree->string-when-dec-literal
           start-of-tree->string-when-bin-literal
           start-of-tree->string-when-oct-literal
           start-of-tree->string-when-hex-literal)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-token-when-integer-literal
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           abnf::parse-next
           nfix
           lex-integer-literal-when-tree-match
           lex-float-literal-when-integer-literal
           first-of-tree->string-when-integer-literal
           prefixp-of-cons-and-append-when-first-differs
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable prefix-splitters)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Character literals and lifetimes.

; A single quote starts a character literal or a lifetime.
; The function tries a character literal first, and then a lifetime.

; If the function for character literals does not fail,
; the input has a backslash after the quote,
; or a second quote after one character;
; and the literal has at least three characters.

(local
 (defmacro def-lex-fails-when-not-backslash (fn)
   `(defruledl ,(acl2::packn-pos (list fn '-when-not-backslash) fn)
      (implies (and (nat-listp input)
                    (not (equal (car input) #x5c)))
               (reserrp (mv-nth 0 (,fn input))))
      :enable (,fn
               parse-ichars-when-caseless-chars
               parse-schars-is-prefix-match
               prefixp))))

(local
 (progn
   (def-lex-fails-when-not-backslash lex-quote-escape)
   (def-lex-fails-when-not-backslash lex-ascii-escape)
   (def-lex-fails-when-not-backslash lex-unicode-escape)))

(defrule lex-char-literal-when-ok
  (implies (and (nat-listp input)
                (not (reserrp (mv-nth 0 (lex-char-literal ver input)))))
           (and (or (equal (cadr input) #x5c)
                    (equal (caddr input) #x27))
                (<= (+ 3 (len (mv-nth 1 (lex-char-literal ver input))))
                    (len input))))
  :rule-classes nil
  :enable (lex-char-literal
           lex-char-literal-item
           lex-char-literal-char
           abnf::parse-next
           parse-ichars-when-caseless-chars
           lex-quote-escape-when-not-backslash
           lex-ascii-escape-when-not-backslash
           lex-unicode-escape-when-not-backslash
           prefixp
           nthcdr
           len
           nfix)
  :disable acl2::len-of-cdr)

; The string of a tree for a lifetime has, after the quote,
; a character that is not a backslash,
; and then, if anything, a character that is not a quote:
; these are characters of an identifier, or the "#" of a raw lifetime.
; So the function for character literals fails on it,
; unless the lifetime is two characters and a quote follows it:
; then the character literal is longer than the lifetime.

(defruled start-of-tree->string-when-raw-lifetime
  (implies (cst-matchp tree "raw-lifetime")
           (and (consp (abnf::tree->string tree))
                (consp (cdr (abnf::tree->string tree)))
                (consp (cddr (abnf::tree->string tree)))
                (equal (car (abnf::tree->string tree)) #x27)
                (equal (cadr (abnf::tree->string tree)) #x72)
                (equal (caddr (abnf::tree->string tree)) #x23)))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrule start-of-identifier-like-codes
  (implies (identifier-like-codes-p i)
           (and (implies (consp i)
                         (and (natp (car i))
                              (not (member-equal
                                    (car i)
                                    '(#x5c #x27 #x22 #x23)))))
                (implies (consp (cdr i))
                         (and (natp (cadr i))
                              (not (member-equal
                                    (cadr i)
                                    '(#x5c #x27 #x22 #x23)))))
                (implies (consp (cddr i))
                         (and (natp (caddr i))
                              (not (member-equal
                                    (caddr i)
                                    '(#x5c #x27 #x22 #x23)))))))
  :rule-classes nil
  :expand ((identifier-like-codes-p i)
           (identifier-like-codes-p (cdr i))
           (identifier-like-codes-p (cddr i)))
  :enable identifier-like-code-p)

(defruled start-of-tree->string-when-lifetime-token
  (implies (cst-matchp tree "lifetime-token")
           (and (consp (abnf::tree->string tree))
                (equal (car (abnf::tree->string tree)) #x27)
                (consp (cdr (abnf::tree->string tree)))
                (not (equal (cadr (abnf::tree->string tree)) #x5c))
                (implies (consp (cddr (abnf::tree->string tree)))
                         (not (equal (caddr (abnf::tree->string tree))
                                     #x27)))))
  :enable (tree-matching
           tree->string-when-leafterm
           not-tree-match-element-p-of-rulename-when-leafterm
           start-of-tree->string-when-raw-lifetime
           identifier-like-codes-p-when-identifier-or-keyword
           first-of-tree->string-when-identifier-or-keyword)
  :disable (abnf::tree->string)
  :use (:instance start-of-identifier-like-codes
                  (i (abnf::tree->string
                      (car (cadr (abnf::tree-nonleaf->branches tree))))))
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-token-when-lifetime-token
  (implies (and (cst-matchp tree "lifetime-token")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           abnf::parse-next
           lex-lifetime-token-when-tree-match
           start-of-tree->string-when-lifetime-token
           nat-listp-of-tree->string-when-cst-matchp$)
  :use ((:instance lex-char-literal-when-ok
                   (input (append (abnf::tree->string tree) rest))))
  :expand ((len (abnf::tree->string tree))
           (len (cdr (abnf::tree->string tree)))
           (len (cddr (abnf::tree->string tree))))
  :disable prefix-splitters)

; The string of a tree for a character literal has, after the quote,
; a backslash, or one character and a second quote.
; If the function for character literals fails on it
; (on the value of a unicode escape [SC9]),
; the function for lifetimes fails after a quote and a backslash;
; and after a quote, one character, and a quote,
; it leaves that second quote, on which the function for tokens fails
; [SC12].

(defruledl cdr-of-tree->string-when-char-literal-char
  (implies (cst-matchp tree "char-literal-char")
           (and (consp (abnf::tree->string tree))
                (not (consp (cdr (abnf::tree->string tree))))))
  :enable (tree-matching len)
  :disable acl2::len-of-cdr
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrulel start-of-tree->string-when-char-literal-item
  (implies
   (cst-matchp
    tree
    "( char-literal-char / quote-escape / ascii-escape / unicode-escape )")
   (and (consp (abnf::tree->string tree))
        (or (equal (car (abnf::tree->string tree)) #x5c)
            (not (consp (cdr (abnf::tree->string tree)))))))
  :rule-classes nil
  :enable (tree-matching
           inline-groups
           cdr-of-tree->string-when-char-literal-char
           first-two-of-tree->string-when-quote-escape
           first-two-of-tree->string-when-ascii-escape
           first-two-of-tree->string-when-unicode-escape)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrule start-of-tree->string-when-char-literal
  (implies (cst-matchp tree "char-literal")
           (and (consp (abnf::tree->string tree))
                (equal (car (abnf::tree->string tree)) #x27)
                (consp (cdr (abnf::tree->string tree)))
                (or (equal (cadr (abnf::tree->string tree)) #x5c)
                    (and (consp (cddr (abnf::tree->string tree)))
                         (equal (caddr (abnf::tree->string tree)) #x27)))))
  :rule-classes nil
  :enable (tree-matching
           tree->string-when-leafterm)
  :disable (abnf::tree->string)
  :use (:instance start-of-tree->string-when-char-literal-item
                  (tree (car (cadr (abnf::tree-nonleaf->branches tree)))))
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-lifetime-token-when-second-is-backslash
  (implies (and (nat-listp input)
                (consp input)
                (consp (cdr input))
                (equal (cadr input) #x5c))
           (reserrp (mv-nth 0 (lex-lifetime-token ver input))))
  :enable (lex-lifetime-token
           lex-raw-lifetime-when-not-prefix
           lex-identifier-or-keyword
           lex-identifier-start-when-ascii-and-not-letter
           parse-ichars-of-underscore-when-not-underscore
           parse-ichars-when-caseless-chars
           prefixp
           nthcdr))

(defruledl lex-identifier-continue-when-quote
  (implies (and (consp input)
                (equal (car input) #x27))
           (reserrp (mv-nth 0 (lex-identifier-continue ver input))))
  :enable (lex-identifier-continue
           lex-ascii-letter
           lex-dec-digit
           lex-non-ascii-identifier-continue
           parse-ichars-of-underscore-when-not-underscore
           abnf::parse-next
           nfix))

(defruledl lex-lifetime-token-when-third-is-quote
  (implies (and (nat-listp input)
                (consp input)
                (consp (cdr input))
                (consp (cddr input))
                (equal (caddr input) #x27)
                (not (reserrp (mv-nth 0 (lex-lifetime-token ver input)))))
           (prefixp '(#x27) (mv-nth 1 (lex-lifetime-token ver input))))
  :enable (lex-lifetime-token
           lex-raw-lifetime-when-not-prefix
           lex-identifier-or-keyword
           lex-identifier-start
           lex-ascii-letter
           lex-non-ascii-identifier-start
           abnf::parse-next
           lex-identifier-continue-when-quote
           parse-ichars-when-caseless-chars
           prefixp
           nthcdr
           nfix)
  :expand ((lex-*-identifier-continue ver (cddr input))))

(defruledl lex-token-when-char-literal
  (implies (and (cst-matchp tree "char-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           abnf::parse-next
           lex-char-literal-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$)
  :use (start-of-tree->string-when-char-literal
        (:instance lex-lifetime-token-when-second-is-backslash
                   (input (append (abnf::tree->string tree) rest)))
        (:instance lex-lifetime-token-when-third-is-quote
                   (input (append (abnf::tree->string tree) rest))))
  :disable prefix-splitters)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals with a prefix.

; On an input that starts with the prefix of a literal and a quote or "#"
; (b', b", br", br#, c", cr", cr#, r", r#),
; the function tries that literal first.
; On the string of a tree for such a literal,
; the function for the literal leaves at most the remaining input,
; if it does not fail.
; If it fails (on the value of an escape, or on [SC10] or [SC13]),
; the function for tokens goes on to an identifier,
; which is the prefix alone, followed by the quote or the "#":
; that is a reserved prefix [SC8], and the function fails.

(defruledl lex-identifier-continue-when-quote-or-pound
  (implies (and (consp input)
                (member-equal (car input) '(#x22 #x23 #x27)))
           (reserrp (mv-nth 0 (lex-identifier-continue ver input))))
  :enable (lex-identifier-continue
           lex-ascii-letter
           lex-dec-digit
           lex-non-ascii-identifier-continue
           parse-ichars-of-underscore-when-not-underscore
           abnf::parse-next
           nfix))

(defruledl lex-identifier-continue-when-letter-r
  (implies (and (nat-listp input)
                (consp input)
                (equal (car input) #x72))
           (and (not (reserrp (mv-nth 0 (lex-identifier-continue ver input))))
                (equal (mv-nth 1 (lex-identifier-continue ver input))
                       (cdr input))))
  :enable (lex-identifier-continue
           lex-ascii-letter
           abnf::parse-next
           abnf::not-reserrp-when-treep
           nfix))

(defruled lex-token-identifier-or-keyword-when-reserved-prefix
  (implies (and (nat-listp input)
                (consp input)
                (consp (cdr input))
                (or (and (member-equal (car input) '(#x62 #x63 #x72))
                         (member-equal (cadr input) '(#x22 #x23 #x27)))
                    (and (member-equal (car input) '(#x62 #x63))
                         (equal (cadr input) #x72)
                         (consp (cddr input))
                         (member-equal (caddr input) '(#x22 #x23 #x27)))))
           (reserrp (mv-nth 0 (lex-token-identifier-or-keyword ver input))))
  :enable (lex-token-identifier-or-keyword
           lex-identifier-or-keyword
           lex-identifier-start
           lex-ascii-letter
           abnf::parse-next
           lex-identifier-continue-when-quote-or-pound
           lex-identifier-continue-when-letter-r
           abnf::not-reserrp-when-treep
           prefixp
           nfix)
  :expand ((lex-*-identifier-continue ver (cdr input))
           (lex-*-identifier-continue ver (cddr input))))

(defruledl lex-identifier-or-keyword-when-letter
  (implies (and (nat-listp input)
                (consp input)
                (or (and (<= #x41 (car input)) (<= (car input) #x5a))
                    (and (<= #x61 (car input)) (<= (car input) #x7a))))
           (not (reserrp (mv-nth 0 (lex-identifier-or-keyword ver input)))))
  :enable (lex-identifier-or-keyword
           lex-identifier-start
           lex-ascii-letter
           abnf::parse-next
           abnf::not-reserrp-when-treep
           nfix))

; After r#, the function also tries a raw identifier,
; which fails if a double quote or a "#" follows.

(defruledl lex-raw-identifier-when-third-is-quote-or-pound
  (implies (and (nat-listp input)
                (consp input)
                (consp (cdr input))
                (consp (cddr input))
                (member-equal (caddr input) '(#x22 #x23)))
           (reserrp (mv-nth 0 (lex-raw-identifier ver input))))
  :enable (lex-raw-identifier
           parse-schars-is-prefix-match
           lex-identifier-or-keyword
           lex-identifier-start-when-ascii-and-not-letter
           parse-ichars-of-underscore-when-not-underscore
           nthcdr
           prefixp))

; How the strings of the trees for these literals start:
; the prefix, and then one of the characters given last.

(defmacro def-start-of-tree->string-when-prefixed (rule firsts last
                                                        &key enable use)
  (b* ((s '(abnf::tree->string tree))
       (conjs (if (equal (len firsts) 1)
                  `((consp ,s)
                    (consp (cdr ,s))
                    (equal (car ,s) ,(car firsts))
                    (member-equal (cadr ,s) ',last))
                `((consp ,s)
                  (consp (cdr ,s))
                  (consp (cddr ,s))
                  (equal (car ,s) ,(car firsts))
                  (equal (cadr ,s) ,(cadr firsts))
                  (member-equal (caddr ,s) ',last)))))
    `(defruled ,(acl2::packn-pos (list 'start-of-tree->string-when-
                                       (acl2::string-upcase rule))
                                 'lex-token)
       (implies (cst-matchp tree ,rule)
                (and ,@conjs))
       :enable (tree-matching ,@enable)
       :use ,use
       :expand ((:free (element rules)
                 (abnf::tree-match-element-p tree element rules))
                (abnf::tree-terminatedp tree)))))

(local
 (progn
   (def-first-of-tree->string "raw-string-content"
     (member-equal first '(#x22 #x23))
     :enable (first-of-tree->string-when-dquote))
   (def-first-of-tree->string "raw-byte-string-content"
     (member-equal first '(#x22 #x23))
     :enable (first-of-tree->string-when-dquote))
   (def-first-of-tree->string "raw-c-string-content"
     (member-equal first '(#x22 #x23))
     :enable (first-of-tree->string-when-dquote))))

(def-start-of-tree->string-when-prefixed "byte-literal"
  (#x62) (#x27))
(def-start-of-tree->string-when-prefixed "byte-string-literal"
  (#x62) (#x22)
  :enable (first-of-tree->string-when-dquote))
(def-start-of-tree->string-when-prefixed "c-string-literal"
  (#x63) (#x22)
  :enable (first-of-tree->string-when-dquote))
(def-start-of-tree->string-when-prefixed "raw-string-literal"
  (#x72) (#x22 #x23)
  :use (:instance first-of-tree->string-when-raw-string-content
                  (tree (car (cadr (abnf::tree-nonleaf->branches tree))))))
(def-start-of-tree->string-when-prefixed "raw-byte-string-literal"
  (#x62 #x72) (#x22 #x23)
  :use (:instance first-of-tree->string-when-raw-byte-string-content
                  (tree (car (cadr (abnf::tree-nonleaf->branches tree))))))
(def-start-of-tree->string-when-prefixed "raw-c-string-literal"
  (#x63 #x72) (#x22 #x23)
  :use (:instance first-of-tree->string-when-raw-c-string-content
                  (tree (car (cadr (abnf::tree-nonleaf->branches tree))))))

; A raw string literal that starts with r# goes on with a double quote
; or another "#": so the raw identifier is not tried in vain only.

(defrulel second-of-tree->string-when-raw-string-content
  (implies (cst-matchp tree "raw-string-content")
           (and (consp (cdr (abnf::tree->string tree)))
                (implies (equal (car (abnf::tree->string tree)) #x23)
                         (member-equal (cadr (abnf::tree->string tree))
                                       '(#x22 #x23)))))
  :rule-classes nil
  :enable (tree-matching
           first-of-tree->string-when-dquote)
  :use (:instance first-of-tree->string-when-raw-string-content
                  (tree (car (cadr (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrule third-of-tree->string-when-raw-string-literal
  (implies (cst-matchp tree "raw-string-literal")
           (and (consp (cddr (abnf::tree->string tree)))
                (implies (equal (cadr (abnf::tree->string tree)) #x23)
                         (member-equal (caddr (abnf::tree->string tree))
                                       '(#x22 #x23)))))
  :rule-classes nil
  :enable (tree-matching
           first-of-tree->string-when-raw-string-content)
  :use (:instance second-of-tree->string-when-raw-string-content
                  (tree (car (cadr (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The theorem for each of the six kinds.
; The keyword arguments are the side condition
; that the theorem for the function of the kind needs, if any,
; and more lemma instances.

(local
 (defmacro def-lex-token-when-prefixed-literal (rule fn &key hyp use)
   `(defruledl ,(acl2::packn-pos (list 'lex-token-when-
                                       (acl2::string-upcase rule))
                                 'lex-token)
      (implies (and (cst-matchp tree ,rule)
                    (cst-identifier-chars-okp ver tree)
                    ,@(and hyp (list hyp))
                    (nat-listp rest)
                    (not (reserrp
                          (mv-nth 0 (lex-token
                                     ver (append (abnf::tree->string tree)
                                             rest))))))
               (<= (len (mv-nth 1 (lex-token
                                   ver (append (abnf::tree->string tree)
                                           rest))))
                   (len rest)))
      :rule-classes :linear
      :enable (lex-token
               abnf::parse-next
               ,(acl2::packn-pos (list fn '-when-tree-match) 'lex-token)
               nat-listp-of-tree->string-when-cst-matchp$)
      :use (,(acl2::packn-pos (list 'start-of-tree->string-when-
                                    (acl2::string-upcase rule))
                              'lex-token)
            (:instance lex-token-identifier-or-keyword-when-reserved-prefix
                       (input (append (abnf::tree->string tree) rest)))
            (:instance lex-identifier-or-keyword-when-letter
                       (input (append (abnf::tree->string tree) rest)))
            ,@use)
      :disable (acl2::prefixp-of-cons-right
                acl2::prefixp-of-append-arg2
                acl2::len-of-cdr))))

(local
 (progn
   (def-lex-token-when-prefixed-literal "byte-literal"
     lex-byte-literal)
   (def-lex-token-when-prefixed-literal "byte-string-literal"
     lex-byte-string-literal
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree))))
   (def-lex-token-when-prefixed-literal "c-string-literal"
     lex-c-string-literal
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree))))
   (def-lex-token-when-prefixed-literal "raw-byte-string-literal"
     lex-raw-byte-string-literal
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree)))))
   (def-lex-token-when-prefixed-literal "raw-c-string-literal"
     lex-raw-c-string-literal
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree)))))
   (def-lex-token-when-prefixed-literal "raw-string-literal"
     lex-raw-string-literal
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (third-of-tree->string-when-raw-string-literal
           (:instance lex-raw-identifier-when-third-is-quote-or-pound
                      (input (append (abnf::tree->string tree) rest)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Raw identifiers.

; On r#, the function tries a raw string literal first,
; which fails when the character of an identifier follows;
; then it lexes a raw identifier.

(defruled lex-raw-string-literal-when-raw-identifier-ahead
  (implies (and (nat-listp input)
                (consp input)
                (equal (car input) #x72)
                (consp (cdr input))
                (equal (cadr input) #x23)
                (not (member-equal (caddr input) '(#x22 #x23))))
           (reserrp (mv-nth 0 (lex-raw-string-literal ver input))))
  :enable (lex-raw-string-literal
           parse-schars-is-prefix-match
           lex-dquote-when-not-dquote
           parse-ichars-when-caseless-chars
           nthcdr
           prefixp
           nfix)
  :expand ((count-leading-hashes (cdr input))
           (count-leading-hashes (cddr input))
           (lex-raw-string-content 1 1 (cdr input))
           (lex-raw-string-content 0 1 (cddr input))))

(defrule start-of-tree->string-when-raw-identifier
  (implies (cst-matchp tree "raw-identifier")
           (and (consp (abnf::tree->string tree))
                (consp (cdr (abnf::tree->string tree)))
                (consp (cddr (abnf::tree->string tree)))
                (equal (car (abnf::tree->string tree)) #x72)
                (equal (cadr (abnf::tree->string tree)) #x23)
                (not (member-equal (caddr (abnf::tree->string tree))
                                   '(#x22 #x23)))))
  :rule-classes nil
  :enable (tree-matching
           identifier-like-codes-p-when-identifier-or-keyword
           first-of-tree->string-when-identifier-or-keyword)
  :use (:instance start-of-identifier-like-codes
                  (i (abnf::tree->string
                      (car (cadr (abnf::tree-nonleaf->branches tree))))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-token-when-raw-identifier
  (implies (and (cst-matchp tree "raw-identifier")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           abnf::parse-next
           lex-raw-identifier-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$)
  :use (start-of-tree->string-when-raw-identifier
        (:instance lex-raw-string-literal-when-raw-identifier-ahead
                   (input (append (abnf::tree->string tree) rest))))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers and keywords.

; An identifier starts with a letter, an underscore,
; or a non-ASCII character.
; If it is the prefix of a literal (b, br, c, cr, r)
; and a quote or a "#" follows it in the input,
; the function tries that literal first,
; which is longer than the prefix if the function for it does not fail:
; a literal with a prefix of two letters has at least two characters.
; After r#, the function also tries a raw identifier,
; which is longer than r.
; Otherwise the function lexes an identifier, as much of one as it can.

(local
 (defmacro def-len-of-raw-literal-bound (fn)
   `(defruledl ,(acl2::packn-pos (list 'len-of- fn '-bound) fn)
      (implies (and (nat-listp input)
                    (not (reserrp (mv-nth 0 (,fn ver input)))))
               (<= (+ 2 (len (mv-nth 1 (,fn ver input))))
                   (len input)))
      :rule-classes :linear
      :enable (,fn
               parse-schars-is-prefix-match
               nthcdr
               prefixp
               len)
      :disable acl2::len-of-cdr)))

(local
 (progn
   (def-len-of-raw-literal-bound lex-raw-byte-string-literal)
   (def-len-of-raw-literal-bound lex-raw-c-string-literal)))

(defrulel first-of-tree->string-when-ascii-letter-is-letter
  (implies (cst-matchp tree "ascii-letter")
           (let ((c (car (abnf::tree->string tree))))
             (or (and (<= #x41 c) (<= c #x5a))
                 (and (<= #x61 c) (<= c #x7a)))))
  :rule-classes nil
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrule first-of-tree->string-when-identifier-start-is-start
  (implies (cst-matchp tree "identifier-start")
           (let ((c (car (abnf::tree->string tree))))
             (and (natp c)
                  (or (and (<= #x41 c) (<= c #x5a))
                      (and (<= #x61 c) (<= c #x7a))
                      (<= #x80 c)))))
  :rule-classes nil
  :enable (tree-matching
           first-of-tree->string-when-ascii-letter
           first-of-tree->string-when-non-ascii-identifier-start)
  :use (:instance first-of-tree->string-when-ascii-letter-is-letter
                  (tree (car (car (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrule first-of-tree->string-when-identifier-or-keyword-is-start
  (implies (cst-matchp tree "identifier-or-keyword")
           (let ((c (car (abnf::tree->string tree))))
             (and (natp c)
                  (or (and (<= #x41 c) (<= c #x5a))
                      (and (<= #x61 c) (<= c #x7a))
                      (equal c #x5f)
                      (<= #x80 c)))))
  :rule-classes nil
  :enable (tree-matching
           first-of-tree->string-when-identifier-start)
  :use (:instance first-of-tree->string-when-identifier-start-is-start
                  (tree (car (car (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-token-when-identifier-or-keyword
  (implies (and (cst-matchp tree "identifier-or-keyword")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-token
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-token
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token
           lex-token-identifier-or-keyword
           abnf::parse-next
           nfix
           lex-identifier-or-keyword-when-tree-match
           identifier-like-codes-p-when-identifier-or-keyword
           first-of-tree->string-when-identifier-or-keyword
           len-of-lex-raw-byte-string-literal-bound
           len-of-lex-raw-c-string-literal-bound
           nat-listp-of-tree->string-when-cst-matchp$)
  :use (first-of-tree->string-when-identifier-or-keyword-is-start
        (:instance start-of-identifier-like-codes
                   (i (abnf::tree->string tree)))
        (:instance lex-identifier-or-keyword-when-tree-match (rest nil)))
  :expand ((len (abnf::tree->string tree))
           (len (cdr (abnf::tree->string tree)))
           (len (cddr (abnf::tree->string tree))))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::prefixp-when-equal-lengths
            acl2::len-of-cdr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens: the function that lexes a lexeme.

; The lexer looks for whitespace, then for a comment
; if the input starts with // or /*, and then for a token.
; So on an input that starts with no whitespace character,
; and not with // or /*, it leaves what the function for tokens leaves.

(local
 (defund whitespace-code-p (code)
   (and (member-equal code '(#x9 #xa #xb #xc #xd #x20 #x85
                             #x200e #x200f #x2028 #x2029))
        t)))

(defruledl lex-lexeme-when-token-ahead
  (implies (and (nat-listp input)
                (consp input)
                (not (whitespace-code-p (car input)))
                (not (prefixp '(#x2f #x2f) input))
                (not (prefixp '(#x2f #x2a) input))
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (and (not (reserrp (mv-nth 0 (lex-token ver input))))
                (equal (mv-nth 1 (lex-lexeme ver input))
                       (mv-nth 1 (lex-token ver input)))))
  :enable (lex-lexeme
           lex-whitespace
           lex-whitespace-char
           whitespace-code-p
           abnf::parse-next
           abnf::not-reserrp-when-treep
           nfix)
  :disable prefix-splitters)

; The string of a tree for a token of any kind
; starts with no whitespace character;
; and only punctuation starts with a "/".
; So there is a theorem for each kind of token,
; like the ones above for whitespace and for comments:
; on the string of a tree of that kind,
; followed by any remaining input,
; the lexer, if it does not fail, leaves at most the remaining input.
; The keyword arguments are the side condition
; that the theorem for the kind needs, if any,
; and what gives the first character of the string.

(local
 (defmacro def-lex-lexeme-when-token-kind (rule &key hyp use enable)
   (b* ((call '(lex-lexeme ver (append (abnf::tree->string tree) rest))))
     `(defruledl ,(acl2::packn-pos (list 'lex-lexeme-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (implies (and (cst-matchp tree ,rule)
                      (cst-identifier-chars-okp ver tree)
                      ,@(and hyp (list hyp))
                      (nat-listp rest)
                      (not (reserrp (mv-nth 0 ,call))))
                 (<= (len (mv-nth 1 ,call))
                     (len rest)))
        :rule-classes :linear
        :enable (,(acl2::packn-pos (list 'lex-token-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
                 whitespace-code-p
                 nat-listp-of-tree->string-when-cst-matchp$
                 ,@enable)
        :use ((:instance lex-lexeme-when-token-ahead
                         (input (append (abnf::tree->string tree) rest)))
              ,@use)
        :disable (acl2::prefixp-of-cons-right
                  acl2::prefixp-of-append-arg2
                  acl2::len-of-cdr)))))

(defrule first-of-tree->string-when-delimiter
  (implies (cst-matchp tree "delimiter")
           (and (consp (abnf::tree->string tree))
                (member-equal (car (abnf::tree->string tree))
                              '(#x28 #x29 #x5b #x5d #x7b #x7d))))
  :rule-classes nil
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(local
 (progn
   (def-lex-lexeme-when-token-kind "string-literal"
     :hyp (string-continues-maximal-p
           (cadr (abnf::tree-nonleaf->branches tree)))
     :enable (first-of-tree->string-when-string-literal))
   (def-lex-lexeme-when-token-kind "float-literal"
     :hyp (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                   (number-period-follower-okp ver rest))
     :enable (first-of-tree->string-when-float-literal))
   (def-lex-lexeme-when-token-kind "integer-literal"
     :enable (first-of-tree->string-when-integer-literal))
   (def-lex-lexeme-when-token-kind "lifetime-token"
     :enable (start-of-tree->string-when-lifetime-token))
   (def-lex-lexeme-when-token-kind "char-literal"
     :use (start-of-tree->string-when-char-literal))
   (def-lex-lexeme-when-token-kind "byte-literal"
     :use (start-of-tree->string-when-byte-literal))
   (def-lex-lexeme-when-token-kind "byte-string-literal"
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree)))
     :use (start-of-tree->string-when-byte-string-literal))
   (def-lex-lexeme-when-token-kind "c-string-literal"
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree)))
     :use (start-of-tree->string-when-c-string-literal))
   (def-lex-lexeme-when-token-kind "raw-string-literal"
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (start-of-tree->string-when-raw-string-literal))
   (def-lex-lexeme-when-token-kind "raw-byte-string-literal"
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (start-of-tree->string-when-raw-byte-string-literal))
   (def-lex-lexeme-when-token-kind "raw-c-string-literal"
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (start-of-tree->string-when-raw-c-string-literal))
   (def-lex-lexeme-when-token-kind "raw-identifier"
     :use (start-of-tree->string-when-raw-identifier))
   (def-lex-lexeme-when-token-kind "delimiter"
     :use (first-of-tree->string-when-delimiter))))

; Punctuation.
; If the input starts with // or /*,
; the tree is the punctuation "/", of one character,
; and the lexer lexes a comment, which is longer.

(defrule second-of-tree->string-when-punctuation-and-slash
  (implies (and (cst-matchp tree "punctuation")
                (equal (car (abnf::tree->string tree)) #x2f)
                (consp (cdr (abnf::tree->string tree))))
           (equal (cadr (abnf::tree->string tree)) #x3d))
  :rule-classes nil
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-lexeme-when-punctuation
  (implies (and (cst-matchp tree "punctuation")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-token-when-punctuation
           whitespace-code-p
           punctuation-start-code-p
           nat-listp-of-tree->string-when-cst-matchp$)
  :use ((:instance lex-lexeme-when-token-ahead
                   (input (append (abnf::tree->string tree) rest)))
        punctuation-start-code-p-of-first-when-punctuation
        second-of-tree->string-when-punctuation-and-slash
        (:instance len-of-lex-lexeme-<
                   (input (append (abnf::tree->string tree) rest))))
  :expand ((len (abnf::tree->string tree))
           (len (cdr (abnf::tree->string tree))))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr
            len-of-lex-lexeme-<))

; Identifiers and keywords.
; A non-ASCII character that starts an identifier
; has the property XID_Start [SC4],
; which no character with the property Pattern_White_Space has:
; so it is not one of the non-ASCII whitespace characters.

(defruledl not-identifier-start-code-p-when-whitespace-code-p
  (implies (whitespace-code-p code)
           (not (identifier-start-code-p ver code)))
  :enable (whitespace-code-p
           identifier-start-code-p
           unicode::not-xid-start-p-when-pattern-white-space-p
           unicode::pattern-white-space-p-alt-def))

(defrulel identifier-start-code-p-of-first-when-non-ascii-identifier-start
  (implies (and (cst-matchp tree "non-ascii-identifier-start")
                (cst-identifier-chars-okp ver tree))
           (identifier-start-code-p ver (car (abnf::tree->string tree))))
  :rule-classes nil
  :enable (tree-matching identifier-char-cst-okp)
  :use (:instance identifier-char-cst-okp-when-cst-identifier-chars-okp)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defrulel first-of-tree->string-when-identifier-start-not-whitespace
  (implies (and (cst-matchp tree "identifier-start")
                (cst-identifier-chars-okp ver tree))
           (not (whitespace-code-p (car (abnf::tree->string tree)))))
  :rule-classes nil
  :enable (tree-matching
           identifier-chars-of-subtrees
           not-identifier-start-code-p-when-whitespace-code-p
           first-of-tree->string-when-ascii-letter
           first-of-tree->string-when-non-ascii-identifier-start)
  :use ((:instance
         first-of-tree->string-when-ascii-letter-is-letter
         (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance
         identifier-start-code-p-of-first-when-non-ascii-identifier-start
         (tree (car (car (abnf::tree-nonleaf->branches tree))))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (x) (whitespace-code-p x))))

(defrulel first-of-tree->string-when-identifier-or-keyword-not-whitespace
  (implies (and (cst-matchp tree "identifier-or-keyword")
                (cst-identifier-chars-okp ver tree))
           (not (whitespace-code-p (car (abnf::tree->string tree)))))
  :rule-classes nil
  :enable (tree-matching
           identifier-chars-of-subtrees
           first-of-tree->string-when-identifier-start
           (:e whitespace-code-p))
  :use (:instance first-of-tree->string-when-identifier-start-not-whitespace
                  (tree (car (car (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(local
 (def-lex-lexeme-when-token-kind "identifier-or-keyword"
   :use (first-of-tree->string-when-identifier-or-keyword-not-whitespace
         first-of-tree->string-when-identifier-or-keyword-is-start)))

; A tree for a token is a tree for one of the fifteen kinds.
; The side conditions are stated on that subtree,
; as the theorems for the kinds need them.

(defruledl lex-lexeme-when-token
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree))))
       (items2 (cadr (abnf::tree-nonleaf->branches sub)))
       (items3 (caddr (abnf::tree-nonleaf->branches sub))))
    (implies (and (cst-matchp tree "token")
                  (cst-identifier-chars-okp ver tree)
                  (implies (cst-matchp sub "string-literal")
                           (string-continues-maximal-p items2))
                  (implies (or (cst-matchp sub "byte-string-literal")
                               (cst-matchp sub "c-string-literal"))
                           (string-continues-maximal-p items3))
                  (implies (or (cst-matchp sub "raw-string-literal")
                               (cst-matchp sub "raw-byte-string-literal")
                               (cst-matchp sub "raw-c-string-literal"))
                           (raw-content-string-p
                            (abnf::tree-list->string items2)))
                  (implies (and (cst-matchp sub "float-literal")
                                (equal (car (last (abnf::tree->string sub)))
                                       #x2e))
                           (number-period-follower-okp ver rest))
                  (nat-listp rest)
                  (not (reserrp
                        (mv-nth 0 (lex-lexeme
                                   ver (append (abnf::tree->string tree)
                                           rest))))))
             (<= (len (mv-nth 1 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest))))
                 (len rest))))
  :rule-classes :linear
  :enable (tree-matching
           identifier-chars-of-subtrees
           lex-lexeme-when-identifier-or-keyword
           lex-lexeme-when-raw-identifier
           lex-lexeme-when-lifetime-token
           lex-lexeme-when-char-literal
           lex-lexeme-when-byte-literal
           lex-lexeme-when-string-literal
           lex-lexeme-when-byte-string-literal
           lex-lexeme-when-c-string-literal
           lex-lexeme-when-raw-string-literal
           lex-lexeme-when-raw-byte-string-literal
           lex-lexeme-when-raw-c-string-literal
           lex-lexeme-when-integer-literal
           lex-lexeme-when-float-literal
           lex-lexeme-when-punctuation
           lex-lexeme-when-delimiter)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Valid lexeme CSTs.

; The specification states the side conditions [SC10], [SC13], and [SC14]
; on a lexeme CST, by looking for the kinds of tokens that they are about.
; These theorems give, for a tree for a lexeme that holds such a token,
; the condition on the subtree for that token,
; in the form in which the theorems above need it.

(local
 (deftheory check-tree-utilities-3-4-5
   '(abnf::check-tree-nonleaf-3
     abnf::check-tree-nonleaf-4
     abnf::check-tree-nonleaf-5
     abnf::check-tree-list-list-3
     abnf::check-tree-list-list-4
     abnf::check-tree-list-list-5
     abnf::not-reserrp-when-tree-list-tuple3p
     abnf::not-reserrp-when-tree-list-tuple4p
     abnf::not-reserrp-when-tree-list-tuple5p)))

(local
 (defmacro def-side-condition-of-token-in-lexeme (name pred rule concl
                                                       &key enable)
   `(defruledl ,name
      (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
           (sub (car (car (abnf::tree-nonleaf->branches tok)))))
        (implies (and ,pred
                      (cst-matchp tree "lexeme")
                      (cst-matchp tok "token")
                      (cst-matchp sub ,rule))
                 ,concl))
      :enable (check-tree-utilities
               check-tree-utilities-3-4-5
               tree-matching
               ,@enable)
      :expand ((:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (abnf::tree-terminatedp tree)
               (:free (element rules)
                (abnf::tree-match-element-p
                 (car (car (abnf::tree-nonleaf->branches tree)))
                 element rules))
               (abnf::tree-terminatedp
                (car (car (abnf::tree-nonleaf->branches tree))))
               (:free (element rules)
                (abnf::tree-match-element-p
                 (car (car (abnf::tree-nonleaf->branches
                            (car (car (abnf::tree-nonleaf->branches
                                       tree))))))
                 element rules))
               (abnf::tree-terminatedp
                (car (car (abnf::tree-nonleaf->branches
                           (car (car (abnf::tree-nonleaf->branches
                                      tree)))))))))))

(local
 (progn
   (def-side-condition-of-token-in-lexeme
     string-continues-maximal-p-when-lexeme-of-string-literal
     (lexeme-cst-string-continues-okp tree)
     "string-literal"
     (string-continues-maximal-p
      (cadr (abnf::tree-nonleaf->branches sub)))
     :enable (lexeme-cst-string-continues-okp))
   (def-side-condition-of-token-in-lexeme
     string-continues-maximal-p-when-lexeme-of-byte-string-literal
     (lexeme-cst-string-continues-okp tree)
     "byte-string-literal"
     (string-continues-maximal-p
      (caddr (abnf::tree-nonleaf->branches sub)))
     :enable (lexeme-cst-string-continues-okp))
   (def-side-condition-of-token-in-lexeme
     string-continues-maximal-p-when-lexeme-of-c-string-literal
     (lexeme-cst-string-continues-okp tree)
     "c-string-literal"
     (string-continues-maximal-p
      (caddr (abnf::tree-nonleaf->branches sub)))
     :enable (lexeme-cst-string-continues-okp))
   (def-side-condition-of-token-in-lexeme
     raw-content-string-p-when-lexeme-of-raw-string-literal
     (lexeme-cst-raw-termination-okp tree)
     "raw-string-literal"
     (raw-content-string-p
      (abnf::tree-list->string (cadr (abnf::tree-nonleaf->branches sub))))
     :enable (lexeme-cst-raw-termination-okp raw-content-branch-okp))
   (def-side-condition-of-token-in-lexeme
     raw-content-string-p-when-lexeme-of-raw-byte-string-literal
     (lexeme-cst-raw-termination-okp tree)
     "raw-byte-string-literal"
     (raw-content-string-p
      (abnf::tree-list->string (cadr (abnf::tree-nonleaf->branches sub))))
     :enable (lexeme-cst-raw-termination-okp raw-content-branch-okp))
   (def-side-condition-of-token-in-lexeme
     raw-content-string-p-when-lexeme-of-raw-c-string-literal
     (lexeme-cst-raw-termination-okp tree)
     "raw-c-string-literal"
     (raw-content-string-p
      (abnf::tree-list->string (cadr (abnf::tree-nonleaf->branches sub))))
     :enable (lexeme-cst-raw-termination-okp raw-content-branch-okp))))

(defruledl number-period-follower-okp-when-lexeme-of-float-literal
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
       (sub (car (car (abnf::tree-nonleaf->branches tok)))))
    (implies (and (lexeme-cst-float-period-okp ver tree rest)
                  (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (cst-matchp sub "float-literal")
                  (equal (car (last (abnf::tree->string sub))) #x2e))
             (number-period-follower-okp ver rest)))
  :enable (lexeme-cst-float-period-okp
           float-period-lexeme-cst-p
           check-tree-utilities
           tree-matching)
  :expand ((abnf::tree->string tree)
           (abnf::tree->string (car (car (abnf::tree-nonleaf->branches tree))))
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches tree)))
             element rules))
           (abnf::tree-terminatedp
            (car (car (abnf::tree-nonleaf->branches tree))))
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches
                        (car (car (abnf::tree-nonleaf->branches tree))))))
             element rules))
           (abnf::tree-terminatedp
            (car (car (abnf::tree-nonleaf->branches
                       (car (car (abnf::tree-nonleaf->branches tree)))))))))

; The case of a lexeme that holds a token,
; from the theorem for tokens and the seven theorems just above.

(defruledl lex-lexeme-when-lexeme-of-token
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (and (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (cst-identifier-chars-okp ver tok)
                  (lexeme-cst-raw-termination-okp tree)
                  (lexeme-cst-string-continues-okp tree)
                  (lexeme-cst-float-period-okp ver tree rest)
                  (nat-listp rest)
                  (not (reserrp
                        (mv-nth 0 (lex-lexeme
                                   ver (append (abnf::tree->string tok) rest))))))
             (<= (len (mv-nth 1 (lex-lexeme
                                 ver (append (abnf::tree->string tok) rest))))
                 (len rest))))
  :rule-classes :linear
  :use ((:instance lex-lexeme-when-token
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        string-continues-maximal-p-when-lexeme-of-string-literal
        string-continues-maximal-p-when-lexeme-of-byte-string-literal
        string-continues-maximal-p-when-lexeme-of-c-string-literal
        raw-content-string-p-when-lexeme-of-raw-string-literal
        raw-content-string-p-when-lexeme-of-raw-byte-string-literal
        raw-content-string-p-when-lexeme-of-raw-c-string-literal
        number-period-follower-okp-when-lexeme-of-float-literal))

; The property of the lexer from which maximal munch follows:
; on the string of a valid lexeme CST followed by any remaining input,
; which satisfies [SC14] with the CST,
; the lexer, if it does not fail, leaves at most the remaining input.
; The lexeme is whitespace, a comment, or a token.

(defruled lex-lexeme-when-lexeme-cst-okp
  :short "On the string of a valid lexeme CST followed by more input,
          the lexer, if it does not fail, leaves at most that input."
  :long
  (xdoc::topstring
   (xdoc::p
    "The input that follows satisfies [SC14] with the CST
     (see @(tsee lexeme-cst-float-period-okp)).
     Maximal munch follows from this property:
     see @(tsee lexeme-cst-maximal-p-of-lex-lexeme)."))
  (implies (and (lexeme-cst-okp ver tree)
                (lexeme-cst-float-period-okp ver tree rest)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest))))))
           (<= (len (mv-nth 1 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest))))
               (len rest)))
  :rule-classes :linear
  :enable (lexeme-cst-okp
           lexeme-cst-p
           tree-matching
           identifier-chars-of-subtrees
           lex-lexeme-when-whitespace
           lex-lexeme-when-comment)
  :use (lex-lexeme-when-lexeme-of-token)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Maximal munch.

; A candidate against the lexeme that the lexer returns
; is a valid lexeme CST whose string starts with the string of the lexeme,
; and which, with the input after it, makes up the same input.
; By the theorem above, on that input the lexer leaves
; at most the input after the candidate:
; so the string of the lexeme is at least as long as the candidate's,
; of which it is a prefix, and the two strings are equal.

(defrulel equal-when-prefixp-and-len
  (implies (and (prefixp x y)
                (<= (len y) (len x))
                (true-listp x)
                (true-listp y))
           (equal y x))
  :rule-classes nil
  :induct (prefixp x y)
  :enable (prefixp len)
  :disable acl2::len-of-cdr)

(defrule lexeme-cst-maximal-p-of-lex-lexeme
  :short "The lexeme that the lexer returns is maximal [SC1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "No valid lexeme CST covers the string of the lexeme
     and more of the input after it
     (see @(tsee lexeme-cst-maximal-p)).
     This follows from @(tsee lex-lexeme-when-lexeme-cst-okp):
     on the string of any valid lexeme CST
     followed by any remaining input,
     the lexer, if it does not fail, leaves at most the remaining input."))
  (b* (((mv tree rest-input) (lex-lexeme ver input)))
    (implies (not (reserrp tree))
             (lexeme-cst-maximal-p ver tree rest-input)))
  :enable (lexeme-cst-maximal-p
           nat-listp-of-tree->string-when-cst-matchp$)
  :use ((:instance lex-lexeme-when-lexeme-cst-okp
                   (tree (mv-nth 0 (lexeme-cst-maximal-p-witness
                                    ver (mv-nth 0 (lex-lexeme ver input))
                                    (mv-nth 1 (lex-lexeme ver input)))))
                   (rest (mv-nth 1 (lexeme-cst-maximal-p-witness
                                    ver (mv-nth 0 (lex-lexeme ver input))
                                    (mv-nth 1 (lex-lexeme ver input))))))
        (:instance equal-when-prefixp-and-len
                   (x (abnf::tree->string (mv-nth 0 (lex-lexeme ver input))))
                   (y (abnf::tree->string
                       (mv-nth 0 (lexeme-cst-maximal-p-witness
                                  ver (mv-nth 0 (lex-lexeme ver input))
                                  (mv-nth 1 (lex-lexeme ver input)))))))
        input-decomposition-of-lex-lexeme
        (:instance acl2::len-of-append
                   (x (abnf::tree->string (mv-nth 0 (lex-lexeme ver input))))
                   (y (mv-nth 1 (lex-lexeme ver input))))
        (:instance acl2::len-of-append
                   (x (abnf::tree->string
                       (mv-nth 0 (lexeme-cst-maximal-p-witness
                                  ver (mv-nth 0 (lex-lexeme ver input))
                                  (mv-nth 1 (lex-lexeme ver input))))))
                   (y (mv-nth 1 (lexeme-cst-maximal-p-witness
                                 ver (mv-nth 0 (lex-lexeme ver input))
                                 (mv-nth 1 (lex-lexeme ver input)))))))
  :disable (input-decomposition-of-lex-lexeme
            acl2::len-of-append))

; Each lexeme of the list that the lexer returns
; is maximal against the input that the lexer goes on from.

(defruledl lexeme-cst-list-maximal-p-of-lex-*-lexeme
  (b* (((mv trees &) (lex-*-lexeme ver input)))
    (lexeme-cst-list-maximal-p ver trees input))
  :induct (lex-*-lexeme ver input)
  :enable (lex-*-lexeme
           lexeme-cst-list-maximal-p
           lexeme-cst-maximal-p-of-lex-lexeme
           abnf::treep-when-result-not-error))

(defrule lexing-okp-of-lexemize-rust
  :short "The lexemes that the lexer returns satisfy the specification."
  :long
  (xdoc::topstring
   (xdoc::p
    "When @(tsee lexemize-rust) succeeds,
     its result satisfies @(tsee lexing-okp):
     the lexemes are valid lexeme CSTs,
     each one is maximal [SC1],
     they satisfy the other side conditions of the lexical grammar,
     and they cover the input exactly.
     This is @(tsee lexing-okp-of-lexemize-rust-when-maximal)
     without its hypothesis,
     which @(tsee lexeme-cst-maximal-p-of-lex-lexeme) discharges.")
   (xdoc::p
    "The specification allows at most one way
     to split an input into lexemes (see @(see lexing-uniqueness)).
     So the result of the lexer, when it succeeds,
     has the lexeme strings of every lexing of the input
     that satisfies the specification.
     That the lexer succeeds on every input
     that has a lexing satisfying the specification
     is proved in @(see lexer-completeness)."))
  (b* ((trees (lexemize-rust ver input)))
    (implies (not (reserrp trees))
             (lexing-okp ver trees input)))
  :enable (lexemize-rust
           lexeme-cst-list-maximal-p-of-lex-*-lexeme)
  :use lexing-okp-of-lexemize-rust-when-maximal
  :disable lexing-okp-of-lexemize-rust-when-maximal)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tree that the lexer returns.

; The theorems above say how much input the lexer takes
; on the string of a valid lexeme CST followed by any remaining input:
; at least that string.
; The theorems below say which tree the lexer returns
; when it takes exactly that string: the CST.
; They follow the theorems above case by case,
; and rest on the theorems about trees in the tree-completeness book
; for the functions that lex each kind.
; Where the lexer may choose a lexeme of another kind than the CST,
; that lexeme is longer than the string of the CST,
; so the lexer does not take exactly that string.

; Whitespace.

(defruledl lex-lexeme-tree-when-whitespace
  (implies (and (cst-matchp tree "whitespace")
                (<= (len rest)
                    (len (mv-nth 1 (lex-lexeme
                                    ver (append (abnf::tree->string tree)
                                            rest))))))
           (equal (mv-nth 0 (lex-lexeme
                             ver (append (abnf::tree->string tree) rest)))
                  (abnf::tree-nonleaf (abnf::rulename "lexeme")
                                      (list (list (abnf::tree-fix tree))))))
  :enable (lex-lexeme
           lex-whitespace-when-tree-match
           lex-whitespace-tree-when-tree-match
           abnf::not-reserrp-when-treep))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens: the function that lexes a token.

; For each kind of token, on the string of a tree of that kind
; followed by any remaining input,
; the function, if it takes exactly that string,
; returns the tree, as a token.
; The keyword arguments are a side condition on the tree, and the hints.

(local
 (defmacro def-lex-token-tree-when-kind (rule &key
                                              hyp enable use expand cases
                                              (disable '(prefix-splitters)))
   (b* ((call '(lex-token ver (append (abnf::tree->string tree) rest))))
     `(defruledl ,(acl2::packn-pos (list 'lex-token-tree-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (implies (and (cst-matchp tree ,rule)
                      (cst-identifier-chars-okp ver tree)
                      ,@(and hyp (list hyp))
                      (nat-listp rest)
                      (not (reserrp (mv-nth 0 ,call)))
                      (<= (len rest)
                          (len (mv-nth 1 ,call))))
                 (equal (mv-nth 0 ,call)
                        (abnf::tree-nonleaf
                         (abnf::rulename "token")
                         (list (list (abnf::tree-fix tree))))))
        :enable (lex-token
                 abnf::parse-next
                 abnf::not-reserrp-when-treep
                 nat-listp-of-tree->string-when-cst-matchp$
                 ,@enable)
        :use ,use
        ,@(and cases `(:cases ,cases))
        :expand ,expand
        :disable ,disable))))

(local
 (def-lex-token-tree-when-kind "string-literal"
   :hyp (string-continues-maximal-p
         (cadr (abnf::tree-nonleaf->branches tree)))
   :enable (lex-string-literal-when-tree-match
            lex-string-literal-tree-when-tree-match
            first-of-tree->string-when-string-literal)))

(local
 (def-lex-token-tree-when-kind "float-literal"
   :hyp (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                 (number-period-follower-okp ver rest))
   :enable (nfix
            lex-float-literal-when-tree-match
            lex-float-literal-tree-when-tree-match
            float-literal-ahead-p-when-float-literal
            first-of-tree->string-when-float-literal
            prefixp-of-cons-and-append-when-first-differs)))

(local
 (def-lex-token-tree-when-kind "raw-identifier"
   :enable (lex-raw-identifier-when-tree-match
            lex-raw-identifier-tree-when-tree-match)
   :use (start-of-tree->string-when-raw-identifier
         (:instance lex-raw-string-literal-when-raw-identifier-ahead
                    (input (append (abnf::tree->string tree) rest))))
   :disable (acl2::prefixp-of-cons-right
             acl2::prefixp-of-append-arg2
             acl2::len-of-cdr)))

(local
 (def-lex-token-tree-when-kind "lifetime-token"
   :enable (lex-lifetime-token-when-tree-match
            lex-lifetime-token-tree-when-tree-match
            start-of-tree->string-when-lifetime-token)
   :use ((:instance lex-char-literal-when-ok
                    (input (append (abnf::tree->string tree) rest))))
   :expand ((len (abnf::tree->string tree))
            (len (cdr (abnf::tree->string tree)))
            (len (cddr (abnf::tree->string tree))))))

(local
 (def-lex-token-tree-when-kind "char-literal"
   :enable (lex-char-literal-when-tree-match
            lex-char-literal-tree-when-tree-match)
   :use (start-of-tree->string-when-char-literal
         (:instance lex-lifetime-token-when-second-is-backslash
                    (input (append (abnf::tree->string tree) rest)))
         (:instance lex-lifetime-token-when-third-is-quote
                    (input (append (abnf::tree->string tree) rest))))))

(local
 (defmacro def-lex-token-tree-when-prefixed-literal (rule fn &key hyp use)
   `(def-lex-token-tree-when-kind ,rule
      :hyp ,hyp
      :enable (,(acl2::packn-pos (list fn '-when-tree-match) 'lex-token)
               ,(acl2::packn-pos (list fn '-tree-when-tree-match) 'lex-token))
      :use (,(acl2::packn-pos (list 'start-of-tree->string-when-
                                    (acl2::string-upcase rule))
                              'lex-token)
            (:instance lex-token-identifier-or-keyword-when-reserved-prefix
                       (input (append (abnf::tree->string tree) rest)))
            (:instance lex-identifier-or-keyword-when-letter
                       (input (append (abnf::tree->string tree) rest)))
            ,@use)
      :disable (acl2::prefixp-of-cons-right
                acl2::prefixp-of-append-arg2
                acl2::len-of-cdr))))

(local
 (progn
   (def-lex-token-tree-when-prefixed-literal "byte-literal"
     lex-byte-literal)
   (def-lex-token-tree-when-prefixed-literal "byte-string-literal"
     lex-byte-string-literal
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree))))
   (def-lex-token-tree-when-prefixed-literal "c-string-literal"
     lex-c-string-literal
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree))))
   (def-lex-token-tree-when-prefixed-literal "raw-byte-string-literal"
     lex-raw-byte-string-literal
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree)))))
   (def-lex-token-tree-when-prefixed-literal "raw-c-string-literal"
     lex-raw-c-string-literal
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree)))))
   (def-lex-token-tree-when-prefixed-literal "raw-string-literal"
     lex-raw-string-literal
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (third-of-tree->string-when-raw-string-literal
           (:instance lex-raw-identifier-when-third-is-quote-or-pound
                      (input (append (abnf::tree->string tree) rest)))))))

(defruledl lex-token-tree-when-delimiter
  (implies (and (cst-matchp tree "delimiter")
                (nat-listp rest))
           (equal (mv-nth 0 (lex-token ver (append (abnf::tree->string tree) rest)))
                  (abnf::tree-nonleaf (abnf::rulename "token")
                                      (list (list (abnf::tree-fix tree))))))
  :enable (tree-matching
           tree-building
           lex-token
           lex-delimiter
           abnf::parse-next)
  :disable (prefix-splitters
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; Punctuation: an identifier that starts with the underscore is longer.

(local
 (def-lex-token-tree-when-kind "punctuation"
   :enable (lex-token-identifier-or-keyword
            lex-punctuation-when-tree-match
            lex-punctuation-tree-when-tree-match
            punctuation-start-code-p
            prefixp-of-cons-and-append-when-first-differs)
   :use (punctuation-start-code-p-of-first-when-punctuation
         len-of-tree->string-when-punctuation-and-underscore
         (:instance len-of-lex-identifier-or-keyword-when-underscore
                    (input (append (abnf::tree->string tree) rest))))))

; Integer literals: a float literal is longer.

(defruledl len-of-lex-float-literal-bound-<
  (implies (not (reserrp (mv-nth 0 (lex-float-literal ver input))))
           (< (len (mv-nth 1 (lex-float-literal ver input)))
              (len (mv-nth 1 (lex-dec-literal input)))))
  :rule-classes :linear
  :enable (lex-float-literal
           len-of-rest-of-parse-ichars-when-caseless-chars))

(defruledl len-of-lex-float-literal-of-dec-literal-and-suffix-no-e-<
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp x "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (float-literal-ahead-p
                 ver (append (abnf::tree->string d)
                         (append (abnf::tree->string x) rest)))
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append (abnf::tree->string d)
                                         (append (abnf::tree->string x)
                                                 rest)))))))
           (< (len (mv-nth 1 (lex-float-literal
                              ver (append (abnf::tree->string d)
                                      (append (abnf::tree->string x)
                                              rest)))))
              (len rest)))
  :rule-classes :linear
  :cases ((consp (abnf::tree->string x)))
  :enable (float-literal-ahead-p
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           not-dec-digit/underscore-when-option-suffix-no-e
           not-exponent-letter-when-option-suffix-no-e
           exponent-letter-ahead-p-of-append-when-consp
           number-period-ahead-p-is-period-and-follower-okp
           identifier-continue-code-p-when-ascii
           nat-listp-of-tree->string-when-cst-matchp$)
  :expand ((identifier-continue-codes-p ver (abnf::tree->string x)))
  :use ((:instance len-of-lex-float-literal-bound-<
                   (input (append (abnf::tree->string d)
                                  (append (abnf::tree->string x) rest))))
        (:instance len-of-lex-*-dec-digit/underscore-<= (input rest))
        (:instance identifier-continue-codes-p-when-option-suffix-no-e
                   (tree x))))

(defruledl lex-float-literal-when-integer-literal-<
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (float-literal-ahead-p
                 ver (append (abnf::tree->string tree) rest))
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append (abnf::tree->string tree) rest))))))
           (< (len (mv-nth 1 (lex-float-literal
                              ver (append (abnf::tree->string tree) rest))))
              (len rest)))
  :rule-classes :linear
  :enable (tree-matching
           identifier-chars-of-subtrees
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           not-float-literal-ahead-p-of-bin-literal
           not-float-literal-ahead-p-of-oct-literal
           not-float-literal-ahead-p-of-hex-literal
           len-of-lex-float-literal-of-dec-literal-and-suffix-no-e-<)
  :disable (lex-float-literal
            abnf::tree->string
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The theorem for integer literals has the hypothesis from [SC7]
; of the theorem about trees for the function that lexes them
; (see lex-integer-literal-tree-when-tree-match).

(local
 (def-lex-token-tree-when-kind "integer-literal"
   :hyp (implies (cst-matchp
                  (car (car (abnf::tree-nonleaf->branches
                             (car (car (abnf::tree-nonleaf->branches
                                        tree))))))
                  "dec-literal")
                 (not (radix-prefix-p (abnf::tree->string tree))))
   :enable (nfix
            lex-integer-literal-when-tree-match
            lex-integer-literal-tree-when-tree-match
            lex-float-literal-when-integer-literal-<
            first-of-tree->string-when-integer-literal
            prefixp-of-cons-and-append-when-first-differs)))

; Identifiers and keywords: a literal with a prefix, and a raw identifier,
; are longer than the prefix.

(local
 (defmacro def-len-of-prefixed-token-bound (fn n)
   `(defruledl ,(acl2::packn-pos (list 'len-of- fn '-prefix-bound) fn)
      (implies (not (reserrp (mv-nth 0 (,fn ver input))))
               (<= (+ ,n (len (mv-nth 1 (,fn ver input))))
                   (len input)))
      :rule-classes :linear
      :enable (,fn
               len-of-rest-of-parse-schars))))

(local
 (progn
   (def-len-of-prefixed-token-bound lex-byte-literal 2)
   (def-len-of-prefixed-token-bound lex-byte-string-literal 2)
   (def-len-of-prefixed-token-bound lex-c-string-literal 2)
   (def-len-of-prefixed-token-bound lex-raw-string-literal 2)
   (def-len-of-prefixed-token-bound lex-raw-byte-string-literal 3)
   (def-len-of-prefixed-token-bound lex-raw-c-string-literal 3)
   (def-len-of-prefixed-token-bound lex-raw-identifier 3)))

(local
 (def-lex-token-tree-when-kind "identifier-or-keyword"
   :enable (lex-token-identifier-or-keyword
            nfix
            lex-identifier-or-keyword-when-tree-match
            lex-identifier-or-keyword-tree-when-tree-match
            identifier-like-codes-p-when-identifier-or-keyword
            first-of-tree->string-when-identifier-or-keyword
            len-of-lex-byte-literal-prefix-bound
            len-of-lex-byte-string-literal-prefix-bound
            len-of-lex-c-string-literal-prefix-bound
            len-of-lex-raw-string-literal-prefix-bound
            len-of-lex-raw-byte-string-literal-prefix-bound
            len-of-lex-raw-c-string-literal-prefix-bound
            len-of-lex-raw-identifier-prefix-bound)
   :use (first-of-tree->string-when-identifier-or-keyword-is-start
         (:instance start-of-identifier-like-codes
                    (i (abnf::tree->string tree)))
         (:instance lex-identifier-or-keyword-when-tree-match (rest nil))
         (:instance lex-identifier-or-keyword-tree-when-tree-match
                    (rest nil)))
   :expand ((len (abnf::tree->string tree))
            (len (cdr (abnf::tree->string tree)))
            (len (cddr (abnf::tree->string tree))))
   :disable (acl2::prefixp-of-cons-right
             acl2::prefixp-of-append-arg2
             acl2::prefixp-when-equal-lengths
             acl2::len-of-cdr)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens: the function that lexes a lexeme.

; On an input that starts as no whitespace and no comment does,
; the lexeme that the lexer returns
; holds the token that the function for tokens returns.

(defruledl lex-lexeme-tree-when-token-ahead
  (implies (and (nat-listp input)
                (consp input)
                (not (whitespace-code-p (car input)))
                (not (prefixp '(#x2f #x2f) input))
                (not (prefixp '(#x2f #x2a) input))
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (equal (mv-nth 0 (lex-lexeme ver input))
                  (abnf::tree-nonleaf
                   (abnf::rulename "lexeme")
                   (list (list (mv-nth 0 (lex-token ver input)))))))
  :enable (lex-lexeme
           lex-whitespace
           lex-whitespace-char
           whitespace-code-p
           abnf::parse-next
           abnf::not-reserrp-when-treep
           nfix)
  :disable prefix-splitters)

(local
 (defmacro def-lex-lexeme-tree-when-token-kind (rule &key hyp use enable)
   (b* ((call '(lex-lexeme ver (append (abnf::tree->string tree) rest))))
     `(defruledl ,(acl2::packn-pos (list 'lex-lexeme-tree-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (implies (and (cst-matchp tree ,rule)
                      (cst-identifier-chars-okp ver tree)
                      ,@(and hyp (list hyp))
                      (nat-listp rest)
                      (not (reserrp (mv-nth 0 ,call)))
                      (<= (len rest)
                          (len (mv-nth 1 ,call))))
                 (equal (mv-nth 0 ,call)
                        (abnf::tree-nonleaf
                         (abnf::rulename "lexeme")
                         (list (list (abnf::tree-nonleaf
                                      (abnf::rulename "token")
                                      (list (list (abnf::tree-fix
                                                   tree)))))))))
        :enable (,(acl2::packn-pos (list 'lex-token-tree-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
                 whitespace-code-p
                 nat-listp-of-tree->string-when-cst-matchp$
                 ,@enable)
        :use ((:instance lex-lexeme-when-token-ahead
                         (input (append (abnf::tree->string tree) rest)))
              (:instance lex-lexeme-tree-when-token-ahead
                         (input (append (abnf::tree->string tree) rest)))
              ,@use)
        :disable (acl2::prefixp-of-cons-right
                  acl2::prefixp-of-append-arg2
                  acl2::len-of-cdr)))))

(local
 (progn
   (def-lex-lexeme-tree-when-token-kind "string-literal"
     :hyp (string-continues-maximal-p
           (cadr (abnf::tree-nonleaf->branches tree)))
     :enable (first-of-tree->string-when-string-literal))
   (def-lex-lexeme-tree-when-token-kind "float-literal"
     :hyp (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                   (number-period-follower-okp ver rest))
     :enable (first-of-tree->string-when-float-literal))
   (def-lex-lexeme-tree-when-token-kind "integer-literal"
     :hyp (implies (cst-matchp
                    (car (car (abnf::tree-nonleaf->branches
                               (car (car (abnf::tree-nonleaf->branches
                                          tree))))))
                    "dec-literal")
                   (not (radix-prefix-p (abnf::tree->string tree))))
     :enable (first-of-tree->string-when-integer-literal))
   (def-lex-lexeme-tree-when-token-kind "lifetime-token"
     :enable (start-of-tree->string-when-lifetime-token))
   (def-lex-lexeme-tree-when-token-kind "char-literal"
     :use (start-of-tree->string-when-char-literal))
   (def-lex-lexeme-tree-when-token-kind "byte-literal"
     :use (start-of-tree->string-when-byte-literal))
   (def-lex-lexeme-tree-when-token-kind "byte-string-literal"
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree)))
     :use (start-of-tree->string-when-byte-string-literal))
   (def-lex-lexeme-tree-when-token-kind "c-string-literal"
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree)))
     :use (start-of-tree->string-when-c-string-literal))
   (def-lex-lexeme-tree-when-token-kind "raw-string-literal"
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (start-of-tree->string-when-raw-string-literal))
   (def-lex-lexeme-tree-when-token-kind "raw-byte-string-literal"
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (start-of-tree->string-when-raw-byte-string-literal))
   (def-lex-lexeme-tree-when-token-kind "raw-c-string-literal"
     :hyp (raw-content-string-p
           (abnf::tree-list->string
            (cadr (abnf::tree-nonleaf->branches tree))))
     :use (start-of-tree->string-when-raw-c-string-literal))
   (def-lex-lexeme-tree-when-token-kind "raw-identifier"
     :use (start-of-tree->string-when-raw-identifier))
   (def-lex-lexeme-tree-when-token-kind "delimiter"
     :use (first-of-tree->string-when-delimiter))
   (def-lex-lexeme-tree-when-token-kind "identifier-or-keyword"
     :use (first-of-tree->string-when-identifier-or-keyword-not-whitespace
           first-of-tree->string-when-identifier-or-keyword-is-start))))

; Punctuation: a comment is longer than the "/".

(defruledl len-of-lex-lexeme-bound-when-slash-star
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2a) input)
                (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
           (<= (+ 2 (len (mv-nth 1 (lex-lexeme ver input))))
               (len input)))
  :rule-classes :linear
  :enable (lexeme-to-comment
           lex-block-comment
           lex-outer-block-doc
           lex-inner-block-doc
           len-of-rest-of-parse-ichars-when-caseless-chars
           nfix
           fix))

(defruledl lex-lexeme-tree-when-punctuation
  (implies (and (cst-matchp tree "punctuation")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest)))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-lexeme
                                    ver (append (abnf::tree->string tree)
                                            rest))))))
           (equal (mv-nth 0 (lex-lexeme
                             ver (append (abnf::tree->string tree) rest)))
                  (abnf::tree-nonleaf
                   (abnf::rulename "lexeme")
                   (list (list (abnf::tree-nonleaf
                                (abnf::rulename "token")
                                (list (list (abnf::tree-fix tree)))))))))
  :enable (lex-token-tree-when-punctuation
           whitespace-code-p
           punctuation-start-code-p
           nat-listp-of-tree->string-when-cst-matchp$)
  :use ((:instance lex-lexeme-when-token-ahead
                   (input (append (abnf::tree->string tree) rest)))
        (:instance lex-lexeme-tree-when-token-ahead
                   (input (append (abnf::tree->string tree) rest)))
        punctuation-start-code-p-of-first-when-punctuation
        second-of-tree->string-when-punctuation-and-slash
        (:instance len-of-lex-lexeme-bound-when-two-slashes
                   (input (append (abnf::tree->string tree) rest)))
        (:instance len-of-lex-lexeme-bound-when-slash-star
                   (input (append (abnf::tree->string tree) rest))))
  :expand ((len (abnf::tree->string tree))
           (len (cdr (abnf::tree->string tree))))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

; A tree for a token is a tree for one of the fifteen kinds,
; and is the token that holds that tree.

(defruledl tree-when-token
  (implies (cst-matchp tree "token")
           (equal (abnf::tree-nonleaf
                   (abnf::rulename "token")
                   (list (list (abnf::tree-fix
                                (car (car (abnf::tree-nonleaf->branches
                                           tree)))))))
                  (abnf::tree-fix tree)))
  :enable (tree-matching
           tree-building)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The conclusion is stated on the subtree,
; so that the proof does not split on what the token is equal to.

(defruledl lex-lexeme-tree-when-token
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree))))
       (items2 (cadr (abnf::tree-nonleaf->branches sub)))
       (items3 (caddr (abnf::tree-nonleaf->branches sub))))
    (implies (and (cst-matchp tree "token")
                  (cst-identifier-chars-okp ver tree)
                  (implies (cst-matchp sub "string-literal")
                           (string-continues-maximal-p items2))
                  (implies (or (cst-matchp sub "byte-string-literal")
                               (cst-matchp sub "c-string-literal"))
                           (string-continues-maximal-p items3))
                  (implies (or (cst-matchp sub "raw-string-literal")
                               (cst-matchp sub "raw-byte-string-literal")
                               (cst-matchp sub "raw-c-string-literal"))
                           (raw-content-string-p
                            (abnf::tree-list->string items2)))
                  (implies (and (cst-matchp sub "float-literal")
                                (equal (car (last (abnf::tree->string sub)))
                                       #x2e))
                           (number-period-follower-okp ver rest))
                  (implies (and (cst-matchp sub "integer-literal")
                                (cst-matchp
                                 (car (car (abnf::tree-nonleaf->branches
                                            (car (car
                                                  (abnf::tree-nonleaf->branches
                                                   sub))))))
                                 "dec-literal"))
                           (not (radix-prefix-p (abnf::tree->string sub))))
                  (nat-listp rest)
                  (not (reserrp
                        (mv-nth 0 (lex-lexeme
                                   ver (append (abnf::tree->string tree)
                                           rest)))))
                  (<= (len rest)
                      (len (mv-nth 1 (lex-lexeme
                                      ver (append (abnf::tree->string tree)
                                              rest))))))
             (equal (mv-nth 0 (lex-lexeme
                               ver (append (abnf::tree->string tree) rest)))
                    (abnf::tree-nonleaf
                     (abnf::rulename "lexeme")
                     (list (list (abnf::tree-nonleaf
                                  (abnf::rulename "token")
                                  (list (list (abnf::tree-fix sub))))))))))
  :enable (tree-matching
           identifier-chars-of-subtrees
           lex-lexeme-tree-when-identifier-or-keyword
           lex-lexeme-tree-when-raw-identifier
           lex-lexeme-tree-when-lifetime-token
           lex-lexeme-tree-when-char-literal
           lex-lexeme-tree-when-byte-literal
           lex-lexeme-tree-when-string-literal
           lex-lexeme-tree-when-byte-string-literal
           lex-lexeme-tree-when-c-string-literal
           lex-lexeme-tree-when-raw-string-literal
           lex-lexeme-tree-when-raw-byte-string-literal
           lex-lexeme-tree-when-raw-c-string-literal
           lex-lexeme-tree-when-integer-literal
           lex-lexeme-tree-when-float-literal
           lex-lexeme-tree-when-punctuation
           lex-lexeme-tree-when-delimiter)
  :disable (abnf::tree->string
            abnf::equal-of-tree-nonleaf)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comments.

; The lexer chooses the kind of a comment by the characters that start it,
; and returns the tree that the function for that kind returns.

(local
 (defmacro def-lex-lexeme-tree-when-comment-ahead (kind fn hyps)
   `(defruledl ,(acl2::packn-pos (list 'lex-lexeme-tree-when- kind '-ahead)
                                 'lex-token)
      (implies (and (nat-listp input)
                    ,@hyps
                    (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
               (and (not (reserrp (mv-nth 0 (,fn input))))
                    (equal (mv-nth 1 (lex-lexeme ver input))
                           (mv-nth 1 (,fn input)))
                    (equal (mv-nth 0 (lex-lexeme ver input))
                           (abnf::tree-nonleaf
                            (abnf::rulename "lexeme")
                            (list (list (abnf::tree-nonleaf
                                         (abnf::rulename "comment")
                                         (list (list (mv-nth 0 (,fn
                                                                input)))))))))))
      :enable lexeme-to-comment)))

(local
 (progn
   (def-lex-lexeme-tree-when-comment-ahead inner-line-doc lex-inner-line-doc
     ((prefixp '(#x2f #x2f #x21) input)))
   (def-lex-lexeme-tree-when-comment-ahead outer-line-doc lex-outer-line-doc
     ((prefixp '(#x2f #x2f #x2f) input)
      (not (prefixp '(#x2f #x2f #x2f #x2f) input))))
   (def-lex-lexeme-tree-when-comment-ahead line-comment lex-line-comment
     ((prefixp '(#x2f #x2f) input)
      (not (prefixp '(#x2f #x2f #x21) input))
      (or (not (prefixp '(#x2f #x2f #x2f) input))
          (prefixp '(#x2f #x2f #x2f #x2f) input))))
   (def-lex-lexeme-tree-when-comment-ahead inner-block-doc lex-inner-block-doc
     ((prefixp '(#x2f #x2a #x21) input)))
   (def-lex-lexeme-tree-when-comment-ahead outer-block-doc lex-outer-block-doc
     ((prefixp '(#x2f #x2a #x2a) input)
      (not (prefixp '(#x2f #x2a #x2a #x2a) input))
      (not (prefixp '(#x2f #x2a #x2a #x2f) input))))
   (def-lex-lexeme-tree-when-comment-ahead block-comment lex-block-comment
     ((prefixp '(#x2f #x2a) input)
      (not (prefixp '(#x2f #x2a #x21) input))
      (or (not (prefixp '(#x2f #x2a #x2a) input))
          (prefixp '(#x2f #x2a #x2a #x2a) input)
          (prefixp '(#x2f #x2a #x2a #x2f) input))))))

; Line comments.
; Where the lexer chooses another kind than the kind of the tree,
; it takes more than the string of the tree (see above).
; The cases are on how the string of the tree and the remaining input start.
; The theorems for the functions are also used with no remaining input,
; for the case in which the remaining input is not a cons pair.

(local
 (defmacro def-lex-lexeme-tree-when-line-comment-kind (rule fn &key cases)
   (b* ((call '(lex-lexeme ver (append (abnf::tree->string tree) rest))))
     `(defruledl ,(acl2::packn-pos (list 'lex-lexeme-tree-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (implies (and (cst-matchp tree ,rule)
                      (nat-listp rest)
                      (not (reserrp (mv-nth 0 ,call)))
                      (<= (len rest)
                          (len (mv-nth 1 ,call))))
                 (equal (mv-nth 0 ,call)
                        (abnf::tree-nonleaf
                         (abnf::rulename "lexeme")
                         (list (list (abnf::tree-nonleaf
                                      (abnf::rulename "comment")
                                      (list (list (abnf::tree-fix
                                                   tree)))))))))
        ,@(and cases `(:cases ,cases))
        :use ((:instance ,(acl2::packn-pos (list fn '-when-tree-match)
                                           'lex-token)
                         (rest nil))
              (:instance ,(acl2::packn-pos (list fn '-tree-when-tree-match)
                                           'lex-token)
                         (rest nil)))
        :enable (cst-matchp$
                 lex-lexeme-tree-when-inner-line-doc-ahead
                 lex-lexeme-tree-when-outer-line-doc-ahead
                 lex-lexeme-tree-when-line-comment-ahead
                 ,(acl2::packn-pos (list 'start-of-tree->string-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
                 ,(acl2::packn-pos (list fn '-when-tree-match) 'lex-token)
                 ,(acl2::packn-pos (list fn '-tree-when-tree-match)
                                   'lex-token)
                 len-of-lex-inner-line-doc-bound
                 len-of-lex-outer-line-doc-bound
                 len-of-lex-line-comment-bound
                 len-of-lex-line-comment-bound-when-four-slashes
                 abnf::nat-listp-of-tree->string-when-terminated)
        :disable (acl2::prefixp-of-append-arg2
                  acl2::prefixp-when-equal-lengths
                  acl2::prefixp-when-prefixp
                  abnf::equal-of-tree-nonleaf)))))

(local
 (def-lex-lexeme-tree-when-line-comment-kind "inner-line-doc"
   lex-inner-line-doc))

(local
 (def-lex-lexeme-tree-when-line-comment-kind "outer-line-doc"
   lex-outer-line-doc
   :cases ((consp (cdddr (abnf::tree->string tree)))
           (and (not (consp (cdddr (abnf::tree->string tree))))
                (consp rest)
                (equal (car rest) #x2f)))))

(local
 (def-lex-lexeme-tree-when-line-comment-kind "line-comment"
   lex-line-comment
   :cases ((consp (cddr (abnf::tree->string tree)))
           (and (not (consp (cddr (abnf::tree->string tree))))
                (consp rest)
                (equal (car rest) #x21))
           (and (not (consp (cddr (abnf::tree->string tree))))
                (consp rest)
                (equal (car rest) #x2f)
                (consp (cdr rest))
                (equal (cadr rest) #x2f))
           (and (not (consp (cddr (abnf::tree->string tree))))
                (consp rest)
                (equal (car rest) #x2f)
                (not (and (consp (cdr rest))
                          (equal (cadr rest) #x2f)))))))

; Block comments.
; The string of a tree for each kind starts
; as the lexer requires for that kind,
; and the function for the kind returns the tree
; (see lex-block-comment-when-tree-match
; and its companions for the two kinds of doc comments).

(local
 (defmacro def-lex-lexeme-tree-when-block-comment-kind (rule fn start-thm)
   (b* ((call '(lex-lexeme ver (append (abnf::tree->string tree) rest))))
     `(defruledl ,(acl2::packn-pos (list 'lex-lexeme-tree-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (implies (and (cst-matchp tree ,rule)
                      (nat-listp rest)
                      (not (reserrp (mv-nth 0 ,call))))
                 (equal (mv-nth 0 ,call)
                        (abnf::tree-nonleaf
                         (abnf::rulename "lexeme")
                         (list (list (abnf::tree-nonleaf
                                      (abnf::rulename "comment")
                                      (list (list (abnf::tree-fix
                                                   tree)))))))))
        :use (,start-thm
              ,(acl2::packn-pos (list 'start-of-tree->string-when-
                                      (acl2::string-upcase rule))
                                'lex-token))
        :enable (lex-lexeme-tree-when-inner-block-doc-ahead
                 lex-lexeme-tree-when-outer-block-doc-ahead
                 lex-lexeme-tree-when-block-comment-ahead
                 ,(acl2::packn-pos (list fn '-when-tree-match) 'lex-token)
                 nat-listp-of-tree->string-when-cst-matchp$)
        :disable (acl2::prefixp-of-append-arg2
                  acl2::prefixp-when-equal-lengths
                  acl2::prefixp-when-prefixp
                  abnf::equal-of-tree-nonleaf)))))

(local
 (progn
   (def-lex-lexeme-tree-when-block-comment-kind "inner-block-doc"
     lex-inner-block-doc
     doc-start-of-tree->string-when-inner-block-doc)
   (def-lex-lexeme-tree-when-block-comment-kind "outer-block-doc"
     lex-outer-block-doc
     doc-start-of-tree->string-when-outer-block-doc)
   (def-lex-lexeme-tree-when-block-comment-kind "block-comment"
     lex-block-comment
     plain-start-of-tree->string-when-block-comment)))

; A tree for a comment is a tree for one of the six kinds,
; and is the comment that holds that tree.

(defruledl tree-when-comment
  (implies (cst-matchp tree "comment")
           (equal (abnf::tree-nonleaf
                   (abnf::rulename "comment")
                   (list (list (abnf::tree-fix
                                (car (car (abnf::tree-nonleaf->branches
                                           tree)))))))
                  (abnf::tree-fix tree)))
  :enable (tree-matching
           tree-building)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-lexeme-tree-when-comment
  (implies (and (cst-matchp tree "comment")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest)))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-lexeme
                                    ver (append (abnf::tree->string tree)
                                            rest))))))
           (equal (mv-nth 0 (lex-lexeme
                             ver (append (abnf::tree->string tree) rest)))
                  (abnf::tree-nonleaf
                   (abnf::rulename "lexeme")
                   (list (list (abnf::tree-nonleaf
                                (abnf::rulename "comment")
                                (list (list (abnf::tree-fix
                                             (car (car
                                                   (abnf::tree-nonleaf->branches
                                                    tree))))))))))))
  :enable (tree-matching
           lex-lexeme-tree-when-line-comment
           lex-lexeme-tree-when-outer-line-doc
           lex-lexeme-tree-when-inner-line-doc
           lex-lexeme-tree-when-block-comment
           lex-lexeme-tree-when-outer-block-doc
           lex-lexeme-tree-when-inner-block-doc)
  :disable (abnf::tree->string
            abnf::equal-of-tree-nonleaf)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Valid lexeme CSTs.

; The first clause of [SC7] is stated on a lexeme CST
; (see lexeme-cst-reserved-number-okp):
; the CST is not a decimal integer literal
; whose string starts with a radix prefix.
; These theorems give it on the subtree for the integer literal,
; in the form in which the theorem for integer literals above needs it.

(defruled not-dec-literal-first-subtree-when-hex-literal
  (implies (cst-matchp tree "hex-literal")
           (not (cst-matchp (car (car (abnf::tree-nonleaf->branches tree)))
                            "dec-literal")))
  :enable (tree-matching
           not-tree-match-element-p-of-rulename-when-leafterm)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled dec-integer-literal-lexeme-cst-p-when-dec-shape
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
       (sub (car (car (abnf::tree-nonleaf->branches tok)))))
    (implies (and (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (cst-matchp sub "integer-literal")
                  (cst-matchp
                   (car (car (abnf::tree-nonleaf->branches
                              (car (car (abnf::tree-nonleaf->branches sub))))))
                   "dec-literal"))
             (dec-integer-literal-lexeme-cst-p tree)))
  :enable (dec-integer-literal-lexeme-cst-p
           check-tree-utilities
           abnf::check-tree-nonleaf-2
           abnf::check-tree-list-list-2
           abnf::check-tree-list-1
           abnf::not-reserrp-when-tree-list-tuple2p
           tree-matching
           tree-match-element-p-of-group
           not-tree-match-element-p-of-rulename-when-leafterm)
  :disable (abnf::tree->string)
  :use ((:instance
         rulename-when-cst-matchp$
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches
                                     (car (car (abnf::tree-nonleaf->branches
                                                (car (car (abnf::tree-nonleaf->branches
                                                           tree)))))))))))))
         (elem (abnf::element-rulename (abnf::rulename "dec-literal"))))
        (:instance
         not-dec-literal-first-subtree-when-hex-literal
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches
                                     (car (car (abnf::tree-nonleaf->branches
                                                tree)))))))))))
        (:instance
         rulename-when-cst-matchp$
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree)))))))
         (elem (abnf::element-rulename (abnf::rulename "integer-literal")))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches tree)))
             element rules))
           (abnf::tree-terminatedp
            (car (car (abnf::tree-nonleaf->branches tree))))
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches
                        (car (car (abnf::tree-nonleaf->branches tree))))))
             element rules))
           (abnf::tree-terminatedp
            (car (car (abnf::tree-nonleaf->branches
                       (car (car (abnf::tree-nonleaf->branches tree)))))))))

(defrule integer-lexeme-facts
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
       (sub (car (car (abnf::tree-nonleaf->branches tok)))))
    (implies (and (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (cst-matchp sub "integer-literal"))
             (and (number-literal-lexeme-cst-p tree)
                  (abnf::tree-terminatedp tree)
                  (equal (abnf::tree-nonleaf->rulename? sub)
                         (abnf::rulename "integer-literal"))
                  (equal (abnf::tree->string tree)
                         (abnf::tree->string sub)))))
  :rule-classes nil
  :enable (number-literal-lexeme-cst-p
           check-tree-utilities
           tree-matching)
  :disable (abnf::tree->string)
  :use ((:instance
         rulename-when-cst-matchp$
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree)))))))
         (elem (abnf::element-rulename (abnf::rulename "integer-literal")))))
  :expand ((abnf::tree->string tree)
           (abnf::tree->string (car (car (abnf::tree-nonleaf->branches tree))))
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches tree)))
             element rules))
           (abnf::tree-terminatedp
            (car (car (abnf::tree-nonleaf->branches tree))))))

(defruledl not-radix-prefix-p-when-lexeme-of-dec-integer-literal
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
       (sub (car (car (abnf::tree-nonleaf->branches tok)))))
    (implies (and (not (and (radix-prefix-p (abnf::tree->string tree))
                            (dec-integer-literal-lexeme-cst-p tree)))
                  (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (cst-matchp sub "integer-literal")
                  (cst-matchp
                   (car (car (abnf::tree-nonleaf->branches
                              (car (car (abnf::tree-nonleaf->branches sub))))))
                   "dec-literal"))
             (not (radix-prefix-p (abnf::tree->string sub)))))
  :use (integer-lexeme-facts
        dec-integer-literal-lexeme-cst-p-when-dec-shape))

; The case of a lexeme that holds a token,
; from the theorem for tokens, the seven theorems
; about side conditions in the section on valid lexeme CSTs above,
; and the theorem just above.

(defruledl lex-lexeme-tree-when-lexeme-of-token
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (and (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (cst-identifier-chars-okp ver tok)
                  (lexeme-cst-raw-termination-okp tree)
                  (lexeme-cst-string-continues-okp tree)
                  (lexeme-cst-float-period-okp ver tree rest)
                  (not (and (radix-prefix-p (abnf::tree->string tree))
                            (dec-integer-literal-lexeme-cst-p tree)))
                  (nat-listp rest)
                  (not (reserrp
                        (mv-nth 0 (lex-lexeme
                                   ver (append (abnf::tree->string tok) rest)))))
                  (<= (len rest)
                      (len (mv-nth 1 (lex-lexeme
                                      ver (append (abnf::tree->string tok)
                                              rest))))))
             (equal (mv-nth 0 (lex-lexeme
                               ver (append (abnf::tree->string tok) rest)))
                    (abnf::tree-nonleaf
                     (abnf::rulename "lexeme")
                     (list (list (abnf::tree-fix tok)))))))
  :use ((:instance lex-lexeme-tree-when-token
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance tree-when-token
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        string-continues-maximal-p-when-lexeme-of-string-literal
        string-continues-maximal-p-when-lexeme-of-byte-string-literal
        string-continues-maximal-p-when-lexeme-of-c-string-literal
        raw-content-string-p-when-lexeme-of-raw-string-literal
        raw-content-string-p-when-lexeme-of-raw-byte-string-literal
        raw-content-string-p-when-lexeme-of-raw-c-string-literal
        number-period-follower-okp-when-lexeme-of-float-literal
        not-radix-prefix-p-when-lexeme-of-dec-integer-literal))

; A tree for a lexeme is a tree for whitespace, a comment, or a token,
; and is the lexeme that holds that tree.

(defruledl tree-when-lexeme
  (implies (cst-matchp tree "lexeme")
           (equal (abnf::tree-nonleaf
                   (abnf::rulename "lexeme")
                   (list (list (abnf::tree-fix
                                (car (car (abnf::tree-nonleaf->branches
                                           tree)))))))
                  (abnf::tree-fix tree)))
  :enable (tree-matching
           tree-building)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled lex-lexeme-tree-when-lexeme-cst-okp
  :short "On the string of a valid lexeme CST followed by more input,
          the lexer, if it takes exactly that string, returns the CST."
  :long
  (xdoc::topstring
   (xdoc::p
    "This goes with @(tsee lex-lexeme-when-lexeme-cst-okp),
     which says that the lexer, if it does not fail,
     leaves at most the input that follows.
     Here the lexer is assumed to leave at least that input too,
     so that it takes exactly the string of the CST;
     the conclusion is that the lexeme that it returns is the CST.
     So a valid lexeme CST is determined by its string
     and by the input that follows it.")
   (xdoc::p
    "There is one more hypothesis, the first clause of [SC7]
     (see @(tsee lexeme-cst-reserved-number-okp)):
     the CST is not a decimal integer literal
     whose string starts with a radix prefix.
     Without it the conclusion does not hold.
     The text @('0b1') is the string of the CST for a binary literal,
     which is the one that the lexer returns,
     and it is also the string of the CST
     for the decimal literal @('0') with the suffix @('b1'),
     which satisfies @(tsee lexeme-cst-okp)."))
  (implies (and (lexeme-cst-okp ver tree)
                (lexeme-cst-float-period-okp ver tree rest)
                (not (and (radix-prefix-p (abnf::tree->string tree))
                          (dec-integer-literal-lexeme-cst-p tree)))
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest)))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-lexeme
                                    ver (append (abnf::tree->string tree)
                                            rest))))))
           (equal (mv-nth 0 (lex-lexeme
                             ver (append (abnf::tree->string tree) rest)))
                  (abnf::tree-fix tree)))
  :enable (lexeme-cst-okp
           lexeme-cst-p
           tree-matching
           identifier-chars-of-subtrees
           lex-lexeme-tree-when-whitespace
           lex-lexeme-tree-when-comment)
  :use (lex-lexeme-tree-when-lexeme-of-token
        tree-when-lexeme
        (:instance tree-when-comment
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))))
  :disable (abnf::tree->string
            abnf::equal-of-tree-nonleaf)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))
