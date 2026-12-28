; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "lexer-correctness")

(include-book "kestrel/unicode/pattern-white-space" :dir :system)

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/typed-lists-light/nat-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ lexer-tree-completeness
  :parents (lexer-correctness)
  :short "What the lexing functions do on the strings of
          the trees that match their rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "The other theorems in @(see lexer-correctness) are about
     the trees that the lexer returns.
     The specification of lexing also speaks of
     all the trees that the grammar and the side conditions allow:
     maximal munch (see @(tsee lexeme-cst-maximal-p))
     compares each lexeme with every valid lexeme CST
     whose string starts the same input.
     The theorems here relate the lexing functions to those trees.")
   (xdoc::p
    "For each lexing function,
     we prove what it does on an input that consists of
     the string of a tree that matches the function's rule
     followed by any remaining input.
     One theorem is about the input that the function leaves:
     it leaves exactly the remaining input,
     if the rule fixes where a match ends;
     or it leaves at most the remaining input,
     if the function takes as much input as it can
     (as for a run of whitespace, or the suffix of a literal).
     A companion theorem is about the tree that the function returns:
     it is the tree itself,
     provided that the function does not go into the remaining input
     (a hypothesis that is not needed
     when the rule fixes where a match ends).
     The two together are the form of the completeness theorems of
     the parser of ABNF grammars
     (see @(see abnf::grammar-parser-completeness)).")
   (xdoc::p
    "The companion theorems say that
     the rules, with the side conditions, are not ambiguous:
     a function returns one tree,
     so two trees for the same rule and with the same string,
     on which the function stops at the same place,
     are the same tree.
     For lexemes this is @(tsee lex-lexeme-tree-when-lexeme-cst-okp),
     from which it follows that an input has at most one correct lexing
     (see @(tsee lexemize-rust-when-lexing-okp)).")
   (xdoc::p
    "There are such theorems for the lexing functions of:
     the character classes;
     whitespace;
     line comments;
     punctuation and delimiters;
     escapes, including unicode escapes and string continuations;
     identifiers and suffixes;
     character, byte, string, byte string, and C string literals;
     raw string, raw byte string, and raw C string literals;
     and the digits of number literals:
     decimal, binary, octal, and hexadecimal literals,
     and the exponents of float literals.
     The functions that check the value of a unicode escape [SC9]
     may fail on the string of a tree that matches their rule,
     so their theorems are about the remaining input when they do not fail;
     likewise the functions for the digits after a radix prefix,
     which fail when a decimal digit follows them [SC7].
     The theorems for string literals use [SC13],
     and the theorems for raw literals use [SC10].
     The theorems for identifiers and suffixes,
     and for the literals that take a suffix, use [SC4]:
     the rules allow every non-ASCII character in an identifier,
     and the lexer takes only those with the Unicode properties
     that [SC4] requires (see @(tsee cst-identifier-chars-okp)).
     The three conditions are part of @(tsee lexeme-cst-okp).
     For the digits of number literals, which the functions take greedily,
     the theorems say exactly how far a function goes
     into the remaining input:
     as far as the digits and underscores at its start.")
   (xdoc::p
    "For block comments and for the content of raw literals,
     the theorems about the input that the functions leave
     are about the strings that satisfy [SC2] and [SC10],
     not about trees.
     They are in @(see lexer-correctness),
     with the other theorems about those conditions.
     The rules for the content of raw literals
     allow more strings than are valid,
     and [SC10] says which strings are.
     The rules for block comments allow only strings that satisfy [SC2]:
     that is proved here, of the trees for the three kinds of block comments
     (see @(tsee block-comment-string-p-of-tree->string-when-block-comment),
     @(tsee block-comment-string-p-of-tree->string-when-outer-block-doc),
     and @(tsee block-comment-string-p-of-tree->string-when-inner-block-doc)),
     so the theorems about strings apply to those trees.
     The theorems about the trees that these functions return are here.
     For the content of a raw literal,
     the function returns the tree
     if it stops where the string of the tree ends.
     For block comments, whose rules fix where a match ends,
     one theorem for each function gives
     both the tree and the remaining input;
     since the rules are mutually recursive,
     the proof is by induction on the trees.")
   (xdoc::p
    "The theorem for a lexing function is named after the function,
     with @('-when-tree-match') added,
     or with @('-when-tree-list-match') for a function that
     lexes a repetition;
     the companion about the tree has
     @('-tree-when-tree-match') and @('-trees-when-tree-list-match').
     With them are theorems about
     the first characters of the strings of trees,
     and about the first characters on which lexing functions fail,
     which say that the alternatives of a rule do not overlap;
     and theorems about how the strings of the trees for comments start,
     from which the lexer chooses the kind of a comment.
     All these theorems are disabled.
     The proof that the lexer satisfies maximal munch
     is built on them (see @(see lexer-maximal-munch))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Trees that match the terminal elements of the grammar.

; A tree matches a terminal element (a numeric value or a character value)
; exactly when it is a leaf with certain natural numbers.
; These rules say which, for the constant elements of the grammar,
; so that the proofs below need not open the matching predicates.

(defruled tree-match-element-p-of-num-val
  (implies (and (syntaxp (quotep elem))
                (abnf::element-case elem :num-val))
           (equal (abnf::tree-match-element-p tree elem rules)
                  (abnf::tree-match-num-val-p
                   tree (abnf::element-num-val->get elem))))
  :expand (abnf::tree-match-element-p tree elem rules))

(defruled tree-match-element-p-of-char-val
  (implies (and (syntaxp (quotep elem))
                (abnf::element-case elem :char-val))
           (equal (abnf::tree-match-element-p tree elem rules)
                  (abnf::tree-match-char-val-p
                   tree (abnf::element-char-val->get elem))))
  :expand (abnf::tree-match-element-p tree elem rules))

(defruled tree-match-num-val-p-of-direct
  (implies (and (syntaxp (quotep num-val))
                (abnf::num-val-case num-val :direct))
           (equal (abnf::tree-match-num-val-p tree num-val)
                  (and (abnf::tree-case tree :leafterm)
                       (equal (abnf::tree-leafterm->get tree)
                              (abnf::num-val-direct->get num-val)))))
  :enable abnf::tree-match-num-val-p)

(defruled tree-match-num-val-p-of-range
  (implies (and (syntaxp (quotep num-val))
                (abnf::num-val-case num-val :range))
           (equal (abnf::tree-match-num-val-p tree num-val)
                  (and (abnf::tree-case tree :leafterm)
                       (consp (abnf::tree-leafterm->get tree))
                       (not (consp (cdr (abnf::tree-leafterm->get tree))))
                       (natp (car (abnf::tree-leafterm->get tree)))
                       (<= (abnf::num-val-range->min num-val)
                           (car (abnf::tree-leafterm->get tree)))
                       (<= (car (abnf::tree-leafterm->get tree))
                           (abnf::num-val-range->max num-val)))))
  :enable (abnf::tree-match-num-val-p
           len)
  :disable acl2::len-of-cdr)

(defruled nats-match-sensitive-chars-p-is-equal
  (implies (and (nat-listp nats)
                (character-listp chars))
           (equal (abnf::nats-match-sensitive-chars-p nats chars)
                  (equal nats (acl2::chars=>nats chars))))
  :induct (abnf::nats-match-sensitive-chars-p nats chars)
  :expand (acl2::chars=>nats chars)
  :enable (abnf::nats-match-sensitive-chars-p
           abnf::nat-match-sensitive-char-p
           acl2::chars=>nats
           character-listp
           nat-listp
           nfix))

(defruled nats-match-insensitive-chars-p-is-equal
  (implies (and (nat-listp nats)
                (character-listp chars)
                (caseless-chars-p chars))
           (equal (abnf::nats-match-insensitive-chars-p nats chars)
                  (equal nats (acl2::chars=>nats chars))))
  :induct (abnf::nats-match-insensitive-chars-p nats chars)
  :expand (acl2::chars=>nats chars)
  :enable (abnf::nats-match-insensitive-chars-p
           abnf::nat-match-insensitive-char-p
           acl2::chars=>nats
           caseless-chars-p
           character-listp
           nat-listp
           nfix))

(defruled tree-match-char-val-p-of-sensitive
  (implies (and (syntaxp (quotep char-val))
                (abnf::char-val-case char-val :sensitive))
           (equal (abnf::tree-match-char-val-p tree char-val)
                  (and (abnf::tree-case tree :leafterm)
                       (equal (abnf::tree-leafterm->get tree)
                              (acl2::chars=>nats
                               (str::explode
                                (abnf::char-val-sensitive->get char-val)))))))
  :enable (abnf::tree-match-char-val-p
           nats-match-sensitive-chars-p-is-equal))

(defruled tree-match-char-val-p-of-insensitive
  (implies (and (syntaxp (quotep char-val))
                (abnf::char-val-case char-val :insensitive)
                (caseless-chars-p
                 (str::explode (abnf::char-val-insensitive->get char-val))))
           (equal (abnf::tree-match-char-val-p tree char-val)
                  (and (abnf::tree-case tree :leafterm)
                       (equal (abnf::tree-leafterm->get tree)
                              (acl2::chars=>nats
                               (str::explode
                                (abnf::char-val-insensitive->get
                                 char-val)))))))
  :enable (abnf::tree-match-char-val-p
           nats-match-insensitive-chars-p-is-equal))

; A tree matches a group or an option
; exactly when it has no rule name and its branches match the alternation,
; or, for an option, when it has no branches.
; These two rules apply to any tree.
; They are for the proofs about lexing functions that
; lex a group or an option of their rule themselves:
; the subtree for that group or option is then opened.
; When a group or an option has a lexing function of its own,
; the subtree must stay closed, for the theorem of that function to apply;
; then the proof just expands the matching of the main tree,
; as the proofs for all the other rules do.

(defruled tree-match-element-p-of-group
  (implies (and (syntaxp (quotep elem))
                (abnf::element-case elem :group))
           (equal (abnf::tree-match-element-p tree elem rules)
                  (and (abnf::tree-case tree :nonleaf)
                       (null (abnf::tree-nonleaf->rulename? tree))
                       (abnf::tree-list-list-match-alternation-p
                        (abnf::tree-nonleaf->branches tree)
                        (abnf::element-group->get elem)
                        rules))))
  :expand (abnf::tree-match-element-p tree elem rules))

(defruled tree-match-element-p-of-option
  (implies (and (syntaxp (quotep elem))
                (abnf::element-case elem :option))
           (equal (abnf::tree-match-element-p tree elem rules)
                  (and (abnf::tree-case tree :nonleaf)
                       (null (abnf::tree-nonleaf->rulename? tree))
                       (or (abnf::tree-list-list-match-alternation-p
                            (abnf::tree-nonleaf->branches tree)
                            (abnf::element-option->get elem)
                            rules)
                           (null (abnf::tree-nonleaf->branches tree))))))
  :expand (abnf::tree-match-element-p tree elem rules))

(deftheory inline-groups
  '(tree-match-element-p-of-group
    tree-match-element-p-of-option))

; A leaf does not match a rule name.
; Where the alternatives of a rule start with
; a fixed string and with a rule name,
; this excludes the second kind for a tree that starts with a leaf.

(defruled not-tree-match-element-p-of-rulename-when-leafterm
  (implies (and (syntaxp (quotep elem))
                (abnf::element-case elem :rulename)
                (equal (abnf::tree-kind tree) :leafterm))
           (not (abnf::tree-match-element-p tree elem rules)))
  :expand (abnf::tree-match-element-p tree elem rules))

; A tree that matches a rule name is a tree for that rule.

(defruled rulename-when-cst-matchp$
  (implies (and (cst-matchp$ tree elem)
                (abnf::element-case elem :rulename))
           (and (equal (abnf::tree-kind tree) :nonleaf)
                (equal (abnf::tree-nonleaf->rulename? tree)
                       (abnf::element-rulename->get elem))))
  :enable cst-matchp$
  :expand ((abnf::tree-match-element-p tree elem *lexical-grammar*)
           (abnf::tree-terminatedp tree)))

; A list of trees matches a repetition of zero or more elements
; exactly when each tree matches the element.

(defruled tree-list-match-repetition-p-of-0+-repetitions
  (implies (and (syntaxp (quotep rep))
                (equal (abnf::repetition->range rep)
                       (abnf::repeat-range 0 (abnf::nati-infinity))))
           (equal (abnf::tree-list-match-repetition-p trees rep rules)
                  (abnf::tree-list-match-element-p
                   trees (abnf::repetition->element rep) rules)))
  :enable (abnf::tree-list-match-repetition-p
           abnf::numrep-match-repeat-range-p))

; The string of a non-empty list of trees.

(defruled tree-list->string-when-consp
  (implies (consp trees)
           (equal (abnf::tree-list->string trees)
                  (append (abnf::tree->string (car trees))
                          (abnf::tree-list->string (cdr trees)))))
  :enable abnf::tree-list->string)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Matching a fixed string against an input that starts with known codes.

; In the proofs below, the input of a lexing function has the form
; (append codes x), where codes is a constant list
; (the string of a subtree that matches a fixed string)
; and x is the rest (the strings of the following subtrees,
; and then the remaining input).
; These rules say what the two matchers of fixed strings do on such an input,
; according to how the codes of the string that is matched
; relate to the known codes:
; if they start the known codes, the match succeeds;
; if they differ from the known codes at some position, it fails;
; if the known codes are a proper prefix of them,
; it depends on the rest in the way that the last rule of each group says.
; The rules keep the input in that form, without splitting into cases.

(defruled append-of-constant-and-append-of-constant
  (implies (syntaxp (and (quotep codes1) (quotep codes2)))
           (equal (append codes1 (append codes2 x))
                  (append (append codes1 codes2) x))))

; The three cases are stated with the tests that
; acl2::prefixp-of-append-arg2 gives for (prefixp pattern (append codes x)),
; which are evaluated when the pattern and the codes are constants.

(defruled parse-ichars-of-append-codes
  (implies (and (syntaxp (and (quotep chars) (quotep codes)))
                (stringp chars)
                (caseless-chars-p (str::explode chars))
                (nat-listp codes)
                (prefixp (acl2::chars=>nats (str::explode chars)) codes))
           (b* (((mv tree rest-input)
                 (abnf::parse-ichars chars (append codes x))))
             (and (not (reserrp tree))
                  (equal rest-input
                         (append (nthcdr (len (str::explode chars)) codes)
                                 (nat-list-fix x))))))
  :use (:instance acl2::len-when-prefixp
                  (x (acl2::chars=>nats (str::explode chars)))
                  (y codes))
  :enable (abnf::parse-ichars
           parse-ichars-aux-when-caseless-chars
           abnf::not-reserrp-when-treep
           not-reserrp-when-nat-listp
           nfix)
  :disable acl2::len-when-prefixp)

(defruled parse-ichars-of-append-codes-when-mismatch
  (implies (and (syntaxp (and (quotep chars) (quotep codes)))
                (stringp chars)
                (caseless-chars-p (str::explode chars))
                (nat-listp codes)
                (not (prefixp (acl2::chars=>nats (str::explode chars)) codes))
                (not (equal (true-list-fix codes)
                            (take (len codes)
                                  (acl2::chars=>nats (str::explode chars))))))
           (reserrp (mv-nth 0 (abnf::parse-ichars chars (append codes x)))))
  :enable (abnf::parse-ichars
           parse-ichars-aux-when-caseless-chars
           abnf::not-reserrp-when-treep))

(defruled parse-ichars-of-append-codes-when-shorter
  (implies (and (syntaxp (and (quotep chars) (quotep codes)))
                (stringp chars)
                (caseless-chars-p (str::explode chars))
                (nat-listp codes)
                (not (prefixp (acl2::chars=>nats (str::explode chars)) codes))
                (equal (true-list-fix codes)
                       (take (len codes)
                             (acl2::chars=>nats (str::explode chars)))))
           (equal (reserrp
                   (mv-nth 0 (abnf::parse-ichars chars (append codes x))))
                  (not (prefixp (nthcdr (len codes)
                                        (acl2::chars=>nats
                                         (str::explode chars)))
                                (nat-list-fix x)))))
  :enable (abnf::parse-ichars
           parse-ichars-aux-when-caseless-chars
           abnf::not-reserrp-when-treep))

(defruled parse-schars-of-append-codes
  (implies (and (syntaxp (and (quotep chars) (quotep codes)))
                (stringp chars)
                (nat-listp codes)
                (prefixp (acl2::chars=>nats (str::explode chars)) codes))
           (b* (((mv tree rest-input)
                 (abnf::parse-schars chars (append codes x))))
             (and (not (reserrp tree))
                  (equal rest-input
                         (append (nthcdr (len (str::explode chars)) codes)
                                 (nat-list-fix x))))))
  :use (:instance acl2::len-when-prefixp
                  (x (acl2::chars=>nats (str::explode chars)))
                  (y codes))
  :enable (abnf::parse-schars
           parse-schars-aux-is-prefix-match
           abnf::not-reserrp-when-treep
           not-reserrp-when-nat-listp
           nfix)
  :disable acl2::len-when-prefixp)

(defruled parse-schars-of-append-codes-when-mismatch
  (implies (and (syntaxp (and (quotep chars) (quotep codes)))
                (stringp chars)
                (nat-listp codes)
                (not (prefixp (acl2::chars=>nats (str::explode chars)) codes))
                (not (equal (true-list-fix codes)
                            (take (len codes)
                                  (acl2::chars=>nats (str::explode chars))))))
           (reserrp (mv-nth 0 (abnf::parse-schars chars (append codes x)))))
  :enable (abnf::parse-schars
           parse-schars-aux-is-prefix-match
           abnf::not-reserrp-when-treep))

(defruled parse-schars-of-append-codes-when-shorter
  (implies (and (syntaxp (and (quotep chars) (quotep codes)))
                (stringp chars)
                (nat-listp codes)
                (not (prefixp (acl2::chars=>nats (str::explode chars)) codes))
                (equal (true-list-fix codes)
                       (take (len codes)
                             (acl2::chars=>nats (str::explode chars)))))
           (equal (reserrp
                   (mv-nth 0 (abnf::parse-schars chars (append codes x))))
                  (not (prefixp (nthcdr (len codes)
                                        (acl2::chars=>nats
                                         (str::explode chars)))
                                (nat-list-fix x)))))
  :enable (abnf::parse-schars
           parse-schars-aux-is-prefix-match
           abnf::not-reserrp-when-treep))

; A list that starts with a given code is not a prefix of an input
; whose first part starts with another code.

(defruled prefixp-of-cons-and-append-when-first-differs
  (implies (and (consp y)
                (not (equal a (car y))))
           (not (prefixp (cons a x) (append y z))))
  :enable (prefixp append))

; The match of a fixed string, when it succeeds,
; leaves the input without the characters of the string.

(defruled len-of-rest-of-parse-ichars-when-caseless-chars
  (implies (and (syntaxp (quotep chars))
                (stringp chars)
                (caseless-chars-p (str::explode chars))
                (not (reserrp (mv-nth 0 (abnf::parse-ichars chars input)))))
           (equal (len (mv-nth 1 (abnf::parse-ichars chars input)))
                  (- (len input) (len (str::explode chars)))))
  :use (:instance acl2::len-when-prefixp
                  (x (acl2::chars=>nats (str::explode chars)))
                  (y (nat-list-fix input)))
  :enable (abnf::parse-ichars
           parse-ichars-aux-when-caseless-chars
           abnf::not-reserrp-when-treep
           not-reserrp-when-nat-listp
           nfix)
  :disable acl2::len-when-prefixp)

(defruled len-of-rest-of-parse-schars
  (implies (and (syntaxp (quotep chars))
                (stringp chars)
                (not (reserrp (mv-nth 0 (abnf::parse-schars chars input)))))
           (equal (len (mv-nth 1 (abnf::parse-schars chars input)))
                  (- (len input) (len (str::explode chars)))))
  :use (:instance acl2::len-when-prefixp
                  (x (acl2::chars=>nats (str::explode chars)))
                  (y (nat-list-fix input)))
  :enable (abnf::parse-schars
           parse-schars-aux-is-prefix-match
           abnf::not-reserrp-when-treep
           not-reserrp-when-nat-listp
           nfix)
  :disable acl2::len-when-prefixp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comparing the tree that a lexing function builds with a given tree.

; The companion theorems below say that a lexing function returns
; the tree whose string it is given.
; The function builds its tree from the trees that
; the functions that it calls return, and from the leaves for fixed strings;
; the given tree matches the function's rule,
; so its branches have the shape that the rule gives them.
; These rules reduce the equality of the two trees
; to equalities of their parts.

; An equality with a list that is built with cons
; becomes equalities with its car and with its cdr.
; A quoted constant is opened in this way only when its car is
; a tree or a list of trees:
; not, for example, a rule name, which starts with a keyword.

(defruled equal-of-cons-right
  (implies (syntaxp (not (quotep a)))
           (equal (equal x (cons a b))
                  (and (consp x)
                       (equal (car x) a)
                       (equal (cdr x) b)))))

(defruled equal-of-cons-right-when-constant-trees
  (implies (and (syntaxp (quotep a))
                (or (abnf::treep a)
                    (abnf::tree-listp a)))
           (equal (equal x (cons a b))
                  (and (consp x)
                       (equal (car x) a)
                       (equal (cdr x) b)))))

(defruled equal-of-nil-when-true-listp
  (implies (true-listp x)
           (equal (equal x nil)
                  (not (consp x)))))

; The trees that match one element are a list of one tree.

(defruled cdr-when-len-is-1
  (implies (and (equal (len x) 1)
                (true-listp x))
           (equal (cdr x) nil))
  :enable len
  :disable acl2::len-of-cdr
  :expand ((len x) (len (cdr x))))

; An equality with a constant tree becomes equalities with its parts.
; The prover gets a constant tree when a lexing function runs on
; an input that is constant, such as the string of a punctuation
; with no remaining input.

(defruled equal-of-constant-leafterm
  (implies (and (syntaxp (quotep c))
                (abnf::treep c)
                (abnf::tree-case c :leafterm))
           (equal (equal x c)
                  (and (abnf::treep x)
                       (abnf::tree-case x :leafterm)
                       (equal (abnf::tree-leafterm->get x)
                              (abnf::tree-leafterm->get c)))))
  :rule-classes
  (:rewrite
   (:rewrite
    :corollary
    (implies (and (syntaxp (quotep c))
                  (abnf::treep c)
                  (abnf::tree-case c :leafterm))
             (equal (equal c x)
                    (and (abnf::treep x)
                         (abnf::tree-case x :leafterm)
                         (equal (abnf::tree-leafterm->get x)
                                (abnf::tree-leafterm->get c)))))))
  :use ((:instance abnf::tree-leafterm-of-fields (x x))
        (:instance abnf::tree-leafterm-of-fields (x c)))
  :disable (abnf::tree-leafterm-of-fields
            abnf::equal-of-tree-leafterm))

(defruled equal-of-constant-nonleaf
  (implies (and (syntaxp (quotep c))
                (abnf::treep c)
                (abnf::tree-case c :nonleaf))
           (equal (equal x c)
                  (and (abnf::treep x)
                       (abnf::tree-case x :nonleaf)
                       (equal (abnf::tree-nonleaf->rulename? x)
                              (abnf::tree-nonleaf->rulename? c))
                       (equal (abnf::tree-nonleaf->branches x)
                              (abnf::tree-nonleaf->branches c)))))
  :rule-classes
  (:rewrite
   (:rewrite
    :corollary
    (implies (and (syntaxp (quotep c))
                  (abnf::treep c)
                  (abnf::tree-case c :nonleaf))
             (equal (equal c x)
                    (and (abnf::treep x)
                         (abnf::tree-case x :nonleaf)
                         (equal (abnf::tree-nonleaf->rulename? x)
                                (abnf::tree-nonleaf->rulename? c))
                         (equal (abnf::tree-nonleaf->branches x)
                                (abnf::tree-nonleaf->branches c)))))))
  :use ((:instance abnf::tree-nonleaf-of-fields (x x))
        (:instance abnf::tree-nonleaf-of-fields (x c)))
  :disable (abnf::tree-nonleaf-of-fields
            abnf::equal-of-tree-nonleaf))

; The tree for a fixed string that is matched
; is the leaf with the codes of the string's characters.
; This is not used as a rewrite rule for the tree:
; rewriting the tree under the hypothesis that the match succeeds
; would keep the rewriter from establishing, where it has to,
; that a match fails.
; The rules that are used rewrite an equality with the tree,
; and the tree where it is fixed.

(defruledl tree-of-parse-ichars-when-caseless-chars
  (implies (and (stringp chars)
                (caseless-chars-p (str::explode chars))
                (not (reserrp (mv-nth 0 (abnf::parse-ichars chars input)))))
           (equal (mv-nth 0 (abnf::parse-ichars chars input))
                  (abnf::tree-leafterm
                   (acl2::chars=>nats (str::explode chars)))))
  :enable (abnf::parse-ichars
           parse-ichars-aux-when-caseless-chars
           not-reserrp-when-nat-listp))

(defruledl tree-of-parse-schars
  (implies (and (stringp chars)
                (not (reserrp (mv-nth 0 (abnf::parse-schars chars input)))))
           (equal (mv-nth 0 (abnf::parse-schars chars input))
                  (abnf::tree-leafterm
                   (acl2::chars=>nats (str::explode chars)))))
  :enable (abnf::parse-schars
           parse-schars-aux-is-prefix-match
           not-reserrp-when-nat-listp))

(defruled equal-of-tree-of-parse-ichars-when-caseless-chars
  (implies (and (syntaxp (quotep chars))
                (stringp chars)
                (caseless-chars-p (str::explode chars))
                (not (reserrp (mv-nth 0 (abnf::parse-ichars chars input)))))
           (equal (equal x (mv-nth 0 (abnf::parse-ichars chars input)))
                  (equal x (abnf::tree-leafterm
                            (acl2::chars=>nats (str::explode chars))))))
  :enable tree-of-parse-ichars-when-caseless-chars)

(defruled equal-of-tree-of-parse-schars
  (implies (and (syntaxp (quotep chars))
                (stringp chars)
                (not (reserrp (mv-nth 0 (abnf::parse-schars chars input)))))
           (equal (equal x (mv-nth 0 (abnf::parse-schars chars input)))
                  (equal x (abnf::tree-leafterm
                            (acl2::chars=>nats (str::explode chars))))))
  :enable tree-of-parse-schars)

(defruled tree-fix-of-tree-of-parse-ichars-when-caseless-chars
  (implies (and (syntaxp (quotep chars))
                (stringp chars)
                (caseless-chars-p (str::explode chars))
                (not (reserrp (mv-nth 0 (abnf::parse-ichars chars input)))))
           (equal (abnf::tree-fix (mv-nth 0 (abnf::parse-ichars chars input)))
                  (abnf::tree-leafterm
                   (acl2::chars=>nats (str::explode chars)))))
  :enable tree-of-parse-ichars-when-caseless-chars)

(defruled tree-fix-of-tree-of-parse-schars
  (implies (and (syntaxp (quotep chars))
                (stringp chars)
                (not (reserrp (mv-nth 0 (abnf::parse-schars chars input)))))
           (equal (abnf::tree-fix (mv-nth 0 (abnf::parse-schars chars input)))
                  (abnf::tree-leafterm
                   (acl2::chars=>nats (str::explode chars)))))
  :enable tree-of-parse-schars)

(deftheory tree-building
  '(equal-of-cons-right
    equal-of-cons-right-when-constant-trees
    equal-of-nil-when-true-listp
    cdr-when-len-is-1
    equal-of-constant-leafterm
    equal-of-constant-nonleaf
    abnf::equal-of-tree-leafterm
    abnf::equal-of-tree-nonleaf
    equal-of-tree-of-parse-ichars-when-caseless-chars
    equal-of-tree-of-parse-schars
    tree-fix-of-tree-of-parse-ichars-when-caseless-chars
    tree-fix-of-tree-of-parse-schars
    len-of-rest-of-parse-ichars-when-caseless-chars
    len-of-rest-of-parse-schars))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lexing the string of a tree.

; For each lexing function, we prove what it does on an input that
; consists of the string of a tree that matches the function's rule,
; followed by any remaining input.
; This is the form of the completeness theorems of the parser of ABNF
; grammars (see abnf::grammar-parser-completeness), in two theorems:
; one about the input that the function leaves,
; and a companion about the tree that it returns.
; There are two kinds of conclusions about the input that is left.
; For a function whose rule fixes where a match ends,
; the function succeeds and leaves exactly the remaining input.
; For a function that takes as much input as it can,
; the function leaves at most the remaining input;
; and it leaves exactly that if it cannot go on into it.
; The companion says that the function returns the tree itself.
; For a function that takes as much input as it can,
; this is under the hypothesis that it does not go into
; the remaining input: that it leaves at least as much.
; (Then it leaves exactly the remaining input,
; and what it has lexed is the string of the tree.)

; The proofs open the matching of the tree against its rule,
; and use the theorems for the functions that the lexing function calls.

(deftheory tree-matching
  '(cst-matchp$
    cst-list-elem-matchp$
    cst-list-rep-matchp$
    abnf::tree->string
    abnf::tree-list->string
    abnf::tree-list-list->string
    abnf::branches-terminated-when-tree-terminated
    abnf::tree-list-match-repetition-p-of-1-repetition
    abnf::tree-list-match-repetition-p-of-1+-repetitions
    tree-list-match-repetition-p-of-0+-repetitions
    tree-list->string-when-consp
    abnf::not-reserrp-when-treep
    acl2::not-reserrp-when-natp
    tree-match-element-p-of-num-val
    tree-match-element-p-of-char-val
    tree-match-num-val-p-of-direct
    tree-match-num-val-p-of-range
    tree-match-char-val-p-of-sensitive
    tree-match-char-val-p-of-insensitive
    append-of-constant-and-append-of-constant
    parse-ichars-of-append-codes
    parse-ichars-of-append-codes-when-mismatch
    parse-ichars-of-append-codes-when-shorter
    parse-schars-of-append-codes
    parse-schars-of-append-codes-when-mismatch
    parse-schars-of-append-codes-when-shorter
    prefixp-of-cons-and-append-when-first-differs))

; The rules that open the matching of a tree against a constant element
; that is not a rule name.
; They are disabled in the proofs by induction on a list of trees,
; where the matching of each tree is used as it is,
; as the hypothesis of the theorem for the function that lexes one tree.

(deftheory tree-matching-openers
  '(tree-match-element-p-of-group
    tree-match-element-p-of-option
    tree-match-element-p-of-num-val
    tree-match-element-p-of-char-val))

; The rules that pass the side condition on identifier characters [SC4]
; from a tree to the trees within it.
; The rule alone lets a tree for a non-ASCII character of an identifier
; have any non-ASCII character,
; and the lexer takes only one with the property that [SC4] requires.
; So the theorems for the functions whose rules include such a character
; (identifiers, lifetimes, suffixes, and the literals that take a suffix)
; have the side condition as a hypothesis on the tree,
; and their proofs need it of the subtrees
; to which the theorems for the called functions apply.

(deftheory identifier-chars-of-subtrees
  '(cst-list-list-identifier-chars-okp-of-branches
    cst-list-identifier-chars-okp-of-car
    cst-list-list-identifier-chars-okp-of-cdr
    cst-identifier-chars-okp-of-car
    cst-list-identifier-chars-okp-of-cdr))

; This macro generates the theorem for a lexing function and its rule.
; The kind is :exact for a conclusion of the first kind,
; and :at-most for a conclusion of the second kind.
; The theorem is named after the function, with -when-tree-match;
; it is a pair of rewrite rules for the first kind,
; and a rewrite rule and a linear rule for the second.
; It is disabled.
; The kinds :exact-if-ok and :at-most-if-ok are for the functions
; that may fail on the string of a tree that matches their rule,
; because they check a side condition that the rule does not state
; (the value of a unicode escape, [SC9]):
; the conclusion is then only about the remaining input,
; under the hypothesis that the function does not fail.
; The kinds :continues and :continues-if-ok are for the functions
; that end with a repetition of which they take all they can
; (the digits of a number):
; the conclusion is that the function leaves
; what the function for that repetition, given as :then,
; leaves of the remaining input.
; This says exactly how far the function goes into the remaining input.
; The keyword arguments are another name for the theorem,
; an additional hypothesis
; (about the remaining input, or a side condition on the tree),
; whether the side condition on identifier characters [SC4]
; is a hypothesis on the tree,
; and additions to the hints.
; The side condition is a hypothesis for the functions
; whose rules have characters of identifiers,
; which are the functions that take a version of Unicode,
; so with it the function is called with the version;
; :ver says that the function takes the version
; where the side condition is not a hypothesis,
; because the rule has no characters of identifiers
; (as for a token that is a delimiter).
; The rule is in ABNF notation, as for cst-matchp;
; a long one can be given as a list of strings, which are joined.

; The macro also generates the companion about the tree,
; named after the function with -tree-when-tree-match,
; when :tree or :tree-only is given.
; The companion has the hypotheses of the theorem;
; that the function does not fail, for the kinds that may fail;
; and that the function leaves at least the remaining input,
; for the kinds that take as much input as they can.
; Its proof has the hints of the theorem,
; with the rules that compare trees,
; and with the rules given as :tree in addition
; (the companions for the functions that the lexing function calls;
; t if there are none),
; or with the rules given as :tree-only in place of
; the rules that the theorem enables.
; The argument :tree-hyp is a hypothesis of the companion alone.

(defmacro def-lex-when-tree-match (fn rule kind
                                      &key
                                      name hyp sc4 ver then
                                      enable disable expand use
                                      tree tree-only tree-hyp)
  (b* ((thm (or name (acl2::packn-pos (list fn '-when-tree-match) fn)))
       (tree-thm (acl2::packn-pos (list fn '-tree-when-tree-match) fn))
       (rule (if (stringp rule) rule (acl2::string-append-lst rule)))
       (call `(,fn ,@(and (or sc4 ver) '(ver))
                   (append (abnf::tree->string tree) rest)))
       (hyps `(and (cst-matchp tree ,rule)
                   ,@(and sc4 '((cst-identifier-chars-okp ver tree)))
                   ,@(and hyp (list hyp))))
       (expands `((:free (element rules)
                   (abnf::tree-match-element-p tree element rules))
                  (abnf::tree-terminatedp tree)
                  ,@expand))
       (hints `(:enable (tree-matching
                         ,fn
                         ,@(and sc4 '(identifier-chars-of-subtrees))
                         ,@enable)
                :disable (acl2::append-of-cons
                          acl2::append-of-cons-arg1
                          ,@disable)
                :use ,use
                :expand ,expands))
       (okp (member-eq kind '(:exact-if-ok :at-most-if-ok :continues-if-ok)))
       (greedyp (member-eq kind '(:at-most :at-most-if-ok
                                  :continues :continues-if-ok)))
       (tree-events
        (and (or tree tree-only)
             `((defruled ,tree-thm
                 (implies (and ,hyps
                               ,@(and tree-hyp (list tree-hyp))
                               ,@(and okp
                                      `((not (reserrp (mv-nth 0 ,call)))))
                               ,@(and greedyp
                                      `((<= (len rest)
                                            (len (mv-nth 1 ,call))))))
                          (equal (mv-nth 0 ,call)
                                 (abnf::tree-fix tree)))
                 :enable (tree-matching
                          tree-building
                          ,fn
                          ,@(and sc4 '(identifier-chars-of-subtrees))
                          ,@(or tree-only
                                (append enable (and (consp tree) tree))))
                 :disable (acl2::append-of-cons
                           acl2::append-of-cons-arg1
                           (:e abnf::tree-leafterm)
                           (:e abnf::tree-nonleaf)
                           ,@disable)
                 :use ,use
                 :expand ,expands))))
       (event
        (case kind
          (:exact
           `(defruled ,thm
              (implies ,hyps
                       (and (not (reserrp (mv-nth 0 ,call)))
                            (equal (mv-nth 1 ,call)
                                   (nat-list-fix rest))))
              ,@hints))
          (:exact-if-ok
           `(defruled ,thm
              (implies (and ,hyps
                            (not (reserrp (mv-nth 0 ,call))))
                       (equal (mv-nth 1 ,call)
                              (nat-list-fix rest)))
              ,@hints))
          (:at-most
           `(defruled ,thm
              (implies ,hyps
                       (and (not (reserrp (mv-nth 0 ,call)))
                            (<= (len (mv-nth 1 ,call))
                                (len rest))))
              :rule-classes
              ((:rewrite
                :corollary (implies ,hyps
                                    (not (reserrp (mv-nth 0 ,call)))))
               (:linear
                :corollary (implies ,hyps
                                    (<= (len (mv-nth 1 ,call))
                                        (len rest)))))
              ,@hints))
          (:continues
           `(defruled ,thm
              (implies ,hyps
                       (and (not (reserrp (mv-nth 0 ,call)))
                            (equal (mv-nth 1 ,call)
                                   (mv-nth 1 (,then rest)))))
              ,@hints))
          (:continues-if-ok
           `(defruled ,thm
              (implies (and ,hyps
                            (not (reserrp (mv-nth 0 ,call))))
                       (equal (mv-nth 1 ,call)
                              (mv-nth 1 (,then rest))))
              ,@hints))
          (t ; :at-most-if-ok
           `(defruled ,thm
              (implies (and ,hyps
                            (not (reserrp (mv-nth 0 ,call))))
                       (<= (len (mv-nth 1 ,call))
                           (len rest)))
              :rule-classes :linear
              ,@hints)))))
    (if tree-events
        `(progn ,event ,@tree-events)
      event)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Character classes.

(defmacro def-lex-char-class-when-tree-match (rulename)
  (b* ((fn (acl2::packn-pos (list 'lex- (acl2::string-upcase rulename))
                            'lex-whitespace-char)))
    `(def-lex-when-tree-match ,fn ,rulename :exact
       :enable (abnf::parse-next nfix)
       :tree t)))

(def-lex-char-class-when-tree-match "whitespace-char")
(def-lex-char-class-when-tree-match "ascii-letter")
(def-lex-char-class-when-tree-match "ascii-letter-no-e")
(def-lex-char-class-when-tree-match "ascii-letter-no-hex-digit")
(def-lex-char-class-when-tree-match "dec-digit")
(def-lex-char-class-when-tree-match "bin-digit")
(def-lex-char-class-when-tree-match "oct-digit")
(def-lex-char-class-when-tree-match "not-lf")
(def-lex-char-class-when-tree-match "not-slash-bang-lf")
(def-lex-char-class-when-tree-match "not-slash-lf")
(def-lex-char-class-when-tree-match "not-star-slash")
(def-lex-char-class-when-tree-match "not-star-bang-slash")
(def-lex-char-class-when-tree-match "nonzero-hex-digit")
(def-lex-char-class-when-tree-match "dquote")
(def-lex-char-class-when-tree-match "lf")
(def-lex-char-class-when-tree-match "skipped-whitespace-char")
(def-lex-char-class-when-tree-match "char-literal-char")
(def-lex-char-class-when-tree-match "string-literal-char")
(def-lex-char-class-when-tree-match "c-string-literal-char")
(def-lex-char-class-when-tree-match "raw-string-char")
(def-lex-char-class-when-tree-match "raw-c-string-char")
(def-lex-char-class-when-tree-match "ascii-for-char")
(def-lex-char-class-when-tree-match "ascii-for-string")
(def-lex-char-class-when-tree-match "ascii-for-raw")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The whitespace characters.

; The rule whitespace-char lists eleven characters.
; They are the code points with the Unicode property Pattern_White_Space,
; which is how the Rust Reference defines whitespace:
; a tree for the rule has one character, with the property;
; and the function for the rule succeeds exactly on
; an input whose first character has the property
; (the tree that it returns then matches the rule,
; and its string is that character).

(defruled pattern-white-space-p-when-whitespace-char
  :short "The character of a @('whitespace-char') CST
          has the Unicode property @('Pattern_White_Space')."
  (implies (cst-matchp tree "whitespace-char")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (not (consp (cdr string)))
                  (unicode::pattern-white-space-p (car string)
                                                  (unicode-version)))))
  :enable (tree-matching
           unicode::pattern-white-space-p-alt-def
           unicode::code-point-p)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled reserrp-of-lex-whitespace-char
  :short "The function for @('whitespace-char') succeeds exactly when
          the input starts with a code point that has
          the Unicode property @('Pattern_White_Space')."
  (implies (nat-listp input)
           (equal (reserrp (mv-nth 0 (lex-whitespace-char input)))
                  (not (and (consp input)
                            (unicode::pattern-white-space-p
                             (car input) (unicode-version))))))
  :enable (lex-whitespace-char
           abnf::parse-next
           unicode::pattern-white-space-p-alt-def
           unicode::code-point-fix
           unicode::code-point-p
           abnf::not-reserrp-when-treep
           nfix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Repetitions.

; The repetition functions take as many elements as they can.
; So on the strings of a list of trees that match the element,
; followed by any remaining input,
; a repetition function leaves at most the remaining input;
; and it leaves exactly that if no element starts the remaining input.
; Both follow from the third theorem:
; it leaves what it leaves of the remaining input alone.
; The theorem for the element function must be of the first kind:
; the element fixes where it ends.
; The keyword argument says whether the side condition
; on identifier characters [SC4] is a hypothesis on the trees,
; and so whether the two functions take a version of Unicode.

; Two more theorems are about the trees that the function returns.
; A repetition function that leaves all its input has taken no element,
; since an element is not empty.
; So the repetition function returns the list of trees itself,
; if it does not go into the remaining input: this is the companion.

(defmacro def-lex-repetition-when-tree-list-match (rep-fn
                                                   elem-fn
                                                   elem-string
                                                   &key sc4)
  (b* ((elem-thm (acl2::packn-pos (list elem-fn '-when-tree-match) rep-fn))
       (elem-tree-thm (acl2::packn-pos (list elem-fn '-tree-when-tree-match)
                                       rep-fn))
       (elem-len-thm (acl2::packn-pos (list 'len-of- elem-fn '-<) rep-fn))
       (rep-len-thm (acl2::packn-pos (list 'len-of- rep-fn '-<=) rep-fn))
       (len-thm (acl2::packn-pos (list 'len-of- rep-fn '-when-tree-list-match)
                                 rep-fn))
       (rest-thm (acl2::packn-pos (list rep-fn '-when-tree-list-match)
                                  rep-fn))
       (append-thm (acl2::packn-pos
                    (list rep-fn '-of-append-when-tree-list-match)
                    rep-fn))
       (none-thm (acl2::packn-pos (list rep-fn '-when-nothing-taken) rep-fn))
       (trees-thm (acl2::packn-pos (list rep-fn '-trees-when-tree-list-match)
                                   rep-fn))
       (ver-args (and sc4 '(ver)))
       (call `(,rep-fn ,@ver-args (append (abnf::tree-list->string trees) rest)))
       (hyps `((cst-list-elem-matchp trees ,elem-string)
               ,@(and sc4 '((cst-list-identifier-chars-okp ver trees)))))
       (enable `(tree-matching
                 ,rep-fn
                 ,elem-thm
                 ,@(and sc4 '(identifier-chars-of-subtrees))
                 (:induction len))))
    `(progn
       (defruled ,none-thm
         (implies (<= (len input)
                      (len (mv-nth 1 (,rep-fn ,@ver-args input))))
                  (and (equal (mv-nth 0 (,rep-fn ,@ver-args input))
                              nil)
                       (equal (mv-nth 1 (,rep-fn ,@ver-args input))
                              (nat-list-fix input))))
         :expand (,rep-fn ,@ver-args input)
         :use ((:instance ,elem-len-thm)
               (:instance ,rep-len-thm
                          (input (mv-nth 1 (,elem-fn ,@ver-args input)))))
         :disable (,elem-len-thm ,rep-len-thm))
       (defruled ,trees-thm
         (implies (and ,@hyps
                       (<= (len rest)
                           (len (mv-nth 1 ,call))))
                  (equal (mv-nth 0 ,call)
                         (abnf::tree-list-fix trees)))
         :induct (len trees)
         :enable (,@enable
                  tree-building
                  ,elem-tree-thm
                  ,none-thm)
         :disable tree-matching-openers)
       (defruled ,append-thm
         (implies (and ,@hyps)
                  (equal (mv-nth 1 ,call)
                         (mv-nth 1 (,rep-fn ,@ver-args rest))))
         :induct (len trees)
         :enable ,enable
         :disable tree-matching-openers)
       (defruled ,len-thm
         (implies (and ,@hyps)
                  (<= (len (mv-nth 1 ,call))
                      (len rest)))
         :rule-classes :linear
         :induct (len trees)
         :enable ,enable
         :disable tree-matching-openers)
       (defruled ,rest-thm
         (implies (and ,@hyps
                       (reserrp (mv-nth 0 (,elem-fn ,@ver-args rest))))
                  (equal (mv-nth 1 ,call)
                         (nat-list-fix rest)))
         :induct (len trees)
         :enable ,enable
         :disable tree-matching-openers))))

(def-lex-repetition-when-tree-list-match lex-*-whitespace-char
  lex-whitespace-char "whitespace-char")

(def-lex-repetition-when-tree-list-match lex-*-not-lf
  lex-not-lf "not-lf")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Whitespace.

(def-lex-when-tree-match lex-whitespace "whitespace" :at-most
  :enable (lex-whitespace-char-when-tree-match
           len-of-lex-*-whitespace-char-when-tree-list-match)
  :tree (lex-whitespace-char-tree-when-tree-match
         lex-*-whitespace-char-trees-when-tree-list-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Line comments.

; Each of the three functions takes the characters up to the next line feed,
; so it leaves at most the remaining input.

(def-lex-when-tree-match lex-inner-line-doc "inner-line-doc" :at-most
  :enable (len-of-lex-*-not-lf-when-tree-list-match)
  :tree (lex-*-not-lf-trees-when-tree-list-match))

(def-lex-when-tree-match lex-outer-line-doc "outer-line-doc" :at-most
  :enable (inline-groups
           lex-not-slash-lf-when-tree-match
           len-of-lex-*-not-lf-when-tree-list-match)
  :tree (lex-not-slash-lf-tree-when-tree-match
         lex-*-not-lf-trees-when-tree-list-match))

; In a plain line comment, a second // may follow the first:
; there the function for the character after the first // fails,
; since that character is a slash.

(defruled lex-not-slash-bang-lf-when-slash
  (implies (and (consp input)
                (equal (car input) #x2f))
           (reserrp (mv-nth 0 (lex-not-slash-bang-lf input))))
  :enable (lex-not-slash-bang-lf
           abnf::parse-next))

(def-lex-when-tree-match lex-line-comment "line-comment" :at-most
  :enable (inline-groups
           lex-not-slash-bang-lf-when-tree-match
           lex-not-slash-bang-lf-when-slash
           len-of-lex-*-not-lf-when-tree-list-match)
  :tree (lex-not-slash-bang-lf-tree-when-tree-match
         lex-*-not-lf-trees-when-tree-list-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Punctuation and delimiters.

; The function for punctuation tries a list of strings in order,
; with the longer strings first,
; so on a punctuation string it takes that string or a longer one.
; We prove that for any list of strings without letters
; that is in order of length, longest first:
; if the input starts with (the codes of) a string of the list,
; the string that is taken is that one or an earlier one,
; which is at least as long.

(local
 (defun punctuation-strings-p (strings)
   (or (atom strings)
       (and (stringp (car strings))
            (caseless-chars-p (str::explode (car strings)))
            (or (atom (cdr strings))
                (and (stringp (cadr strings))
                     (<= (len (str::explode (cadr strings)))
                         (len (str::explode (car strings))))))
            (punctuation-strings-p (cdr strings))))))

(local
 (defun punctuation-strings-codes (strings)
   (if (atom strings)
       nil
     (cons (acl2::chars=>nats (str::explode (car strings)))
           (punctuation-strings-codes (cdr strings))))))

(defruledl len-of-car-when-punctuation-strings-p
  (implies (and (punctuation-strings-p strings)
                (member-equal codes (punctuation-strings-codes strings)))
           (<= (len codes)
               (len (str::explode (car strings)))))
  :rule-classes :linear
  :induct (punctuation-strings-p strings)
  :enable (punctuation-strings-p
           punctuation-strings-codes
           member-equal))

(defruledl lex-punctuation-cascade-of-append
  (implies (and (punctuation-strings-p strings)
                (member-equal codes (punctuation-strings-codes strings)))
           (b* (((mv tree1 rest1)
                 (lex-punctuation-cascade strings (append codes rest))))
             (and (not (reserrp tree1))
                  (<= (len rest1) (len rest)))))
  :rule-classes
  ((:rewrite
    :corollary
    (implies (and (punctuation-strings-p strings)
                  (member-equal codes (punctuation-strings-codes strings)))
             (not (reserrp (mv-nth 0 (lex-punctuation-cascade
                                      strings (append codes rest)))))))
   (:linear
    :corollary
    (implies (and (punctuation-strings-p strings)
                  (member-equal codes (punctuation-strings-codes strings)))
             (<= (len (mv-nth 1 (lex-punctuation-cascade
                                 strings (append codes rest))))
                 (len rest)))))
  :induct (punctuation-strings-p strings)
  :enable (punctuation-strings-p
           punctuation-strings-codes
           member-equal
           lex-punctuation-cascade
           lex-punctuation-string
           abnf::parse-ichars
           parse-ichars-aux-when-caseless-chars
           len-of-car-when-punctuation-strings-p
           abnf::not-reserrp-when-treep
           nfix))

; For the companion, the function is run on each of the punctuation strings:
; where it takes a longer string, it goes into the remaining input.

(def-lex-when-tree-match lex-punctuation "punctuation" :at-most
  :enable (lex-punctuation-cascade-of-append)
  :tree-only (lex-punctuation-cascade
              lex-punctuation-string
              nfix))

(def-lex-when-tree-match lex-delimiter "delimiter" :exact
  :enable (abnf::parse-next nfix)
  :tree t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The first character of the string of a tree.

; Where a lexing function tries alternatives in order,
; the proofs need to know that the earlier alternatives fail
; on the string of a tree for a later one.
; For that, these rules give the first character of
; the strings of trees that match certain rules,
; and say on which first characters certain functions fail.

(defmacro def-first-of-tree->string (rule fact &key name linear enable)
  (b* ((rule (if (stringp rule) rule (acl2::string-append-lst rule)))
       (thm (or name
                (acl2::packn-pos
                 (list 'first-of-tree->string-when-
                       (acl2::string-upcase rule))
                 'lex-whitespace-char)))
       (first '(car (abnf::tree->string tree))))
    `(defruled ,thm
       (implies (cst-matchp tree ,rule)
                (and (consp (abnf::tree->string tree))
                     ,(subst first 'first fact)
                     ,@(and linear (list (subst first 'first linear)))))
       :rule-classes
       ,(if linear
            `((:rewrite
               :corollary (implies (cst-matchp tree ,rule)
                                   (and (consp (abnf::tree->string tree))
                                        ,(subst first 'first fact))))
              (:linear
               :corollary (implies (cst-matchp tree ,rule)
                                   ,(subst first 'first linear))))
          :rewrite)
       :enable (tree-matching ,@enable)
       :expand ((:free (element rules)
                 (abnf::tree-match-element-p tree element rules))
                (abnf::tree-terminatedp tree)))))

(def-first-of-tree->string "dquote" (equal first #x22))
(def-first-of-tree->string "lf" (equal first #xa))
(def-first-of-tree->string "dec-digit"
  (natp first)
  :linear (and (<= #x30 first) (<= first #x39)))
(def-first-of-tree->string "oct-digit"
  (natp first)
  :linear (and (<= #x30 first) (<= first #x37)))
(def-first-of-tree->string "nonzero-hex-digit"
  (and (natp first) (not (equal first #x30))))

(defruled lex-dec-digit-when-not-dec-digit
  (implies (and (consp input)
                (natp (car input))
                (not (and (<= #x30 (car input))
                          (<= (car input) #x39))))
           (reserrp (mv-nth 0 (lex-dec-digit input))))
  :enable (lex-dec-digit
           abnf::parse-next
           nfix))

(defruled lex-nonzero-hex-digit-when-zero
  (implies (and (consp input)
                (equal (car input) #x30))
           (reserrp (mv-nth 0 (lex-nonzero-hex-digit input))))
  :enable (lex-nonzero-hex-digit
           abnf::parse-next))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Hexadecimal digits, and escapes.

(def-lex-when-tree-match lex-hex-digit "hex-digit" :exact
  :enable (lex-dec-digit-when-tree-match
           lex-dec-digit-when-not-dec-digit
           first-of-tree->string-when-dec-digit
           abnf::parse-next
           nfix)
  :tree (lex-dec-digit-tree-when-tree-match))

(def-lex-when-tree-match lex-quote-escape "quote-escape" :exact
  :enable (lex-dquote-when-tree-match
           first-of-tree->string-when-dquote)
  :tree (lex-dquote-tree-when-tree-match))

(def-lex-when-tree-match lex-ascii-escape "ascii-escape" :exact
  :enable (lex-oct-digit-when-tree-match
           lex-hex-digit-when-tree-match)
  :tree (lex-oct-digit-tree-when-tree-match
         lex-hex-digit-tree-when-tree-match))

(def-lex-when-tree-match lex-byte-escape "byte-escape" :exact
  :enable (lex-hex-digit-when-tree-match
           lex-dquote-when-tree-match
           first-of-tree->string-when-dquote)
  :tree (lex-hex-digit-tree-when-tree-match
         lex-dquote-tree-when-tree-match))

(def-lex-when-tree-match lex-c-byte-escape "c-byte-escape" :exact
  :enable (inline-groups
           lex-nonzero-hex-digit-when-tree-match
           lex-nonzero-hex-digit-when-zero
           lex-hex-digit-when-tree-match
           lex-dquote-when-tree-match
           first-of-tree->string-when-dquote)
  :tree (lex-nonzero-hex-digit-tree-when-tree-match
         lex-hex-digit-tree-when-tree-match
         lex-dquote-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Unicode escapes.

; A unicode escape has one to six groups,
; each a hexadecimal digit followed by underscores.
; A group is followed by another group or by the closing brace,
; neither of which starts with an underscore,
; so the function for a group leaves exactly what follows it.
; The function for the escape fails if the value is not valid [SC9],
; which the rule does not say;
; so its theorem is about the remaining input when it does not fail.

(defruled lex-underscore-when-not-underscore
  (implies (not (and (consp input)
                     (equal (car input) #x5f)))
           (reserrp (mv-nth 0 (lex-underscore input))))
  :enable (lex-underscore
           parse-ichars-when-caseless-chars
           prefixp
           nfix)
  :expand (nat-list-fix input))

(defruled lex-hex-digit-when-not-hex-digit
  (implies (and (consp input)
                (natp (car input))
                (not (and (<= #x30 (car input)) (<= (car input) #x39)))
                (not (and (<= #x41 (car input)) (<= (car input) #x46)))
                (not (and (<= #x61 (car input)) (<= (car input) #x66))))
           (reserrp (mv-nth 0 (lex-hex-digit input))))
  :enable (lex-hex-digit
           lex-dec-digit-when-not-dec-digit
           abnf::parse-next
           nfix))

(def-first-of-tree->string "hex-digit"
  (and (natp first) (not (equal first #x5f)))
  :enable (first-of-tree->string-when-dec-digit))

(def-lex-when-tree-match lex-underscore "\"_\"" :exact
  :tree t)

(def-lex-repetition-when-tree-list-match lex-*-underscore
  lex-underscore "\"_\"")

(def-lex-when-tree-match lex-hex-digit-underscores "( hex-digit *\"_\" )"
  :exact
  :hyp (reserrp (mv-nth 0 (lex-underscore rest)))
  :enable (lex-hex-digit-when-tree-match
           lex-*-underscore-when-tree-list-match)
  :tree (lex-hex-digit-tree-when-tree-match
         lex-*-underscore-trees-when-tree-list-match))

(def-first-of-tree->string "( hex-digit *\"_\" )"
  (and (natp first) (not (equal first #x5f)))
  :name first-of-tree->string-when-hex-digit-underscores
  :enable (first-of-tree->string-when-hex-digit))

(defruled lex-hex-digit-underscores-when-lex-hex-digit-fails
  (implies (reserrp (mv-nth 0 (lex-hex-digit input)))
           (reserrp (mv-nth 0 (lex-hex-digit-underscores input))))
  :enable lex-hex-digit-underscores)

; No underscore starts a list of groups followed by an input
; that does not start with an underscore.

(defruled lex-underscore-of-groups-when-lex-underscore-fails
  (implies (and (cst-list-elem-matchp trees "( hex-digit *\"_\" )")
                (reserrp (mv-nth 0 (lex-underscore rest))))
           (reserrp (mv-nth 0 (lex-underscore
                               (append (abnf::tree-list->string trees)
                                       rest)))))
  :cases ((consp trees))
  :enable (tree-matching
           lex-underscore-when-not-underscore
           first-of-tree->string-when-hex-digit-underscores)
  :disable tree-matching-openers)

(local
 (defun lex-unicode-escape-groups-induction (trees n)
   (if (or (atom trees) (zp n))
       (list trees n)
     (lex-unicode-escape-groups-induction (cdr trees) (1- n)))))

(defruled lex-unicode-escape-groups-when-tree-list-match
  (implies (and (cst-list-elem-matchp trees "( hex-digit *\"_\" )")
                (<= (len trees) (nfix n))
                (nat-listp rest)
                (reserrp (mv-nth 0 (lex-hex-digit rest)))
                (reserrp (mv-nth 0 (lex-underscore rest))))
           (equal (mv-nth 1 (lex-unicode-escape-groups
                             n (append (abnf::tree-list->string trees) rest)))
                  rest))
  :induct (lex-unicode-escape-groups-induction trees n)
  :enable (tree-matching
           lex-unicode-escape-groups
           lex-hex-digit-underscores-when-tree-match
           lex-hex-digit-underscores-when-lex-hex-digit-fails
           lex-underscore-of-groups-when-lex-underscore-fails
           nfix)
  :disable (tree-matching-openers
            tree-list->string-when-consp)
  :expand ((:free (input) (lex-unicode-escape-groups n input))
           (abnf::tree-list->string trees)))

(defruled lex-unicode-escape-groups-trees-when-tree-list-match
  (implies (and (cst-list-elem-matchp trees "( hex-digit *\"_\" )")
                (<= (len trees) (nfix n))
                (nat-listp rest)
                (reserrp (mv-nth 0 (lex-hex-digit rest)))
                (reserrp (mv-nth 0 (lex-underscore rest))))
           (equal (mv-nth 0 (lex-unicode-escape-groups
                             n (append (abnf::tree-list->string trees) rest)))
                  (abnf::tree-list-fix trees)))
  :induct (lex-unicode-escape-groups-induction trees n)
  :enable (tree-matching
           tree-building
           lex-unicode-escape-groups
           lex-hex-digit-underscores-when-tree-match
           lex-hex-digit-underscores-tree-when-tree-match
           lex-hex-digit-underscores-when-lex-hex-digit-fails
           lex-underscore-of-groups-when-lex-underscore-fails
           nfix)
  :disable (tree-matching-openers
            tree-list->string-when-consp)
  :expand ((:free (input) (lex-unicode-escape-groups n input))
           (abnf::tree-list->string trees)))

; A list of trees matches a repetition of one to six elements
; exactly when it has one to six trees and each matches the element.

(defruled tree-list-match-repetition-p-of-1-to-6-repetitions
  (implies (and (syntaxp (quotep rep))
                (equal (abnf::repetition->range rep)
                       (abnf::repeat-range 1 (abnf::nati-finite 6))))
           (equal (abnf::tree-list-match-repetition-p trees rep rules)
                  (and (consp trees)
                       (<= (len trees) 6)
                       (abnf::tree-match-element-p
                        (car trees) (abnf::repetition->element rep) rules)
                       (abnf::tree-list-match-element-p
                        (cdr trees) (abnf::repetition->element rep) rules))))
  :enable (abnf::tree-list-match-repetition-p
           abnf::numrep-match-repeat-range-p
           nfix)
  :expand (abnf::tree-list-match-element-p
           trees (abnf::repetition->element rep) rules))

(def-lex-when-tree-match lex-unicode-escape "unicode-escape" :exact-if-ok
  :enable (tree-list-match-repetition-p-of-1-to-6-repetitions
           lex-hex-digit-underscores-when-tree-match
           lex-unicode-escape-groups-when-tree-list-match
           lex-underscore-of-groups-when-lex-underscore-fails
           lex-underscore-when-not-underscore
           lex-hex-digit-when-not-hex-digit
           first-of-tree->string-when-hex-digit-underscores)
  :tree (lex-hex-digit-underscores-tree-when-tree-match
         lex-unicode-escape-groups-trees-when-tree-list-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; String continuations.

; The function takes the whole run of skipped whitespace after the line feed,
; so it leaves at most the remaining input,
; and exactly that if the remaining input does not start with
; a character of that kind.

(def-lex-repetition-when-tree-list-match lex-*-skipped-whitespace-char
  lex-skipped-whitespace-char "skipped-whitespace-char")

(def-lex-when-tree-match lex-string-continue "string-continue" :at-most
  :enable (lex-lf-when-tree-match
           len-of-lex-*-skipped-whitespace-char-when-tree-list-match)
  :tree (lex-lf-tree-when-tree-match
         lex-*-skipped-whitespace-char-trees-when-tree-list-match))

(def-lex-when-tree-match lex-string-continue "string-continue" :exact
  :name lex-string-continue-when-tree-match-exact
  :hyp (reserrp (mv-nth 0 (lex-skipped-whitespace-char rest)))
  :enable (lex-lf-when-tree-match
           lex-*-skipped-whitespace-char-when-tree-list-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The items of character and string literals.

; An item is a single character or one of several escapes,
; and the function for an item tries them in order.
; Every escape starts with a backslash,
; which is not a character of a literal,
; and the escapes differ in their second character.
; The following rules say that:
; for the trees, what the first two characters of their strings are;
; for the functions, on which first two characters they fail.

(defmacro def-first-two-of-tree->string (rule seconds &key enable)
  (b* ((thm (acl2::packn-pos
             (list 'first-two-of-tree->string-when-
                   (acl2::string-upcase rule))
             'lex-whitespace-char))
       (string '(abnf::tree->string tree)))
    `(defruled ,thm
       (implies (cst-matchp tree ,rule)
                (and (consp ,string)
                     (consp (cdr ,string))
                     (equal (car ,string) #x5c)
                     (member-equal (car (cdr ,string)) ',seconds)))
       :rule-classes
       ((:rewrite
         :corollary (implies (cst-matchp tree ,rule)
                             (and (consp ,string)
                                  (consp (cdr ,string))
                                  (equal (car ,string) #x5c))))
        (:rewrite
         :corollary (implies (and (cst-matchp tree ,rule)
                                  (syntaxp (quotep code))
                                  (not (member-equal code ',seconds)))
                             (equal (equal (car (cdr ,string)) code)
                                    nil))))
       :enable (tree-matching
                member-equal
                ,@enable)
       :expand ((:free (element rules)
                 (abnf::tree-match-element-p tree element rules))
                (abnf::tree-terminatedp tree)))))

(def-first-two-of-tree->string "quote-escape" (#x27 #x22)
  :enable (first-of-tree->string-when-dquote))
(def-first-two-of-tree->string "ascii-escape"
  (#x78 #x6e #x72 #x74 #x5c #x30))
(def-first-two-of-tree->string "byte-escape"
  (#x78 #x6e #x72 #x74 #x5c #x30 #x27 #x22)
  :enable (first-of-tree->string-when-dquote))
(def-first-two-of-tree->string "c-byte-escape"
  (#x78 #x6e #x72 #x74 #x5c #x27 #x22)
  :enable (first-of-tree->string-when-dquote))
(def-first-two-of-tree->string "unicode-escape" (#x75))
(def-first-two-of-tree->string "string-continue" (#xa)
  :enable (first-of-tree->string-when-lf))

(defmacro def-lex-fails-when-backslash (fn)
  `(defruled ,(acl2::packn-pos (list fn '-when-backslash) fn)
     (implies (and (consp input)
                   (equal (car input) #x5c))
              (reserrp (mv-nth 0 (,fn input))))
     :enable (,fn abnf::parse-next)))

(def-lex-fails-when-backslash lex-char-literal-char)
(def-lex-fails-when-backslash lex-string-literal-char)
(def-lex-fails-when-backslash lex-c-string-literal-char)
(def-lex-fails-when-backslash lex-ascii-for-char)
(def-lex-fails-when-backslash lex-ascii-for-string)

(defmacro def-lex-fails-when-second (fn seconds &key enable)
  `(defruled ,(acl2::packn-pos (list fn '-when-second-differs) fn)
     (implies (and (nat-listp input)
                   (consp input)
                   (consp (cdr input))
                   (not (member-equal (car (cdr input)) ',seconds)))
              (reserrp (mv-nth 0 (,fn input))))
     :enable (,fn
              parse-ichars-when-caseless-chars
              parse-schars-is-prefix-match
              prefixp
              member-equal
              ,@enable)))

(def-lex-fails-when-second lex-quote-escape (#x27 #x22)
  :enable (lex-dquote abnf::parse-next nfix))
(def-lex-fails-when-second lex-ascii-escape
  (#x78 #x6e #x72 #x74 #x5c #x30))
(def-lex-fails-when-second lex-byte-escape
  (#x78 #x6e #x72 #x74 #x5c #x30 #x27 #x22)
  :enable (lex-dquote abnf::parse-next nfix))
(def-lex-fails-when-second lex-c-byte-escape
  (#x78 #x6e #x72 #x74 #x5c #x27 #x22)
  :enable (lex-dquote abnf::parse-next nfix))
(def-lex-fails-when-second lex-unicode-escape (#x75))
(def-lex-fails-when-second lex-c-unicode-escape (#x75)
  :enable (lex-unicode-escape-when-second-differs))
(def-lex-fails-when-second lex-string-continue (#xa)
  :enable (lex-lf abnf::parse-next nfix))

; The items of a character literal and of a byte literal.

(def-lex-when-tree-match lex-char-literal-item
  "( char-literal-char / quote-escape / ascii-escape / unicode-escape )"
  :exact-if-ok
  :hyp (nat-listp rest)
  :enable (lex-char-literal-char-when-tree-match
           lex-quote-escape-when-tree-match
           lex-ascii-escape-when-tree-match
           lex-unicode-escape-when-tree-match
           lex-char-literal-char-when-backslash
           lex-quote-escape-when-second-differs
           lex-ascii-escape-when-second-differs
           first-two-of-tree->string-when-quote-escape
           first-two-of-tree->string-when-ascii-escape
           first-two-of-tree->string-when-unicode-escape)
  :tree (lex-char-literal-char-tree-when-tree-match
         lex-quote-escape-tree-when-tree-match
         lex-ascii-escape-tree-when-tree-match
         lex-unicode-escape-tree-when-tree-match))

(def-lex-when-tree-match lex-byte-literal-item
  "( ascii-for-char / byte-escape )"
  :exact
  :enable (lex-ascii-for-char-when-tree-match
           lex-byte-escape-when-tree-match
           lex-ascii-for-char-when-backslash
           first-two-of-tree->string-when-byte-escape)
  :tree (lex-ascii-for-char-tree-when-tree-match
         lex-byte-escape-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers and suffixes.

; The theorems for the characters of identifiers
; are the only ones here that depend on which characters those are;
; the theorems for identifiers and suffixes are proved from them.
; The rules for the non-ASCII characters of identifiers
; allow every non-ASCII character,
; and the lexer takes one only if it has the property
; that the side condition [SC4] requires of it.
; So these theorems, and the ones proved from them,
; have that side condition as a hypothesis on the tree.

(defruled lex-ascii-letter-when-not-letter
  (implies (and (consp input)
                (natp (car input))
                (not (and (<= #x41 (car input)) (<= (car input) #x5a)))
                (not (and (<= #x61 (car input)) (<= (car input) #x7a))))
           (reserrp (mv-nth 0 (lex-ascii-letter input))))
  :enable (lex-ascii-letter
           abnf::parse-next
           nfix))

(defruled lex-non-ascii-identifier-start-when-ascii
  (implies (and (consp input)
                (natp (car input))
                (< (car input) #x80))
           (reserrp (mv-nth 0 (lex-non-ascii-identifier-start ver input))))
  :enable (lex-non-ascii-identifier-start
           abnf::parse-next
           nfix))

(defruled lex-non-ascii-identifier-continue-when-ascii
  (implies (and (consp input)
                (natp (car input))
                (< (car input) #x80))
           (reserrp (mv-nth 0 (lex-non-ascii-identifier-continue ver input))))
  :enable (lex-non-ascii-identifier-continue
           abnf::parse-next
           nfix))

(def-first-of-tree->string "non-ascii-identifier-start"
  (natp first)
  :linear (<= #x80 first))

(def-first-of-tree->string "non-ascii-identifier-continue"
  (natp first)
  :linear (<= #x80 first))

(def-lex-when-tree-match lex-non-ascii-identifier-start
  "non-ascii-identifier-start"
  :exact
  :sc4 t
  :enable (abnf::parse-next
           nfix
           identifier-char-cst-okp
           identifier-start-code-p)
  :use (:instance identifier-char-cst-okp-when-cst-identifier-chars-okp)
  :tree t)

(def-lex-when-tree-match lex-non-ascii-identifier-continue
  "non-ascii-identifier-continue"
  :exact
  :sc4 t
  :enable (abnf::parse-next
           nfix
           identifier-char-cst-okp
           identifier-continue-code-p)
  :use (:instance identifier-char-cst-okp-when-cst-identifier-chars-okp)
  :tree t)

(def-lex-when-tree-match lex-identifier-start "identifier-start" :exact
  :sc4 t
  :enable (lex-ascii-letter-when-tree-match
           lex-non-ascii-identifier-start-when-tree-match
           lex-ascii-letter-when-not-letter
           first-of-tree->string-when-non-ascii-identifier-start)
  :tree (lex-ascii-letter-tree-when-tree-match
         lex-non-ascii-identifier-start-tree-when-tree-match))

(defruled lex-identifier-start-when-ascii-and-not-letter
  (implies (and (consp input)
                (natp (car input))
                (< (car input) #x80)
                (not (and (<= #x41 (car input)) (<= (car input) #x5a)))
                (not (and (<= #x61 (car input)) (<= (car input) #x7a))))
           (reserrp (mv-nth 0 (lex-identifier-start ver input))))
  :enable (lex-identifier-start
           lex-ascii-letter-when-not-letter
           lex-non-ascii-identifier-start-when-ascii))

(defruled parse-ichars-of-underscore-when-not-underscore
  (implies (not (and (consp input)
                     (equal (car input) #x5f)))
           (reserrp (mv-nth 0 (abnf::parse-ichars "_" input))))
  :enable (parse-ichars-when-caseless-chars
           prefixp
           nfix)
  :expand (nat-list-fix input))

(def-lex-when-tree-match lex-identifier-continue "identifier-continue" :exact
  :sc4 t
  :enable (lex-ascii-letter-when-tree-match
           lex-dec-digit-when-tree-match
           lex-non-ascii-identifier-continue-when-tree-match
           lex-ascii-letter-when-not-letter
           lex-dec-digit-when-not-dec-digit
           parse-ichars-of-underscore-when-not-underscore
           first-of-tree->string-when-dec-digit
           first-of-tree->string-when-non-ascii-identifier-continue)
  :tree (lex-ascii-letter-tree-when-tree-match
         lex-dec-digit-tree-when-tree-match
         lex-non-ascii-identifier-continue-tree-when-tree-match))

(def-lex-repetition-when-tree-list-match lex-*-identifier-continue
  lex-identifier-continue "identifier-continue"
  :sc4 t)

(def-lex-when-tree-match lex-identifier-or-keyword "identifier-or-keyword"
  :at-most
  :sc4 t
  :enable (lex-identifier-start-when-tree-match
           lex-identifier-start-when-ascii-and-not-letter
           lex-identifier-continue-when-tree-match
           len-of-lex-*-identifier-continue-when-tree-list-match)
  :tree (lex-identifier-start-tree-when-tree-match
         lex-identifier-continue-tree-when-tree-match
         lex-*-identifier-continue-trees-when-tree-list-match))

(def-lex-when-tree-match lex-suffix "suffix" :at-most
  :sc4 t
  :enable (lex-identifier-or-keyword-when-tree-match)
  :tree (lex-identifier-or-keyword-tree-when-tree-match))

(def-lex-when-tree-match lex-option-suffix "[ suffix ]" :at-most
  :sc4 t
  :enable (lex-suffix-when-tree-match)
  :tree (lex-suffix-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters of identifiers.

; The string of a tree for an identifier or keyword consists of
; letters, digits, underscores, and non-ASCII characters:
; this is what the rules alone say, without the side condition [SC4].
; So such a string has none of the characters
; by which the lexer tells other tokens from identifiers:
; quotes, "#", and the characters of punctuation.

(define identifier-like-code-p (code)
  :returns (yes/no booleanp)
  :parents (lexer-tree-completeness)
  :short "Recognize the characters that the rules allow in identifiers:
          ASCII letters, digits, the underscore, and non-ASCII characters."
  (and (natp code)
       (or (and (<= #x30 code) (<= code #x39)) ; 0-9
           (and (<= #x41 code) (<= code #x5a)) ; A-Z
           (and (<= #x61 code) (<= code #x7a)) ; a-z
           (equal code #x5f) ; _
           (<= #x80 code)))) ; non-ASCII

(define identifier-like-codes-p (codes)
  :returns (yes/no booleanp)
  :parents (lexer-tree-completeness)
  :short "Recognize the lists of characters that the rules allow in identifiers
          (see @(tsee identifier-like-code-p))."
  (or (atom codes)
      (and (identifier-like-code-p (car codes))
           (identifier-like-codes-p (cdr codes))))

  ///

  (defruled identifier-like-codes-p-of-append
    (equal (identifier-like-codes-p (append x y))
           (and (identifier-like-codes-p x)
                (identifier-like-codes-p y)))
    :induct (len x)
    :enable (append (:induction len)))

  (defruled identifier-like-codes-p-of-cons
    (equal (identifier-like-codes-p (cons x y))
           (and (identifier-like-code-p x)
                (identifier-like-codes-p y))))

  (defruled identifier-like-codes-p-of-nil
    (identifier-like-codes-p nil))

  (defruled identifier-like-codes-p-when-len-is-1
    (implies (equal (len x) 1)
             (equal (identifier-like-codes-p x)
                    (identifier-like-code-p (car x))))
    :enable len
    :disable acl2::len-of-cdr
    :expand ((identifier-like-codes-p x)
             (identifier-like-codes-p (cdr x)))))

(defmacro def-identifier-like-codes-when-tree-match (rule &key enable)
  `(defruled ,(acl2::packn-pos (list 'identifier-like-codes-p-when-
                                     (acl2::string-upcase rule))
                               'lex-whitespace-char)
     (implies (cst-matchp tree ,rule)
              (identifier-like-codes-p (abnf::tree->string tree)))
     :enable (tree-matching
              identifier-like-codes-p-of-append
              identifier-like-codes-p-of-cons
              identifier-like-codes-p-of-nil
              identifier-like-codes-p-when-len-is-1
              identifier-like-code-p
              ,@enable)
     :expand ((:free (element rules)
               (abnf::tree-match-element-p tree element rules))
              (abnf::tree-terminatedp tree))))

(def-identifier-like-codes-when-tree-match "ascii-letter")
(def-identifier-like-codes-when-tree-match "dec-digit")
(def-identifier-like-codes-when-tree-match "non-ascii-identifier-start")
(def-identifier-like-codes-when-tree-match "non-ascii-identifier-continue")
(def-identifier-like-codes-when-tree-match "identifier-start"
  :enable (identifier-like-codes-p-when-ascii-letter
           identifier-like-codes-p-when-non-ascii-identifier-start))
(def-identifier-like-codes-when-tree-match "identifier-continue"
  :enable (identifier-like-codes-p-when-ascii-letter
           identifier-like-codes-p-when-dec-digit
           identifier-like-codes-p-when-non-ascii-identifier-continue))

(defruled identifier-like-codes-p-when-identifier-continue-list
  (implies (cst-list-elem-matchp trees "identifier-continue")
           (identifier-like-codes-p (abnf::tree-list->string trees)))
  :induct (len trees)
  :enable (tree-matching
           identifier-like-codes-p-of-append
           identifier-like-codes-p-of-nil
           identifier-like-codes-p-when-identifier-continue
           (:induction len))
  :disable tree-matching-openers)

(def-identifier-like-codes-when-tree-match "identifier-or-keyword"
  :enable (identifier-like-codes-p-when-identifier-start
           identifier-like-codes-p-when-identifier-continue
           identifier-like-codes-p-when-identifier-continue-list))

(def-first-of-tree->string "ascii-letter" (natp first))

(def-first-of-tree->string "identifier-start" (natp first)
  :enable (first-of-tree->string-when-ascii-letter
           first-of-tree->string-when-non-ascii-identifier-start))

(def-first-of-tree->string "identifier-or-keyword" (natp first)
  :enable (first-of-tree->string-when-identifier-start))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Raw identifiers and lifetimes.

; After the fixed characters at the start,
; these are identifiers or keywords,
; of which the functions take as much as they can.

(def-lex-when-tree-match lex-raw-identifier "raw-identifier" :at-most
  :sc4 t
  :enable (lex-identifier-or-keyword-when-tree-match)
  :tree (lex-identifier-or-keyword-tree-when-tree-match))

(def-lex-when-tree-match lex-raw-lifetime "raw-lifetime" :at-most
  :sc4 t
  :enable (lex-identifier-or-keyword-when-tree-match)
  :tree (lex-identifier-or-keyword-tree-when-tree-match))

; The function for lifetimes tries a raw lifetime first.
; On the string of a tree for a lifetime that is not raw, it finds one
; only if the lifetime is 'r and the remaining input starts with "#",
; since an identifier has no "#":
; then it takes more than the string of the tree.

(defruled lex-raw-lifetime-when-not-prefix
  (implies (not (prefixp '(#x27 #x72 #x23) (nat-list-fix input)))
           (reserrp (mv-nth 0 (lex-raw-lifetime ver input))))
  :enable (lex-raw-lifetime parse-schars-is-prefix-match))

(defruled len-of-lex-raw-lifetime-of-quote-and-identifier-like
  (implies (and (consp i)
                (identifier-like-codes-p i)
                (not (reserrp
                      (mv-nth 0 (lex-raw-lifetime
                                 ver (append '(#x27) (append i rest)))))))
           (< (len (mv-nth 1 (lex-raw-lifetime
                              ver (append '(#x27) (append i rest)))))
              (len rest)))
  :rule-classes :linear
  :cases ((consp (cdr i)))
  :expand ((identifier-like-codes-p i)
           (identifier-like-codes-p (cdr i)))
  :enable (lex-raw-lifetime
           parse-schars-is-prefix-match
           identifier-like-code-p
           append
           nthcdr
           len
           nfix)
  :disable (acl2::len-of-cdr
            len-of-lex-identifier-or-keyword-<)
  :use (:instance len-of-lex-identifier-or-keyword-<
                  (input (nthcdr 3 (append '(#x27) (append i rest))))))

; For the lifetime '_, the function looks for an identifier after the quote.
; An identifier that starts with an underscore has a second character,
; so if the function finds one there,
; it takes more than the string of the tree.

(defruled len-of-lex-identifier-or-keyword-when-underscore
  (implies (and (consp input)
                (equal (car input) #x5f)
                (not (reserrp (mv-nth 0 (lex-identifier-or-keyword ver input)))))
           (<= (+ 2 (len (mv-nth 1 (lex-identifier-or-keyword ver input))))
               (len input)))
  :rule-classes :linear
  :enable (lex-identifier-or-keyword
           lex-identifier-start-when-ascii-and-not-letter
           len-of-rest-of-parse-ichars-when-caseless-chars)
  :use ((:instance len-of-lex-identifier-continue-<
                   (input (mv-nth 1 (abnf::parse-ichars "_" input))))
        (:instance len-of-lex-*-identifier-continue-<=
                   (input (mv-nth 1 (lex-identifier-continue
                                     ver (mv-nth 1 (abnf::parse-ichars
                                                "_" input)))))))
  :disable (len-of-lex-identifier-continue-<
            len-of-lex-*-identifier-continue-<=))

(def-lex-when-tree-match lex-lifetime-token "lifetime-token" :at-most
  :sc4 t
  :enable (lex-raw-lifetime-when-tree-match
           lex-identifier-or-keyword-when-tree-match
           not-tree-match-element-p-of-rulename-when-leafterm
           lex-raw-lifetime-when-not-prefix
           len-of-lex-raw-lifetime-of-quote-and-identifier-like
           identifier-like-codes-p-when-identifier-or-keyword
           first-of-tree->string-when-identifier-or-keyword)
  :tree (lex-raw-lifetime-tree-when-tree-match
         lex-identifier-or-keyword-tree-when-tree-match
         len-of-lex-identifier-or-keyword-when-underscore))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Character literals and byte literals.

; The item and the closing quote fix where the literal ends
; except for the suffix, of which the function takes as much as it can.
; A character literal may hold a unicode escape,
; on which the function may fail [SC9].

(def-lex-when-tree-match lex-char-literal "char-literal" :at-most-if-ok
  :sc4 t
  :hyp (nat-listp rest)
  :enable (lex-char-literal-item-when-tree-match
           lex-option-suffix-when-tree-match)
  :tree (lex-char-literal-item-tree-when-tree-match
         lex-option-suffix-tree-when-tree-match))

(def-lex-when-tree-match lex-byte-literal "byte-literal" :at-most
  :sc4 t
  :enable (lex-byte-literal-item-when-tree-match
           lex-option-suffix-when-tree-match)
  :tree (lex-byte-literal-item-tree-when-tree-match
         lex-option-suffix-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; String literals.

; The body of a string literal is a list of items, up to the closing quote.
; An item fixes where it ends, except for a string continuation,
; which the function extends over all the skipped whitespace that follows.
; In a valid lexeme, the item after a string continuation
; does not start with such whitespace [SC13],
; so the function for an item leaves exactly what follows the item.
; If the function for an item fails on an item (an invalid unicode escape),
; the function for the list of items stops there, before a backslash,
; and the closing quote is not found:
; the function for the literal fails.

(deftheory check-tree-utilities
  '(abnf::check-tree-nonleaf?
    abnf::check-tree-nonleaf
    abnf::check-tree-nonleaf-1
    abnf::check-tree-nonleaf-1-1
    abnf::check-tree-list-list-1
    abnf::check-tree-list-1
    abnf::not-reserrp-when-treep
    abnf::not-reserrp-when-tree-listp
    abnf::not-reserrp-when-tree-list-listp))

(defruled lex-dquote-when-not-dquote
  (implies (not (and (consp input)
                     (equal (car input) #x22)))
           (reserrp (mv-nth 0 (lex-dquote input))))
  :enable (lex-dquote
           abnf::parse-next
           nfix))

(defruled lex-skipped-whitespace-char-when-not-skipped-whitespace
  (implies (not (and (consp input)
                     (member-equal (car input) '(#x9 #xa #xd #x20))))
           (reserrp (mv-nth 0 (lex-skipped-whitespace-char input))))
  :enable (lex-skipped-whitespace-char
           abnf::parse-next
           member-equal
           nfix))

(def-first-of-tree->string "string-literal-char"
  (and (natp first) (not (equal first #x22))))

(defmacro cst-list-elem-matchp+ (trees &rest strings)
  `(cst-list-elem-matchp ,trees ,(acl2::string-append-lst strings)))

(def-first-of-tree->string
  ("( string-literal-char / quote-escape / ascii-escape"
   " / unicode-escape / string-continue )")
  (not (equal first #x22))
  :name first-of-tree->string-when-string-literal-item
  :enable (first-of-tree->string-when-string-literal-char
           first-two-of-tree->string-when-quote-escape
           first-two-of-tree->string-when-ascii-escape
           first-two-of-tree->string-when-unicode-escape
           first-two-of-tree->string-when-string-continue))

(defruled lex-string-literal-item-when-dquote
  (implies (and (nat-listp input)
                (consp input)
                (equal (car input) #x22))
           (reserrp (mv-nth 0 (lex-string-literal-item input))))
  :enable (lex-string-literal-item
           lex-string-literal-char
           lex-quote-escape
           lex-ascii-escape
           lex-unicode-escape
           lex-string-continue
           abnf::parse-next
           parse-ichars-when-caseless-chars
           parse-schars-is-prefix-match
           prefixp))

(def-lex-when-tree-match lex-string-literal-item
  ("( string-literal-char / quote-escape / ascii-escape"
   " / unicode-escape / string-continue )")
  :exact-if-ok
  :hyp (and (nat-listp rest)
            (or (not (string-continue-item-cst-p tree))
                (reserrp (mv-nth 0 (lex-skipped-whitespace-char rest)))))
  :enable (lex-string-literal-char-when-tree-match
           lex-quote-escape-when-tree-match
           lex-ascii-escape-when-tree-match
           lex-unicode-escape-when-tree-match
           lex-string-continue-when-tree-match-exact
           lex-string-literal-char-when-backslash
           lex-quote-escape-when-second-differs
           lex-ascii-escape-when-second-differs
           lex-unicode-escape-when-second-differs
           lex-string-continue-when-second-differs
           first-two-of-tree->string-when-quote-escape
           first-two-of-tree->string-when-ascii-escape
           first-two-of-tree->string-when-unicode-escape
           first-two-of-tree->string-when-string-continue
           string-continue-item-cst-p
           check-tree-utilities
           cst-string-continue-nonleaf
           cst-string-continue-rulename)
  :tree (lex-string-literal-char-tree-when-tree-match
         lex-quote-escape-tree-when-tree-match
         lex-ascii-escape-tree-when-tree-match
         lex-unicode-escape-tree-when-tree-match
         lex-string-continue-tree-when-tree-match))

(defruled lex-*-string-literal-item-when-tree-list-match
  (implies
   (and (cst-list-elem-matchp+
         trees
         "( string-literal-char / quote-escape / ascii-escape"
         " / unicode-escape / string-continue )")
        (abnf::tree-listp trees)
        (string-continues-maximal-p trees)
        (nat-listp rest)
        (consp rest)
        (equal (car rest) #x22)
        (not (reserrp
              (mv-nth 0 (lex-dquote
                         (mv-nth 1 (lex-*-string-literal-item
                                    (append (abnf::tree-list->string trees)
                                            rest))))))))
   (equal (mv-nth 1 (lex-*-string-literal-item
                     (append (abnf::tree-list->string trees) rest)))
          rest))
  :induct (len trees)
  :enable (tree-matching
           lex-*-string-literal-item
           lex-string-literal-item-when-tree-match
           lex-string-literal-item-when-dquote
           lex-dquote-when-not-dquote
           lex-skipped-whitespace-char-when-not-skipped-whitespace
           first-of-tree->string-when-string-literal-item
           string-continues-maximal-p
           prefixp
           member-equal
           (:induction len))
  :disable tree-matching-openers
  :expand ((string-continues-maximal-p trees)
           (lex-*-string-literal-item rest)
           (lex-*-string-literal-item
            (append (abnf::tree->string (car trees)) rest))
           (lex-*-string-literal-item
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) rest)))))

(defruled lex-*-string-literal-item-trees-when-tree-list-match
  (implies
   (and (cst-list-elem-matchp+
         trees
         "( string-literal-char / quote-escape / ascii-escape"
         " / unicode-escape / string-continue )")
        (abnf::tree-listp trees)
        (string-continues-maximal-p trees)
        (nat-listp rest)
        (consp rest)
        (equal (car rest) #x22)
        (not (reserrp
              (mv-nth 0 (lex-dquote
                         (mv-nth 1 (lex-*-string-literal-item
                                    (append (abnf::tree-list->string trees)
                                            rest))))))))
   (equal (mv-nth 0 (lex-*-string-literal-item
                     (append (abnf::tree-list->string trees) rest)))
          trees))
  :induct (len trees)
  :enable (tree-matching
           tree-building
           lex-*-string-literal-item
           lex-string-literal-item-when-tree-match
           lex-string-literal-item-tree-when-tree-match
           lex-string-literal-item-when-dquote
           lex-dquote-when-not-dquote
           lex-skipped-whitespace-char-when-not-skipped-whitespace
           first-of-tree->string-when-string-literal-item
           string-continues-maximal-p
           prefixp
           member-equal
           (:induction len))
  :disable tree-matching-openers
  :expand ((string-continues-maximal-p trees)
           (lex-*-string-literal-item rest)
           (lex-*-string-literal-item
            (append (abnf::tree->string (car trees)) rest))
           (lex-*-string-literal-item
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) rest)))))

(def-lex-when-tree-match lex-string-literal "string-literal" :at-most-if-ok
  :sc4 t
  :hyp (and (nat-listp rest)
            (string-continues-maximal-p
             (cadr (abnf::tree-nonleaf->branches tree))))
  :enable (lex-dquote-when-tree-match
           first-of-tree->string-when-dquote
           lex-*-string-literal-item-when-tree-list-match
           lex-option-suffix-when-tree-match)
  :tree (lex-dquote-tree-when-tree-match
         lex-*-string-literal-item-trees-when-tree-list-match
         lex-option-suffix-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Byte string literals.

; These are as string literals, without unicode escapes.

(def-first-of-tree->string "ascii-for-string"
  (and (natp first) (not (equal first #x22))))

(def-first-of-tree->string
  "( ascii-for-string / byte-escape / string-continue )"
  (not (equal first #x22))
  :name first-of-tree->string-when-byte-string-literal-item
  :enable (first-of-tree->string-when-ascii-for-string
           first-two-of-tree->string-when-byte-escape
           first-two-of-tree->string-when-string-continue))

(defruled lex-byte-string-literal-item-when-dquote
  (implies (and (nat-listp input)
                (consp input)
                (equal (car input) #x22))
           (reserrp (mv-nth 0 (lex-byte-string-literal-item input))))
  :enable (lex-byte-string-literal-item
           lex-ascii-for-string
           lex-byte-escape
           lex-string-continue
           abnf::parse-next
           parse-ichars-when-caseless-chars
           parse-schars-is-prefix-match
           prefixp))

(def-lex-when-tree-match lex-byte-string-literal-item
  "( ascii-for-string / byte-escape / string-continue )"
  :exact-if-ok
  :hyp (and (nat-listp rest)
            (or (not (string-continue-item-cst-p tree))
                (reserrp (mv-nth 0 (lex-skipped-whitespace-char rest)))))
  :enable (lex-ascii-for-string-when-tree-match
           lex-byte-escape-when-tree-match
           lex-string-continue-when-tree-match-exact
           lex-ascii-for-string-when-backslash
           lex-byte-escape-when-second-differs
           lex-string-continue-when-second-differs
           first-two-of-tree->string-when-byte-escape
           first-two-of-tree->string-when-string-continue
           string-continue-item-cst-p
           check-tree-utilities
           cst-string-continue-nonleaf
           cst-string-continue-rulename)
  :tree (lex-ascii-for-string-tree-when-tree-match
         lex-byte-escape-tree-when-tree-match
         lex-string-continue-tree-when-tree-match))

(defruled lex-*-byte-string-literal-item-when-tree-list-match
  (implies
   (and (cst-list-elem-matchp
         trees
         "( ascii-for-string / byte-escape / string-continue )")
        (abnf::tree-listp trees)
        (string-continues-maximal-p trees)
        (nat-listp rest)
        (consp rest)
        (equal (car rest) #x22)
        (not (reserrp
              (mv-nth 0 (lex-dquote
                         (mv-nth 1 (lex-*-byte-string-literal-item
                                    (append (abnf::tree-list->string trees)
                                            rest))))))))
   (equal (mv-nth 1 (lex-*-byte-string-literal-item
                     (append (abnf::tree-list->string trees) rest)))
          rest))
  :induct (len trees)
  :enable (tree-matching
           lex-*-byte-string-literal-item
           lex-byte-string-literal-item-when-tree-match
           lex-byte-string-literal-item-when-dquote
           lex-dquote-when-not-dquote
           lex-skipped-whitespace-char-when-not-skipped-whitespace
           first-of-tree->string-when-byte-string-literal-item
           string-continues-maximal-p
           prefixp
           member-equal
           (:induction len))
  :disable tree-matching-openers
  :expand ((string-continues-maximal-p trees)
           (lex-*-byte-string-literal-item rest)
           (lex-*-byte-string-literal-item
            (append (abnf::tree->string (car trees)) rest))
           (lex-*-byte-string-literal-item
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) rest)))))

(defruled lex-*-byte-string-literal-item-trees-when-tree-list-match
  (implies
   (and (cst-list-elem-matchp
         trees
         "( ascii-for-string / byte-escape / string-continue )")
        (abnf::tree-listp trees)
        (string-continues-maximal-p trees)
        (nat-listp rest)
        (consp rest)
        (equal (car rest) #x22)
        (not (reserrp
              (mv-nth 0 (lex-dquote
                         (mv-nth 1 (lex-*-byte-string-literal-item
                                    (append (abnf::tree-list->string trees)
                                            rest))))))))
   (equal (mv-nth 0 (lex-*-byte-string-literal-item
                     (append (abnf::tree-list->string trees) rest)))
          trees))
  :induct (len trees)
  :enable (tree-matching
           tree-building
           lex-*-byte-string-literal-item
           lex-byte-string-literal-item-when-tree-match
           lex-byte-string-literal-item-tree-when-tree-match
           lex-byte-string-literal-item-when-dquote
           lex-dquote-when-not-dquote
           lex-skipped-whitespace-char-when-not-skipped-whitespace
           first-of-tree->string-when-byte-string-literal-item
           string-continues-maximal-p
           prefixp
           member-equal
           (:induction len))
  :disable tree-matching-openers
  :expand ((string-continues-maximal-p trees)
           (lex-*-byte-string-literal-item rest)
           (lex-*-byte-string-literal-item
            (append (abnf::tree->string (car trees)) rest))
           (lex-*-byte-string-literal-item
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) rest)))))

(def-lex-when-tree-match lex-byte-string-literal "byte-string-literal"
  :at-most-if-ok
  :sc4 t
  :hyp (and (nat-listp rest)
            (string-continues-maximal-p
             (caddr (abnf::tree-nonleaf->branches tree))))
  :enable (lex-dquote-when-tree-match
           first-of-tree->string-when-dquote
           lex-*-byte-string-literal-item-when-tree-list-match
           lex-option-suffix-when-tree-match)
  :tree (lex-dquote-tree-when-tree-match
         lex-*-byte-string-literal-item-trees-when-tree-list-match
         lex-option-suffix-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; C string literals.

; These are as string literals, with their own escapes;
; the function for a unicode escape in a C string literal
; also fails on the value zero [SC9].

(def-lex-when-tree-match lex-c-unicode-escape "unicode-escape" :exact-if-ok
  :enable (lex-unicode-escape-when-tree-match)
  :expand ((lex-c-unicode-escape (append (abnf::tree->string tree) rest)))
  :disable (lex-c-unicode-escape))

(defruled lex-c-unicode-escape-tree-when-tree-match
  (implies (and (cst-matchp tree "unicode-escape")
                (not (reserrp
                      (mv-nth 0 (lex-c-unicode-escape
                                 (append (abnf::tree->string tree) rest))))))
           (equal (mv-nth 0 (lex-c-unicode-escape
                             (append (abnf::tree->string tree) rest)))
                  (abnf::tree-fix tree)))
  :enable (lex-c-unicode-escape
           lex-unicode-escape-tree-when-tree-match
           abnf::not-reserrp-when-treep))

(def-first-of-tree->string "c-string-literal-char"
  (and (natp first) (not (equal first #x22))))

(def-first-of-tree->string
  ("( c-string-literal-char / c-byte-escape"
   " / unicode-escape / string-continue )")
  (not (equal first #x22))
  :name first-of-tree->string-when-c-string-literal-item
  :enable (first-of-tree->string-when-c-string-literal-char
           first-two-of-tree->string-when-c-byte-escape
           first-two-of-tree->string-when-unicode-escape
           first-two-of-tree->string-when-string-continue))

(defruled lex-c-string-literal-item-when-dquote
  (implies (and (nat-listp input)
                (consp input)
                (equal (car input) #x22))
           (reserrp (mv-nth 0 (lex-c-string-literal-item input))))
  :enable (lex-c-string-literal-item
           lex-c-string-literal-char
           lex-c-byte-escape
           lex-c-unicode-escape
           lex-unicode-escape
           lex-string-continue
           abnf::parse-next
           parse-ichars-when-caseless-chars
           parse-schars-is-prefix-match
           prefixp))

(def-lex-when-tree-match lex-c-string-literal-item
  ("( c-string-literal-char / c-byte-escape"
   " / unicode-escape / string-continue )")
  :exact-if-ok
  :hyp (and (nat-listp rest)
            (or (not (string-continue-item-cst-p tree))
                (reserrp (mv-nth 0 (lex-skipped-whitespace-char rest)))))
  :enable (lex-c-string-literal-char-when-tree-match
           lex-c-byte-escape-when-tree-match
           lex-c-unicode-escape-when-tree-match
           lex-string-continue-when-tree-match-exact
           lex-c-string-literal-char-when-backslash
           lex-c-byte-escape-when-second-differs
           lex-c-unicode-escape-when-second-differs
           lex-string-continue-when-second-differs
           first-two-of-tree->string-when-c-byte-escape
           first-two-of-tree->string-when-unicode-escape
           first-two-of-tree->string-when-string-continue
           string-continue-item-cst-p
           check-tree-utilities
           cst-string-continue-nonleaf
           cst-string-continue-rulename)
  :tree (lex-c-string-literal-char-tree-when-tree-match
         lex-c-byte-escape-tree-when-tree-match
         lex-c-unicode-escape-tree-when-tree-match
         lex-string-continue-tree-when-tree-match))

(defruled lex-*-c-string-literal-item-when-tree-list-match
  (implies
   (and (cst-list-elem-matchp+
         trees
         "( c-string-literal-char / c-byte-escape"
         " / unicode-escape / string-continue )")
        (abnf::tree-listp trees)
        (string-continues-maximal-p trees)
        (nat-listp rest)
        (consp rest)
        (equal (car rest) #x22)
        (not (reserrp
              (mv-nth 0 (lex-dquote
                         (mv-nth 1 (lex-*-c-string-literal-item
                                    (append (abnf::tree-list->string trees)
                                            rest))))))))
   (equal (mv-nth 1 (lex-*-c-string-literal-item
                     (append (abnf::tree-list->string trees) rest)))
          rest))
  :induct (len trees)
  :enable (tree-matching
           lex-*-c-string-literal-item
           lex-c-string-literal-item-when-tree-match
           lex-c-string-literal-item-when-dquote
           lex-dquote-when-not-dquote
           lex-skipped-whitespace-char-when-not-skipped-whitespace
           first-of-tree->string-when-c-string-literal-item
           string-continues-maximal-p
           prefixp
           member-equal
           (:induction len))
  :disable tree-matching-openers
  :expand ((string-continues-maximal-p trees)
           (lex-*-c-string-literal-item rest)
           (lex-*-c-string-literal-item
            (append (abnf::tree->string (car trees)) rest))
           (lex-*-c-string-literal-item
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) rest)))))

(defruled lex-*-c-string-literal-item-trees-when-tree-list-match
  (implies
   (and (cst-list-elem-matchp+
         trees
         "( c-string-literal-char / c-byte-escape"
         " / unicode-escape / string-continue )")
        (abnf::tree-listp trees)
        (string-continues-maximal-p trees)
        (nat-listp rest)
        (consp rest)
        (equal (car rest) #x22)
        (not (reserrp
              (mv-nth 0 (lex-dquote
                         (mv-nth 1 (lex-*-c-string-literal-item
                                    (append (abnf::tree-list->string trees)
                                            rest))))))))
   (equal (mv-nth 0 (lex-*-c-string-literal-item
                     (append (abnf::tree-list->string trees) rest)))
          trees))
  :induct (len trees)
  :enable (tree-matching
           tree-building
           lex-*-c-string-literal-item
           lex-c-string-literal-item-when-tree-match
           lex-c-string-literal-item-tree-when-tree-match
           lex-c-string-literal-item-when-dquote
           lex-dquote-when-not-dquote
           lex-skipped-whitespace-char-when-not-skipped-whitespace
           first-of-tree->string-when-c-string-literal-item
           string-continues-maximal-p
           prefixp
           member-equal
           (:induction len))
  :disable tree-matching-openers
  :expand ((string-continues-maximal-p trees)
           (lex-*-c-string-literal-item rest)
           (lex-*-c-string-literal-item
            (append (abnf::tree->string (car trees)) rest))
           (lex-*-c-string-literal-item
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) rest)))))

(def-lex-when-tree-match lex-c-string-literal "c-string-literal"
  :at-most-if-ok
  :sc4 t
  :hyp (and (nat-listp rest)
            (string-continues-maximal-p
             (caddr (abnf::tree-nonleaf->branches tree))))
  :enable (lex-dquote-when-tree-match
           first-of-tree->string-when-dquote
           lex-*-c-string-literal-item-when-tree-list-match
           lex-option-suffix-when-tree-match)
  :tree (lex-dquote-tree-when-tree-match
         lex-*-c-string-literal-item-trees-when-tree-list-match
         lex-option-suffix-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Raw literals.

; The rules for the content of a raw literal overapproximate:
; [SC10] says which of the strings that they give are contents.
; So the theorem for the content is about
; any string that satisfies [SC10], and not about trees:
; it is rest-input-of-lex-raw-string-content-when-raw-content-string-p,
; with its companions for the other two kinds of raw literals,
; proved with the other theorems about [SC10].
; In a valid lexeme CST, the content of a raw literal satisfies [SC10]
; (see lexeme-cst-raw-termination-okp).
; After the content, the function for the literal
; takes as much of a suffix as it can.

; The theorems about the trees for the content are about trees.
; The function for the body of a raw literal
; takes characters up to a terminator.
; On the strings of trees for the characters of the body,
; followed by any remaining input,
; if it stops exactly where those strings end, it returns those trees:
; had it stopped before, at an earlier terminator, it would leave more;
; and had it gone on, it would leave less.
; Each of those trees is one character.

(local
 (progn
   (def-first-of-tree->string "raw-string-char" (natp first))
   (def-first-of-tree->string "ascii-for-raw" (natp first))
   (def-first-of-tree->string "raw-c-string-char" (natp first))))

(defmacro def-lex-raw-body-trees-when-tree-list-match (body-fn
                                                       char-fn
                                                       char-rule)
  (b* ((thm (acl2::packn-pos (list body-fn '-trees-when-tree-list-match)
                             body-fn))
       (char-thm (acl2::packn-pos (list char-fn '-when-tree-match) body-fn))
       (char-tree-thm (acl2::packn-pos (list char-fn '-tree-when-tree-match)
                                       body-fn))
       (first-thm (acl2::packn-pos (list 'first-of-tree->string-when-
                                         (acl2::string-upcase char-rule))
                                   body-fn))
       (call `(,body-fn n (append (abnf::tree-list->string trees) rest))))
    `(defruled ,thm
       (implies (and (cst-list-elem-matchp trees ,char-rule)
                     (nat-listp rest)
                     (not (reserrp (mv-nth 0 ,call)))
                     (<= (len rest) (len (mv-nth 1 ,call)))
                     (<= (len (mv-nth 1 ,call)) (len rest)))
                (and (equal (mv-nth 0 ,call)
                            (abnf::tree-list-fix trees))
                     (equal (mv-nth 1 ,call)
                            rest)))
       :induct (len trees)
       :enable (tree-matching
                tree-building
                ,body-fn
                ,char-thm
                ,char-tree-thm
                ,first-thm
                (:induction len))
       :disable tree-matching-openers
       :expand ((,body-fn n rest)
                (,body-fn n (append (abnf::tree->string (car trees))
                                    (append (abnf::tree-list->string
                                             (cdr trees))
                                            rest)))))))

(def-lex-raw-body-trees-when-tree-list-match lex-raw-string-body
  lex-raw-string-char "raw-string-char")

(def-lex-raw-body-trees-when-tree-list-match lex-raw-byte-string-body
  lex-ascii-for-raw "ascii-for-raw")

(def-lex-raw-body-trees-when-tree-list-match lex-raw-c-string-body
  lex-raw-c-string-char "raw-c-string-char")

; The function for the content of a raw literal
; takes a number of "#", the content within them, and as many "#";
; or, when no "#" is left to take,
; a double quote, the body, and a double quote.
; On the string of a tree for the content,
; if it stops exactly where the string ends, it returns the tree.
; The proof is by induction on the number of "#",
; into the tree for the content within them,
; which is followed by one more "#".

(defruled len-of-tree->string-when-dquote
  (implies (cst-matchp tree "dquote")
           (equal (len (abnf::tree->string tree))
                  1))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled len-of-rest-of-lex-dquote
  (implies (not (reserrp (mv-nth 0 (lex-dquote input))))
           (equal (len (mv-nth 1 (lex-dquote input)))
                  (1- (len input))))
  :enable (lex-dquote abnf::parse-next len)
  :disable acl2::len-of-cdr
  :expand ((len input) (len (nat-list-fix input))))

(defruled parse-ichars-of-pound-when-not-pound
  (implies (not (and (consp input)
                     (equal (car input) #x23)))
           (reserrp (mv-nth 0 (abnf::parse-ichars "#" input))))
  :enable (parse-ichars-when-caseless-chars
           prefixp
           nfix)
  :expand (nat-list-fix input))

(local
 (defun raw-content-trees-induction (k tree rest)
   (declare (xargs :measure (nfix k)
                   :hints (("Goal" :in-theory (enable nfix zp)))))
   (if (zp k)
       (list tree rest)
     (raw-content-trees-induction
      (1- k)
      (car (cadr (abnf::tree-nonleaf->branches tree)))
      (append '(#x23) rest)))))

(defmacro def-lex-raw-content-tree-when-tree-match (content-fn
                                                    content-rule
                                                    body-fn)
  (b* ((thm (acl2::packn-pos (list content-fn '-tree-when-tree-match)
                             content-fn))
       (body-thm (acl2::packn-pos (list body-fn '-trees-when-tree-list-match)
                                  content-fn))
       (call `(,content-fn k n (append (abnf::tree->string tree) rest))))
    `(defruled ,thm
       (implies (and (cst-matchp tree ,content-rule)
                     (nat-listp rest)
                     (not (reserrp (mv-nth 0 ,call)))
                     (<= (len rest) (len (mv-nth 1 ,call)))
                     (<= (len (mv-nth 1 ,call)) (len rest)))
                (equal (mv-nth 0 ,call)
                       (abnf::tree-fix tree)))
       :induct (raw-content-trees-induction k tree rest)
       :enable (tree-matching
                tree-building
                ,content-fn
                ,body-thm
                lex-dquote-when-tree-match
                lex-dquote-tree-when-tree-match
                lex-dquote-when-not-dquote
                parse-ichars-of-pound-when-not-pound
                first-of-tree->string-when-dquote
                len-of-tree->string-when-dquote
                len-of-rest-of-lex-dquote
                not-tree-match-element-p-of-rulename-when-leafterm)
       :disable (acl2::append-of-cons
                 acl2::append-of-cons-arg1)
       :expand ((:free (element rules)
                 (abnf::tree-match-element-p tree element rules))
                (abnf::tree-terminatedp tree)
                (:free (input) (,content-fn k n input))))))

(def-lex-raw-content-tree-when-tree-match lex-raw-string-content
  "raw-string-content" lex-raw-string-body)

(def-lex-raw-content-tree-when-tree-match lex-raw-byte-string-content
  "raw-byte-string-content" lex-raw-byte-string-body)

(def-lex-raw-content-tree-when-tree-match lex-raw-c-string-content
  "raw-c-string-content" lex-raw-c-string-body)

; The literals.

(def-lex-when-tree-match lex-raw-string-literal "raw-string-literal"
  :at-most-if-ok
  :sc4 t
  :hyp (raw-content-string-p
        (abnf::tree-list->string (cadr (abnf::tree-nonleaf->branches tree))))
  :enable (rest-input-of-lex-raw-string-content-when-raw-content-string-p
           lex-option-suffix-when-tree-match)
  :tree (lex-raw-string-content-tree-when-tree-match
         lex-option-suffix-tree-when-tree-match))

(def-lex-when-tree-match lex-raw-byte-string-literal "raw-byte-string-literal"
  :at-most-if-ok
  :sc4 t
  :hyp (raw-content-string-p
        (abnf::tree-list->string (cadr (abnf::tree-nonleaf->branches tree))))
  :enable (rest-input-of-lex-raw-byte-string-content-when-raw-content-string-p
           lex-option-suffix-when-tree-match)
  :tree (lex-raw-byte-string-content-tree-when-tree-match
         lex-option-suffix-tree-when-tree-match))

(def-lex-when-tree-match lex-raw-c-string-literal "raw-c-string-literal"
  :at-most-if-ok
  :sc4 t
  :hyp (raw-content-string-p
        (abnf::tree-list->string (cadr (abnf::tree-nonleaf->branches tree))))
  :enable (rest-input-of-lex-raw-c-string-content-when-raw-content-string-p
           lex-option-suffix-when-tree-match)
  :tree (lex-raw-c-string-content-tree-when-tree-match
         lex-option-suffix-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Digits and underscores.

; The digits of a number literal, in each of the four radixes,
; are a list of items, each a digit or an underscore,
; and the functions take all the items that they can.
; For each radix, this macro generates:
; the theorems for an item and for a list of items;
; and four theorems that say that the function for a list of items
; leaves the same when part of the items has been taken before:
; one digit, by the function for a digit;
; the underscores at the start, by the function for those;
; the strings of trees for underscores;
; or the string of a tree for a digit.
; The first two of these are about the lexing functions alone.
; The keyword argument is for the function for a digit
; that is not a character class.
; The last theorem is for the companions about trees:
; the function for an underscore fails on the string of a tree for a digit,
; so the underscores before the first digit of a literal end there.

(defmacro def-lex-fails-when-underscore (fn &key enable)
  `(defruled ,(acl2::packn-pos (list fn '-when-underscore) fn)
     (implies (prefixp '(#x5f) (nat-list-fix input))
              (reserrp (mv-nth 0 (,fn input))))
     :enable (,fn abnf::parse-next nfix ,@enable)
     :expand (nat-list-fix input)))

(defmacro def-lex-digit-items-when-tree-match (radix &key enable)
  (b* ((pkg 'lex-dec-digit)
       (digit-fn (acl2::packn-pos (list 'lex- radix '-digit) pkg))
       (item-fn (acl2::packn-pos (list 'lex- radix '-digit/underscore) pkg))
       (items-fn (acl2::packn-pos (list 'lex-*- radix '-digit/underscore) pkg))
       (underscore-fn 'lex-underscore)
       (underscores-fn 'lex-*-underscore)
       (items-of-underscores-thm
        (acl2::packn-pos (list items-fn '-of- underscores-fn) pkg))
       (digit-rule (acl2::concatenate
                    'acl2::string
                    (acl2::string-downcase (acl2::symbol-name radix))
                    "-digit"))
       (item-rule (acl2::concatenate 'acl2::string
                                     "( " digit-rule " / \"_\" )"))
       (digit-thm (acl2::packn-pos (list digit-fn '-when-tree-match) pkg))
       (digit-tree-thm (acl2::packn-pos (list digit-fn '-tree-when-tree-match)
                                        pkg))
       (fails-thm (acl2::packn-pos (list digit-fn '-when-underscore) pkg)))
    `(progn
       (def-lex-fails-when-underscore ,digit-fn :enable ,enable)
       (def-lex-when-tree-match ,item-fn ,item-rule :exact
         :enable (,digit-thm ,fails-thm)
         :tree (,digit-tree-thm))
       (def-lex-repetition-when-tree-list-match ,items-fn ,item-fn ,item-rule)
       (defruled ,(acl2::packn-pos
                   (list 'lex-underscore-of-append-when- radix '-digit) pkg)
         (implies (cst-matchp tree ,digit-rule)
                  (reserrp (mv-nth 0 (lex-underscore
                                      (append (abnf::tree->string tree)
                                              rest)))))
         :use (:instance lex-underscore-when-not-underscore
                         (input (append (abnf::tree->string tree) rest)))
         :enable (tree-matching
                  first-of-tree->string-when-dec-digit)
         :expand ((:free (element rules)
                   (abnf::tree-match-element-p tree element rules))
                  (abnf::tree-terminatedp tree)))
       (defruled ,(acl2::packn-pos (list items-fn '-of- digit-fn) pkg)
         (implies (not (reserrp (mv-nth 0 (,digit-fn input))))
                  (equal (mv-nth 1 (,items-fn (mv-nth 1 (,digit-fn input))))
                         (mv-nth 1 (,items-fn input))))
         :expand (,items-fn input)
         :enable (,item-fn
                  abnf::not-reserrp-when-treep))
       (defruled ,items-of-underscores-thm
         (equal (mv-nth 1 (,items-fn (mv-nth 1 (,underscores-fn input))))
                (mv-nth 1 (,items-fn input)))
         :induct (,underscores-fn input)
         :enable (,underscores-fn
                  ,underscore-fn
                  ,item-fn
                  ,fails-thm
                  parse-ichars-when-caseless-chars
                  abnf::not-reserrp-when-treep)
         :expand (,items-fn input))
       (defruled ,(acl2::packn-pos
                   (list items-fn '-of-append-when-underscore-trees-match) pkg)
         (implies (cst-list-elem-matchp trees "\"_\"")
                  (equal (mv-nth 1 (,items-fn
                                    (append (abnf::tree-list->string trees)
                                            rest)))
                         (mv-nth 1 (,items-fn rest))))
         :enable lex-*-underscore-of-append-when-tree-list-match
         :use ((:instance ,items-of-underscores-thm
                          (input (append (abnf::tree-list->string trees)
                                         rest)))
               (:instance ,items-of-underscores-thm
                          (input rest))))
       (defruled ,(acl2::packn-pos
                   (list items-fn '-of-append-when-digit-tree-match) pkg)
         (implies (cst-matchp tree ,digit-rule)
                  (equal (mv-nth 1 (,items-fn
                                    (append (abnf::tree->string tree) rest)))
                         (mv-nth 1 (,items-fn rest))))
         :expand (,items-fn (append (abnf::tree->string tree) rest))
         :enable (,item-fn
                  ,digit-thm
                  abnf::not-reserrp-when-treep)))))

(def-lex-digit-items-when-tree-match dec)
(def-lex-digit-items-when-tree-match bin)
(def-lex-digit-items-when-tree-match oct)
(def-lex-digit-items-when-tree-match hex
  :enable (lex-dec-digit-when-underscore))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The digits of number literals.

; A decimal literal is a digit and a list of items,
; of which the function takes all that it can:
; so it leaves what the function for a list of items
; leaves of the remaining input.

(def-lex-when-tree-match lex-dec-literal "dec-literal" :continues
  :then lex-*-dec-digit/underscore
  :enable (lex-dec-digit-when-tree-match
           lex-*-dec-digit/underscore-of-append-when-tree-list-match)
  :tree (lex-dec-digit-tree-when-tree-match
         lex-*-dec-digit/underscore-trees-when-tree-list-match))

; The other three literals have, after the prefix,
; underscores, a digit, and a list of items.
; The function takes the underscores, the first digit,
; and all the items that it can,
; which is to take all the items that it can from after the prefix;
; and the string of the tree, after the prefix, consists of items.
; The function fails if a decimal digit follows what it takes [SC7].

; The companions follow the parts of the tree instead:
; the underscores end where the first digit starts,
; and the items after that digit are the ones of the tree
; if the function does not go into the remaining input.

(def-lex-when-tree-match lex-bin-literal "bin-literal" :continues-if-ok
  :then lex-*-bin-digit/underscore
  :enable (lex-*-bin-digit/underscore-of-lex-bin-digit
           lex-*-bin-digit/underscore-of-lex-*-underscore
           lex-*-bin-digit/underscore-of-append-when-underscore-trees-match
           lex-*-bin-digit/underscore-of-append-when-tree-list-match
           lex-*-bin-digit/underscore-of-append-when-digit-tree-match)
  :tree-only (lex-*-underscore-when-tree-list-match
              lex-*-underscore-trees-when-tree-list-match
              lex-underscore-of-append-when-bin-digit
              lex-bin-digit-when-tree-match
              lex-bin-digit-tree-when-tree-match
              lex-*-bin-digit/underscore-trees-when-tree-list-match))

(def-lex-when-tree-match lex-oct-literal "oct-literal" :continues-if-ok
  :then lex-*-oct-digit/underscore
  :enable (lex-*-oct-digit/underscore-of-lex-oct-digit
           lex-*-oct-digit/underscore-of-lex-*-underscore
           lex-*-oct-digit/underscore-of-append-when-underscore-trees-match
           lex-*-oct-digit/underscore-of-append-when-tree-list-match
           lex-*-oct-digit/underscore-of-append-when-digit-tree-match)
  :tree-only (lex-*-underscore-when-tree-list-match
              lex-*-underscore-trees-when-tree-list-match
              lex-underscore-of-append-when-oct-digit
              lex-oct-digit-when-tree-match
              lex-oct-digit-tree-when-tree-match
              lex-*-oct-digit/underscore-trees-when-tree-list-match))

(def-lex-when-tree-match lex-hex-literal "hex-literal" :continues-if-ok
  :then lex-*-hex-digit/underscore
  :enable (lex-*-hex-digit/underscore-of-lex-hex-digit
           lex-*-hex-digit/underscore-of-lex-*-underscore
           lex-*-hex-digit/underscore-of-append-when-underscore-trees-match
           lex-*-hex-digit/underscore-of-append-when-tree-list-match
           lex-*-hex-digit/underscore-of-append-when-digit-tree-match)
  :tree-only (lex-*-underscore-when-tree-list-match
              lex-*-underscore-trees-when-tree-list-match
              lex-underscore-of-append-when-hex-digit
              lex-hex-digit-when-tree-match
              lex-hex-digit-tree-when-tree-match
              lex-*-hex-digit/underscore-trees-when-tree-list-match))

; The exponent of a float literal has, after the letter and the sign,
; the same three parts, in decimal digits.
; The sign is optional;
; when there is none, the function for it takes nothing,
; since a digit or an underscore follows.
; The function for the exponent fails if it finds no digit,
; which does not happen on the string of a tree;
; but the theorem that it does not fail is not needed
; for the remaining input, and is not here.

(def-lex-when-tree-match lex-exponent-letter "( %s\"e\" / %s\"E\" )" :exact
  :tree t)

(def-lex-when-tree-match lex-option-sign "[ \"+\" / \"-\" ]" :exact
  :hyp (and (reserrp (mv-nth 0 (abnf::parse-ichars "+" rest)))
            (reserrp (mv-nth 0 (abnf::parse-ichars "-" rest))))
  :tree t)

(defruled parse-ichars-of-plus-when-not-plus
  (implies (not (and (consp input)
                     (equal (car input) #x2b)))
           (reserrp (mv-nth 0 (abnf::parse-ichars "+" input))))
  :enable (parse-ichars-when-caseless-chars
           prefixp
           nfix)
  :expand (nat-list-fix input))

(defruled parse-ichars-of-minus-when-not-minus
  (implies (not (and (consp input)
                     (equal (car input) #x2d)))
           (reserrp (mv-nth 0 (abnf::parse-ichars "-" input))))
  :enable (parse-ichars-when-caseless-chars
           prefixp
           nfix)
  :expand (nat-list-fix input))

(def-first-of-tree->string "\"_\""
  (equal first #x5f)
  :name first-of-tree->string-when-underscore)

(defruled parse-ichars-of-sign-of-underscores-and-dec-digit
  (implies (and (cst-list-elem-matchp trees "\"_\"")
                (cst-matchp tree "dec-digit"))
           (and (reserrp
                 (mv-nth 0 (abnf::parse-ichars
                            "+"
                            (append (abnf::tree-list->string trees)
                                    (append (abnf::tree->string tree)
                                            rest)))))
                (reserrp
                 (mv-nth 0 (abnf::parse-ichars
                            "-"
                            (append (abnf::tree-list->string trees)
                                    (append (abnf::tree->string tree)
                                            rest)))))))
  :cases ((consp trees))
  :enable (tree-matching
           parse-ichars-of-plus-when-not-plus
           parse-ichars-of-minus-when-not-minus
           first-of-tree->string-when-underscore
           first-of-tree->string-when-dec-digit)
  :disable tree-matching-openers)

(def-lex-when-tree-match lex-float-exponent "float-exponent" :continues-if-ok
  :then lex-*-dec-digit/underscore
  :enable (lex-exponent-letter-when-tree-match
           lex-option-sign-when-tree-match
           parse-ichars-of-sign-of-underscores-and-dec-digit
           lex-*-dec-digit/underscore-of-lex-dec-digit
           lex-*-dec-digit/underscore-of-lex-*-underscore
           lex-*-dec-digit/underscore-of-append-when-underscore-trees-match
           lex-*-dec-digit/underscore-of-append-when-tree-list-match
           lex-*-dec-digit/underscore-of-append-when-digit-tree-match)
  :tree-only (lex-exponent-letter-when-tree-match
              lex-exponent-letter-tree-when-tree-match
              lex-option-sign-when-tree-match
              lex-option-sign-tree-when-tree-match
              parse-ichars-of-sign-of-underscores-and-dec-digit
              lex-*-underscore-when-tree-list-match
              lex-*-underscore-trees-when-tree-list-match
              lex-underscore-of-append-when-dec-digit
              lex-dec-digit-when-tree-match
              lex-dec-digit-tree-when-tree-match
              lex-*-dec-digit/underscore-trees-when-tree-list-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The suffixes of number literals.

; A suffix is a first character and a list of identifier characters,
; of which the function takes as many as it can.
; The first character is a letter of the class of its rule,
; or a non-ASCII character,
; on which the function for the letters fails.

(defruled lex-ascii-letter-no-e-when-non-ascii
  (implies (and (consp input)
                (natp (car input))
                (<= #x80 (car input)))
           (reserrp (mv-nth 0 (lex-ascii-letter-no-e input))))
  :enable (lex-ascii-letter-no-e
           abnf::parse-next
           nfix))

(defruled lex-ascii-letter-no-hex-digit-when-non-ascii
  (implies (and (consp input)
                (natp (car input))
                (<= #x80 (car input)))
           (reserrp (mv-nth 0 (lex-ascii-letter-no-hex-digit input))))
  :enable (lex-ascii-letter-no-hex-digit
           abnf::parse-next
           nfix))

(def-lex-when-tree-match lex-suffix-no-e "suffix-no-e" :at-most
  :sc4 t
  :enable (lex-ascii-letter-no-e-when-tree-match
           lex-non-ascii-identifier-start-when-tree-match
           lex-ascii-letter-no-e-when-non-ascii
           first-of-tree->string-when-non-ascii-identifier-start
           len-of-lex-*-identifier-continue-when-tree-list-match)
  :tree (lex-ascii-letter-no-e-tree-when-tree-match
         lex-non-ascii-identifier-start-tree-when-tree-match
         lex-*-identifier-continue-trees-when-tree-list-match))

(def-lex-when-tree-match lex-suffix-no-hex-digit "suffix-no-hex-digit"
  :at-most
  :sc4 t
  :enable (lex-ascii-letter-no-hex-digit-when-tree-match
           lex-non-ascii-identifier-start-when-tree-match
           lex-ascii-letter-no-hex-digit-when-non-ascii
           first-of-tree->string-when-non-ascii-identifier-start
           len-of-lex-*-identifier-continue-when-tree-list-match)
  :tree (lex-ascii-letter-no-hex-digit-tree-when-tree-match
         lex-non-ascii-identifier-start-tree-when-tree-match
         lex-*-identifier-continue-trees-when-tree-list-match))

(def-lex-when-tree-match lex-suffix-no-underscore "suffix-no-underscore"
  :at-most
  :sc4 t
  :enable (lex-identifier-start-when-tree-match
           len-of-lex-*-identifier-continue-when-tree-list-match)
  :tree (lex-identifier-start-tree-when-tree-match
         lex-*-identifier-continue-trees-when-tree-list-match))

(def-lex-when-tree-match lex-option-suffix-no-e "[ suffix-no-e ]" :at-most
  :sc4 t
  :enable (lex-suffix-no-e-when-tree-match)
  :tree (lex-suffix-no-e-tree-when-tree-match))

(def-lex-when-tree-match lex-option-suffix-no-hex-digit
  "[ suffix-no-hex-digit ]"
  :at-most
  :sc4 t
  :enable (lex-suffix-no-hex-digit-when-tree-match)
  :tree (lex-suffix-no-hex-digit-tree-when-tree-match))

(def-lex-when-tree-match lex-option-suffix-no-underscore
  "[ suffix-no-underscore ]"
  :at-most
  :sc4 t
  :enable (lex-suffix-no-underscore-when-tree-match)
  :tree (lex-suffix-no-underscore-tree-when-tree-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Integer literals.

; The digits of an integer literal extend as far as they can,
; and a suffix does not start with a character that continues them:
; so the function for the digits, on the string of a tree
; for the digits and a suffix, stops where the suffix starts,
; and then the function for the suffix takes as much as it can.
; The two predicates below say which characters continue the digits:
; a suffix after decimal, binary, or octal digits
; does not start with a decimal digit or an underscore,
; and a suffix after hexadecimal digits
; does not start with a hexadecimal digit or an underscore.

(define dec-digit/underscore-code-p (code)
  :returns (yes/no booleanp)
  :parents (lexer-tree-completeness)
  :short "Recognize the decimal digits and the underscore."
  (and (natp code)
       (or (and (<= #x30 code) (<= code #x39)) ; 0-9
           (equal code #x5f)))) ; _

(define hex-digit/underscore-code-p (code)
  :returns (yes/no booleanp)
  :parents (lexer-tree-completeness)
  :short "Recognize the hexadecimal digits and the underscore."
  (and (natp code)
       (or (and (<= #x30 code) (<= code #x39)) ; 0-9
           (and (<= #x41 code) (<= code #x46)) ; A-F
           (and (<= #x61 code) (<= code #x66)) ; a-f
           (equal code #x5f)))) ; _

; The first character of the string of a tree is not in a class.
; The class is opened for a rule that is a character class,
; and stays closed for a rule whose first character
; is that of a subtree, for which there is such a theorem already.
; For an option, the theorem is about a string that is not empty.

(defmacro def-first-of-tree->string-not (rule pred name
                                              &key enable when-consp leaf)
  (b* ((first '(car (abnf::tree->string tree))))
    `(defruled ,name
       (implies (and (cst-matchp tree ,rule)
                     ,@(and when-consp
                            '((consp (abnf::tree->string tree)))))
                (and ,@(and (not when-consp)
                            '((consp (abnf::tree->string tree))))
                     (natp ,first)
                     (not (,pred ,first))))
       :enable (tree-matching
                ,@(and leaf (list pred))
                ,@(and when-consp '(inline-groups))
                ,@enable)
       :expand ((:free (element rules)
                 (abnf::tree-match-element-p tree element rules))
                (abnf::tree-terminatedp tree)))))

(def-first-of-tree->string-not "ascii-letter-no-hex-digit"
  hex-digit/underscore-code-p
  not-hex-digit/underscore-when-ascii-letter-no-hex-digit
  :leaf t)

(def-first-of-tree->string-not "non-ascii-identifier-start"
  hex-digit/underscore-code-p
  not-hex-digit/underscore-when-non-ascii-identifier-start
  :leaf t)

(def-first-of-tree->string-not "suffix-no-hex-digit"
  hex-digit/underscore-code-p
  not-hex-digit/underscore-when-suffix-no-hex-digit
  :enable (not-hex-digit/underscore-when-ascii-letter-no-hex-digit
           not-hex-digit/underscore-when-non-ascii-identifier-start))

(def-first-of-tree->string-not "[ suffix-no-hex-digit ]"
  hex-digit/underscore-code-p
  not-hex-digit/underscore-when-option-suffix-no-hex-digit
  :when-consp t
  :enable (not-hex-digit/underscore-when-suffix-no-hex-digit))

(def-first-of-tree->string-not "ascii-letter-no-e"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-ascii-letter-no-e
  :leaf t)

(def-first-of-tree->string-not "non-ascii-identifier-start"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-non-ascii-identifier-start
  :leaf t)

(def-first-of-tree->string-not "suffix-no-e"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-suffix-no-e
  :enable (not-dec-digit/underscore-when-ascii-letter-no-e
           not-dec-digit/underscore-when-non-ascii-identifier-start))

(def-first-of-tree->string-not "[ suffix-no-e ]"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-option-suffix-no-e
  :when-consp t
  :enable (not-dec-digit/underscore-when-suffix-no-e))

; The function for a list of digits and underscores takes nothing
; from an input that does not start with one of them.

(defmacro def-lex-digit-items-when-not-item (radix pred &key enable)
  (b* ((items-fn (acl2::packn-pos (list 'lex-*- radix '-digit/underscore)
                                  'lex-whitespace-char))
       (item-fn (acl2::packn-pos (list 'lex- radix '-digit/underscore)
                                 'lex-whitespace-char))
       (digit-fn (acl2::packn-pos (list 'lex- radix '-digit)
                                  'lex-whitespace-char)))
    `(defruled ,(acl2::packn-pos (list items-fn '-when-not-item)
                                 'lex-whitespace-char)
       (implies (and (consp input)
                     (natp (car input))
                     (not (,pred (car input))))
                (equal (mv-nth 1 (,items-fn input))
                       (nat-list-fix input)))
       :expand (,items-fn input)
       :enable (,item-fn
                ,digit-fn
                ,pred
                abnf::parse-next
                parse-ichars-of-underscore-when-not-underscore
                nfix
                ,@enable))))

(def-lex-digit-items-when-not-item dec dec-digit/underscore-code-p)
(def-lex-digit-items-when-not-item bin dec-digit/underscore-code-p)
(def-lex-digit-items-when-not-item oct dec-digit/underscore-code-p)
(def-lex-digit-items-when-not-item hex hex-digit/underscore-code-p
  :enable (lex-dec-digit))

; The string of a tree for a literal with a radix prefix
; starts with that prefix,
; from which the function for integer literals chooses the radix.

(defmacro def-start-of-tree->string-when-radix-literal (rule letter)
  `(defruled ,(acl2::packn-pos (list 'start-of-tree->string-when-
                                     (acl2::string-upcase rule))
                               'lex-whitespace-char)
     (implies (cst-matchp tree ,rule)
              (and (consp (abnf::tree->string tree))
                   (consp (cdr (abnf::tree->string tree)))
                   (equal (car (abnf::tree->string tree)) #x30)
                   (equal (cadr (abnf::tree->string tree)) ,letter)))
     :enable tree-matching
     :expand ((:free (element rules)
               (abnf::tree-match-element-p tree element rules))
              (abnf::tree-terminatedp tree))))

(def-start-of-tree->string-when-radix-literal "bin-literal" #x62)
(def-start-of-tree->string-when-radix-literal "oct-literal" #x6f)
(def-start-of-tree->string-when-radix-literal "hex-literal" #x78)

(defruled nat-listp-of-tree->string-when-cst-matchp$
  (implies (cst-matchp$ tree elem)
           (nat-listp (abnf::tree->string tree)))
  :enable (cst-matchp$
           abnf::nat-listp-of-tree->string-when-terminated))

; A literal with a radix prefix, and an optional suffix.
; These theorems are about the strings of the two trees,
; which are subtrees of the tree for an integer literal.
; The companion gives the tree that the function builds from the two:
; for a binary or an octal literal, with the group of the rule around it
; (the last argument of the macro says whether there is that group).
; When the tree has no suffix and the function does not go into
; the remaining input, the function for the digits has taken nothing
; of that input, and neither has the function for the suffix.

(defmacro def-lex-integer-literal-of-radix-literal-and-suffix (radix
                                                               suffix
                                                               pred
                                                               groupp)
  (b* ((rule (concatenate 'string
                          (acl2::string-downcase (symbol-name radix))
                          "-literal"))
       (pos 'lex-whitespace-char)
       (lit-fn (acl2::packn-pos (list 'lex- radix '-literal) pos))
       (items-fn (acl2::packn-pos (list 'lex-*- radix '-digit/underscore)
                                  pos))
       (option-fn (acl2::packn-pos (list 'lex-option- suffix) pos))
       (option-rule (concatenate 'string
                                 "[ "
                                 (acl2::string-downcase (symbol-name suffix))
                                 " ]"))
       (call '(lex-integer-literal
               ver
               (append (abnf::tree->string h)
                       (append (abnf::tree->string x) rest))))
       (enable `(lex-integer-literal
                 ,(acl2::packn-pos
                   (list 'start-of-tree->string-when- radix '-literal)
                   pos)
                 ,(acl2::packn-pos (list lit-fn '-when-tree-match) pos)
                 ,(acl2::packn-pos (list option-fn '-when-tree-match) pos)
                 ,(acl2::packn-pos (list 'not- pred '-when-option- suffix)
                                   pos)
                 ,(acl2::packn-pos (list items-fn '-when-not-item) pos)
                 nat-listp-of-tree->string-when-cst-matchp$))
       (use `((:instance ,(acl2::packn-pos (list 'len-of- items-fn '-<=) pos)
                         (input rest))
              (:instance ,(acl2::packn-pos (list 'len-of- option-fn '-<=) pos)
                         (input (mv-nth 1 (,items-fn rest)))))))
    `(progn
       (defruled ,(acl2::packn-pos
                   (list 'lex-integer-literal-of- radix '-literal-and-suffix)
                   pos)
         (implies (and (cst-matchp h ,rule)
                       (cst-matchp x ,option-rule)
                       (cst-identifier-chars-okp ver x)
                       (not (reserrp (mv-nth 0 ,call))))
                  (<= (len (mv-nth 1 ,call))
                      (len rest)))
         :rule-classes :linear
         :cases ((consp (abnf::tree->string x)))
         :enable ,enable
         :disable (acl2::prefixp-of-append-arg2)
         :use ,use)
       (defruled ,(acl2::packn-pos
                   (list 'lex-integer-literal-tree-of- radix
                         '-literal-and-suffix)
                   pos)
         (implies (and (cst-matchp h ,rule)
                       (cst-matchp x ,option-rule)
                       (cst-identifier-chars-okp ver x)
                       (not (reserrp (mv-nth 0 ,call)))
                       (<= (len rest)
                           (len (mv-nth 1 ,call))))
                  (equal (mv-nth 0 ,call)
                         (abnf::tree-nonleaf
                          (abnf::rulename "integer-literal")
                          (list (list ,(if groupp
                                           '(abnf::tree-nonleaf
                                             nil (list (list h)))
                                         'h))
                                (list x)))))
         :cases ((consp (abnf::tree->string x)))
         :enable (,@enable
                  ,(acl2::packn-pos (list items-fn '-when-nothing-taken) pos)
                  fix)
         :disable (acl2::prefixp-of-append-arg2)
         :use (,@use
               (:instance ,(acl2::packn-pos
                            (list lit-fn '-tree-when-tree-match) pos)
                          (tree h)
                          (rest (append (abnf::tree->string x) rest)))
               (:instance ,(acl2::packn-pos
                            (list option-fn '-tree-when-tree-match) pos)
                          (tree x)))))))

(def-lex-integer-literal-of-radix-literal-and-suffix
  bin suffix-no-e dec-digit/underscore t)

(def-lex-integer-literal-of-radix-literal-and-suffix
  oct suffix-no-e dec-digit/underscore t)

(def-lex-integer-literal-of-radix-literal-and-suffix
  hex suffix-no-hex-digit hex-digit/underscore nil)

; A decimal literal and an optional suffix.
; If the string does not start with a radix prefix, the proof is as above.
; If it does, the tree is the decimal literal 0
; with a suffix that starts with "b", "o", or "x",
; and the function lexes a literal in the radix of the prefix.
; This case rests on what the characters are, not on the tree:
; the string of the tree consists of characters
; that can continue an identifier
; (digits and underscores, and the characters of a suffix [SC4]),
; and the function, when it lexes a literal with a radix prefix,
; fails unless what it leaves starts with no such character [SC7].
; So it does not stop within the string of the tree.

(define identifier-continue-codes-p ((ver unicode::versionp) codes)
  :guard (nat-listp codes)
  :returns (yes/no booleanp)
  :parents (lexer-tree-completeness)
  :short "Recognize the lists of characters that can continue an identifier,
          in a version of Unicode
          (see @(tsee identifier-continue-code-p))."
  (or (atom codes)
      (and (identifier-continue-code-p ver (car codes))
           (identifier-continue-codes-p ver (cdr codes))))
  :guard-hints (("Goal" :in-theory (enable nat-listp)))

  ///

  (defruled identifier-continue-codes-p-of-append
    (equal (identifier-continue-codes-p ver (append x y))
           (and (identifier-continue-codes-p ver x)
                (identifier-continue-codes-p ver y)))
    :induct (len x)
    :enable (append (:induction len)))

  (defruled identifier-continue-codes-p-of-nil
    (identifier-continue-codes-p ver nil))

  (defruled identifier-continue-codes-p-when-len-is-1
    (implies (equal (len x) 1)
             (equal (identifier-continue-codes-p ver x)
                    (identifier-continue-code-p ver (car x))))
    :enable len
    :disable acl2::len-of-cdr
    :expand ((identifier-continue-codes-p ver x)
             (identifier-continue-codes-p ver (cdr x)))))

(defmacro def-identifier-continue-codes-when-tree-match (rule
                                                         &key
                                                         name sc4 enable use)
  `(defruled ,(or name
                  (acl2::packn-pos (list 'identifier-continue-codes-p-when-
                                         (acl2::string-upcase rule))
                                   'lex-whitespace-char))
     (implies (and (cst-matchp tree ,rule)
                   ,@(and sc4 '((cst-identifier-chars-okp ver tree))))
              (identifier-continue-codes-p ver (abnf::tree->string tree)))
     :enable (tree-matching
              identifier-continue-codes-p-of-append
              identifier-continue-codes-p-of-nil
              identifier-continue-codes-p-when-len-is-1
              identifier-continue-code-p-when-ascii
              ,@(and sc4 '(identifier-chars-of-subtrees))
              ,@enable)
     :use ,use
     :expand ((:free (element rules)
               (abnf::tree-match-element-p tree element rules))
              (abnf::tree-terminatedp tree))))

(def-identifier-continue-codes-when-tree-match "ascii-letter")
(def-identifier-continue-codes-when-tree-match "ascii-letter-no-e")
(def-identifier-continue-codes-when-tree-match "dec-digit")

(def-identifier-continue-codes-when-tree-match "non-ascii-identifier-start"
  :sc4 t
  :enable (identifier-char-cst-okp)
  :use (:instance identifier-char-cst-okp-when-cst-identifier-chars-okp))

(def-identifier-continue-codes-when-tree-match "non-ascii-identifier-continue"
  :sc4 t
  :enable (identifier-char-cst-okp)
  :use (:instance identifier-char-cst-okp-when-cst-identifier-chars-okp))

(def-identifier-continue-codes-when-tree-match "identifier-continue"
  :sc4 t
  :enable (identifier-continue-codes-p-when-ascii-letter
           identifier-continue-codes-p-when-dec-digit
           identifier-continue-codes-p-when-non-ascii-identifier-continue))

(defruled identifier-continue-codes-p-when-identifier-continue-list
  (implies (and (cst-list-elem-matchp trees "identifier-continue")
                (cst-list-identifier-chars-okp ver trees))
           (identifier-continue-codes-p ver (abnf::tree-list->string trees)))
  :induct (len trees)
  :enable (tree-matching
           identifier-chars-of-subtrees
           identifier-continue-codes-p-of-append
           identifier-continue-codes-p-of-nil
           identifier-continue-codes-p-when-identifier-continue
           (:induction len))
  :disable tree-matching-openers)

(def-identifier-continue-codes-when-tree-match "suffix-no-e"
  :sc4 t
  :enable (identifier-continue-codes-p-when-ascii-letter-no-e
           identifier-continue-codes-p-when-non-ascii-identifier-start
           identifier-continue-codes-p-when-identifier-continue-list))

(def-identifier-continue-codes-when-tree-match "[ suffix-no-e ]"
  :name identifier-continue-codes-p-when-option-suffix-no-e
  :sc4 t
  :enable (inline-groups
           identifier-continue-codes-p-when-suffix-no-e))

(def-identifier-continue-codes-when-tree-match "( dec-digit / \"_\" )"
  :name identifier-continue-codes-p-when-dec-item
  :enable (inline-groups
           identifier-continue-codes-p-when-dec-digit))

(defruled identifier-continue-codes-p-when-dec-item-list
  (implies (cst-list-elem-matchp trees "( dec-digit / \"_\" )")
           (identifier-continue-codes-p ver (abnf::tree-list->string trees)))
  :induct (len trees)
  :enable (tree-matching
           identifier-continue-codes-p-of-append
           identifier-continue-codes-p-of-nil
           identifier-continue-codes-p-when-dec-item
           (:induction len))
  :disable tree-matching-openers)

(def-identifier-continue-codes-when-tree-match "dec-literal"
  :enable (identifier-continue-codes-p-when-dec-digit
           identifier-continue-codes-p-when-dec-item-list))

; The lexer takes a character that can continue an identifier as one.
; A character with the property XID_Continue is not a surrogate,
; so it is in the range that the lexer tests first.

(defruled identifier-continue-ahead-p-when-identifier-continue-code-p
  (implies (and (consp input)
                (identifier-continue-code-p ver (car input)))
           (identifier-continue-ahead-p ver input))
  :enable (identifier-continue-ahead-p
           lex-identifier-continue
           lex-ascii-letter
           lex-dec-digit
           lex-non-ascii-identifier-continue
           parse-ichars-when-caseless-chars
           identifier-continue-code-p
           unicode::xid-continue-p-when-ascii
           unicode::code-point-p
           unicode::scalar-value-p-alt-def
           abnf::parse-next
           abnf::not-reserrp-when-treep
           prefixp
           nfix)
  :expand (nat-list-fix input)
  :use (:instance unicode::scalar-value-p-when-xid-continue-p
                  (cp (nfix (car input)))
                  (unicode::ver ver))
  :disable (unicode::scalar-value-p-when-xid-continue-p
            unicode::scalar-value-p))

(defruled not-identifier-continue-ahead-p-after-lex-integer-literal
  (b* (((mv tree rest-input) (lex-integer-literal ver input))
       (input (nat-list-fix input)))
    (implies (and (not (reserrp tree))
                  (or (prefixp '(#x30 #x78) input)
                      (prefixp '(#x30 #x62) input)
                      (prefixp '(#x30 #x6f) input)))
             (not (identifier-continue-ahead-p ver rest-input))))
  :enable lex-integer-literal
  :disable (acl2::prefixp-of-cons-left
            acl2::prefixp-of-cons-right
            acl2::len-of-cdr))

; If an input is a list of characters that can continue an identifier
; followed by more input,
; and it is also split in another way,
; into a first part and a second part longer than that further input,
; then the second part starts with one of those characters.

(local
 (defun cdr-cdr-induction (s x)
   (if (or (atom s) (atom x))
       nil
     (cdr-cdr-induction (cdr s) (cdr x)))))

(defruled identifier-continue-code-p-of-car-when-overlap
  (implies (and (identifier-continue-codes-p ver x)
                (equal (append s out) (append x rest))
                (< (len rest) (len out)))
           (and (consp out)
                (identifier-continue-code-p ver (car out))))
  :induct (cdr-cdr-induction s x)
  :enable (identifier-continue-codes-p append len fix)
  :disable acl2::len-of-cdr)

(defruled len-of-lex-integer-literal-when-radix-prefix
  (implies (and (identifier-continue-codes-p ver y)
                (nat-listp y)
                (nat-listp rest)
                (or (prefixp '(#x30 #x78) (append y rest))
                    (prefixp '(#x30 #x62) (append y rest))
                    (prefixp '(#x30 #x6f) (append y rest)))
                (not (reserrp
                      (mv-nth 0 (lex-integer-literal ver (append y rest))))))
           (<= (len (mv-nth 1 (lex-integer-literal ver (append y rest))))
               (len rest)))
  :rule-classes :linear
  :use ((:instance identifier-continue-code-p-of-car-when-overlap
                   (x y)
                   (s (abnf::tree->string
                       (mv-nth 0 (lex-integer-literal ver (append y rest)))))
                   (out (mv-nth 1 (lex-integer-literal ver (append y rest)))))
        (:instance not-identifier-continue-ahead-p-after-lex-integer-literal
                   (input (append y rest)))
        (:instance input-decomposition-of-lex-integer-literal
                   (input (append y rest)))
        (:instance identifier-continue-ahead-p-when-identifier-continue-code-p
                   (input (mv-nth 1 (lex-integer-literal ver (append y rest))))))
  :disable (input-decomposition-of-lex-integer-literal
            acl2::prefixp-of-cons-left
            acl2::prefixp-of-append-arg2))

(defruled lex-integer-literal-of-dec-literal-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp x "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-integer-literal
                                 ver (append (abnf::tree->string d)
                                         (append (abnf::tree->string x)
                                                 rest)))))))
           (<= (len (mv-nth 1 (lex-integer-literal
                               ver (append (abnf::tree->string d)
                                       (append (abnf::tree->string x)
                                               rest)))))
               (len rest)))
  :rule-classes :linear
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-integer-literal
           lex-dec-literal-when-tree-match
           lex-option-suffix-no-e-when-tree-match
           not-dec-digit/underscore-when-option-suffix-no-e
           lex-*-dec-digit/underscore-when-not-item
           nat-listp-of-tree->string-when-cst-matchp$
           identifier-continue-codes-p-of-append
           identifier-continue-codes-p-when-dec-literal
           identifier-continue-codes-p-when-option-suffix-no-e)
  :disable (acl2::prefixp-of-cons-left
            acl2::prefixp-of-append-arg2
            acl2::associativity-of-append)
  :use ((:instance len-of-lex-*-dec-digit/underscore-<=
                   (input rest))
        (:instance len-of-lex-option-suffix-no-e-<=
                   (input (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance len-of-lex-integer-literal-when-radix-prefix
                   (y (append (abnf::tree->string d)
                              (abnf::tree->string x))))))

; The companion for a decimal literal and an optional suffix
; has one more hypothesis:
; the string of the two trees does not start with a radix prefix.
; This is the first clause of [SC7]
; (see lexeme-cst-reserved-number-okp).
; Without it the companion does not hold:
; on 0b1 the function returns the tree with a binary literal,
; and not the tree with the decimal literal 0 and the suffix b1.
; With it, the input can still start with a radix prefix,
; when the string of the trees is just 0
; and the remaining input starts with "b", "o", or "x":
; then the function lexes a literal in the radix of the prefix,
; which has at least the two characters of the prefix,
; and so goes into the remaining input.

(defruled start-of-tree->string-when-dec-literal
  (implies (cst-matchp tree "dec-literal")
           (and (consp (abnf::tree->string tree))
                (natp (car (abnf::tree->string tree)))
                (<= #x30 (car (abnf::tree->string tree)))
                (<= (car (abnf::tree->string tree)) #x39)))
  :enable (tree-matching
           first-of-tree->string-when-dec-digit)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defmacro def-len-of-lex-radix-literal-bound (fn)
  `(defruled ,(acl2::packn-pos (list 'len-of- fn '-bound) fn)
     (implies (not (reserrp (mv-nth 0 (,fn input))))
              (<= (+ 2 (len (mv-nth 1 (,fn input))))
                  (len input)))
     :rule-classes :linear
     :enable (,fn
              len-of-rest-of-parse-schars)))

(def-len-of-lex-radix-literal-bound lex-bin-literal)
(def-len-of-lex-radix-literal-bound lex-oct-literal)
(def-len-of-lex-radix-literal-bound lex-hex-literal)

(defruled len-of-lex-integer-literal-bound-when-radix-prefix
  (implies (and (not (reserrp (mv-nth 0 (lex-integer-literal ver input))))
                (or (prefixp '(#x30 #x78) (nat-list-fix input))
                    (prefixp '(#x30 #x62) (nat-list-fix input))
                    (prefixp '(#x30 #x6f) (nat-list-fix input))))
           (<= (+ 2 (len (mv-nth 1 (lex-integer-literal ver input))))
               (len input)))
  :rule-classes :linear
  :enable (lex-integer-literal
           len-of-lex-bin-literal-bound
           len-of-lex-oct-literal-bound
           len-of-lex-hex-literal-bound)
  :disable (acl2::prefixp-of-cons-left
            acl2::prefixp-of-cons-right
            acl2::len-of-cdr))

; If a list starts an input extended by more input,
; and does not start the input alone, then it is longer than the input.

(defrulel len-when-prefixp-of-append-and-not-prefixp
  (implies (and (prefixp p (append s rest))
                (not (prefixp p s)))
           (< (len s) (len p)))
  :rule-classes nil
  :induct (cdr-cdr-induction p s)
  :enable (prefixp append len fix)
  :disable acl2::len-of-cdr)

(defruled lex-integer-literal-tree-of-dec-literal-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp x "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (radix-prefix-p (append (abnf::tree->string d)
                                             (abnf::tree->string x))))
                (not (reserrp
                      (mv-nth 0 (lex-integer-literal
                                 ver (append (abnf::tree->string d)
                                         (append (abnf::tree->string x)
                                                 rest))))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-integer-literal
                                    ver (append (abnf::tree->string d)
                                            (append (abnf::tree->string x)
                                                    rest)))))))
           (equal (mv-nth 0 (lex-integer-literal
                             ver (append (abnf::tree->string d)
                                     (append (abnf::tree->string x)
                                             rest))))
                  (abnf::tree-nonleaf
                   (abnf::rulename "integer-literal")
                   (list (list (abnf::tree-nonleaf nil (list (list d))))
                         (list x)))))
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-integer-literal
           radix-prefix-p
           start-of-tree->string-when-dec-literal
           lex-dec-literal-when-tree-match
           lex-option-suffix-no-e-when-tree-match
           not-dec-digit/underscore-when-option-suffix-no-e
           lex-*-dec-digit/underscore-when-not-item
           lex-*-dec-digit/underscore-when-nothing-taken
           nat-listp-of-tree->string-when-cst-matchp$
           fix)
  :disable (acl2::prefixp-of-cons-left
            acl2::prefixp-of-append-arg2)
  :use ((:instance len-of-lex-*-dec-digit/underscore-<=
                   (input rest))
        (:instance len-of-lex-option-suffix-no-e-<=
                   (input (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance lex-dec-literal-tree-when-tree-match
                   (tree d)
                   (rest (append (abnf::tree->string x) rest)))
        (:instance lex-option-suffix-no-e-tree-when-tree-match
                   (tree x))
        (:instance len-of-lex-integer-literal-bound-when-radix-prefix
                   (input (append (abnf::tree->string d)
                                  (append (abnf::tree->string x) rest))))
        (:instance len-when-prefixp-of-append-and-not-prefixp
                   (p '(#x30 #x78))
                   (s (append (abnf::tree->string d)
                              (abnf::tree->string x))))
        (:instance len-when-prefixp-of-append-and-not-prefixp
                   (p '(#x30 #x62))
                   (s (append (abnf::tree->string d)
                              (abnf::tree->string x))))
        (:instance len-when-prefixp-of-append-and-not-prefixp
                   (p '(#x30 #x6f))
                   (s (append (abnf::tree->string d)
                              (abnf::tree->string x))))))

; The theorem for integer literals.
; The function builds the group for the literals without a radix prefix
; itself, so the proof opens the tree for that group, and only that one:
; the strings of the other subtrees stay closed,
; for the theorems above to apply.
; The companion has the hypothesis from [SC7] explained above,
; for a tree whose literal is decimal.

(defruled tree->string-when-no-rulename
  (implies (and (equal (abnf::tree-kind tree) :nonleaf)
                (not (abnf::tree-nonleaf->rulename? tree)))
           (equal (abnf::tree->string tree)
                  (abnf::tree-list-list->string
                   (abnf::tree-nonleaf->branches tree))))
  :expand (abnf::tree->string tree))

(def-lex-when-tree-match lex-integer-literal "integer-literal" :at-most-if-ok
  :sc4 t
  :hyp (nat-listp rest)
  :enable (tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           lex-integer-literal-of-dec-literal-and-suffix
           lex-integer-literal-of-bin-literal-and-suffix
           lex-integer-literal-of-oct-literal-and-suffix
           lex-integer-literal-of-hex-literal-and-suffix)
  :disable (lex-integer-literal abnf::tree->string)
  :expand ((abnf::tree->string tree))
  :tree-only (tree-match-element-p-of-group
              tree->string-when-no-rulename
              not-tree-match-element-p-of-rulename-when-leafterm
              lex-integer-literal-tree-of-dec-literal-and-suffix
              lex-integer-literal-tree-of-bin-literal-and-suffix
              lex-integer-literal-tree-of-oct-literal-and-suffix
              lex-integer-literal-tree-of-hex-literal-and-suffix)
  :tree-hyp (implies (cst-matchp
                      (car (car (abnf::tree-nonleaf->branches
                                 (car (car (abnf::tree-nonleaf->branches
                                            tree))))))
                      "dec-literal")
                     (not (radix-prefix-p (abnf::tree->string tree)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Float literals.

; A float literal has one of four shapes:
; digits and a period;
; digits, a period, digits, and an optional suffix;
; and the last two with an exponent before the suffix,
; the period and the digits after it being optional then.
; The function looks at what follows the first digits,
; and each part of the string of a tree is followed by
; a character that does not continue it:
; a period, the letter of an exponent, or the first character of a suffix.
; So there is a theorem for each shape, about the strings of the subtrees,
; proved like the ones for integer literals above.
; For the first shape, the function takes the period
; only if what follows leaves the period to the literal,
; which is the side condition [SC14] on the tree and the remaining input:
; it is a hypothesis of the theorem.

(define exponent-letter-code-p (code)
  :returns (yes/no booleanp)
  :parents (lexer-tree-completeness)
  :short "Recognize the two letters that start an exponent."
  (or (equal code #x65) ; e
      (equal code #x45))) ; E

(defruled exponent-letter-ahead-p-of-append-when-consp
  (implies (and (consp x)
                (natp (car x)))
           (equal (exponent-letter-ahead-p (append x rest))
                  (exponent-letter-code-p (car x))))
  :enable (exponent-letter-ahead-p
           exponent-letter-code-p
           prefixp
           nfix)
  :expand (nat-list-fix (append x rest)))

(defruled exponent-letter-ahead-p-of-cons
  (implies (natp a)
           (equal (exponent-letter-ahead-p (cons a x))
                  (exponent-letter-code-p a)))
  :enable (exponent-letter-ahead-p
           exponent-letter-code-p
           prefixp
           nfix)
  :expand (nat-list-fix (cons a x)))

(defruled not-dec-digit/underscore-code-p-when-exponent-letter-code-p
  (implies (exponent-letter-code-p code)
           (not (dec-digit/underscore-code-p code)))
  :enable (exponent-letter-code-p
           dec-digit/underscore-code-p))

(defruled exponent-letter-code-p-of-first-when-float-exponent
  (implies (cst-matchp tree "float-exponent")
           (and (consp (abnf::tree->string tree))
                (natp (car (abnf::tree->string tree)))
                (exponent-letter-code-p (car (abnf::tree->string tree)))))
  :enable (tree-matching
           inline-groups
           exponent-letter-code-p)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(def-first-of-tree->string-not "ascii-letter-no-e"
  exponent-letter-code-p
  not-exponent-letter-when-ascii-letter-no-e
  :leaf t)

(def-first-of-tree->string-not "non-ascii-identifier-start"
  exponent-letter-code-p
  not-exponent-letter-when-non-ascii-identifier-start
  :leaf t)

(def-first-of-tree->string-not "suffix-no-e"
  exponent-letter-code-p
  not-exponent-letter-when-suffix-no-e
  :enable (not-exponent-letter-when-ascii-letter-no-e
           not-exponent-letter-when-non-ascii-identifier-start))

(def-first-of-tree->string-not "[ suffix-no-e ]"
  exponent-letter-code-p
  not-exponent-letter-when-option-suffix-no-e
  :when-consp t
  :enable (not-exponent-letter-when-suffix-no-e))

(def-first-of-tree->string-not "ascii-letter"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-ascii-letter
  :leaf t)

(def-first-of-tree->string-not "identifier-start"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-identifier-start
  :enable (not-dec-digit/underscore-when-ascii-letter
           not-dec-digit/underscore-when-non-ascii-identifier-start))

(def-first-of-tree->string-not "suffix-no-underscore"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-suffix-no-underscore
  :enable (not-dec-digit/underscore-when-identifier-start))

(def-first-of-tree->string-not "[ suffix-no-underscore ]"
  dec-digit/underscore-code-p
  not-dec-digit/underscore-when-option-suffix-no-underscore
  :when-consp t
  :enable (not-dec-digit/underscore-when-suffix-no-underscore))

(defruled lex-float-literal-of-dec-literal-and-period
  (implies (and (cst-matchp d "dec-literal")
                (number-period-follower-okp ver rest)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append (abnf::tree->string d)
                                         (append '(#x2e) rest)))))))
           (<= (len (mv-nth 1 (lex-float-literal
                               ver (append (abnf::tree->string d)
                                       (append '(#x2e) rest)))))
               (len rest)))
  :rule-classes :linear
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           exponent-letter-ahead-p
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$))

(defruled lex-float-literal-of-fraction-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp d2 "dec-literal")
                (cst-matchp x "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append
                                  (abnf::tree->string d)
                                  (append
                                   '(#x2e)
                                   (append (abnf::tree->string d2)
                                           (append (abnf::tree->string x)
                                                   rest)))))))))
           (<= (len (mv-nth 1 (lex-float-literal
                               ver (append
                                (abnf::tree->string d)
                                (append
                                 '(#x2e)
                                 (append (abnf::tree->string d2)
                                         (append (abnf::tree->string x)
                                                 rest)))))))
               (len rest)))
  :rule-classes :linear
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           number-period-follower-okp
           identifier-start-code-p-when-ascii
           start-of-tree->string-when-dec-literal
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-ahead-p-of-cons
           not-exponent-letter-when-option-suffix-no-e
           not-dec-digit/underscore-when-option-suffix-no-e
           lex-option-suffix-no-e-when-tree-match
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$))

(defruled lex-float-literal-of-exponent-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp e "float-exponent")
                (cst-matchp x "[ suffix-no-underscore ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append
                                  (abnf::tree->string d)
                                  (append (abnf::tree->string e)
                                          (append (abnf::tree->string x)
                                                  rest))))))))
           (<= (len (mv-nth 1 (lex-float-literal
                               ver (append
                                (abnf::tree->string d)
                                (append (abnf::tree->string e)
                                        (append (abnf::tree->string x)
                                                rest))))))
               (len rest)))
  :rule-classes :linear
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-float-exponent-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-code-p-of-first-when-float-exponent
           not-dec-digit/underscore-code-p-when-exponent-letter-code-p
           not-dec-digit/underscore-when-option-suffix-no-underscore
           lex-option-suffix-no-underscore-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$))

(defruled lex-float-literal-of-fraction-exponent-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp d2 "dec-literal")
                (cst-matchp e "float-exponent")
                (cst-matchp x "[ suffix-no-underscore ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append
                                  (abnf::tree->string d)
                                  (append
                                   '(#x2e)
                                   (append
                                    (abnf::tree->string d2)
                                    (append
                                     (abnf::tree->string e)
                                     (append (abnf::tree->string x)
                                             rest))))))))))
           (<= (len (mv-nth 1 (lex-float-literal
                               ver (append
                                (abnf::tree->string d)
                                (append
                                 '(#x2e)
                                 (append
                                  (abnf::tree->string d2)
                                  (append
                                   (abnf::tree->string e)
                                   (append (abnf::tree->string x)
                                           rest))))))))
               (len rest)))
  :rule-classes :linear
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-float-exponent-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           number-period-follower-okp
           identifier-start-code-p-when-ascii
           start-of-tree->string-when-dec-literal
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-ahead-p-of-cons
           exponent-letter-code-p-of-first-when-float-exponent
           not-dec-digit/underscore-code-p-when-exponent-letter-code-p
           not-dec-digit/underscore-when-option-suffix-no-underscore
           lex-option-suffix-no-underscore-when-tree-match
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$))

; The companions for the four shapes give the tree that the function builds
; from the subtrees, when it does not go into the remaining input.
; Then the functions for the parts that the tree does not have
; (more digits, an exponent, a suffix) have taken nothing of that input.

(defruled lex-float-literal-tree-of-dec-literal-and-period
  (implies (and (cst-matchp d "dec-literal")
                (number-period-follower-okp ver rest)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append (abnf::tree->string d)
                                         (append '(#x2e) rest))))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-float-literal
                                    ver (append (abnf::tree->string d)
                                            (append '(#x2e) rest)))))))
           (equal (mv-nth 0 (lex-float-literal
                             ver (append (abnf::tree->string d)
                                     (append '(#x2e) rest))))
                  (abnf::tree-nonleaf
                   (abnf::rulename "float-literal")
                   (list (list d)
                         (list (abnf::tree-leafterm '(#x2e)))))))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           exponent-letter-ahead-p
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$
           tree-building
           fix)
  :use ((:instance lex-dec-literal-tree-when-tree-match
                   (tree d)
                   (rest (append '(#x2e) rest)))
        (:instance len-of-lex-dec-literal-<
                   (input rest))
        (:instance len-of-lex-float-exponent-<=
                   (input (mv-nth 1 (lex-dec-literal rest))))
        (:instance len-of-lex-option-suffix-no-underscore-<=
                   (input (mv-nth 1 (lex-float-exponent
                                     (mv-nth 1 (lex-dec-literal rest))))))
        (:instance len-of-lex-option-suffix-no-e-<=
                   (input (mv-nth 1 (lex-dec-literal rest))))))

(defruled lex-float-literal-tree-of-fraction-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp d2 "dec-literal")
                (cst-matchp x "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append
                                  (abnf::tree->string d)
                                  (append
                                   '(#x2e)
                                   (append (abnf::tree->string d2)
                                           (append (abnf::tree->string x)
                                                   rest))))))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-float-literal
                                    ver (append
                                     (abnf::tree->string d)
                                     (append
                                      '(#x2e)
                                      (append (abnf::tree->string d2)
                                              (append (abnf::tree->string x)
                                                      rest)))))))))
           (equal (mv-nth 0 (lex-float-literal
                             ver (append
                              (abnf::tree->string d)
                              (append
                               '(#x2e)
                               (append (abnf::tree->string d2)
                                       (append (abnf::tree->string x)
                                               rest))))))
                  (abnf::tree-nonleaf
                   (abnf::rulename "float-literal")
                   (list (list d)
                         (list (abnf::tree-leafterm '(#x2e)))
                         (list d2)
                         (list x)))))
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           lex-*-dec-digit/underscore-when-nothing-taken
           number-period-ahead-p-is-period-and-follower-okp
           number-period-follower-okp
           identifier-start-code-p-when-ascii
           start-of-tree->string-when-dec-literal
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-ahead-p-of-cons
           not-exponent-letter-when-option-suffix-no-e
           not-dec-digit/underscore-when-option-suffix-no-e
           lex-option-suffix-no-e-when-tree-match
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$
           tree-building
           fix)
  :use ((:instance lex-dec-literal-tree-when-tree-match
                   (tree d)
                   (rest (append '(#x2e)
                                 (append (abnf::tree->string d2)
                                         (append (abnf::tree->string x)
                                                 rest)))))
        (:instance lex-dec-literal-tree-when-tree-match
                   (tree d2)
                   (rest (append (abnf::tree->string x) rest)))
        (:instance lex-option-suffix-no-e-tree-when-tree-match
                   (tree x))
        (:instance len-of-lex-*-dec-digit/underscore-<=
                   (input rest))
        (:instance len-of-lex-option-suffix-no-e-<=
                   (input (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance len-of-lex-float-exponent-<=
                   (input (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance len-of-lex-option-suffix-no-underscore-<=
                   (input (mv-nth 1 (lex-float-exponent
                                     (mv-nth 1 (lex-*-dec-digit/underscore
                                                rest))))))))

(defruled lex-float-literal-tree-of-exponent-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp e "float-exponent")
                (cst-matchp x "[ suffix-no-underscore ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append
                                  (abnf::tree->string d)
                                  (append (abnf::tree->string e)
                                          (append (abnf::tree->string x)
                                                  rest)))))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-float-literal
                                    ver (append
                                     (abnf::tree->string d)
                                     (append (abnf::tree->string e)
                                             (append (abnf::tree->string x)
                                                     rest))))))))
           (equal (mv-nth 0 (lex-float-literal
                             ver (append
                              (abnf::tree->string d)
                              (append (abnf::tree->string e)
                                      (append (abnf::tree->string x)
                                              rest)))))
                  (abnf::tree-nonleaf
                   (abnf::rulename "float-literal")
                   (list (list d)
                         (list (abnf::tree-nonleaf nil nil))
                         (list e)
                         (list x)))))
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-float-exponent-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           lex-*-dec-digit/underscore-when-nothing-taken
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-code-p-of-first-when-float-exponent
           not-dec-digit/underscore-code-p-when-exponent-letter-code-p
           not-dec-digit/underscore-when-option-suffix-no-underscore
           lex-option-suffix-no-underscore-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$
           tree-building
           fix)
  :use ((:instance lex-dec-literal-tree-when-tree-match
                   (tree d)
                   (rest (append (abnf::tree->string e)
                                 (append (abnf::tree->string x) rest))))
        (:instance lex-float-exponent-tree-when-tree-match
                   (tree e)
                   (rest (append (abnf::tree->string x) rest)))
        (:instance lex-option-suffix-no-underscore-tree-when-tree-match
                   (tree x))
        (:instance len-of-lex-*-dec-digit/underscore-<=
                   (input rest))
        (:instance len-of-lex-option-suffix-no-underscore-<=
                   (input (mv-nth 1 (lex-*-dec-digit/underscore rest))))))

(defruled lex-float-literal-tree-of-fraction-exponent-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp d2 "dec-literal")
                (cst-matchp e "float-exponent")
                (cst-matchp x "[ suffix-no-underscore ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-float-literal
                                 ver (append
                                  (abnf::tree->string d)
                                  (append
                                   '(#x2e)
                                   (append
                                    (abnf::tree->string d2)
                                    (append
                                     (abnf::tree->string e)
                                     (append (abnf::tree->string x)
                                             rest)))))))))
                (<= (len rest)
                    (len (mv-nth 1 (lex-float-literal
                                    ver (append
                                     (abnf::tree->string d)
                                     (append
                                      '(#x2e)
                                      (append
                                       (abnf::tree->string d2)
                                       (append
                                        (abnf::tree->string e)
                                        (append (abnf::tree->string x)
                                                rest))))))))))
           (equal (mv-nth 0 (lex-float-literal
                             ver (append
                              (abnf::tree->string d)
                              (append
                               '(#x2e)
                               (append
                                (abnf::tree->string d2)
                                (append
                                 (abnf::tree->string e)
                                 (append (abnf::tree->string x)
                                         rest)))))))
                  (abnf::tree-nonleaf
                   (abnf::rulename "float-literal")
                   (list (list d)
                         (list (abnf::tree-nonleaf
                                nil
                                (list (list (abnf::tree-leafterm '(#x2e)))
                                      (list d2))))
                         (list e)
                         (list x)))))
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-float-exponent-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           lex-*-dec-digit/underscore-when-nothing-taken
           number-period-ahead-p-is-period-and-follower-okp
           number-period-follower-okp
           identifier-start-code-p-when-ascii
           start-of-tree->string-when-dec-literal
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-ahead-p-of-cons
           exponent-letter-code-p-of-first-when-float-exponent
           not-dec-digit/underscore-code-p-when-exponent-letter-code-p
           not-dec-digit/underscore-when-option-suffix-no-underscore
           lex-option-suffix-no-underscore-when-tree-match
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$
           tree-building
           fix)
  :use ((:instance lex-dec-literal-tree-when-tree-match
                   (tree d)
                   (rest (append
                          '(#x2e)
                          (append
                           (abnf::tree->string d2)
                           (append (abnf::tree->string e)
                                   (append (abnf::tree->string x) rest))))))
        (:instance lex-dec-literal-tree-when-tree-match
                   (tree d2)
                   (rest (append (abnf::tree->string e)
                                 (append (abnf::tree->string x) rest))))
        (:instance lex-float-exponent-tree-when-tree-match
                   (tree e)
                   (rest (append (abnf::tree->string x) rest)))
        (:instance lex-option-suffix-no-underscore-tree-when-tree-match
                   (tree x))
        (:instance len-of-lex-*-dec-digit/underscore-<=
                   (input rest))
        (:instance len-of-lex-option-suffix-no-underscore-<=
                   (input (mv-nth 1 (lex-*-dec-digit/underscore rest))))))

; The theorem for float literals.
; The function builds the option for the period and the digits after it
; itself, so the proof opens the tree for that option, and only that one.
; A float literal that ends with its period is the first shape.

(defruled tree->string-when-leafterm
  (implies (equal (abnf::tree-kind tree) :leafterm)
           (equal (abnf::tree->string tree)
                  (abnf::tree-leafterm->get tree)))
  :expand (abnf::tree->string tree))

(defruled car-of-last-of-append-when-consp
  (implies (consp y)
           (equal (car (last (append x y)))
                  (car (last y))))
  :induct (len x)
  :enable (append last (:induction len)))

(def-lex-when-tree-match lex-float-literal "float-literal" :at-most-if-ok
  :sc4 t
  :hyp (and (nat-listp rest)
            (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                     (number-period-follower-okp ver rest)))
  :enable (tree->string-when-no-rulename
           tree->string-when-leafterm
           not-tree-match-element-p-of-rulename-when-leafterm
           car-of-last-of-append-when-consp
           lex-float-literal-of-dec-literal-and-period
           lex-float-literal-of-fraction-and-suffix
           lex-float-literal-of-exponent-and-suffix
           lex-float-literal-of-fraction-exponent-and-suffix)
  :disable (lex-float-literal
            abnf::tree->string
            acl2::last-of-append)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (cadr (abnf::tree-nonleaf->branches tree)))
             element rules)))
  :tree-only (tree->string-when-no-rulename
              tree->string-when-leafterm
              not-tree-match-element-p-of-rulename-when-leafterm
              car-of-last-of-append-when-consp
              lex-float-literal-tree-of-dec-literal-and-period
              lex-float-literal-tree-of-fraction-and-suffix
              lex-float-literal-tree-of-exponent-and-suffix
              lex-float-literal-tree-of-fraction-exponent-and-suffix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; How the strings of comments start.

; The lexer chooses the kind of a comment from its first characters.
; These theorems say how the string of a tree
; for each kind of comment starts,
; as far as that choice needs:
; which the first characters are,
; and which character does not follow them.
; (The car of the rest of a string that ends is nil,
; so a statement that a character of a string is not a given one
; also covers the strings that end before it.)
; For a line comment that may be just its opening characters,
; the last conjunct gives the length of the string in that case.

(def-first-of-tree->string "not-slash-bang-lf"
  (and (natp first)
       (not (equal first #x2f))
       (not (equal first #x21))))

(def-first-of-tree->string "not-slash-lf"
  (and (natp first)
       (not (equal first #x2f))))

(defruled start-of-tree->string-when-line-comment
  (implies (cst-matchp tree "line-comment")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (consp (cdr string))
                  (equal (car string) #x2f)
                  (equal (cadr string) #x2f)
                  (not (equal (caddr string) #x21))
                  (implies (equal (caddr string) #x2f)
                           (and (consp (cdddr string))
                                (equal (cadddr string) #x2f)))
                  (implies (not (consp (cddr string)))
                           (equal (len string) 2)))))
  :enable (tree-matching
           inline-groups
           first-of-tree->string-when-not-slash-bang-lf)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled start-of-tree->string-when-outer-line-doc
  (implies (cst-matchp tree "outer-line-doc")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (consp (cdr string))
                  (consp (cddr string))
                  (equal (car string) #x2f)
                  (equal (cadr string) #x2f)
                  (equal (caddr string) #x2f)
                  (not (equal (cadddr string) #x2f))
                  (implies (not (consp (cdddr string)))
                           (equal (len string) 3)))))
  :enable (tree-matching
           inline-groups
           first-of-tree->string-when-not-slash-lf)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled start-of-tree->string-when-inner-line-doc
  (implies (cst-matchp tree "inner-line-doc")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (consp (cdr string))
                  (consp (cddr string))
                  (equal (car string) #x2f)
                  (equal (cadr string) #x2f)
                  (equal (caddr string) #x21))))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The theorem for block comments is about
; any string that satisfies [SC2], and not about trees:
; it is rest-input-of-lex-lexeme-when-block-comment-string-p,
; proved with the other theorems about [SC2].
; The strings of the trees for the three kinds of block comments
; satisfy [SC2], which is proved below.
; First, how they start.

(defmacro def-start-of-tree->string-when-block-comment (rule)
  `(defruled ,(acl2::packn-pos
               (list 'start-of-tree->string-when- (acl2::string-upcase rule))
               'lex-whitespace-char)
     (implies (cst-matchp tree ,rule)
              (b* ((string (abnf::tree->string tree)))
                (and (consp string)
                     (consp (cdr string))
                     (equal (car string) #x2f)
                     (equal (cadr string) #x2a))))
     :enable tree-matching
     :expand ((:free (element rules)
               (abnf::tree-match-element-p tree element rules))
              (abnf::tree-terminatedp tree))))

(def-start-of-tree->string-when-block-comment "block-comment")
(def-start-of-tree->string-when-block-comment "outer-block-doc")
(def-start-of-tree->string-when-block-comment "inner-block-doc")
(def-start-of-tree->string-when-block-comment "block-comment-or-doc")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules for block comments give complete block comments [SC2].

; The string of a tree for any of the three kinds of block comments
; satisfies block-comment-string-p:
; its nesting depth returns to zero exactly at its end.
; The rules say that within a comment
; a star is followed by a slash only where the two close a comment,
; and a slash by a star only where the two open a nested comment;
; so the scan of [SC2], which counts every /* and every */,
; goes through the string as the tree is built.

; The scan, one step at a time.

(defruledl bc-rest-closes-p-of-cons-when-plain
  (implies (and (posp d)
                (natp c)
                (not (equal c #x2a))
                (not (equal c #x2f))
                (nat-listp y))
           (equal (bc-rest-closes-p (cons c y) d)
                  (bc-rest-closes-p y d)))
  :expand ((bc-rest-closes-p (cons c y) d))
  :enable (posp nfix))

(defruledl bc-rest-closes-p-of-cons-of-star
  (implies (and (posp d)
                (nat-listp y)
                (not (equal (car y) #x2f)))
           (equal (bc-rest-closes-p (cons #x2a y) d)
                  (bc-rest-closes-p y d)))
  :expand ((bc-rest-closes-p (cons #x2a y) d))
  :enable (posp nfix))

(defruledl bc-rest-closes-p-of-cons-of-slash
  (implies (and (posp d)
                (nat-listp y)
                (not (equal (car y) #x2a)))
           (equal (bc-rest-closes-p (cons #x2f y) d)
                  (bc-rest-closes-p y d)))
  :expand ((bc-rest-closes-p (cons #x2f y) d))
  :enable (posp nfix))

(defruledl bc-rest-closes-p-of-star-slash
  (implies (and (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (list* #x2a #x2f y) d)
                  (bc-rest-closes-p y (1- d))))
  :expand ((bc-rest-closes-p (list* #x2a #x2f y) d))
  :enable (posp nfix))

(defruledl bc-rest-closes-p-of-slash-star
  (implies (and (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (list* #x2f #x2a y) d)
                  (bc-rest-closes-p y (1+ d))))
  :expand ((bc-rest-closes-p (list* #x2f #x2a y) d))
  :enable (posp nfix))

(defruledl bc-rest-closes-p-of-append-when-one-plain
  (implies (and (equal (len x) 1)
                (nat-listp x)
                (not (equal (car x) #x2a))
                (not (equal (car x) #x2f))
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append x y) d)
                  (bc-rest-closes-p y d)))
  :use (:instance bc-rest-closes-p-of-cons-when-plain (c (car x)))
  :expand ((append x y)
           (append (cdr x) y)))

(defruledl nat-listp-of-append-when-nat-listp
  (implies (and (nat-listp a)
                (nat-listp b))
           (nat-listp (append a b))))

; Stars that are not followed by a slash,
; and slashes that are not followed by a star:
; the scan goes through them.

(defruledl car-of-append-of-stars-not-slash
  (implies (and (cst-list-elem-matchp trees "\"*\"")
                (not (equal (car y) #x2f)))
           (not (equal (car (append (abnf::tree-list->string trees) y))
                       #x2f)))
  :cases ((consp trees))
  :enable tree-matching)

(defruledl car-of-append-of-slashes-not-star
  (implies (and (cst-list-elem-matchp trees "\"/\"")
                (not (equal (car y) #x2a)))
           (not (equal (car (append (abnf::tree-list->string trees) y))
                       #x2a)))
  :cases ((consp trees))
  :enable tree-matching)

(defruledl bc-rest-closes-p-of-cons-of-star-and-stars
  (implies (and (abnf::tree-list-terminatedp trees)
                (abnf::tree-list-match-element-p
                 trees '(:char-val (:insensitive nil "*")) *lexical-grammar*)
                (posp d)
                (nat-listp y)
                (not (equal (car y) #x2f)))
           (equal (bc-rest-closes-p
                   (cons #x2a (append (abnf::tree-list->string trees) y)) d)
                  (bc-rest-closes-p
                   (append (abnf::tree-list->string trees) y) d)))
  :use ((:instance bc-rest-closes-p-of-cons-of-star
                   (y (append (abnf::tree-list->string trees) y)))
        car-of-append-of-stars-not-slash)
  :enable (cst-list-elem-matchp$
           abnf::nat-listp-of-tree-list->string-when-terminated
           nat-listp-of-append-when-nat-listp))

(defruledl bc-rest-closes-p-of-cons-of-slash-and-slashes
  (implies (and (abnf::tree-list-terminatedp trees)
                (abnf::tree-list-match-element-p
                 trees '(:char-val (:insensitive nil "/")) *lexical-grammar*)
                (posp d)
                (nat-listp y)
                (not (equal (car y) #x2a)))
           (equal (bc-rest-closes-p
                   (cons #x2f (append (abnf::tree-list->string trees) y)) d)
                  (bc-rest-closes-p
                   (append (abnf::tree-list->string trees) y) d)))
  :use ((:instance bc-rest-closes-p-of-cons-of-slash
                   (y (append (abnf::tree-list->string trees) y)))
        car-of-append-of-slashes-not-star)
  :enable (cst-list-elem-matchp$
           abnf::nat-listp-of-tree-list->string-when-terminated
           nat-listp-of-append-when-nat-listp))

(defruledl bc-rest-closes-p-of-append-of-stars
  (implies (and (cst-list-elem-matchp trees "\"*\"")
                (posp d)
                (nat-listp y)
                (not (equal (car y) #x2f)))
           (equal (bc-rest-closes-p (append (abnf::tree-list->string trees) y)
                                    d)
                  (bc-rest-closes-p y d)))
  :induct (len trees)
  :enable (tree-matching
           bc-rest-closes-p-of-cons-of-star-and-stars
           (:induction len))
  :expand ((:free (elem rules)
            (abnf::tree-list-match-element-p trees elem rules))
           (abnf::tree-list-terminatedp trees)))

(defruledl bc-rest-closes-p-of-append-of-slashes
  (implies (and (cst-list-elem-matchp trees "\"/\"")
                (posp d)
                (nat-listp y)
                (not (equal (car y) #x2a)))
           (equal (bc-rest-closes-p (append (abnf::tree-list->string trees) y)
                                    d)
                  (bc-rest-closes-p y d)))
  :induct (len trees)
  :enable (tree-matching
           bc-rest-closes-p-of-cons-of-slash-and-slashes
           (:induction len))
  :expand ((:free (elem rules)
            (abnf::tree-list-match-element-p trees elem rules))
           (abnf::tree-list-terminatedp trees)))

; The parts of a block comment that have no comment nested in them:
; a character other than a star and a slash,
; and stars with the character after them.

(local
 (progn
   (def-first-of-tree->string "not-star-slash"
     (and (not (equal first #x2a))
          (not (equal first #x2f))))
   (def-first-of-tree->string "block-star-run" (equal first #x2a))
   (def-first-of-tree->string "block-comment-or-doc" (equal first #x2f))
   (def-first-of-tree->string "( not-star-slash / block-comment-or-doc )"
     (not (equal first #x2a))
     :name first-of-tree->string-when-block-slash-run-end
     :enable (first-of-tree->string-when-not-star-slash
              first-of-tree->string-when-block-comment-or-doc))))

(defruledl bc-rest-closes-p-of-append-when-not-star-slash
  (implies (and (cst-matchp tree "not-star-slash")
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append (abnf::tree->string tree) y) d)
                  (bc-rest-closes-p y d)))
  :enable (tree-matching
           bc-rest-closes-p-of-append-when-one-plain)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl bc-rest-closes-p-of-append-when-not-star-bang-slash
  (implies (and (cst-matchp tree "not-star-bang-slash")
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append (abnf::tree->string tree) y) d)
                  (bc-rest-closes-p y d)))
  :enable (tree-matching
           bc-rest-closes-p-of-append-when-one-plain)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl bc-rest-closes-p-of-append-when-block-star-run
  (implies (and (cst-matchp tree "block-star-run")
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append (abnf::tree->string tree) y) d)
                  (bc-rest-closes-p y d)))
  :enable (tree-matching
           bc-rest-closes-p-of-cons-of-star-and-stars
           bc-rest-closes-p-of-append-of-stars
           bc-rest-closes-p-of-append-when-not-star-slash
           first-of-tree->string-when-not-star-slash
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The parts in which a comment may be nested:
; a nested comment, an item, slashes with what follows them,
; and a list of items.
; The rules for these are mutually recursive,
; so the proof is by induction on the trees.
; The scan goes from a tree, or a list of trees, to what follows it:
; in the induction, what follows a tree in a list
; is the rest of the list and what follows the list;
; and what follows the items of a nested comment
; is the stars before its closing */, that */,
; and what follows the comment,
; with one more comment open.

(local
 (defun bc-tree-induct (flag x y d)
   (declare (xargs :measure (if (eq flag :tree)
                                (abnf::tree-count x)
                              (abnf::tree-list-count x))
                   :ruler-extenders :all
                   :verify-guards nil)
            (irrelevant y d))
   (if (eq flag :tree)
       (if (equal (abnf::tree-kind x) :nonleaf)
           (b* ((branches (abnf::tree-nonleaf->branches x)))
             (list (if (and (consp branches)
                            (consp (car branches)))
                       (bc-tree-induct :tree (car (car branches)) y d)
                     nil)
                   (if (and (consp branches)
                            (consp (cdr branches)))
                       (bc-tree-induct :list
                                       (cadr branches)
                                       (append (abnf::tree-list->string
                                                (caddr branches))
                                               (append '(#x2a #x2f) y))
                                       (1+ d))
                     nil)
                   (if (and (consp branches)
                            (consp (cdr branches))
                            (consp (cadr branches)))
                       (bc-tree-induct :tree (car (cadr branches)) y d)
                     nil)))
         nil)
     (if (consp x)
         (list (bc-tree-induct :tree
                               (car x)
                               (append (abnf::tree-list->string (cdr x)) y)
                               d)
               (bc-tree-induct :list (cdr x) y d))
       nil))))

(defrulel bc-rest-closes-p-of-append-of-block-trees
  (if (eq flag :tree)
      (implies (and (or (cst-matchp x "block-comment-or-doc")
                        (cst-matchp x "block-item")
                        (cst-matchp x "block-slash-run")
                        (cst-matchp
                         x "( not-star-slash / block-comment-or-doc )"))
                    (posp d)
                    (nat-listp y))
               (equal (bc-rest-closes-p (append (abnf::tree->string x) y) d)
                      (bc-rest-closes-p y d)))
    (implies (and (cst-list-elem-matchp x "block-item")
                  (posp d)
                  (nat-listp y))
             (equal (bc-rest-closes-p (append (abnf::tree-list->string x) y)
                                      d)
                    (bc-rest-closes-p y d))))
  :rule-classes nil
  :induct (bc-tree-induct flag x y d)
  :enable (tree-matching
           bc-rest-closes-p-of-slash-star
           bc-rest-closes-p-of-star-slash
           bc-rest-closes-p-of-append-of-stars
           bc-rest-closes-p-of-append-of-slashes
           bc-rest-closes-p-of-cons-of-slash-and-slashes
           bc-rest-closes-p-of-append-when-not-star-slash
           bc-rest-closes-p-of-append-when-block-star-run
           first-of-tree->string-when-block-slash-run-end
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated
           posp
           fix)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)
           (:free (elem rules)
            (abnf::tree-list-match-element-p x elem rules))
           (abnf::tree-list-terminatedp x)))

(defruled bc-rest-closes-p-of-append-when-block-comment-or-doc
  :short "The scan of [SC2] goes through a nested block comment
          and leaves the nesting depth as it was."
  (implies (and (cst-matchp tree "block-comment-or-doc")
                (posp depth)
                (nat-listp rest))
           (equal (bc-rest-closes-p (append (abnf::tree->string tree) rest)
                                    depth)
                  (bc-rest-closes-p rest depth)))
  :use (:instance bc-rest-closes-p-of-append-of-block-trees
                  (flag :tree)
                  (x tree)
                  (y rest)
                  (d depth)))

(defruledl bc-rest-closes-p-of-append-when-block-slash-run
  (implies (and (cst-matchp tree "block-slash-run")
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append (abnf::tree->string tree) y) d)
                  (bc-rest-closes-p y d)))
  :use (:instance bc-rest-closes-p-of-append-of-block-trees
                  (flag :tree)
                  (x tree)))

(defruledl bc-rest-closes-p-of-append-when-block-items
  (implies (and (cst-list-elem-matchp trees "block-item")
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append (abnf::tree-list->string trees) y)
                                    d)
                  (bc-rest-closes-p y d)))
  :use (:instance bc-rest-closes-p-of-append-of-block-trees
                  (flag :list)
                  (x trees)))

; The first item of a plain block comment,
; and the first item with the items after it, if they are there.

(defruledl bc-rest-closes-p-of-append-when-block-first-item
  (implies (and (cst-matchp tree "block-first-item")
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append (abnf::tree->string tree) y) d)
                  (bc-rest-closes-p y d)))
  :enable (tree-matching
           not-tree-match-element-p-of-rulename-when-leafterm
           bc-rest-closes-p-of-cons-of-star
           bc-rest-closes-p-of-append-when-block-comment-or-doc
           bc-rest-closes-p-of-append-when-block-slash-run
           bc-rest-closes-p-of-append-when-block-star-run
           bc-rest-closes-p-of-append-when-not-star-bang-slash
           first-of-tree->string-when-block-star-run
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl bc-rest-closes-p-of-append-when-option-block-items
  (implies (and (cst-matchp tree "[ block-first-item *block-item ]")
                (posp d)
                (nat-listp y))
           (equal (bc-rest-closes-p (append (abnf::tree->string tree) y) d)
                  (bc-rest-closes-p y d)))
  :enable (tree-matching
           bc-rest-closes-p-of-append-when-block-first-item
           bc-rest-closes-p-of-append-when-block-items
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The three kinds of block comments.

(defruled block-comment-string-p-of-tree->string-when-block-comment
  :short "The string of a @('block-comment') CST
          is one complete block comment [SC2]."
  (implies (cst-matchp tree "block-comment")
           (block-comment-string-p (abnf::tree->string tree)))
  :enable (tree-matching
           block-comment-string-p
           bc-rest-closes-p-of-append-of-stars
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable tree-match-element-p-of-option
  :use (:instance bc-rest-closes-p-of-append-when-option-block-items
                  (tree (car (cadr (abnf::tree-nonleaf->branches tree))))
                  (y (append (abnf::tree-list->string
                              (caddr (abnf::tree-nonleaf->branches tree)))
                             '(#x2a #x2f)))
                  (d 1))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled block-comment-string-p-of-tree->string-when-outer-block-doc
  :short "The string of an @('outer-block-doc') CST
          is one complete block comment [SC2]."
  (implies (cst-matchp tree "outer-block-doc")
           (block-comment-string-p (abnf::tree->string tree)))
  :enable (tree-matching
           block-comment-string-p
           bc-rest-closes-p-of-cons-of-star
           bc-rest-closes-p-of-append-when-not-star-slash
           first-of-tree->string-when-not-star-slash
           bc-rest-closes-p-of-append-when-block-items
           bc-rest-closes-p-of-append-of-stars
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled block-comment-string-p-of-tree->string-when-inner-block-doc
  :short "The string of an @('inner-block-doc') CST
          is one complete block comment [SC2]."
  (implies (cst-matchp tree "inner-block-doc")
           (block-comment-string-p (abnf::tree->string tree)))
  :enable (tree-matching
           block-comment-string-p
           bc-rest-closes-p-of-cons-when-plain
           bc-rest-closes-p-of-append-when-block-items
           bc-rest-closes-p-of-append-of-stars
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The trees of block comments.

; The theorems above are about the strings of block comments [SC2].
; These are about their trees.
; The rules for block comments say where each part of a comment ends:
; a star is followed by a slash only where the two close a comment,
; and a slash by a star only where the two open a nested comment.
; So, on the string of a tree for a block comment, or for a part of one,
; followed by any remaining input,
; the lexing function returns the tree and leaves the remaining input.
; Each theorem gives both:
; there is one theorem for each function,
; named like the theorems above about the remaining input,
; and no separate companion about the tree.
; The theorems for a star, for a slash, and for the lists
; have hypotheses on what follows the string,
; since those functions look at it.

; Stars and slashes within a block comment.

(defruled lex-block-star-when-not-star
  (implies (not (and (consp input)
                     (equal (car input) #x2a)))
           (reserrp (mv-nth 0 (lex-block-star input))))
  :enable (lex-block-star
           parse-ichars-when-caseless-chars
           prefixp
           nfix)
  :expand (nat-list-fix input))

(defruled lex-block-star-when-star-slash
  (implies (and (consp input)
                (equal (car input) #x2a)
                (consp (cdr input))
                (equal (cadr input) #x2f))
           (reserrp (mv-nth 0 (lex-block-star input))))
  :enable (lex-block-star
           prefixp
           nfix)
  :expand ((nat-list-fix input)
           (nat-list-fix (cdr input))))

(defruled lex-block-slash-when-not-slash
  (implies (not (and (consp input)
                     (equal (car input) #x2f)))
           (reserrp (mv-nth 0 (lex-block-slash input))))
  :enable (lex-block-slash
           parse-ichars-when-caseless-chars
           prefixp
           nfix)
  :expand (nat-list-fix input))

(defruled lex-block-slash-when-slash-star
  (implies (and (consp input)
                (equal (car input) #x2f)
                (consp (cdr input))
                (equal (cadr input) #x2a))
           (reserrp (mv-nth 0 (lex-block-slash input))))
  :enable (lex-block-slash
           prefixp
           nfix)
  :expand ((nat-list-fix input)
           (nat-list-fix (cdr input))))

(defruled car-of-tree-list->string-when-stars
  (implies (and (cst-list-elem-matchp trees "\"*\"")
                (consp (abnf::tree-list->string trees)))
           (equal (car (abnf::tree-list->string trees))
                  #x2a))
  :cases ((consp trees))
  :enable tree-matching)

(defruled car-of-tree-list->string-when-slashes
  (implies (and (cst-list-elem-matchp trees "\"/\"")
                (consp (abnf::tree-list->string trees)))
           (equal (car (abnf::tree-list->string trees))
                  #x2f))
  :cases ((consp trees))
  :enable tree-matching)

; A star that is followed by more stars and then by no slash,
; and a slash that is followed by more slashes and then by no star.

(defruled lex-block-star-of-append-when-tree-match
  (implies (and (cst-matchp tree "\"*\"")
                (cst-list-elem-matchp trees "\"*\"")
                (nat-listp y)
                (not (equal (car y) #x2f)))
           (and (equal (mv-nth 0 (lex-block-star
                                  (append (abnf::tree->string tree)
                                          (append
                                           (abnf::tree-list->string trees)
                                           y))))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-star
                                  (append (abnf::tree->string tree)
                                          (append
                                           (abnf::tree-list->string trees)
                                           y))))
                       (append (abnf::tree-list->string trees) y))))
  :enable (tree-matching
           tree-building
           lex-block-star
           prefixp
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :use car-of-append-of-stars-not-slash
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled lex-block-slash-of-append-when-tree-match
  (implies (and (cst-matchp tree "\"/\"")
                (cst-list-elem-matchp trees "\"/\"")
                (nat-listp y)
                (not (equal (car y) #x2a)))
           (and (equal (mv-nth 0 (lex-block-slash
                                  (append (abnf::tree->string tree)
                                          (append
                                           (abnf::tree-list->string trees)
                                           y))))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-slash
                                  (append (abnf::tree->string tree)
                                          (append
                                           (abnf::tree-list->string trees)
                                           y))))
                       (append (abnf::tree-list->string trees) y))))
  :enable (tree-matching
           tree-building
           lex-block-slash
           prefixp
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :use car-of-append-of-slashes-not-star
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled lex-*-block-star-of-append-when-tree-list-match
  (implies (and (cst-list-elem-matchp trees "\"*\"")
                (nat-listp y)
                (reserrp (mv-nth 0 (lex-block-star y)))
                (not (equal (car y) #x2f)))
           (and (equal (mv-nth 0 (lex-*-block-star
                                  (append (abnf::tree-list->string trees) y)))
                       (abnf::tree-list-fix trees))
                (equal (mv-nth 1 (lex-*-block-star
                                  (append (abnf::tree-list->string trees) y)))
                       y)))
  :induct (len trees)
  :enable (tree-matching
           tree-building
           lex-*-block-star
           lex-block-star-of-append-when-tree-match
           car-of-tree-list->string-when-stars
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated
           (:induction len))
  :disable tree-matching-openers
  :expand ((lex-*-block-star y)
           (lex-*-block-star
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) y)))
           (:free (elem rules)
            (abnf::tree-list-match-element-p trees elem rules))
           (abnf::tree-list-terminatedp trees)))

(defruled lex-*-block-slash-of-append-when-tree-list-match
  (implies (and (cst-list-elem-matchp trees "\"/\"")
                (nat-listp y)
                (reserrp (mv-nth 0 (lex-block-slash y)))
                (not (equal (car y) #x2a)))
           (and (equal (mv-nth 0 (lex-*-block-slash
                                  (append (abnf::tree-list->string trees) y)))
                       (abnf::tree-list-fix trees))
                (equal (mv-nth 1 (lex-*-block-slash
                                  (append (abnf::tree-list->string trees) y)))
                       y)))
  :induct (len trees)
  :enable (tree-matching
           tree-building
           lex-*-block-slash
           lex-block-slash-of-append-when-tree-match
           car-of-tree-list->string-when-slashes
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated
           (:induction len))
  :disable tree-matching-openers
  :expand ((lex-*-block-slash y)
           (lex-*-block-slash
            (append (abnf::tree->string (car trees))
                    (append (abnf::tree-list->string (cdr trees)) y)))
           (:free (elem rules)
            (abnf::tree-list-match-element-p trees elem rules))
           (abnf::tree-list-terminatedp trees)))

; Stars with the character after them.

(defruled lex-block-star-run-when-tree-match
  (implies (and (cst-matchp tree "block-star-run")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-block-star-run
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-star-run
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :enable (tree-matching
           tree-building
           lex-block-star-run
           lex-block-star-of-append-when-tree-match
           lex-*-block-star-of-append-when-tree-list-match
           lex-block-star-when-not-star
           lex-not-star-slash-when-tree-match
           lex-not-star-slash-tree-when-tree-match
           first-of-tree->string-when-not-star-slash
           car-of-tree-list->string-when-stars
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (tree-matching-openers
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled lex-not-star-slash-when-star-or-slash
  (implies (and (consp input)
                (or (equal (car input) #x2a)
                    (equal (car input) #x2f)))
           (reserrp (mv-nth 0 (lex-not-star-slash input))))
  :enable (lex-not-star-slash
           abnf::parse-next))

; The functions for nested comments, one step at a time, on any input.

(defruled lex-block-comment-or-doc-of-open
  (implies (nat-listp z)
           (b* (((mv trees-items input2) (lex-*-block-item z))
                ((mv trees-stars input3) (lex-*-block-star input2))
                ((mv tree-close input4) (abnf::parse-ichars "*/" input3)))
             (implies (not (reserrp tree-close))
                      (and (equal (mv-nth 0 (lex-block-comment-or-doc
                                             (append '(#x2f #x2a) z)))
                                  (abnf::tree-nonleaf
                                   (abnf::rulename "block-comment-or-doc")
                                   (list (list (abnf::tree-leafterm
                                                '(#x2f #x2a)))
                                         trees-items
                                         trees-stars
                                         (list tree-close))))
                           (equal (mv-nth 1 (lex-block-comment-or-doc
                                             (append '(#x2f #x2a) z)))
                                  input4)))))
  :expand ((lex-block-comment-or-doc (append '(#x2f #x2a) z)))
  :enable (parse-ichars-of-append-codes
           tree-building)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1))

(defruled lex-*-block-item-when-item-fails
  (implies (and (nat-listp input)
                (reserrp (mv-nth 0 (lex-block-item input))))
           (and (equal (mv-nth 0 (lex-*-block-item input))
                       nil)
                (equal (mv-nth 1 (lex-*-block-item input))
                       input)))
  :expand (lex-*-block-item input))

(defruled lex-*-block-item-when-item-succeeds
  (implies (and (nat-listp input)
                (not (reserrp (mv-nth 0 (lex-block-item input)))))
           (and (equal (mv-nth 0 (lex-*-block-item input))
                       (cons (mv-nth 0 (lex-block-item input))
                             (mv-nth 0 (lex-*-block-item
                                        (mv-nth 1 (lex-block-item input))))))
                (equal (mv-nth 1 (lex-*-block-item input))
                       (mv-nth 1 (lex-*-block-item
                                  (mv-nth 1 (lex-block-item input)))))))
  :expand (lex-*-block-item input))

(defruled lex-block-item-when-comment-ahead
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2a) input)
                (not (reserrp (mv-nth 0 (lex-block-comment-or-doc input)))))
           (and (equal (mv-nth 0 (lex-block-item input))
                       (abnf::tree-nonleaf
                        (abnf::rulename "block-item")
                        (list (list (mv-nth 0 (lex-block-comment-or-doc
                                               input))))))
                (equal (mv-nth 1 (lex-block-item input))
                       (mv-nth 1 (lex-block-comment-or-doc input)))))
  :expand (lex-block-item input))

(defruled lex-block-item-when-not-star-slash-ahead
  (implies (and (nat-listp input)
                (not (reserrp (mv-nth 0 (lex-not-star-slash input)))))
           (and (equal (mv-nth 0 (lex-block-item input))
                       (abnf::tree-nonleaf
                        (abnf::rulename "block-item")
                        (list (list (mv-nth 0 (lex-not-star-slash input))))))
                (equal (mv-nth 1 (lex-block-item input))
                       (mv-nth 1 (lex-not-star-slash input)))))
  :cases ((and (consp input)
               (equal (car input) #x2f)))
  :expand (lex-block-item input)
  :enable (lex-not-star-slash-when-star-or-slash
           prefixp))

(defruled lex-block-item-when-star-run-ahead
  (implies (and (nat-listp input)
                (not (reserrp (mv-nth 0 (lex-block-star-run input)))))
           (and (equal (mv-nth 0 (lex-block-item input))
                       (abnf::tree-nonleaf
                        (abnf::rulename "block-item")
                        (list (list (mv-nth 0 (lex-block-star-run input))))))
                (equal (mv-nth 1 (lex-block-item input))
                       (mv-nth 1 (lex-block-star-run input)))))
  :cases ((and (consp input)
               (equal (car input) #x2a)))
  :expand (lex-block-item input)
  :enable (lex-block-star-run
           lex-block-star-when-not-star
           lex-not-star-slash-when-star-or-slash
           prefixp))

(defruled lex-block-item-when-slash-run-ahead
  (implies (and (nat-listp input)
                (not (prefixp '(#x2f #x2a) input))
                (not (reserrp (mv-nth 0 (lex-block-slash-run input)))))
           (and (equal (mv-nth 0 (lex-block-item input))
                       (abnf::tree-nonleaf
                        (abnf::rulename "block-item")
                        (list (list (mv-nth 0 (lex-block-slash-run input))))))
                (equal (mv-nth 1 (lex-block-item input))
                       (mv-nth 1 (lex-block-slash-run input)))))
  :cases ((and (consp input)
               (equal (car input) #x2f)))
  :expand ((lex-block-item input)
           (lex-block-slash-run input))
  :enable (lex-block-star-run
           lex-block-star-when-not-star
           lex-block-slash-when-not-slash
           lex-not-star-slash-when-star-or-slash))

(defruled lex-block-item-when-star-ahead-and-run-fails
  (implies (and (nat-listp input)
                (consp input)
                (equal (car input) #x2a)
                (reserrp (mv-nth 0 (lex-block-star-run input))))
           (reserrp (mv-nth 0 (lex-block-item input))))
  :expand ((lex-block-item input)
           (lex-block-slash-run input))
  :enable (lex-block-slash-when-not-slash
           lex-not-star-slash-when-star-or-slash
           prefixp))

(defruled lex-block-slash-run-when-char-after
  (b* (((mv tree1 input1) (lex-block-slash input))
       ((mv trees2 input2) (lex-*-block-slash input1))
       ((mv tree3 input3) (lex-not-star-slash input2)))
    (implies (and (not (reserrp tree1))
                  (not (reserrp tree3)))
             (and (equal (mv-nth 0 (lex-block-slash-run input))
                         (abnf::tree-nonleaf
                          (abnf::rulename "block-slash-run")
                          (list (cons tree1 trees2)
                                (list (abnf::tree-nonleaf
                                       nil (list (list tree3)))))))
                  (equal (mv-nth 1 (lex-block-slash-run input))
                         input3))))
  :expand (lex-block-slash-run input))

(defruled lex-block-slash-run-when-comment-after
  (b* (((mv tree1 input1) (lex-block-slash input))
       ((mv trees2 input2) (lex-*-block-slash input1))
       ((mv tree3 &) (lex-not-star-slash input2))
       ((mv tree4 input4) (lex-block-comment-or-doc input2)))
    (implies (and (not (reserrp tree1))
                  (reserrp tree3)
                  (not (reserrp tree4)))
             (and (equal (mv-nth 0 (lex-block-slash-run input))
                         (abnf::tree-nonleaf
                          (abnf::rulename "block-slash-run")
                          (list (cons tree1 trees2)
                                (list (abnf::tree-nonleaf
                                       nil (list (list tree4)))))))
                  (equal (mv-nth 1 (lex-block-slash-run input))
                         input4))))
  :expand (lex-block-slash-run input))

; The stars before the closing */ of a comment are not an item.

(defruled lex-block-star-run-of-stars-and-close
  (implies (and (cst-list-elem-matchp trees "\"*\"")
                (nat-listp y))
           (reserrp (mv-nth 0 (lex-block-star-run
                               (append (abnf::tree-list->string trees)
                                       (append '(#x2a #x2f) y))))))
  :cases ((consp trees))
  :enable (tree-matching
           lex-block-star-run
           lex-block-star-of-append-when-tree-match
           lex-*-block-star-of-append-when-tree-list-match
           lex-block-star-when-star-slash
           lex-not-star-slash-when-star-or-slash
           nat-listp-of-append-when-nat-listp)
  :disable (tree-matching-openers
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (elem rules)
            (abnf::tree-list-match-element-p trees elem rules))
           (abnf::tree-list-terminatedp trees)))

(defruled lex-block-item-of-stars-and-close
  (implies (and (cst-list-elem-matchp trees "\"*\"")
                (nat-listp y))
           (reserrp (mv-nth 0 (lex-block-item
                               (append (abnf::tree-list->string trees)
                                       (append '(#x2a #x2f) y))))))
  :use (:instance lex-block-item-when-star-ahead-and-run-fails
                  (input (append (abnf::tree-list->string trees)
                                 (append '(#x2a #x2f) y))))
  :enable (lex-block-star-run-of-stars-and-close
           car-of-tree-list->string-when-stars
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated
           cst-list-elem-matchp$)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1))

; The functions for nested comments on the strings of trees,
; given what they do on the strings of the trees within.

(defruled lex-block-comment-or-doc-when-tree-match-and-items
  (implies
   (and (cst-matchp x "block-comment-or-doc")
        (nat-listp y)
        (equal (mv-nth 0 (lex-*-block-item
                          (append
                           (abnf::tree-list->string
                            (cadr (abnf::tree-nonleaf->branches x)))
                           (append
                            (abnf::tree-list->string
                             (caddr (abnf::tree-nonleaf->branches x)))
                            (append '(#x2a #x2f) y)))))
               (cadr (abnf::tree-nonleaf->branches x)))
        (equal (mv-nth 1 (lex-*-block-item
                          (append
                           (abnf::tree-list->string
                            (cadr (abnf::tree-nonleaf->branches x)))
                           (append
                            (abnf::tree-list->string
                             (caddr (abnf::tree-nonleaf->branches x)))
                            (append '(#x2a #x2f) y)))))
               (append (abnf::tree-list->string
                        (caddr (abnf::tree-nonleaf->branches x)))
                       (append '(#x2a #x2f) y))))
   (and (equal (mv-nth 0 (lex-block-comment-or-doc
                          (append (abnf::tree->string x) y)))
               (abnf::tree-fix x))
        (equal (mv-nth 1 (lex-block-comment-or-doc
                          (append (abnf::tree->string x) y)))
               y)))
  :enable (tree-matching
           tree-building
           lex-block-comment-or-doc-of-open
           lex-*-block-star-of-append-when-tree-list-match
           lex-block-star-when-star-slash
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)))

; A slash run does not start with /*:
; after its first slash there is another slash,
; or a character that is not a star,
; or the slash that opens a nested comment.

(defruled start-of-tree->string-when-block-slash-run
  (implies (cst-matchp tree "block-slash-run")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (equal (car string) #x2f)
                  (consp (cdr string))
                  (not (equal (cadr string) #x2a)))))
  :enable (tree-matching
           car-of-tree-list->string-when-slashes
           first-of-tree->string-when-block-slash-run-end)
  :disable (tree-match-element-p-of-group)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled not-prefixp-of-open-when-block-slash-run
  (implies (cst-matchp tree "block-slash-run")
           (not (prefixp '(#x2f #x2a)
                         (append (abnf::tree->string tree) y))))
  :enable (prefixp)
  :use start-of-tree->string-when-block-slash-run)

(defruled prefixp-of-open-when-block-comment-or-doc
  (implies (cst-matchp tree "block-comment-or-doc")
           (prefixp '(#x2f #x2a)
                    (append (abnf::tree->string tree) y)))
  :enable (prefixp)
  :use start-of-tree->string-when-block-comment-or-doc)

; An item, by the kind of tree in it.

(defruled lex-block-item-when-tree-match-and-comment
  (implies
   (and (cst-matchp x "block-item")
        (nat-listp y)
        (cst-matchp (car (car (abnf::tree-nonleaf->branches x)))
                    "block-comment-or-doc")
        (equal (mv-nth 0 (lex-block-comment-or-doc
                          (append
                           (abnf::tree->string
                            (car (car (abnf::tree-nonleaf->branches x))))
                           y)))
               (car (car (abnf::tree-nonleaf->branches x))))
        (equal (mv-nth 1 (lex-block-comment-or-doc
                          (append
                           (abnf::tree->string
                            (car (car (abnf::tree-nonleaf->branches x))))
                           y)))
               y))
   (and (equal (mv-nth 0 (lex-block-item
                          (append (abnf::tree->string x) y)))
               (abnf::tree-fix x))
        (equal (mv-nth 1 (lex-block-item
                          (append (abnf::tree->string x) y)))
               y)))
  :enable (tree-matching
           tree-building
           lex-block-item-when-comment-ahead
           prefixp-of-open-when-block-comment-or-doc
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)))

(defruled lex-block-item-when-tree-match-and-slash-run
  (implies
   (and (cst-matchp x "block-item")
        (nat-listp y)
        (cst-matchp (car (car (abnf::tree-nonleaf->branches x)))
                    "block-slash-run")
        (equal (mv-nth 0 (lex-block-slash-run
                          (append
                           (abnf::tree->string
                            (car (car (abnf::tree-nonleaf->branches x))))
                           y)))
               (car (car (abnf::tree-nonleaf->branches x))))
        (equal (mv-nth 1 (lex-block-slash-run
                          (append
                           (abnf::tree->string
                            (car (car (abnf::tree-nonleaf->branches x))))
                           y)))
               y))
   (and (equal (mv-nth 0 (lex-block-item
                          (append (abnf::tree->string x) y)))
               (abnf::tree-fix x))
        (equal (mv-nth 1 (lex-block-item
                          (append (abnf::tree->string x) y)))
               y)))
  :enable (tree-matching
           tree-building
           lex-block-item-when-slash-run-ahead
           not-prefixp-of-open-when-block-slash-run
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)))

(defruled lex-block-item-when-tree-match-and-not-star-slash
  (implies
   (and (cst-matchp x "block-item")
        (nat-listp y)
        (cst-matchp (car (car (abnf::tree-nonleaf->branches x)))
                    "not-star-slash"))
   (and (equal (mv-nth 0 (lex-block-item
                          (append (abnf::tree->string x) y)))
               (abnf::tree-fix x))
        (equal (mv-nth 1 (lex-block-item
                          (append (abnf::tree->string x) y)))
               y)))
  :enable (tree-matching
           tree-building
           lex-block-item-when-not-star-slash-ahead
           lex-not-star-slash-when-tree-match
           lex-not-star-slash-tree-when-tree-match
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)))

(defruled lex-block-item-when-tree-match-and-star-run
  (implies
   (and (cst-matchp x "block-item")
        (nat-listp y)
        (cst-matchp (car (car (abnf::tree-nonleaf->branches x)))
                    "block-star-run"))
   (and (equal (mv-nth 0 (lex-block-item
                          (append (abnf::tree->string x) y)))
               (abnf::tree-fix x))
        (equal (mv-nth 1 (lex-block-item
                          (append (abnf::tree->string x) y)))
               y)))
  :enable (tree-matching
           tree-building
           lex-block-item-when-star-run-ahead
           lex-block-star-run-when-tree-match
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)))

; A slash run, by the kind of tree after the slashes.

(defruled lex-block-slash-run-when-tree-match-and-not-star-slash
  (implies
   (and (cst-matchp x "block-slash-run")
        (nat-listp y)
        (cst-matchp (car (car (abnf::tree-nonleaf->branches
                               (car (cadr (abnf::tree-nonleaf->branches
                                           x))))))
                    "not-star-slash"))
   (and (equal (mv-nth 0 (lex-block-slash-run
                          (append (abnf::tree->string x) y)))
               (abnf::tree-fix x))
        (equal (mv-nth 1 (lex-block-slash-run
                          (append (abnf::tree->string x) y)))
               y)))
  :enable (tree-matching
           tree-building
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           lex-block-slash-run-when-char-after
           lex-block-slash-of-append-when-tree-match
           lex-*-block-slash-of-append-when-tree-list-match
           lex-block-slash-when-not-slash
           lex-not-star-slash-when-tree-match
           lex-not-star-slash-tree-when-tree-match
           first-of-tree->string-when-not-star-slash
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (tree-match-element-p-of-char-val
            tree-match-element-p-of-num-val
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)))

(defruled lex-block-slash-run-when-tree-match-and-comment
  (implies
   (and (cst-matchp x "block-slash-run")
        (nat-listp y)
        (cst-matchp (car (car (abnf::tree-nonleaf->branches
                               (car (cadr (abnf::tree-nonleaf->branches
                                           x))))))
                    "block-comment-or-doc")
        (equal (mv-nth 0 (lex-block-comment-or-doc
                          (append
                           (abnf::tree->string
                            (car (car (abnf::tree-nonleaf->branches
                                       (car (cadr
                                             (abnf::tree-nonleaf->branches
                                              x)))))))
                           y)))
               (car (car (abnf::tree-nonleaf->branches
                          (car (cadr (abnf::tree-nonleaf->branches x)))))))
        (equal (mv-nth 1 (lex-block-comment-or-doc
                          (append
                           (abnf::tree->string
                            (car (car (abnf::tree-nonleaf->branches
                                       (car (cadr
                                             (abnf::tree-nonleaf->branches
                                              x)))))))
                           y)))
               y))
   (and (equal (mv-nth 0 (lex-block-slash-run
                          (append (abnf::tree->string x) y)))
               (abnf::tree-fix x))
        (equal (mv-nth 1 (lex-block-slash-run
                          (append (abnf::tree->string x) y)))
               y)))
  :enable (tree-matching
           tree-building
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           lex-block-slash-run-when-comment-after
           lex-block-slash-of-append-when-tree-match
           lex-*-block-slash-of-append-when-tree-list-match
           lex-block-slash-when-slash-star
           lex-not-star-slash-when-star-or-slash
           start-of-tree->string-when-block-comment-or-doc
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (tree-match-element-p-of-char-val
            tree-match-element-p-of-num-val
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)))

; The induction on the trees:
; from an item to the nested comment or the slash run in it;
; from a nested comment to its items,
; which are followed by its stars, its closing */,
; and what follows the comment;
; from a slash run to the nested comment after its slashes;
; and from a list of items to each item,
; which is followed by the items after it and what follows the list.
; The flag says which of the four the tree, or the list of trees, is,
; so that each step has only the induction hypotheses that it needs.

(local
 (defun block-tree-induction (flag x y)
   (declare (xargs :measure (if (member-eq flag '(:comment :item :slash-run))
                                (abnf::tree-count x)
                              (abnf::tree-list-count x))
                   :ruler-extenders :all
                   :verify-guards nil)
            (irrelevant y))
   (b* ((branches (abnf::tree-nonleaf->branches x)))
     (case flag
       (:comment
        (if (and (equal (abnf::tree-kind x) :nonleaf)
                 (consp branches)
                 (consp (cdr branches)))
            (block-tree-induction :items
                                  (cadr branches)
                                  (append (abnf::tree-list->string
                                           (caddr branches))
                                          (append '(#x2a #x2f) y)))
          nil))
       (:item
        (if (and (equal (abnf::tree-kind x) :nonleaf)
                 (consp branches)
                 (consp (car branches)))
            (list (block-tree-induction :comment (car (car branches)) y)
                  (block-tree-induction :slash-run (car (car branches)) y))
          nil))
       (:slash-run
        (if (and (equal (abnf::tree-kind x) :nonleaf)
                 (consp branches)
                 (consp (cdr branches))
                 (consp (cadr branches))
                 (equal (abnf::tree-kind (car (cadr branches))) :nonleaf)
                 (consp (abnf::tree-nonleaf->branches (car (cadr branches))))
                 (consp (car (abnf::tree-nonleaf->branches
                              (car (cadr branches))))))
            (block-tree-induction :comment
                                  (car (car (abnf::tree-nonleaf->branches
                                             (car (cadr branches)))))
                                  y)
          nil))
       (t ; :items
        (if (consp x)
            (list (block-tree-induction :item
                                        (car x)
                                        (append (abnf::tree-list->string
                                                 (cdr x))
                                                y))
                  (block-tree-induction :items (cdr x) y))
          nil))))))

(defrulel lex-block-fns-when-tree-match-lemma
  (implies
   (nat-listp y)
   (case flag
     (:comment
      (implies (cst-matchp x "block-comment-or-doc")
               (and (equal (mv-nth 0 (lex-block-comment-or-doc
                                      (append (abnf::tree->string x) y)))
                           (abnf::tree-fix x))
                    (equal (mv-nth 1 (lex-block-comment-or-doc
                                      (append (abnf::tree->string x) y)))
                           y))))
     (:item
      (implies (cst-matchp x "block-item")
               (and (equal (mv-nth 0 (lex-block-item
                                      (append (abnf::tree->string x) y)))
                           (abnf::tree-fix x))
                    (equal (mv-nth 1 (lex-block-item
                                      (append (abnf::tree->string x) y)))
                           y))))
     (:slash-run
      (implies (cst-matchp x "block-slash-run")
               (and (equal (mv-nth 0 (lex-block-slash-run
                                      (append (abnf::tree->string x) y)))
                           (abnf::tree-fix x))
                    (equal (mv-nth 1 (lex-block-slash-run
                                      (append (abnf::tree->string x) y)))
                           y))))
     (t
      (implies (and (cst-list-elem-matchp x "block-item")
                    (reserrp (mv-nth 0 (lex-block-item y))))
               (and (equal (mv-nth 0 (lex-*-block-item
                                      (append (abnf::tree-list->string x)
                                              y)))
                           (abnf::tree-list-fix x))
                    (equal (mv-nth 1 (lex-*-block-item
                                      (append (abnf::tree-list->string x)
                                              y)))
                           y))))))
  :rule-classes nil
  :induct (block-tree-induction flag x y)
  :enable (tree-matching
           tree-building
           tree-match-element-p-of-group
           lex-block-comment-or-doc-when-tree-match-and-items
           lex-block-item-when-tree-match-and-comment
           lex-block-item-when-tree-match-and-slash-run
           lex-block-item-when-tree-match-and-not-star-slash
           lex-block-item-when-tree-match-and-star-run
           lex-block-slash-run-when-tree-match-and-not-star-slash
           lex-block-slash-run-when-tree-match-and-comment
           lex-block-item-of-stars-and-close
           lex-*-block-item-when-item-fails
           lex-*-block-item-when-item-succeeds
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (abnf::tree->string
            tree-match-element-p-of-char-val
            tree-match-element-p-of-num-val
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p x element rules))
           (abnf::tree-terminatedp x)
           (:free (elem rules)
            (abnf::tree-list-match-element-p x elem rules))
           (abnf::tree-list-terminatedp x)))

(defruled lex-block-comment-or-doc-when-tree-match
  (implies (and (cst-matchp tree "block-comment-or-doc")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-block-comment-or-doc
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-comment-or-doc
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :use (:instance lex-block-fns-when-tree-match-lemma
                  (flag :comment)
                  (x tree)
                  (y rest)))

(defruled lex-block-item-when-tree-match
  (implies (and (cst-matchp tree "block-item")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-block-item
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-item
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :use (:instance lex-block-fns-when-tree-match-lemma
                  (flag :item)
                  (x tree)
                  (y rest)))

(defruled lex-block-slash-run-when-tree-match
  (implies (and (cst-matchp tree "block-slash-run")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-block-slash-run
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-slash-run
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :use (:instance lex-block-fns-when-tree-match-lemma
                  (flag :slash-run)
                  (x tree)
                  (y rest)))

(defruled lex-*-block-item-when-tree-list-match
  (implies (and (cst-list-elem-matchp trees "block-item")
                (nat-listp rest)
                (reserrp (mv-nth 0 (lex-block-item rest))))
           (and (equal (mv-nth 0 (lex-*-block-item
                                  (append (abnf::tree-list->string trees)
                                          rest)))
                       (abnf::tree-list-fix trees))
                (equal (mv-nth 1 (lex-*-block-item
                                  (append (abnf::tree-list->string trees)
                                          rest)))
                       rest)))
  :use (:instance lex-block-fns-when-tree-match-lemma
                  (flag :items)
                  (x trees)
                  (y rest)))

; The first item of a plain block comment.

(local
 (progn
   (def-first-of-tree->string "\"*\""
     (equal first #x2a)
     :name first-of-tree->string-when-star)
   (def-first-of-tree->string "not-star-bang-slash"
     (and (not (equal first #x2a))
          (not (equal first #x2f)))
     :name first-of-tree->string-when-not-star-bang-slash-not-star-slash)))

(defruled lex-not-star-bang-slash-when-star-or-slash
  (implies (and (consp input)
                (or (equal (car input) #x2a)
                    (equal (car input) #x2f)))
           (reserrp (mv-nth 0 (lex-not-star-bang-slash input))))
  :enable (lex-not-star-bang-slash
           abnf::parse-next))

(defruled lex-block-slash-run-when-not-slash
  (implies (not (and (consp input)
                     (equal (car input) #x2f)))
           (reserrp (mv-nth 0 (lex-block-slash-run input))))
  :expand (lex-block-slash-run input)
  :enable lex-block-slash-when-not-slash)

(defruled lex-block-star-of-star
  (implies (and (nat-listp rest)
                (not (equal (car rest) #x2f)))
           (and (equal (mv-nth 0 (lex-block-star (append '(#x2a) rest)))
                       (abnf::tree-leafterm '(#x2a)))
                (equal (mv-nth 1 (lex-block-star (append '(#x2a) rest)))
                       rest)))
  :enable (tree-matching
           tree-building
           lex-block-star
           prefixp)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1))

(defruled lex-block-first-item-when-tree-match
  (implies (and (cst-matchp tree "block-first-item")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-block-first-item
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-first-item
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :enable (tree-matching
           tree-building
           lex-block-first-item
           lex-block-comment-or-doc-when-tree-match
           lex-block-slash-run-when-tree-match
           lex-block-star-run-when-tree-match
           lex-block-star-of-star
           lex-not-star-bang-slash-when-tree-match
           lex-not-star-bang-slash-tree-when-tree-match
           lex-not-star-bang-slash-when-star-or-slash
           lex-block-star-when-not-star
           prefixp-of-open-when-block-comment-or-doc
           not-prefixp-of-open-when-block-slash-run
           start-of-tree->string-when-block-slash-run
           first-of-tree->string-when-block-star-run
           first-of-tree->string-when-not-star-bang-slash-not-star-slash
           not-tree-match-element-p-of-rulename-when-leafterm
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1
            acl2::prefixp-of-cons-left
            acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The stars before the closing */ are not a first item.

(defruled lex-block-first-item-of-stars-and-close
  (implies (and (cst-list-elem-matchp trees "\"*\"")
                (nat-listp y))
           (reserrp (mv-nth 0 (lex-block-first-item
                               (append (abnf::tree-list->string trees)
                                       (append '(#x2a #x2f) y))))))
  :cases ((consp trees))
  :enable (tree-matching
           lex-block-first-item
           lex-block-star-of-append-when-tree-match
           lex-block-star-when-star-slash
           lex-block-star-run-of-stars-and-close
           lex-not-star-bang-slash-when-star-or-slash
           lex-block-slash-run-when-not-slash
           first-of-tree->string-when-star
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (tree-matching-openers
            acl2::append-of-cons
            acl2::append-of-cons-arg1
            acl2::prefixp-of-cons-left
            acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2)
  :expand ((:free (elem rules)
            (abnf::tree-list-match-element-p trees elem rules))
           (abnf::tree-list-terminatedp trees)))

; The three kinds of block comments.

(defruled lex-inner-block-doc-when-tree-match
  (implies (and (cst-matchp tree "inner-block-doc")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-inner-block-doc
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-inner-block-doc
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :enable (tree-matching
           tree-building
           lex-inner-block-doc
           lex-*-block-item-when-tree-list-match
           lex-block-item-of-stars-and-close
           lex-*-block-star-of-append-when-tree-list-match
           lex-block-star-when-star-slash
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled lex-outer-block-doc-when-tree-match
  (implies (and (cst-matchp tree "outer-block-doc")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-outer-block-doc
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-outer-block-doc
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :enable (tree-matching
           tree-building
           lex-outer-block-doc
           lex-not-star-slash-when-tree-match
           lex-not-star-slash-tree-when-tree-match
           lex-*-block-item-when-tree-list-match
           lex-block-item-of-stars-and-close
           lex-*-block-star-of-append-when-tree-list-match
           lex-block-star-when-star-slash
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled lex-block-comment-when-tree-match
  (implies (and (cst-matchp tree "block-comment")
                (nat-listp rest))
           (and (equal (mv-nth 0 (lex-block-comment
                                  (append (abnf::tree->string tree) rest)))
                       (abnf::tree-fix tree))
                (equal (mv-nth 1 (lex-block-comment
                                  (append (abnf::tree->string tree) rest)))
                       rest)))
  :enable (tree-matching
           tree-building
           tree-match-element-p-of-option
           tree->string-when-no-rulename
           lex-block-comment
           lex-block-first-item-when-tree-match
           lex-block-first-item-of-stars-and-close
           lex-*-block-item-when-tree-list-match
           lex-block-item-of-stars-and-close
           lex-*-block-star-of-append-when-tree-list-match
           lex-block-star-when-star-slash
           nat-listp-of-append-when-nat-listp
           abnf::nat-listp-of-tree->string-when-terminated
           abnf::nat-listp-of-tree-list->string-when-terminated)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; How the strings of the three kinds of block comments differ at the start.

; The lexer chooses the kind of a block comment by its first characters:
; an inner doc comment on /*!;
; an outer doc comment on /**, unless a star or a slash follows;
; and a plain block comment otherwise.
; The strings of the trees start accordingly.
; The string of a tree for a plain block comment
; does not start as a doc comment does:
; after the /*, it has no "!",
; and if it has a "*" there, it has a "*" or a "/" after that.

(defruled doc-start-of-tree->string-when-inner-block-doc
  (implies (cst-matchp tree "inner-block-doc")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (consp (cdr string))
                  (consp (cddr string))
                  (equal (car string) #x2f)
                  (equal (cadr string) #x2a)
                  (equal (caddr string) #x21))))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled doc-start-of-tree->string-when-outer-block-doc
  (implies (cst-matchp tree "outer-block-doc")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (consp (cdr string))
                  (consp (cddr string))
                  (consp (cdddr string))
                  (equal (car string) #x2f)
                  (equal (cadr string) #x2a)
                  (equal (caddr string) #x2a)
                  (not (equal (cadddr string) #x2a))
                  (not (equal (cadddr string) #x2f)))))
  :enable (tree-matching
           first-of-tree->string-when-not-star-slash)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(local
 (def-first-of-tree->string "not-star-bang-slash"
   (and (not (equal first #x2a))
        (not (equal first #x21)))
   :name first-of-tree->string-when-not-star-bang-slash-not-star-bang))

(defruled start-of-tree->string-when-block-first-item
  (implies (cst-matchp tree "block-first-item")
           (b* ((string (abnf::tree->string tree)))
             (and (consp string)
                  (not (equal (car string) #x21))
                  (implies (equal (car string) #x2a)
                           (and (consp (cdr string))
                                (equal (cadr string) #x2a))))))
  :enable (tree-matching
           not-tree-match-element-p-of-rulename-when-leafterm
           first-of-tree->string-when-not-star-bang-slash-not-star-bang
           first-of-tree->string-when-block-comment-or-doc
           first-of-tree->string-when-block-star-run
           start-of-tree->string-when-block-slash-run)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The same for the first item with the items after it, if they are there:
; with nothing there, the string is empty.

(defruled start-of-tree->string-when-option-block-items
  (implies (cst-matchp tree "[ block-first-item *block-item ]")
           (b* ((string (abnf::tree->string tree)))
             (and (not (equal (car string) #x21))
                  (implies (equal (car string) #x2a)
                           (and (consp (cdr string))
                                (equal (cadr string) #x2a))))))
  :enable tree-matching
  :use (:instance start-of-tree->string-when-block-first-item
                  (tree (car (car (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; The stars before the closing */ of a block comment, with that */,
; start with a star, which is followed by another star or by the slash.

(defruled car-of-append-of-stars-and-star
  (implies (cst-list-elem-matchp trees "\"*\"")
           (equal (car (append (abnf::tree-list->string trees)
                               (cons #x2a y)))
                  #x2a))
  :induct (len trees)
  :enable (tree-matching
           (:induction len)))

(defruled start-of-append-of-stars-and-close
  (implies (cst-list-elem-matchp trees "\"*\"")
           (b* ((string (append (abnf::tree-list->string trees)
                                '(#x2a #x2f))))
             (and (equal (car string) #x2a)
                  (consp (cdr string))
                  (or (equal (cadr string) #x2a)
                      (equal (cadr string) #x2f)))))
  :cases ((consp trees))
  :enable (tree-matching
           car-of-append-of-stars-and-star))

; A plain block comment has at least the four characters of /**/.

(defruled plain-start-of-tree->string-when-block-comment
  (implies (cst-matchp tree "block-comment")
           (b* ((string (abnf::tree->string tree)))
             (and (consp (cddr string))
                  (consp (cdddr string))
                  (not (prefixp (list #x2f #x2a #x21) string))
                  (or (not (prefixp (list #x2f #x2a #x2a) string))
                      (prefixp (list #x2f #x2a #x2a #x2a) string)
                      (prefixp (list #x2f #x2a #x2a #x2f) string)))))
  :enable tree-matching
  :disable tree-match-element-p-of-option
  :use ((:instance start-of-tree->string-when-option-block-items
                   (tree (car (cadr (abnf::tree-nonleaf->branches tree)))))
        (:instance start-of-append-of-stars-and-close
                   (trees (caddr (abnf::tree-nonleaf->branches tree)))))
  :cases ((consp (abnf::tree->string
                  (car (cadr (abnf::tree-nonleaf->branches tree))))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))
