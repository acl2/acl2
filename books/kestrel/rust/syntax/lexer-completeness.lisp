; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "lexer-maximal-munch")
(include-book "lexing-uniqueness")

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/typed-lists-light/nat-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ lexer-completeness
  :parents (lexer-correctness)
  :short "The lexer succeeds on every input
          that has a lexing satisfying the specification."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems in @(see lexer-correctness)
     and in @(see lexer-maximal-munch) say that
     when the lexer succeeds,
     its result satisfies the specification @(tsee lexing-okp).
     This book proves the converse:
     if some list of lexeme CSTs satisfies the specification for an input,
     then the lexer succeeds on that input.
     With the uniqueness of correct lexings
     (see @(see lexing-uniqueness)),
     the lexemes that the lexer returns then have
     the same strings as the given ones.")
   (xdoc::p
    "So the lexer and the specification accept the same inputs,
     and split them into lexemes in the same way.")
   (xdoc::p
    "The lexemes that the lexer returns are also the given ones as trees
     (@(tsee lexemize-rust-when-lexing-okp)).
     So an input has at most one correct lexing
     (@(tsee equal-of-tree-list-fix-when-lexing-okp)):
     the lexical grammar, with its side conditions, is not ambiguous."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules about prefixes that split into cases are disabled
; in the proofs that only follow the tests that the lexer makes.

(local
 (deftheory prefix-case-splitters
   '(acl2::prefixp-of-cons-left
     acl2::prefixp-of-cons-right
     acl2::len-of-cdr)))

; The utilities for trees with three, four, and five branches,
; which the specification uses to look into a lexeme CST.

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

; The condition on identifier characters [SC4] takes a version of Unicode,
; which is a variable in these proofs,
; so it is not evaluated on the trees that are constants,
; such as the tree of the decimal literal 0 or of a period.
; These rules open it on them.

(defrulel cst-identifier-chars-okp-of-quoted-tree
  (implies (syntaxp (quotep tree))
           (equal (cst-identifier-chars-okp ver tree)
                  (and (identifier-char-cst-okp ver tree)
                       (or (not (equal (abnf::tree-kind tree) :nonleaf))
                           (cst-list-list-identifier-chars-okp
                            ver (abnf::tree-nonleaf->branches tree))))))
  :expand (cst-identifier-chars-okp ver tree))

(defrulel identifier-char-cst-okp-of-quoted-tree
  (implies (and (syntaxp (quotep tree))
                (not (and (equal (abnf::tree-kind tree) :nonleaf)
                          (member-equal
                           (abnf::tree-nonleaf->rulename? tree)
                           (list
                            (abnf::rulename "non-ascii-identifier-start")
                            (abnf::rulename "non-ascii-identifier-continue"))))))
           (identifier-char-cst-okp ver tree))
  :enable identifier-char-cst-okp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Candidates against a maximal lexeme.

; Where the lexer goes on into the input after a lexeme,
; or chooses what to lex from that input,
; the argument is that the lexeme is then not maximal:
; some valid lexeme CST, a candidate, is longer.
; This is the form in which we use maximality:
; a candidate that, with the input after it, makes up the same input,
; and that leaves at most the input after the lexeme,
; leaves exactly that input.

(local
 (defun two-lists-induction (a c)
   (if (or (atom a) (atom c))
       (list a c)
     (two-lists-induction (cdr a) (cdr c)))))

(defruledl prefixp-when-equal-appends
  (implies (and (equal (append a b) (append c d))
                (<= (len c) (len a)))
           (prefixp c a))
  :induct (two-lists-induction a c)
  :enable (prefixp append len)
  :disable acl2::len-of-cdr)

(defruledl equal-rests-when-equal-appends
  (implies (and (equal (append a b) (append c d))
                (equal (len a) (len c)))
           (equal (equal b d) t))
  :induct (two-lists-induction a c)
  :enable (append len)
  :disable acl2::len-of-cdr)

(defrulel rest-when-maximal-and-candidate
  (implies (and (lexeme-cst-maximal-p ver tree rest)
                (nat-listp rest)
                (abnf::treep tree2)
                (nat-listp rest2)
                (lexeme-cst-okp ver tree2)
                (lexeme-cst-float-period-okp ver tree2 rest2)
                (equal (append (abnf::tree->string tree2) rest2)
                       (append (abnf::tree->string tree) rest))
                (<= (len rest2) (len rest)))
           (equal rest2 rest))
  :rule-classes nil
  :use ((:instance lexeme-cst-maximal-p-necc
                   (rest-input rest)
                   (rest-input2 rest2))
        (:instance prefixp-when-equal-appends
                   (a (abnf::tree->string tree2))
                   (b rest2)
                   (c (abnf::tree->string tree))
                   (d rest))
        (:instance equal-rests-when-equal-appends
                   (a (abnf::tree->string tree2))
                   (b rest2)
                   (c (abnf::tree->string tree))
                   (d rest))
        (:instance acl2::len-of-append
                   (x (abnf::tree->string tree2))
                   (y rest2))
        (:instance acl2::len-of-append
                   (x (abnf::tree->string tree))
                   (y rest)))
  :disable acl2::len-of-append)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The candidates are made from the trees that the lexing functions return,
; before the checks that make the lexer fail:
; a tree for a kind of token or of comment, wrapped up to a lexeme.
; For the kinds below, such a tree is a valid lexeme CST
; if its string does not start like a block comment:
; the side conditions [SC10] and [SC13] are about other kinds of tokens.
; It also satisfies [SC14], which is about float literals;
; for a float literal that is a hypothesis.

(local
 (define lexeme-of-token ((tree abnf::treep))
   :returns (lexeme abnf::treep)
   (abnf::make-tree-nonleaf
    :rulename? (abnf::rulename "lexeme")
    :branches (list (list (abnf::make-tree-nonleaf
                           :rulename? (abnf::rulename "token")
                           :branches (list (list tree))))))))

(local
 (define lexeme-of-comment ((tree abnf::treep))
   :returns (lexeme abnf::treep)
   (abnf::make-tree-nonleaf
    :rulename? (abnf::rulename "lexeme")
    :branches (list (list (abnf::make-tree-nonleaf
                           :rulename? (abnf::rulename "comment")
                           :branches (list (list tree))))))))

(defruledl tree->string-of-lexeme-of-token
  (equal (abnf::tree->string (lexeme-of-token tree))
         (abnf::tree->string tree))
  :enable (lexeme-of-token
           abnf::tree->string
           abnf::tree-list->string
           abnf::tree-list-list->string))

(defruledl tree->string-of-lexeme-of-comment
  (equal (abnf::tree->string (lexeme-of-comment tree))
         (abnf::tree->string tree))
  :enable (lexeme-of-comment
           abnf::tree->string
           abnf::tree-list->string
           abnf::tree-list-list->string))

(local
 (defmacro def-lexeme-cst-okp-of-wrapped (wrapper rule start-hyp &key hyp)
   `(defruledl ,(acl2::packn-pos (list 'lexeme-cst-okp-of- wrapper '-when-
                                       (acl2::string-upcase rule))
                                 wrapper)
      (implies (and (cst-matchp tree ,rule)
                    (cst-identifier-chars-okp ver tree)
                    ,start-hyp
                    ,@(and hyp (list hyp)))
               (and (lexeme-cst-okp ver (,wrapper tree))
                    (lexeme-cst-float-period-okp ver (,wrapper tree) rest)))
      :enable (,wrapper
               lexeme-cst-okp
               lexeme-cst-p
               lexeme-cst-raw-termination-okp
               lexeme-cst-string-continues-okp
               lexeme-cst-float-period-okp
               float-period-lexeme-cst-p
               check-tree-utilities
               check-tree-utilities-3-4-5
               identifier-char-cst-okp
               cst-matchp
               tree-match-of-make-tree-nonleaf-elem
               tree-match-element-p-when-cst-matchp$
               abnf::tree-list-terminatedp
               abnf::tree-list-list-terminatedp
               abnf::tree-list-list-match-alternation-p
               abnf::tree-list-list-match-concatenation-p
               abnf::tree-list-match-repetition-p
               abnf::tree-list-match-element-p
               abnf::numrep-match-repeat-range-p
               abnf::tree-list->string
               abnf::tree-list-list->string
               prefixp)
      :expand ((:free (element rules)
                (abnf::tree-match-element-p tree element rules))
               (:free (r b) (abnf::tree-terminatedp (abnf::tree-nonleaf r b)))
               (:free (r b) (abnf::tree->string (abnf::tree-nonleaf r b)))))))

(local
 (progn
   (def-lexeme-cst-okp-of-wrapped lexeme-of-token "identifier-or-keyword"
     (not (equal (car (abnf::tree->string tree)) #x2f)))
   (def-lexeme-cst-okp-of-wrapped lexeme-of-token "lifetime-token"
     (not (equal (car (abnf::tree->string tree)) #x2f)))
   (def-lexeme-cst-okp-of-wrapped lexeme-of-token "integer-literal"
     (not (equal (car (abnf::tree->string tree)) #x2f)))
   (def-lexeme-cst-okp-of-wrapped lexeme-of-token "float-literal"
     (not (equal (car (abnf::tree->string tree)) #x2f))
     :hyp (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                   (number-period-follower-okp ver rest)))
   (def-lexeme-cst-okp-of-wrapped lexeme-of-comment "outer-line-doc"
     (not (equal (cadr (abnf::tree->string tree)) #x2a)))
   (def-lexeme-cst-okp-of-wrapped lexeme-of-comment "inner-line-doc"
     (not (equal (cadr (abnf::tree->string tree)) #x2a)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Unicode escapes [SC9].

; The function for a unicode escape checks the value of the escape,
; which it computes from the digits that it lexes.
; On the string of a tree for a unicode escape,
; those are the digits of the tree:
; the function lexes the same groups of digits and underscores,
; as to their string.
; So the function succeeds if the value of the digits of the tree is valid.

(defruledl equal-prefixes-when-equal-appends
  (implies (and (equal (append a b) (append c d))
                (equal (len a) (len c))
                (true-listp a)
                (true-listp c))
           (equal (equal a c) t))
  :induct (two-lists-induction a c)
  :enable (append len)
  :disable acl2::len-of-cdr)

(defrulel strings-of-lexed-unicode-escape-groups
  (b* ((input (append (abnf::tree-list->string trees) rest))
       ((mv tree2 input2) (lex-hex-digit-underscores input))
       ((mv trees3 &) (lex-unicode-escape-groups 5 input2)))
    (implies (and (consp trees)
                  (cst-matchp (car trees) "( hex-digit *\"_\" )")
                  (cst-list-elem-matchp (cdr trees) "( hex-digit *\"_\" )")
                  (<= (len trees) 6)
                  (nat-listp rest)
                  (reserrp (mv-nth 0 (lex-hex-digit rest)))
                  (reserrp (mv-nth 0 (lex-underscore rest))))
             (and (not (reserrp tree2))
                  (equal (append (abnf::tree->string tree2)
                                 (abnf::tree-list->string trees3))
                         (abnf::tree-list->string trees)))))
  :rule-classes nil
  :enable (tree-matching
           lex-hex-digit-underscores-when-tree-match
           lex-unicode-escape-groups-when-tree-list-match
           lex-underscore-of-groups-when-lex-underscore-fails)
  :disable (tree-matching-openers
            tree-list->string-when-consp
            input-decomposition-of-lex-unicode-escape-groups
            input-decomposition-of-lex-hex-digit-underscores)
  :expand ((abnf::tree-list->string trees))
  :use ((:instance input-decomposition-of-lex-hex-digit-underscores
                   (input (append (abnf::tree-list->string trees) rest)))
        (:instance input-decomposition-of-lex-unicode-escape-groups
                   (n 5)
                   (input (mv-nth 1 (lex-hex-digit-underscores
                                     (append (abnf::tree-list->string trees)
                                             rest)))))
        (:instance lex-unicode-escape-groups-when-tree-list-match
                   (trees (cdr trees))
                   (n 5))
        (:instance
         equal-prefixes-when-equal-appends
         (a (append
             (abnf::tree->string
              (mv-nth 0 (lex-hex-digit-underscores
                         (append (abnf::tree-list->string trees) rest))))
             (abnf::tree-list->string
              (mv-nth 0 (lex-unicode-escape-groups
                         5
                         (mv-nth 1 (lex-hex-digit-underscores
                                    (append (abnf::tree-list->string trees)
                                            rest))))))))
         (b rest)
         (c (abnf::tree-list->string trees))
         (d rest))))

(defruledl lex-unicode-escape-succeeds-when-tree-match
  (implies (and (cst-matchp tree "unicode-escape")
                (unicode::scalar-value-p
                 (hex-digits/underscores-value
                  (abnf::tree-list->string
                   (cadr (abnf::tree-nonleaf->branches tree)))
                  0))
                (nat-listp rest))
           (not (reserrp (mv-nth 0 (lex-unicode-escape
                                    (append (abnf::tree->string tree) rest))))))
  :enable (tree-matching
           lex-unicode-escape
           tree-list-match-repetition-p-of-1-to-6-repetitions
           lex-hex-digit-underscores-when-tree-match
           lex-unicode-escape-groups-when-tree-list-match
           lex-underscore-of-groups-when-lex-underscore-fails
           lex-underscore-when-not-underscore
           lex-hex-digit-when-not-hex-digit
           first-of-tree->string-when-hex-digit-underscores
           hex-digits-value-is-hex-digits/underscores-value
           unicode::scalar-value-p-alt-def)
  :disable (acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :use ((:instance strings-of-lexed-unicode-escape-groups
                   (trees (cadr (abnf::tree-nonleaf->branches tree)))
                   (rest (append (abnf::tree-list->string
                                  (caddr (abnf::tree-nonleaf->branches tree)))
                                 rest))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; In a C string literal, the function also checks that the value is not zero.
; It computes the value from the whole string of the escape that it lexed,
; which is the string of the tree;
; the characters around the digits are not hexadecimal digits.

(defruledl hex-digits/underscores-value-of-tree->string-when-unicode-escape
  (implies (cst-matchp tree "unicode-escape")
           (equal (hex-digits/underscores-value (abnf::tree->string tree) 0)
                  (hex-digits/underscores-value
                   (abnf::tree-list->string
                    (cadr (abnf::tree-nonleaf->branches tree)))
                   0)))
  :enable (tree-matching
           hex-digits/underscores-value-of-append
           hex-digits/underscores-value
           hex-digit-code-value
           nfix)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl tree->string-of-lex-unicode-escape-when-tree-match
  (implies (and (cst-matchp tree "unicode-escape")
                (nat-listp rest)
                (not (reserrp
                      (mv-nth 0 (lex-unicode-escape
                                 (append (abnf::tree->string tree) rest))))))
           (equal (abnf::tree->string
                   (mv-nth 0 (lex-unicode-escape
                              (append (abnf::tree->string tree) rest))))
                  (abnf::tree->string tree)))
  :enable (lex-unicode-escape-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable input-decomposition-of-lex-unicode-escape
  :use ((:instance input-decomposition-of-lex-unicode-escape
                   (input (append (abnf::tree->string tree) rest)))
        (:instance equal-prefixes-when-equal-appends
                   (a (abnf::tree->string
                       (mv-nth 0 (lex-unicode-escape
                                  (append (abnf::tree->string tree) rest)))))
                   (b rest)
                   (c (abnf::tree->string tree))
                   (d rest))))

(defruledl lex-c-unicode-escape-succeeds-when-tree-match
  (implies (and (cst-matchp tree "unicode-escape")
                (unicode::scalar-value-p
                 (hex-digits/underscores-value
                  (abnf::tree-list->string
                   (cadr (abnf::tree-nonleaf->branches tree)))
                  0))
                (not (equal (hex-digits/underscores-value
                             (abnf::tree-list->string
                              (cadr (abnf::tree-nonleaf->branches tree)))
                             0)
                            0))
                (nat-listp rest))
           (not (reserrp (mv-nth 0 (lex-c-unicode-escape
                                    (append (abnf::tree->string tree) rest))))))
  :enable (lex-c-unicode-escape
           lex-unicode-escape-succeeds-when-tree-match
           tree->string-of-lex-unicode-escape-when-tree-match
           hex-digits-value-is-hex-digits/underscores-value
           hex-digits/underscores-value-of-tree->string-when-unicode-escape))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Character and string literals.

; This macro generates a theorem that a lexing function succeeds
; on the string of a tree that matches its rule, followed by any input.
; It is for the functions whose theorem in lexer-tree-completeness
; is only about the remaining input when the function does not fail.
; The arguments are as for def-lex-when-tree-match.

(local
 (defmacro def-lex-succeeds-when-tree-match (fn rule
                                                &key
                                                hyp sc4 ver
                                                enable disable expand use)
   (b* ((thm (acl2::packn-pos (list fn '-succeeds-when-tree-match) fn))
        (rule (if (stringp rule) rule (acl2::string-append-lst rule)))
        (call `(,fn ,@(and (or sc4 ver) '(ver))
                    (append (abnf::tree->string tree) rest))))
     `(defruledl ,thm
        (implies (and (cst-matchp tree ,rule)
                      ,@(and sc4 '((cst-identifier-chars-okp ver tree)))
                      ,@(and hyp (list hyp)))
                 (not (reserrp (mv-nth 0 ,call))))
        :enable (tree-matching
                 ,fn
                 ,@(and sc4 '(identifier-chars-of-subtrees))
                 ,@enable)
        :disable (acl2::append-of-cons
                  acl2::append-of-cons-arg1
                  ,@disable)
        :use ,use
        :expand ((:free (element rules)
                  (abnf::tree-match-element-p tree element rules))
                 (abnf::tree-terminatedp tree)
                 ,@expand)))))

; An item of a literal is a tree without a rule name
; that has a single subtree.
; If that subtree is a unicode escape,
; this is the value of its digits,
; as the specification computes it (see unicode-escape-item-value).

(local
 (defmacro unicode-escape-sub-value (tree)
   `(hex-digits/underscores-value
     (abnf::tree-list->string
      (cadr (abnf::tree-nonleaf->branches
             (car (car (abnf::tree-nonleaf->branches ,tree))))))
     0)))

; The functions for the items succeed
; if the value of a unicode escape is valid;
; the one for byte strings, which have no unicode escapes, always does.

(local
 (def-lex-succeeds-when-tree-match lex-char-literal-item
   "( char-literal-char / quote-escape / ascii-escape / unicode-escape )"
   :hyp (and (nat-listp rest)
             (implies (cst-matchp
                       (car (car (abnf::tree-nonleaf->branches tree)))
                       "unicode-escape")
                      (unicode::scalar-value-p
                       (unicode-escape-sub-value tree))))
   :enable (lex-char-literal-char-when-tree-match
            lex-quote-escape-when-tree-match
            lex-ascii-escape-when-tree-match
            lex-unicode-escape-succeeds-when-tree-match
            lex-char-literal-char-when-backslash
            lex-quote-escape-when-second-differs
            lex-ascii-escape-when-second-differs
            first-two-of-tree->string-when-quote-escape
            first-two-of-tree->string-when-ascii-escape
            first-two-of-tree->string-when-unicode-escape
            tree->string-when-no-rulename)
   :disable (abnf::tree->string)
   :expand ((abnf::tree->string tree))))

(local
 (def-lex-succeeds-when-tree-match lex-string-literal-item
   ("( string-literal-char / quote-escape / ascii-escape"
    " / unicode-escape / string-continue )")
   :hyp (and (nat-listp rest)
             (implies (cst-matchp
                       (car (car (abnf::tree-nonleaf->branches tree)))
                       "unicode-escape")
                      (unicode::scalar-value-p
                       (unicode-escape-sub-value tree))))
   :enable (lex-string-literal-char-when-tree-match
            lex-quote-escape-when-tree-match
            lex-ascii-escape-when-tree-match
            lex-unicode-escape-succeeds-when-tree-match
            lex-string-continue-when-tree-match
            lex-string-literal-char-when-backslash
            lex-quote-escape-when-second-differs
            lex-ascii-escape-when-second-differs
            lex-unicode-escape-when-second-differs
            first-two-of-tree->string-when-quote-escape
            first-two-of-tree->string-when-ascii-escape
            first-two-of-tree->string-when-unicode-escape
            first-two-of-tree->string-when-string-continue
            tree->string-when-no-rulename)
   :disable (abnf::tree->string)
   :expand ((abnf::tree->string tree))))

(local
 (def-lex-succeeds-when-tree-match lex-byte-string-literal-item
   "( ascii-for-string / byte-escape / string-continue )"
   :hyp (nat-listp rest)
   :enable (lex-ascii-for-string-when-tree-match
            lex-byte-escape-when-tree-match
            lex-string-continue-when-tree-match
            lex-ascii-for-string-when-backslash
            lex-byte-escape-when-second-differs
            first-two-of-tree->string-when-byte-escape
            first-two-of-tree->string-when-string-continue
            tree->string-when-no-rulename)
   :disable (abnf::tree->string)
   :expand ((abnf::tree->string tree))))

(local
 (def-lex-succeeds-when-tree-match lex-c-string-literal-item
   ("( c-string-literal-char / c-byte-escape"
    " / unicode-escape / string-continue )")
   :hyp (and (nat-listp rest)
             (implies (cst-matchp
                       (car (car (abnf::tree-nonleaf->branches tree)))
                       "unicode-escape")
                      (and (unicode::scalar-value-p
                            (unicode-escape-sub-value tree))
                           (not (equal (unicode-escape-sub-value tree) 0)))))
   :enable (lex-c-string-literal-char-when-tree-match
            lex-c-byte-escape-when-tree-match
            lex-c-unicode-escape-succeeds-when-tree-match
            lex-string-continue-when-tree-match
            lex-c-string-literal-char-when-backslash
            lex-c-byte-escape-when-second-differs
            lex-c-unicode-escape-when-second-differs
            first-two-of-tree->string-when-c-byte-escape
            first-two-of-tree->string-when-unicode-escape
            first-two-of-tree->string-when-string-continue
            tree->string-when-no-rulename)
   :disable (abnf::tree->string)
   :expand ((abnf::tree->string tree))))

; The condition on the unicode escapes of a list of items,
; in the form in which the theorems for the items need it.
; The flag says whether the value must also be nonzero (C strings).

(local
 (defund-nx unicode-escape-subs-okp (trees nonzerop)
   (or (atom trees)
       (and (implies (cst-matchp
                      (car (car (abnf::tree-nonleaf->branches (car trees))))
                      "unicode-escape")
                     (and (unicode::scalar-value-p
                           (unicode-escape-sub-value (car trees)))
                          (implies nonzerop
                                   (not (equal (unicode-escape-sub-value
                                                (car trees))
                                               0)))))
            (unicode-escape-subs-okp (cdr trees) nonzerop)))))

; The function for the body of a string literal takes the items of the tree,
; and stops at the closing double quote:
; each item is lexed as it is in the tree, the item after
; a string continuation does not start with skipped whitespace [SC13],
; and no item starts with a double quote.

(local
 (defmacro def-lex-*-items-when-escapes-ok (rep-fn item-fn first-thm okp-hyps
                                                   &rest rule-strings)
   `(defruledl ,(acl2::packn-pos
                 (list rep-fn '-when-tree-list-match-and-escapes-ok) rep-fn)
      (implies
       (and (cst-list-elem-matchp+ trees ,@rule-strings)
            (abnf::tree-listp trees)
            (string-continues-maximal-p trees)
            ,@okp-hyps
            (nat-listp rest)
            (consp rest)
            (equal (car rest) #x22))
       (equal (mv-nth 1 (,rep-fn (append (abnf::tree-list->string trees) rest)))
              rest))
      :induct (len trees)
      :enable (tree-matching
               ,rep-fn
               ,(acl2::packn-pos (list item-fn '-when-tree-match) rep-fn)
               ,(acl2::packn-pos (list item-fn '-when-dquote) rep-fn)
               lex-skipped-whitespace-char-when-not-skipped-whitespace
               ,first-thm
               string-continues-maximal-p
               unicode-escape-subs-okp
               prefixp
               member-equal
               (:induction len))
      :disable (tree-matching-openers abnf::tree->string)
      :expand ((string-continues-maximal-p trees)
               (:free (nonzerop) (unicode-escape-subs-okp trees nonzerop))
               (,rep-fn rest)
               (,rep-fn (append (abnf::tree->string (car trees)) rest))
               (,rep-fn (append (abnf::tree->string (car trees))
                                (append (abnf::tree-list->string (cdr trees))
                                        rest))))
      :hints ('(:use (:instance
                      ,(acl2::packn-pos
                        (list item-fn '-succeeds-when-tree-match) rep-fn)
                      (tree (car trees))
                      (rest (append (abnf::tree-list->string (cdr trees))
                                    rest))))))))

(local
 (progn
   (def-lex-*-items-when-escapes-ok lex-*-string-literal-item
     lex-string-literal-item
     first-of-tree->string-when-string-literal-item
     ((unicode-escape-subs-okp trees nil))
     "( string-literal-char / quote-escape / ascii-escape"
     " / unicode-escape / string-continue )")
   (def-lex-*-items-when-escapes-ok lex-*-byte-string-literal-item
     lex-byte-string-literal-item
     first-of-tree->string-when-byte-string-literal-item
     nil
     "( ascii-for-string / byte-escape / string-continue )")
   (def-lex-*-items-when-escapes-ok lex-*-c-string-literal-item
     lex-c-string-literal-item
     first-of-tree->string-when-c-string-literal-item
     ((unicode-escape-subs-okp trees t))
     "( c-string-literal-char / c-byte-escape"
     " / unicode-escape / string-continue )")))

; The functions for the four kinds of literals succeed.

(local
 (def-lex-succeeds-when-tree-match lex-char-literal "char-literal"
   :sc4 t
   :hyp (and (nat-listp rest)
             (unicode-escape-subs-okp
              (cadr (abnf::tree-nonleaf->branches tree)) nil))
   :enable (lex-char-literal-item-when-tree-match
            lex-option-suffix-when-tree-match
            unicode-escape-subs-okp
            tree->string-when-leafterm
            tree->string-when-no-rulename)
   :disable (abnf::tree->string)
   :use (:instance lex-char-literal-item-succeeds-when-tree-match
                   (tree (car (cadr (abnf::tree-nonleaf->branches tree))))
                   (rest (append
                          (abnf::tree-list->string
                           (caddr (abnf::tree-nonleaf->branches tree)))
                          (append
                           (abnf::tree-list->string
                            (cadddr (abnf::tree-nonleaf->branches tree)))
                           rest))))
   :expand ((abnf::tree->string tree)
            (unicode-escape-subs-okp
             (cadr (abnf::tree-nonleaf->branches tree)) nil))))

(local
 (def-lex-succeeds-when-tree-match lex-string-literal "string-literal"
   :sc4 t
   :hyp (and (nat-listp rest)
             (string-continues-maximal-p
              (cadr (abnf::tree-nonleaf->branches tree)))
             (unicode-escape-subs-okp
              (cadr (abnf::tree-nonleaf->branches tree)) nil))
   :enable (lex-dquote-when-tree-match
            first-of-tree->string-when-dquote
            lex-*-string-literal-item-when-tree-list-match-and-escapes-ok
            lex-option-suffix-when-tree-match)))

(local
 (def-lex-succeeds-when-tree-match lex-byte-string-literal
   "byte-string-literal"
   :sc4 t
   :hyp (and (nat-listp rest)
             (string-continues-maximal-p
              (caddr (abnf::tree-nonleaf->branches tree))))
   :enable (lex-dquote-when-tree-match
            first-of-tree->string-when-dquote
            lex-*-byte-string-literal-item-when-tree-list-match-and-escapes-ok
            lex-option-suffix-when-tree-match)))

(local
 (def-lex-succeeds-when-tree-match lex-c-string-literal "c-string-literal"
   :sc4 t
   :hyp (and (nat-listp rest)
             (string-continues-maximal-p
              (caddr (abnf::tree-nonleaf->branches tree)))
             (unicode-escape-subs-okp
              (caddr (abnf::tree-nonleaf->branches tree)) t))
   :enable (lex-dquote-when-tree-match
            first-of-tree->string-when-dquote
            lex-*-c-string-literal-item-when-tree-list-match-and-escapes-ok
            lex-option-suffix-when-tree-match)))

(defruledl lex-byte-literal-succeeds-when-tree-match
  (implies (and (cst-matchp tree "byte-literal")
                (cst-identifier-chars-okp ver tree))
           (not (reserrp (mv-nth 0 (lex-byte-literal
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable lex-byte-literal-when-tree-match)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The underscore after a literal [SC11].

; After a character or string literal, with the suffix that it lexed if any,
; the function for tokens fails if an underscore follows.
; The function for the optional suffix takes as much as it can:
; what it leaves starts with an underscore
; only if it leaves its whole input
; (an underscore followed by a character of an identifier starts a suffix,
; and after a suffix no character of an identifier follows).
; So on the string of a tree for the optional suffix
; followed by input that does not start with an underscore,
; it does not leave an underscore:
; if the tree has a suffix, the function takes at least that.

(defruledl lex-identifier-continue-fails-after-lex-identifier-or-keyword
  (implies (not (reserrp (mv-nth 0 (lex-identifier-or-keyword ver input))))
           (reserrp (mv-nth 0 (lex-identifier-continue
                               ver (mv-nth 1 (lex-identifier-or-keyword ver input))))))
  :enable (lex-identifier-or-keyword
           lex-identifier-continue-fails-after-repetition))

(defruledl lex-identifier-continue-when-underscore
  (implies (and (nat-listp x)
                (consp x)
                (equal (car x) #x5f))
           (not (reserrp (mv-nth 0 (lex-identifier-continue ver x)))))
  :enable (lex-identifier-continue
           lex-ascii-letter
           lex-dec-digit
           abnf::parse-next
           parse-ichars-when-caseless-chars
           prefixp
           abnf::not-reserrp-when-treep))

(defruledl lex-option-suffix-when-leaves-underscore
  (implies (prefixp (list #x5f) (mv-nth 1 (lex-option-suffix ver input)))
           (equal (mv-nth 1 (lex-option-suffix ver input))
                  (nat-list-fix input)))
  :enable (lex-option-suffix lex-suffix prefixp)
  :use (lex-identifier-continue-fails-after-lex-identifier-or-keyword
        (:instance lex-identifier-continue-when-underscore
                   (x (mv-nth 1 (lex-identifier-or-keyword ver input))))))

(defruledl no-underscore-after-lex-option-suffix-when-tree-match
  (implies (and (cst-matchp tree "[ suffix ]")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (not (prefixp (list #x5f) rest)))
           (not (prefixp (list #x5f)
                         (mv-nth 1 (lex-option-suffix
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable nat-listp-of-tree->string-when-cst-matchp$
  :cases ((consp (abnf::tree->string tree)))
  :use ((:instance lex-option-suffix-when-leaves-underscore
                   (input (append (abnf::tree->string tree) rest)))
        lex-option-suffix-when-tree-match)
  :disable (prefix-case-splitters
            lex-option-suffix-when-tree-match))

; So the function for each kind of literal,
; on the string of a tree of that kind
; followed by input that does not start with an underscore,
; does not leave an underscore.

(local
 (defmacro def-no-underscore-after-literal (fn rule
                                               &key
                                               hyp enable disable expand use)
   (b* ((thm (acl2::packn-pos
              (list 'no-underscore-after- fn '-when-tree-match) fn))
        (call `(,fn ver (append (abnf::tree->string tree) rest))))
     `(defruledl ,thm
        (implies (and (cst-matchp tree ,rule)
                      (cst-identifier-chars-okp ver tree)
                      ,@(and hyp (list hyp))
                      (nat-listp rest)
                      (not (prefixp (list #x5f) rest)))
                 (not (prefixp (list #x5f) (mv-nth 1 ,call))))
        :enable (tree-matching
                 ,fn
                 identifier-chars-of-subtrees
                 no-underscore-after-lex-option-suffix-when-tree-match
                 ,@enable)
        :disable (acl2::append-of-cons
                  acl2::append-of-cons-arg1
                  prefix-case-splitters
                  ,@disable)
        :use ,use
        :expand ((:free (element rules)
                  (abnf::tree-match-element-p tree element rules))
                 (abnf::tree-terminatedp tree)
                 ,@expand)))))

(local
 (progn
   (def-no-underscore-after-literal lex-string-literal "string-literal"
     :hyp (and (string-continues-maximal-p
                (cadr (abnf::tree-nonleaf->branches tree)))
               (unicode-escape-subs-okp
                (cadr (abnf::tree-nonleaf->branches tree)) nil))
     :enable (lex-dquote-when-tree-match
              first-of-tree->string-when-dquote
              lex-*-string-literal-item-when-tree-list-match-and-escapes-ok))
   (def-no-underscore-after-literal lex-byte-string-literal
     "byte-string-literal"
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree)))
     :enable
     (lex-dquote-when-tree-match
      first-of-tree->string-when-dquote
      lex-*-byte-string-literal-item-when-tree-list-match-and-escapes-ok))
   (def-no-underscore-after-literal lex-c-string-literal "c-string-literal"
     :hyp (and (string-continues-maximal-p
                (caddr (abnf::tree-nonleaf->branches tree)))
               (unicode-escape-subs-okp
                (caddr (abnf::tree-nonleaf->branches tree)) t))
     :enable (lex-dquote-when-tree-match
              first-of-tree->string-when-dquote
              lex-*-c-string-literal-item-when-tree-list-match-and-escapes-ok))
   (def-no-underscore-after-literal lex-byte-literal "byte-literal"
     :enable (lex-byte-literal-item-when-tree-match))
   (def-no-underscore-after-literal lex-char-literal "char-literal"
     :hyp (unicode-escape-subs-okp
           (cadr (abnf::tree-nonleaf->branches tree)) nil)
     :enable (lex-char-literal-item-when-tree-match
              unicode-escape-subs-okp
              tree->string-when-leafterm
              tree->string-when-no-rulename)
     :disable (abnf::tree->string)
     :use (:instance lex-char-literal-item-succeeds-when-tree-match
                     (tree (car (cadr (abnf::tree-nonleaf->branches tree))))
                     (rest (append
                            (abnf::tree-list->string
                             (caddr (abnf::tree-nonleaf->branches tree)))
                            (append
                             (abnf::tree-list->string
                              (cadddr (abnf::tree-nonleaf->branches tree)))
                             rest))))
     :expand ((abnf::tree->string tree)
              (unicode-escape-subs-okp
               (cadr (abnf::tree-nonleaf->branches tree)) nil)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens: the function that lexes a token.

; For each kind of token, the function succeeds
; on the string of a tree of that kind followed by the remaining input,
; under the conditions that the specification puts
; on the tree and on that input.

; String literals: the only tokens that start with a double quote.

(defruledl lex-token-succeeds-when-string-literal
  (implies (and (cst-matchp tree "string-literal")
                (cst-identifier-chars-okp ver tree)
                (string-continues-maximal-p
                 (cadr (abnf::tree-nonleaf->branches tree)))
                (unicode-escape-subs-okp
                 (cadr (abnf::tree-nonleaf->branches tree)) nil)
                (nat-listp rest)
                (not (prefixp (list #x5f) rest)))
           (not (reserrp (mv-nth 0 (lex-token
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token
           abnf::parse-next
           lex-string-literal-succeeds-when-tree-match
           no-underscore-after-lex-string-literal-when-tree-match
           first-of-tree->string-when-string-literal
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep)
  :disable prefix-case-splitters)

; Character literals, and the literals with a prefix.
; The function for the kind of literal succeeds, and no underscore follows.

(local
 (defmacro def-lex-token-succeeds-when-literal (rule fn &key hyp use)
   (b* ((succeeds (acl2::packn-pos (list fn '-succeeds-when-tree-match)
                                   'lex-token))
        (no-underscore (acl2::packn-pos
                        (list 'no-underscore-after- fn '-when-tree-match)
                        'lex-token)))
     `(defruledl ,(acl2::packn-pos (list 'lex-token-succeeds-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (implies (and (cst-matchp tree ,rule)
                      (cst-identifier-chars-okp ver tree)
                      ,@(and hyp (list hyp))
                      (nat-listp rest)
                      (not (prefixp (list #x5f) rest)))
                 (not (reserrp (mv-nth 0 (lex-token
                                          ver (append (abnf::tree->string tree)
                                                  rest))))))
        :enable (lex-token
                 abnf::parse-next
                 ,succeeds
                 ,no-underscore
                 nat-listp-of-tree->string-when-cst-matchp$
                 abnf::not-reserrp-when-treep)
        :use (,(acl2::packn-pos (list 'start-of-tree->string-when-
                                      (acl2::string-upcase rule))
                                'lex-token)
              (:instance ,succeeds (rest nil))
              (:instance ,no-underscore (rest nil))
              ,@use)
        :disable (acl2::prefixp-of-cons-right
                  acl2::prefixp-of-append-arg2
                  acl2::len-of-cdr)))))

(local
 (progn
   (def-lex-token-succeeds-when-literal "char-literal" lex-char-literal
     :hyp (unicode-escape-subs-okp
           (cadr (abnf::tree-nonleaf->branches tree)) nil))
   (def-lex-token-succeeds-when-literal "byte-literal" lex-byte-literal)
   (def-lex-token-succeeds-when-literal "byte-string-literal"
     lex-byte-string-literal
     :hyp (string-continues-maximal-p
           (caddr (abnf::tree-nonleaf->branches tree))))
   (def-lex-token-succeeds-when-literal "c-string-literal"
     lex-c-string-literal
     :hyp (and (string-continues-maximal-p
                (caddr (abnf::tree-nonleaf->branches tree)))
               (unicode-escape-subs-okp
                (caddr (abnf::tree-nonleaf->branches tree)) t)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers and keywords.

; On an input that starts with an identifier or keyword,
; as the function for those lexes it,
; which is not followed by a "#" or a quote,
; the function for tokens succeeds.
; The input does not start with the prefix of a literal
; followed by a quote or a "#":
; the identifier would end before that character
; (see lex-token-identifier-or-keyword-when-reserved-prefix).

(defrulel first-of-input-when-lex-identifier-or-keyword
  (implies (not (reserrp (mv-nth 0 (lex-identifier-or-keyword ver input))))
           (let ((c (car (nat-list-fix input))))
             (and (consp input)
                  (or (and (<= #x41 c) (<= c #x5a))
                      (and (<= #x61 c) (<= c #x7a))
                      (equal c #x5f)
                      (<= #x80 c)))))
  :rule-classes nil
  :enable (lex-identifier-or-keyword
           lex-identifier-start
           lex-ascii-letter
           lex-non-ascii-identifier-start
           parse-ichars-of-underscore-when-not-underscore
           abnf::parse-next
           nfix))

(defruledl lex-token-succeeds-when-identifier-ahead
  (implies (and (nat-listp input)
                (not (reserrp (mv-nth 0 (lex-identifier-or-keyword ver input))))
                (not (prefixp (list #x23)
                              (mv-nth 1 (lex-identifier-or-keyword ver input))))
                (not (prefixp (list #x27)
                              (mv-nth 1 (lex-identifier-or-keyword ver input))))
                (not (prefixp (list #x22)
                              (mv-nth 1 (lex-identifier-or-keyword ver input)))))
           (not (reserrp (mv-nth 0 (lex-token ver input)))))
  :enable (lex-token
           lex-token-identifier-or-keyword
           abnf::parse-next
           nfix
           abnf::not-reserrp-when-treep)
  :use (first-of-input-when-lex-identifier-or-keyword
        lex-token-identifier-or-keyword-when-reserved-prefix)
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

; On the string of a tree for an identifier or keyword
; that is the string of a maximal lexeme,
; the function for identifiers leaves exactly the input after the lexeme:
; the identifier that it lexes, as a lexeme, is a candidate.

(defruledl rest-of-lex-identifier-or-keyword-when-maximal
  (implies (and (cst-matchp tree "identifier-or-keyword")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree)))
           (equal (mv-nth 1 (lex-identifier-or-keyword
                             ver (append (abnf::tree->string tree) rest)))
                  rest))
  :enable (lex-identifier-or-keyword-when-tree-match
           cst-identifier-chars-okp-of-lexing-functions
           tree->string-of-lexeme-of-token
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable input-decomposition-of-lex-identifier-or-keyword
  :use ((:instance rest-when-maximal-and-candidate
                   (tree tree0)
                   (tree2 (lexeme-of-token
                           (mv-nth 0 (lex-identifier-or-keyword
                                      ver (append (abnf::tree->string tree)
                                              rest)))))
                   (rest2 (mv-nth 1 (lex-identifier-or-keyword
                                     ver (append (abnf::tree->string tree)
                                             rest)))))
        (:instance lexeme-cst-okp-of-lexeme-of-token-when-identifier-or-keyword
                   (tree (mv-nth 0 (lex-identifier-or-keyword
                                    ver (append (abnf::tree->string tree) rest))))
                   (rest (mv-nth 1 (lex-identifier-or-keyword
                                    ver (append (abnf::tree->string tree) rest)))))
        (:instance first-of-tree->string-when-identifier-or-keyword-is-start
                   (tree (mv-nth 0 (lex-identifier-or-keyword
                                    ver (append (abnf::tree->string tree) rest)))))
        (:instance input-decomposition-of-lex-identifier-or-keyword
                   (input (append (abnf::tree->string tree) rest)))))

; So the function for tokens succeeds
; if that input does not make a reserved prefix [SC8].

(defruledl lex-token-succeeds-when-identifier-or-keyword
  (implies (and (cst-matchp tree "identifier-or-keyword")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree))
                (not (prefixp (list #x23) rest))
                (not (prefixp (list #x27) rest))
                (not (prefixp (list #x22) rest)))
           (not (reserrp (mv-nth 0 (lex-token
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token-succeeds-when-identifier-ahead
           rest-of-lex-identifier-or-keyword-when-maximal
           lex-identifier-or-keyword-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable prefix-case-splitters)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Raw identifiers.
; The raw string literal that the function tries first fails,
; and then it lexes a raw identifier; nothing is checked after it.

(defruledl lex-token-succeeds-when-raw-identifier
  (implies (and (cst-matchp tree "raw-identifier")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest))
           (not (reserrp (mv-nth 0 (lex-token
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token
           abnf::parse-next
           lex-raw-identifier-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep)
  :use (start-of-tree->string-when-raw-identifier
        (:instance lex-raw-identifier-when-tree-match (rest nil))
        (:instance lex-raw-string-literal-when-raw-identifier-ahead
                   (input (append (abnf::tree->string tree) rest))))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lifetimes.

; As for identifiers: on the string of a tree for a lifetime
; that is the string of a maximal lexeme,
; the function for lifetimes leaves exactly the input after the lexeme,
; and so the lifetime that it lexes has the string of the tree.

(defruledl rest-of-lex-lifetime-token-when-maximal
  (implies (and (cst-matchp tree "lifetime-token")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree)))
           (equal (mv-nth 1 (lex-lifetime-token
                             ver (append (abnf::tree->string tree) rest)))
                  rest))
  :enable (lex-lifetime-token-when-tree-match
           cst-identifier-chars-okp-of-lexing-functions
           tree->string-of-lexeme-of-token
           start-of-tree->string-when-lifetime-token
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable input-decomposition-of-lex-lifetime-token
  :use ((:instance rest-when-maximal-and-candidate
                   (tree tree0)
                   (tree2 (lexeme-of-token
                           (mv-nth 0 (lex-lifetime-token
                                      ver (append (abnf::tree->string tree)
                                              rest)))))
                   (rest2 (mv-nth 1 (lex-lifetime-token
                                     ver (append (abnf::tree->string tree)
                                             rest)))))
        (:instance lexeme-cst-okp-of-lexeme-of-token-when-lifetime-token
                   (tree (mv-nth 0 (lex-lifetime-token
                                    ver (append (abnf::tree->string tree) rest))))
                   (rest (mv-nth 1 (lex-lifetime-token
                                    ver (append (abnf::tree->string tree) rest)))))
        (:instance input-decomposition-of-lex-lifetime-token
                   (input (append (abnf::tree->string tree) rest)))))

(defruledl tree->string-of-lex-lifetime-token-when-maximal
  (implies (and (cst-matchp tree "lifetime-token")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree)))
           (equal (abnf::tree->string
                   (mv-nth 0 (lex-lifetime-token
                              ver (append (abnf::tree->string tree) rest))))
                  (abnf::tree->string tree)))
  :enable (lex-lifetime-token-when-tree-match
           rest-of-lex-lifetime-token-when-maximal
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable input-decomposition-of-lex-lifetime-token
  :use ((:instance input-decomposition-of-lex-lifetime-token
                   (input (append (abnf::tree->string tree) rest)))
        (:instance equal-prefixes-when-equal-appends
                   (a (abnf::tree->string
                       (mv-nth 0 (lex-lifetime-token
                                  ver (append (abnf::tree->string tree) rest)))))
                   (b rest)
                   (c (abnf::tree->string tree))
                   (d rest))))

; The character literal that the function for tokens tries first fails:
; after the quote and one character, the string of the tree
; has no second quote, and the input after it does not start with one [SC12].
; Then the function lexes the lifetime,
; and its checks are the conditions [SC12] and [SC8].

(defruledl prefixp-of-singleton
  (equal (prefixp (list c) x)
         (and (consp x)
              (equal (car x) c)))
  :enable prefixp)

(defruledl lex-token-succeeds-when-lifetime-token
  (implies (and (cst-matchp tree "lifetime-token")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree))
                (not (prefixp (list #x27) rest))
                (implies (not (prefixp (list #x27 #x72 #x23)
                                       (abnf::tree->string tree)))
                         (not (prefixp (list #x23) rest))))
           (not (reserrp (mv-nth 0 (lex-token
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token
           abnf::parse-next
           lex-lifetime-token-when-tree-match
           start-of-tree->string-when-lifetime-token
           rest-of-lex-lifetime-token-when-maximal
           tree->string-of-lex-lifetime-token-when-maximal
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep
           prefixp-of-singleton)
  :use ((:instance lex-char-literal-when-ok
                   (input (append (abnf::tree->string tree) rest)))
        (:instance lex-lifetime-token-when-tree-match (rest nil))
        (:instance rest-of-lex-lifetime-token-when-maximal (rest nil))
        (:instance tree->string-of-lex-lifetime-token-when-maximal (rest nil)))
  :expand ((len (abnf::tree->string tree))
           (len (cdr (abnf::tree->string tree)))
           (len (cddr (abnf::tree->string tree))))
  :disable prefix-case-splitters)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Punctuation.

; The underscore may also start an identifier,
; which the function looks for first.
; If the lone underscore is a maximal lexeme, there is none:
; an identifier that starts with the underscore has more characters,
; and as a lexeme it would be a longer candidate.
; Then the function lexes the underscore as punctuation,
; and its check is the condition [SC8].
; The other first characters of punctuation start nothing else.

(defruledl lex-punctuation-when-underscore
  (implies (and (nat-listp input)
                (consp input)
                (equal (car input) #x5f))
           (and (not (reserrp (mv-nth 0 (lex-punctuation input))))
                (equal (mv-nth 1 (lex-punctuation input))
                       (cdr input))))
  :enable (lex-punctuation
           lex-punctuation-cascade
           lex-punctuation-string
           abnf::parse-next
           parse-ichars-when-caseless-chars
           abnf::not-reserrp-when-treep
           prefixp
           nthcdr
           nfix))

(local
 (def-first-of-tree->string "identifier-continue" (natp first)
   :enable (first-of-tree->string-when-ascii-letter
            first-of-tree->string-when-dec-digit
            first-of-tree->string-when-non-ascii-identifier-continue)))

(defruledl
  consp-of-cdr-of-tree->string-when-identifier-or-keyword-and-underscore
  (implies (and (cst-matchp tree "identifier-or-keyword")
                (equal (car (abnf::tree->string tree)) #x5f))
           (consp (cdr (abnf::tree->string tree))))
  :enable (tree-matching
           first-of-tree->string-when-identifier-start
           first-of-tree->string-when-identifier-continue)
  :use (:instance first-of-tree->string-when-identifier-start-is-start
                  (tree (car (car (abnf::tree-nonleaf->branches tree)))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-identifier-or-keyword-fails-when-underscore-maximal
  (implies (and (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (list #x5f)))
           (reserrp (mv-nth 0 (lex-identifier-or-keyword ver (cons #x5f rest)))))
  :enable (cst-identifier-chars-okp-of-lexing-functions
           tree->string-of-lexeme-of-token)
  :disable (input-decomposition-of-lex-identifier-or-keyword
            len-of-lex-identifier-or-keyword-<
            acl2::len-of-append)
  :use ((:instance rest-when-maximal-and-candidate
                   (tree tree0)
                   (tree2 (lexeme-of-token
                           (mv-nth 0 (lex-identifier-or-keyword
                                      ver (cons #x5f rest)))))
                   (rest2 (mv-nth 1 (lex-identifier-or-keyword
                                     ver (cons #x5f rest)))))
        (:instance lexeme-cst-okp-of-lexeme-of-token-when-identifier-or-keyword
                   (tree (mv-nth 0 (lex-identifier-or-keyword
                                    ver (cons #x5f rest))))
                   (rest (mv-nth 1 (lex-identifier-or-keyword
                                    ver (cons #x5f rest)))))
        (:instance first-of-tree->string-when-identifier-or-keyword-is-start
                   (tree (mv-nth 0 (lex-identifier-or-keyword
                                    ver (cons #x5f rest)))))
        (:instance
         consp-of-cdr-of-tree->string-when-identifier-or-keyword-and-underscore
         (tree (mv-nth 0 (lex-identifier-or-keyword ver (cons #x5f rest)))))
        (:instance input-decomposition-of-lex-identifier-or-keyword
                   (input (cons #x5f rest)))
        (:instance len-of-lex-identifier-or-keyword-<
                   (input (cons #x5f rest)))
        (:instance equal-prefixes-when-equal-appends
                   (a (abnf::tree->string
                       (mv-nth 0 (lex-identifier-or-keyword
                                  ver (cons #x5f rest)))))
                   (b rest)
                   (c (list #x5f))
                   (d rest))
        (:instance acl2::len-of-append
                   (x (abnf::tree->string
                       (mv-nth 0 (lex-identifier-or-keyword
                                  ver (cons #x5f rest)))))
                   (y rest))))

(defruledl tree->string-when-punctuation-and-underscore
  (implies (and (cst-matchp tree "punctuation")
                (equal (car (abnf::tree->string tree)) #x5f))
           (equal (abnf::tree->string tree) (list #x5f)))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-token-succeeds-when-punctuation
  (implies (and (cst-matchp tree "punctuation")
                (nat-listp rest)
                (implies (equal (abnf::tree->string tree) (list #x5f))
                         (and (lexeme-cst-maximal-p ver tree0 rest)
                              (equal (abnf::tree->string tree0) (list #x5f))
                              (not (prefixp (list #x23) rest))
                              (not (prefixp (list #x27) rest))
                              (not (prefixp (list #x22) rest)))))
           (not (reserrp (mv-nth 0 (lex-token
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token
           abnf::parse-next
           lex-punctuation-when-tree-match
           punctuation-start-code-p
           prefixp-of-cons-and-append-when-first-differs
           nat-listp-of-tree->string-when-cst-matchp$
           lex-punctuation-when-underscore
           lex-identifier-or-keyword-fails-when-underscore-maximal
           tree->string-when-punctuation-and-underscore
           abnf::not-reserrp-when-treep)
  :use (punctuation-start-code-p-of-first-when-punctuation
        (:instance lex-punctuation-when-tree-match (rest nil)))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens: the function that lexes a lexeme.

; If the input does not start with // or /*,
; the lexer succeeds when the function for tokens does
; (or on whitespace, which it looks for first).

(defruledl lex-lexeme-succeeds-when-lex-token-succeeds
  (implies (and (nat-listp input)
                (not (prefixp '(#x2f #x2f) input))
                (not (prefixp '(#x2f #x2a) input))
                (not (reserrp (mv-nth 0 (lex-token ver input)))))
           (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
  :enable (lex-lexeme abnf::not-reserrp-when-treep)
  :disable prefix-case-splitters)

; Only punctuation starts with a "/".
; So for each other kind of token, the lexer succeeds
; under the conditions of the theorem for the function for tokens.

(local
 (defmacro def-lex-lexeme-succeeds-when-token-kind (rule &key hyps use enable)
   (b* ((token-thm (acl2::packn-pos (list 'lex-token-succeeds-when-
                                          (acl2::string-upcase rule))
                                    'lex-token)))
     `(defruledl ,(acl2::packn-pos (list 'lex-lexeme-succeeds-when-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (implies (and (cst-matchp tree ,rule)
                      (cst-identifier-chars-okp ver tree)
                      ,@hyps
                      (nat-listp rest))
                 (not (reserrp (mv-nth 0 (lex-lexeme
                                          ver (append (abnf::tree->string tree)
                                                  rest))))))
        :enable (,token-thm
                 lex-lexeme-succeeds-when-lex-token-succeeds
                 nat-listp-of-tree->string-when-cst-matchp$
                 ,@enable)
        :use ((:instance ,token-thm (rest nil))
              ,@use)
        :disable (acl2::prefixp-of-cons-right
                  acl2::prefixp-of-append-arg2
                  acl2::len-of-cdr)))))

(local
 (progn
   (def-lex-lexeme-succeeds-when-token-kind "string-literal"
     :hyps ((string-continues-maximal-p
             (cadr (abnf::tree-nonleaf->branches tree)))
            (unicode-escape-subs-okp
             (cadr (abnf::tree-nonleaf->branches tree)) nil)
            (not (prefixp (list #x5f) rest)))
     :enable (first-of-tree->string-when-string-literal))
   (def-lex-lexeme-succeeds-when-token-kind "char-literal"
     :hyps ((unicode-escape-subs-okp
             (cadr (abnf::tree-nonleaf->branches tree)) nil)
            (not (prefixp (list #x5f) rest)))
     :use (start-of-tree->string-when-char-literal))
   (def-lex-lexeme-succeeds-when-token-kind "byte-literal"
     :hyps ((not (prefixp (list #x5f) rest)))
     :use (start-of-tree->string-when-byte-literal))
   (def-lex-lexeme-succeeds-when-token-kind "byte-string-literal"
     :hyps ((string-continues-maximal-p
             (caddr (abnf::tree-nonleaf->branches tree)))
            (not (prefixp (list #x5f) rest)))
     :use (start-of-tree->string-when-byte-string-literal))
   (def-lex-lexeme-succeeds-when-token-kind "c-string-literal"
     :hyps ((string-continues-maximal-p
             (caddr (abnf::tree-nonleaf->branches tree)))
            (unicode-escape-subs-okp
             (caddr (abnf::tree-nonleaf->branches tree)) t)
            (not (prefixp (list #x5f) rest)))
     :use (start-of-tree->string-when-c-string-literal))
   (def-lex-lexeme-succeeds-when-token-kind "identifier-or-keyword"
     :hyps ((lexeme-cst-maximal-p ver tree0 rest)
            (equal (abnf::tree->string tree0) (abnf::tree->string tree))
            (not (prefixp (list #x23) rest))
            (not (prefixp (list #x27) rest))
            (not (prefixp (list #x22) rest)))
     :use (first-of-tree->string-when-identifier-or-keyword-is-start))
   (def-lex-lexeme-succeeds-when-token-kind "raw-identifier"
     :use (start-of-tree->string-when-raw-identifier))
   (def-lex-lexeme-succeeds-when-token-kind "lifetime-token"
     :hyps ((lexeme-cst-maximal-p ver tree0 rest)
            (equal (abnf::tree->string tree0) (abnf::tree->string tree))
            (not (prefixp (list #x27) rest))
            (implies (not (prefixp (list #x27 #x72 #x23)
                                   (abnf::tree->string tree)))
                     (not (prefixp (list #x23) rest))))
     :enable (start-of-tree->string-when-lifetime-token))))

(defruledl lex-lexeme-succeeds-when-delimiter
  (implies (and (cst-matchp tree "delimiter")
                (nat-listp rest))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token-when-delimiter
           lex-lexeme-succeeds-when-lex-token-succeeds
           nat-listp-of-tree->string-when-cst-matchp$)
  :use ((:instance lex-token-when-delimiter (rest nil))
        first-of-tree->string-when-delimiter)
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

; Punctuation.
; After a "/" that is a maximal lexeme, there is no second "/":
; the two would be a comment, a longer candidate.
; And there is no "*", which would start a block comment:
; that is the condition [SC16].
; So the lexer does not look for a comment.
; The candidate is the lexeme of "//", which does not depend on
; the version of Unicode; the version is a variable here,
; so the functions are opened on that input, not evaluated.

(defruledl no-slash-after-slash-when-maximal
  (implies (and (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (list #x2f)))
           (not (prefixp (list #x2f) rest)))
  :enable (prefixp-of-singleton
           lexeme-cst-float-period-okp
           len
           lex-lexeme
           lexeme-cst-okp
           cst-identifier-chars-okp
           identifier-char-cst-okp)
  :disable acl2::len-of-cdr
  :use ((:instance rest-when-maximal-and-candidate
                   (tree tree0)
                   (tree2 (mv-nth 0 (lex-lexeme ver (list #x2f #x2f))))
                   (rest2 (cdr rest)))))

(defruledl equal-of-singleton-when-not-consp-of-cdr
  (implies (and (true-listp x)
                (consp x)
                (not (consp (cdr x))))
           (equal (equal x (list a))
                  (equal (car x) a))))

(defruledl lex-lexeme-succeeds-when-punctuation
  (implies (and (cst-matchp tree "punctuation")
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree))
                (implies (equal (abnf::tree->string tree) (list #x5f))
                         (and (not (prefixp (list #x23) rest))
                              (not (prefixp (list #x27) rest))
                              (not (prefixp (list #x22) rest))))
                (implies (equal (abnf::tree->string tree) (list #x2f))
                         (not (prefixp (list #x2a) rest))))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (nat-listp-of-tree->string-when-cst-matchp$
           prefixp-of-singleton
           equal-of-singleton-when-not-consp-of-cdr)
  :use (lex-token-succeeds-when-punctuation
        (:instance lex-lexeme-succeeds-when-lex-token-succeeds
                   (input (append (abnf::tree->string tree) rest)))
        punctuation-start-code-p-of-first-when-punctuation
        second-of-tree->string-when-punctuation-and-slash
        no-slash-after-slash-when-maximal)
  :cases ((consp (cdr (abnf::tree->string tree))))
  :expand ((len (abnf::tree->string tree))
           (len (cdr (abnf::tree->string tree))))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Whitespace.

(defruledl lex-lexeme-succeeds-when-whitespace
  (implies (cst-matchp tree "whitespace")
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-lexeme
           lex-whitespace-when-tree-match
           abnf::not-reserrp-when-treep))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Line comments.

; On an input that starts with //, the functions for line comments succeed;
; the lexer fails only on a doc comment with a carriage return [SC3].

(local
 (deftheory lexeme-to-comment
   '(lex-lexeme
     lex-comment
     lex-whitespace
     lex-whitespace-char
     abnf::parse-next
     abnf::not-reserrp-when-treep)))

(defruledl lex-lexeme-succeeds-when-line-comment-ahead
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f) input)
                (not (prefixp '(#x2f #x2f #x21) input))
                (or (not (prefixp '(#x2f #x2f #x2f) input))
                    (prefixp '(#x2f #x2f #x2f #x2f) input)))
           (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
  :enable (lexeme-to-comment
           lex-line-comment
           parse-ichars-when-caseless-chars))

(defruledl lex-lexeme-succeeds-when-inner-line-doc-ahead
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f #x21) input)
                (not (member-equal #xd (abnf::tree->string
                                        (mv-nth 0 (lex-inner-line-doc
                                                   input))))))
           (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
  :enable (lexeme-to-comment
           doc-comment-cr-p
           lex-inner-line-doc
           parse-ichars-when-caseless-chars))

(defruledl lex-lexeme-succeeds-when-outer-line-doc-ahead
  (implies (and (nat-listp input)
                (prefixp '(#x2f #x2f #x2f) input)
                (not (prefixp '(#x2f #x2f #x2f #x2f) input))
                (not (member-equal #xd (abnf::tree->string
                                        (mv-nth 0 (lex-outer-line-doc
                                                   input))))))
           (not (reserrp (mv-nth 0 (lex-lexeme ver input)))))
  :enable (lexeme-to-comment
           doc-comment-cr-p
           lex-outer-line-doc
           parse-ichars-when-caseless-chars))

; After a // that is a maximal lexeme there is no "!" and no "/":
; //! and /// are comments, longer candidates.
; As for "//" above, the functions are opened on those inputs.

(defruledl no-bang-or-slash-after-two-slashes-when-maximal
  (implies (and (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (list #x2f #x2f)))
           (and (not (prefixp (list #x21) rest))
                (not (prefixp (list #x2f) rest))))
  :enable (prefixp-of-singleton
           lexeme-cst-float-period-okp
           len
           lex-lexeme
           lexeme-cst-okp
           cst-identifier-chars-okp
           identifier-char-cst-okp)
  :disable acl2::len-of-cdr
  :use ((:instance rest-when-maximal-and-candidate
                   (tree tree0)
                   (tree2 (mv-nth 0 (lex-lexeme ver (list #x2f #x2f #x21))))
                   (rest2 (cdr rest)))
        (:instance rest-when-maximal-and-candidate
                   (tree tree0)
                   (tree2 (mv-nth 0 (lex-lexeme ver (list #x2f #x2f #x2f))))
                   (rest2 (cdr rest)))))

; On the string of a tree for a line doc comment
; that is the string of a maximal lexeme,
; the function for that kind of comment lexes a comment with the same string:
; the comment that it lexes, as a lexeme, is a candidate.

(local
 (defmacro def-tree->string-of-lex-line-doc-when-maximal (fn rule)
   (b* ((call `(,fn (append (abnf::tree->string tree) rest))))
     `(defruledl ,(acl2::packn-pos (list 'tree->string-of- fn '-when-maximal)
                                   fn)
        (implies (and (cst-matchp tree ,rule)
                      (nat-listp rest)
                      (lexeme-cst-maximal-p ver tree0 rest)
                      (equal (abnf::tree->string tree0)
                             (abnf::tree->string tree)))
                 (equal (abnf::tree->string (mv-nth 0 ,call))
                        (abnf::tree->string tree)))
        :enable (,(acl2::packn-pos (list fn '-when-tree-match) fn)
                 cst-identifier-chars-okp-of-lexing-functions
                 tree->string-of-lexeme-of-comment
                 nat-listp-of-tree->string-when-cst-matchp$)
        :disable (,(acl2::packn-pos (list 'input-decomposition-of- fn) fn))
        :use ((:instance rest-when-maximal-and-candidate
                         (tree tree0)
                         (tree2 (lexeme-of-comment (mv-nth 0 ,call)))
                         (rest2 (mv-nth 1 ,call)))
              (:instance ,(acl2::packn-pos
                           (list 'lexeme-cst-okp-of-lexeme-of-comment-when-
                                 (acl2::string-upcase rule))
                           'lexeme-of-comment)
                         (tree (mv-nth 0 ,call))
                         (rest (mv-nth 1 ,call)))
              (:instance ,(acl2::packn-pos
                           (list 'start-of-tree->string-when-
                                 (acl2::string-upcase rule))
                           'lex-token)
                         (tree (mv-nth 0 ,call)))
              (:instance ,(acl2::packn-pos (list 'input-decomposition-of- fn)
                                           fn)
                         (input (append (abnf::tree->string tree) rest)))
              (:instance equal-prefixes-when-equal-appends
                         (a (abnf::tree->string (mv-nth 0 ,call)))
                         (b rest)
                         (c (abnf::tree->string tree))
                         (d rest)))))))

(local
 (progn
   (def-tree->string-of-lex-line-doc-when-maximal lex-inner-line-doc
     "inner-line-doc")
   (def-tree->string-of-lex-line-doc-when-maximal lex-outer-line-doc
     "outer-line-doc")))

; The three kinds.
; A doc comment that is a lexeme has no carriage return [SC3].
; A plain comment that is just //, and a maximal lexeme,
; is not followed by a character that would make a doc comment.

(defruledl lex-lexeme-succeeds-when-inner-line-doc
  (implies (and (cst-matchp tree "inner-line-doc")
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree))
                (not (member-equal #xd (abnf::tree->string tree))))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (cst-matchp$
           start-of-tree->string-when-inner-line-doc
           nat-listp-of-tree->string-when-cst-matchp$)
  :use (tree->string-of-lex-inner-line-doc-when-maximal
        (:instance lex-lexeme-succeeds-when-inner-line-doc-ahead
                   (input (append (abnf::tree->string tree) rest))))
  :disable acl2::prefixp-of-append-arg2)

(defruledl lex-lexeme-succeeds-when-outer-line-doc
  (implies (and (cst-matchp tree "outer-line-doc")
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree))
                (not (member-equal #xd (abnf::tree->string tree))))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :cases ((consp (cdddr (abnf::tree->string tree))))
  :enable (cst-matchp$
           start-of-tree->string-when-outer-line-doc
           nat-listp-of-tree->string-when-cst-matchp$)
  :use (tree->string-of-lex-outer-line-doc-when-maximal
        (:instance lex-lexeme-succeeds-when-outer-line-doc-ahead
                   (input (append (abnf::tree->string tree) rest)))
        (:instance lex-lexeme-succeeds-when-line-comment-ahead
                   (input (append (abnf::tree->string tree) rest))))
  :disable acl2::prefixp-of-append-arg2)

(defruledl equal-of-pair-when-not-consp-of-cddr
  (implies (and (true-listp x)
                (consp x)
                (consp (cdr x))
                (not (consp (cddr x))))
           (equal (equal x (list a b))
                  (and (equal (car x) a)
                       (equal (cadr x) b)))))

(defruledl lex-lexeme-succeeds-when-line-comment
  (implies (and (cst-matchp tree "line-comment")
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree)))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :cases ((consp (cddr (abnf::tree->string tree)))
          (equal (abnf::tree->string tree) (list #x2f #x2f)))
  :enable (cst-matchp$
           start-of-tree->string-when-line-comment
           nat-listp-of-tree->string-when-cst-matchp$
           prefixp-of-singleton
           equal-of-pair-when-not-consp-of-cddr)
  :use (no-bang-or-slash-after-two-slashes-when-maximal
        start-of-tree->string-when-line-comment
        (:instance lex-lexeme-succeeds-when-line-comment-ahead
                   (input (append (abnf::tree->string tree) rest))))
  :disable (acl2::prefixp-of-append-arg2
            acl2::prefixp-when-equal-lengths))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comments.

; Whether a lexeme is maximal depends only on its string.
; So the condition can be stated on the tree for a comment or a token,
; which has the string of the lexeme that holds it.

(defruledl lexeme-cst-maximal-p-when-same-string
  (implies (and (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) (abnf::tree->string tree)))
           (lexeme-cst-maximal-p ver tree rest))
  :expand ((lexeme-cst-maximal-p ver tree rest))
  :use (:instance lexeme-cst-maximal-p-necc
                  (tree tree0)
                  (rest-input rest)
                  (tree2 (mv-nth 0 (lexeme-cst-maximal-p-witness ver tree rest)))
                  (rest-input2
                   (mv-nth 1 (lexeme-cst-maximal-p-witness ver tree rest)))))

; The lexer chooses the kind of a block comment by its first characters,
; and applies [SC3] to the kinds that it takes for doc comments.
; The string of a tree for a plain block comment
; does not start as a doc comment does
; (see plain-start-of-tree->string-when-block-comment,
; in the book about the trees that the lexing functions return).

; A comment is of one of six kinds.
; A comment whose string starts with /* is a block comment,
; and its string is one complete block comment [SC2].
; For the block comments, the lexer succeeds on a complete block comment
; (see lex-lexeme-succeeds-when-block-comment-string-p,
; proved with the other theorems about [SC2]):
; the characters are Unicode scalar values, and [SC3] holds.

(defruledl block-comment-string-p-of-tree->string-when-comment
  (implies (and (cst-matchp tree "comment")
                (prefixp '(#x2f #x2a) (abnf::tree->string tree)))
           (block-comment-string-p (abnf::tree->string tree)))
  :enable (tree-matching
           start-of-tree->string-when-line-comment
           start-of-tree->string-when-outer-line-doc
           start-of-tree->string-when-inner-line-doc
           block-comment-string-p-of-tree->string-when-block-comment
           block-comment-string-p-of-tree->string-when-outer-block-doc
           block-comment-string-p-of-tree->string-when-inner-block-doc)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-lexeme-succeeds-when-comment-and-closed
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (and (cst-matchp tree "comment")
                  (implies (prefixp '(#x2f #x2a) (abnf::tree->string tree))
                           (block-comment-string-p (abnf::tree->string tree)))
                  (unicode::scalar-value-listp (abnf::tree->string tree))
                  (nat-listp rest)
                  (unicode::scalar-value-listp rest)
                  (lexeme-cst-maximal-p ver tree rest)
                  (implies (not (or (cst-matchp sub "line-comment")
                                    (cst-matchp sub "block-comment")))
                           (not (member-equal #xd (abnf::tree->string tree)))))
             (not (reserrp (mv-nth 0 (lex-lexeme
                                      ver (append (abnf::tree->string tree)
                                              rest)))))))
  :enable (tree-matching
           start-of-tree->string-when-block-comment
           start-of-tree->string-when-outer-block-doc
           start-of-tree->string-when-inner-block-doc
           lex-lexeme-succeeds-when-block-comment-string-p
           nat-listp-of-tree->string-when-cst-matchp$)
  :use ((:instance lexeme-cst-maximal-p-when-same-string
                   (tree0 tree)
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance lex-lexeme-succeeds-when-line-comment
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))
                   (tree0 (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance lex-lexeme-succeeds-when-outer-line-doc
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))
                   (tree0 (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance lex-lexeme-succeeds-when-inner-line-doc
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))
                   (tree0 (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance plain-start-of-tree->string-when-block-comment
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))))
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-lexeme-succeeds-when-comment
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (and (cst-matchp tree "comment")
                  (unicode::scalar-value-listp (abnf::tree->string tree))
                  (nat-listp rest)
                  (unicode::scalar-value-listp rest)
                  (lexeme-cst-maximal-p ver tree rest)
                  (implies (not (or (cst-matchp sub "line-comment")
                                    (cst-matchp sub "block-comment")))
                           (not (member-equal #xd (abnf::tree->string tree)))))
             (not (reserrp (mv-nth 0 (lex-lexeme
                                      ver (append (abnf::tree->string tree)
                                              rest)))))))
  :hints (("Goal"
           :in-theory (theory 'acl2::minimal-theory)
           :use (lex-lexeme-succeeds-when-comment-and-closed
                 block-comment-string-p-of-tree->string-when-comment))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Number literals: the digits.

; After a radix prefix, and in an exponent,
; the lexer takes the underscores, then requires a digit,
; and then takes all the digits and underscores that it can.
; The rules have underscores, a digit,
; and a list of items (digits and underscores).
; On the string of trees for those,
; the lexer finds the digit after the underscores at the start.

(local
 (def-first-of-tree->string "bin-digit"
   (natp first)
   :linear (and (<= #x30 first) (<= first #x31))))

(local
 (defmacro def-digit-after-underscores (radix)
   (b* ((pkg 'lex-dec-digit)
        (digit-fn (acl2::packn-pos (list 'lex- radix '-digit) pkg))
        (digit-rule (acl2::concatenate
                     'acl2::string
                     (acl2::string-downcase (acl2::symbol-name radix))
                     "-digit"))
        (digit-thm (acl2::packn-pos (list digit-fn '-when-tree-match) pkg))
        (first-thm (acl2::packn-pos (list 'first-of-tree->string-when-
                                          (acl2::string-upcase digit-rule))
                                    'lex-whitespace-char)))
     `(defruledl ,(acl2::packn-pos
                   (list digit-fn '-after-leading-underscores) pkg)
        (implies (and (cst-list-elem-matchp trees "\"_\"")
                      (cst-matchp dg ,digit-rule)
                      (nat-listp rest))
                 (not (reserrp
                       (mv-nth 0 (,digit-fn
                                  (mv-nth 1 (lex-*-underscore
                                             (append
                                              (abnf::tree-list->string trees)
                                              (append
                                               (abnf::tree->string dg)
                                               rest)))))))))
        :enable (lex-*-underscore-when-tree-list-match
                 lex-underscore
                 parse-ichars-of-underscore-when-not-underscore
                 ,digit-thm
                 ,first-thm
                 nat-listp-of-tree->string-when-cst-matchp$)
        :disable (abnf::tree->string)))))

(local
 (progn
   (def-digit-after-underscores bin)
   (def-digit-after-underscores oct)
   (def-digit-after-underscores hex)
   (def-digit-after-underscores dec)))

; So the function for a literal with a radix prefix succeeds
; unless a decimal digit follows the digits and underscores that it takes,
; which go on into the remaining input [SC7];
; and the function for an exponent succeeds.

(local
 (progn
   (def-lex-succeeds-when-tree-match lex-bin-literal "bin-literal"
     :hyp (and (nat-listp rest)
               (reserrp (mv-nth 0 (lex-dec-digit
                                   (mv-nth 1 (lex-*-bin-digit/underscore
                                              rest))))))
     :enable (lex-*-bin-digit/underscore-of-lex-bin-digit
              lex-*-bin-digit/underscore-of-lex-*-underscore
              lex-*-bin-digit/underscore-of-append-when-underscore-trees-match
              lex-*-bin-digit/underscore-of-append-when-tree-list-match
              lex-*-bin-digit/underscore-of-append-when-digit-tree-match
              lex-bin-digit-after-leading-underscores))
   (def-lex-succeeds-when-tree-match lex-oct-literal "oct-literal"
     :hyp (and (nat-listp rest)
               (reserrp (mv-nth 0 (lex-dec-digit
                                   (mv-nth 1 (lex-*-oct-digit/underscore
                                              rest))))))
     :enable (lex-*-oct-digit/underscore-of-lex-oct-digit
              lex-*-oct-digit/underscore-of-lex-*-underscore
              lex-*-oct-digit/underscore-of-append-when-underscore-trees-match
              lex-*-oct-digit/underscore-of-append-when-tree-list-match
              lex-*-oct-digit/underscore-of-append-when-digit-tree-match
              lex-oct-digit-after-leading-underscores))
   (def-lex-succeeds-when-tree-match lex-hex-literal "hex-literal"
     :hyp (and (nat-listp rest)
               (reserrp (mv-nth 0 (lex-dec-digit
                                   (mv-nth 1 (lex-*-hex-digit/underscore
                                              rest))))))
     :enable (lex-*-hex-digit/underscore-of-lex-hex-digit
              lex-*-hex-digit/underscore-of-lex-*-underscore
              lex-*-hex-digit/underscore-of-append-when-underscore-trees-match
              lex-*-hex-digit/underscore-of-append-when-tree-list-match
              lex-*-hex-digit/underscore-of-append-when-digit-tree-match
              lex-hex-digit-after-leading-underscores))
   (def-lex-succeeds-when-tree-match lex-float-exponent "float-exponent"
     :hyp (nat-listp rest)
     :enable (lex-exponent-letter-when-tree-match
              lex-option-sign-when-tree-match
              parse-ichars-of-sign-of-underscores-and-dec-digit
              lex-dec-digit-after-leading-underscores))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Float literals: the function for float literals.

; One theorem for each of the four shapes of a float literal,
; about the strings of the subtrees, as in lexer-tree-completeness.
; A literal that ends with its period:
; the function succeeds if no digit follows (it would lex a fraction).
; A literal with a fraction and no exponent:
; the function succeeds if, when the literal has no suffix,
; no exponent letter follows the digits that the function takes
; (they go on into the remaining input).
; A literal with an exponent: the function succeeds.

(defruledl lex-float-literal-succeeds-of-dec-literal-and-period
  (implies (and (cst-matchp d "dec-literal")
                (number-period-follower-okp ver rest)
                (nat-listp rest)
                (reserrp (mv-nth 0 (lex-dec-literal rest))))
           (not (reserrp
                 (mv-nth 0 (lex-float-literal
                            ver (append (abnf::tree->string d)
                                    (append '(#x2e) rest)))))))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           exponent-letter-ahead-p
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep))

(defruledl number-period-follower-okp-of-dec-literal-and-more
  (implies (cst-matchp tree "dec-literal")
           (number-period-follower-okp ver (append (abnf::tree->string tree) y)))
  :enable (number-period-follower-okp
           identifier-start-code-p-when-ascii
           nat-listp-of-tree->string-when-cst-matchp$)
  :use start-of-tree->string-when-dec-literal)

(defruledl lex-float-literal-succeeds-of-fraction-and-suffix
  (b* ((input (append (abnf::tree->string d)
                      (append '(#x2e)
                              (append (abnf::tree->string d2)
                                      (append (abnf::tree->string x)
                                              rest))))))
    (implies (and (cst-matchp d "dec-literal")
                  (cst-matchp d2 "dec-literal")
                  (cst-matchp x "[ suffix-no-e ]")
                  (cst-identifier-chars-okp ver x)
                  (nat-listp rest)
                  (implies (not (consp (abnf::tree->string x)))
                           (not (exponent-letter-ahead-p
                                 (mv-nth 1 (lex-*-dec-digit/underscore
                                            rest))))))
             (not (reserrp (mv-nth 0 (lex-float-literal ver input))))))
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           number-period-follower-okp-of-dec-literal-and-more
           start-of-tree->string-when-dec-literal
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-ahead-p-of-cons
           not-exponent-letter-when-option-suffix-no-e
           not-dec-digit/underscore-when-option-suffix-no-e
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep))

(defruledl lex-float-literal-succeeds-of-exponent-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp e "float-exponent")
                (cst-matchp x "[ suffix-no-underscore ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest))
           (not (reserrp
                 (mv-nth 0 (lex-float-literal
                            ver (append
                             (abnf::tree->string d)
                             (append (abnf::tree->string e)
                                     (append (abnf::tree->string x)
                                             rest))))))))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-float-exponent-succeeds-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-code-p-of-first-when-float-exponent
           not-dec-digit/underscore-code-p-when-exponent-letter-code-p
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep))

(defruledl lex-float-literal-succeeds-of-fraction-exponent-and-suffix
  (b* ((input (append (abnf::tree->string d)
                      (append '(#x2e)
                              (append (abnf::tree->string d2)
                                      (append (abnf::tree->string e)
                                              (append (abnf::tree->string x)
                                                      rest)))))))
    (implies (and (cst-matchp d "dec-literal")
                  (cst-matchp d2 "dec-literal")
                  (cst-matchp e "float-exponent")
                  (cst-matchp x "[ suffix-no-underscore ]")
                  (cst-identifier-chars-okp ver x)
                  (nat-listp rest))
             (not (reserrp (mv-nth 0 (lex-float-literal ver input))))))
  :enable (lex-float-literal
           lex-dec-literal-when-tree-match
           lex-float-exponent-succeeds-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           number-period-ahead-p-is-period-and-follower-okp
           number-period-follower-okp-of-dec-literal-and-more
           start-of-tree->string-when-dec-literal
           exponent-letter-ahead-p-of-append-when-consp
           exponent-letter-ahead-p-of-cons
           exponent-letter-code-p-of-first-when-float-exponent
           not-dec-digit/underscore-code-p-when-exponent-letter-code-p
           parse-ichars-when-caseless-chars
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep))

; The theorem for a tree for a float literal.
; The two conditions are stated on the tree:
; the first for the shape that ends with the period;
; the second for the shape with a fraction (a decimal literal
; as the third subtree) and without a suffix.

(local
 (def-lex-succeeds-when-tree-match lex-float-literal "float-literal"
   :sc4 t
   :hyp (and (nat-listp rest)
             (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                      (number-period-follower-okp ver rest))
             (implies (not (consp (cddr (abnf::tree-nonleaf->branches tree))))
                      (reserrp (mv-nth 0 (lex-dec-literal rest))))
             (implies (and (cst-matchp
                            (car (caddr (abnf::tree-nonleaf->branches tree)))
                            "dec-literal")
                           (not (consp
                                 (abnf::tree->string
                                  (car (cadddr (abnf::tree-nonleaf->branches
                                                tree)))))))
                      (not (exponent-letter-ahead-p
                            (mv-nth 1 (lex-*-dec-digit/underscore rest))))))
   :enable (tree->string-when-no-rulename
            tree->string-when-leafterm
            not-tree-match-element-p-of-rulename-when-leafterm
            car-of-last-of-append-when-consp
            lex-float-literal-succeeds-of-dec-literal-and-period
            lex-float-literal-succeeds-of-fraction-and-suffix
            lex-float-literal-succeeds-of-exponent-and-suffix
            lex-float-literal-succeeds-of-fraction-exponent-and-suffix)
   :disable (lex-float-literal
             abnf::tree->string
             acl2::last-of-append)
   :expand ((abnf::tree->string tree)
            (:free (element rules)
             (abnf::tree-match-element-p
              (car (cadr (abnf::tree-nonleaf->branches tree)))
              element rules)))))

; A digit starts a number literal;
; on the string of a tree for a float literal,
; the function for tokens calls the function for float literals.

(defruledl lex-token-succeeds-when-float-literal-and-conditions
  (implies (and (cst-matchp tree "float-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                         (number-period-follower-okp ver rest))
                (implies (not (consp (cddr (abnf::tree-nonleaf->branches
                                            tree))))
                         (reserrp (mv-nth 0 (lex-dec-literal rest))))
                (implies (and (cst-matchp
                               (car (caddr (abnf::tree-nonleaf->branches
                                            tree)))
                               "dec-literal")
                              (not (consp
                                    (abnf::tree->string
                                     (car (cadddr (abnf::tree-nonleaf->branches
                                                   tree)))))))
                         (not (exponent-letter-ahead-p
                               (mv-nth 1 (lex-*-dec-digit/underscore rest))))))
           (not (reserrp (mv-nth 0 (lex-token
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token
           abnf::parse-next
           nfix
           lex-float-literal-succeeds-when-tree-match
           float-literal-ahead-p-when-float-literal
           first-of-tree->string-when-float-literal
           prefixp-of-cons-and-append-when-first-differs
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep
           acl2::not-reserrp-when-natp)
  :use ((:instance lex-float-literal-succeeds-when-tree-match (rest nil))
        (:instance float-literal-ahead-p-when-float-literal (rest nil)))
  :disable (prefix-case-splitters
            acl2::prefixp-of-append-arg2))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Float literals: the candidates.

; The two conditions above follow from maximality.
; The candidate is a float literal with a fraction and no suffix,
; made from a decimal literal, a period, and a decimal literal.
; It is a valid lexeme CST;
; it does not end with a period, so [SC14] does not apply to it.

(local
 (define float-with-fraction ((d abnf::treep) (d2 abnf::treep))
   :returns (tree abnf::treep)
   (abnf::make-tree-nonleaf
    :rulename? (abnf::rulename "float-literal")
    :branches (list (list d)
                    (list (abnf::tree-leafterm (list #x2e)))
                    (list d2)
                    (list (abnf::make-tree-nonleaf :rulename? nil
                                                   :branches nil))))))

(defruledl cst-matchp-of-float-with-fraction
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp d2 "dec-literal"))
           (cst-matchp (float-with-fraction d d2) "float-literal"))
  :enable (float-with-fraction
           cst-matchp
           tree-match-of-make-tree-nonleaf-elem
           tree-match-of-make-tree-nonleaf-option-elem
           tree-match-element-p-when-cst-matchp$
           tree-match-element-p-of-char-val
           tree-match-char-val-p-of-insensitive
           abnf::tree-terminatedp
           abnf::tree-list-terminatedp
           abnf::tree-list-list-terminatedp
           abnf::tree-list-list-match-alternation-p
           abnf::tree-list-list-match-concatenation-p
           abnf::tree-list-match-repetition-p
           abnf::tree-list-match-element-p
           abnf::numrep-match-repeat-range-p))

(defruledl tree->string-of-float-with-fraction
  (equal (abnf::tree->string (float-with-fraction d d2))
         (append (abnf::tree->string d)
                 (cons #x2e (abnf::tree->string d2))))
  :enable (float-with-fraction
           abnf::tree->string
           abnf::tree-list->string
           abnf::tree-list-list->string))

(defruledl cst-identifier-chars-okp-of-float-with-fraction
  (implies (and (cst-identifier-chars-okp ver d)
                (cst-identifier-chars-okp ver d2))
           (cst-identifier-chars-okp ver (float-with-fraction d d2)))
  :enable (float-with-fraction
           cst-identifier-chars-okp
           identifier-char-cst-okp))

(defruledl not-period-car-of-last-when-identifier-continue-codes-p
  (implies (and (identifier-continue-codes-p ver x)
                (consp x))
           (not (equal (car (last x)) #x2e)))
  :induct (len x)
  :enable (identifier-continue-codes-p
           identifier-continue-code-p-when-ascii
           last
           (:induction len)))

(defruledl not-period-car-of-last-of-tree->string-of-float-with-fraction
  (implies (cst-matchp d2 "dec-literal")
           (not (equal (car (last (abnf::tree->string
                                   (float-with-fraction d d2))))
                       #x2e)))
  :enable (tree->string-of-float-with-fraction
           car-of-last-of-append-when-consp
           identifier-continue-codes-p-when-dec-literal
           start-of-tree->string-when-dec-literal
           last)
  :disable acl2::last-of-append
  :use (:instance not-period-car-of-last-when-identifier-continue-codes-p
                  (x (abnf::tree->string d2))))

(defruledl not-slash-car-of-tree->string-of-float-with-fraction
  (implies (cst-matchp d "dec-literal")
           (not (equal (car (abnf::tree->string (float-with-fraction d d2)))
                       #x2f)))
  :enable tree->string-of-float-with-fraction
  :use (:instance start-of-tree->string-when-dec-literal (tree d)))

(defruledl candidate-of-float-with-fraction
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp d2 "dec-literal")
                (cst-identifier-chars-okp ver d)
                (cst-identifier-chars-okp ver d2))
           (and (lexeme-cst-okp ver (lexeme-of-token (float-with-fraction d d2)))
                (lexeme-cst-float-period-okp
                 ver (lexeme-of-token (float-with-fraction d d2)) rest)))
  :enable (cst-matchp-of-float-with-fraction
           cst-identifier-chars-okp-of-float-with-fraction
           not-period-car-of-last-of-tree->string-of-float-with-fraction
           not-slash-car-of-tree->string-of-float-with-fraction)
  :use ((:instance lexeme-cst-okp-of-lexeme-of-token-when-float-literal
                   (tree (float-with-fraction d d2)))))

; After a float literal that ends with its period and is a maximal lexeme,
; no decimal literal follows: with it, the candidate would be longer.

(defruledl lex-dec-literal-fails-after-float-period-when-maximal
  (implies (and (cst-matchp tree "float-literal")
                (cst-identifier-chars-okp ver tree)
                (not (consp (cddr (abnf::tree-nonleaf->branches tree))))
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest))
           (reserrp (mv-nth 0 (lex-dec-literal rest))))
  :enable (tree-matching
           identifier-chars-of-subtrees
           tree->string-when-leafterm
           tree->string-of-lexeme-of-token
           tree->string-of-float-with-fraction
           cst-identifier-chars-okp-of-lexing-functions
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable (abnf::tree->string
            input-decomposition-of-lex-dec-literal
            len-of-lex-dec-literal-<
            cst-matchp-of-lex-dec-literal)
  :use ((:instance rest-when-maximal-and-candidate
                   (tree2 (lexeme-of-token
                           (float-with-fraction
                            (car (car (abnf::tree-nonleaf->branches tree)))
                            (mv-nth 0 (lex-dec-literal rest)))))
                   (rest2 (mv-nth 1 (lex-dec-literal rest))))
        (:instance candidate-of-float-with-fraction
                   (d (car (car (abnf::tree-nonleaf->branches tree))))
                   (d2 (mv-nth 0 (lex-dec-literal rest)))
                   (rest (mv-nth 1 (lex-dec-literal rest))))
        (:instance cst-matchp-of-lex-dec-literal (input rest))
        (:instance input-decomposition-of-lex-dec-literal (input rest))
        (:instance len-of-lex-dec-literal-< (input rest)))
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; After a float literal with a fraction and no suffix
; that is a maximal lexeme, no digit or underscore follows:
; the candidate has the longer fraction.

(defruledl rest-of-dec-items-after-float-fraction-when-maximal
  (implies (and (cst-matchp tree "float-literal")
                (cst-identifier-chars-okp ver tree)
                (cst-matchp (car (caddr (abnf::tree-nonleaf->branches tree)))
                            "dec-literal")
                (not (consp (abnf::tree->string
                             (car (cadddr (abnf::tree-nonleaf->branches
                                           tree))))))
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest))
           (equal (mv-nth 1 (lex-*-dec-digit/underscore rest))
                  rest))
  :enable (tree-matching
           identifier-chars-of-subtrees
           tree->string-when-leafterm
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           tree->string-of-lexeme-of-token
           tree->string-of-float-with-fraction
           cst-identifier-chars-okp-of-lexing-functions
           lex-dec-literal-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable (abnf::tree->string
            input-decomposition-of-lex-dec-literal
            cst-matchp-of-lex-dec-literal)
  :use ((:instance
         rest-when-maximal-and-candidate
         (tree2 (lexeme-of-token
                 (float-with-fraction
                  (car (car (abnf::tree-nonleaf->branches tree)))
                  (mv-nth 0 (lex-dec-literal
                             (append
                              (abnf::tree->string
                               (car (caddr (abnf::tree-nonleaf->branches
                                            tree))))
                              rest))))))
         (rest2 (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance
         candidate-of-float-with-fraction
         (d (car (car (abnf::tree-nonleaf->branches tree))))
         (d2 (mv-nth 0 (lex-dec-literal
                        (append
                         (abnf::tree->string
                          (car (caddr (abnf::tree-nonleaf->branches tree))))
                         rest))))
         (rest (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance
         cst-matchp-of-lex-dec-literal
         (input (append
                 (abnf::tree->string
                  (car (caddr (abnf::tree-nonleaf->branches tree))))
                 rest)))
        (:instance
         input-decomposition-of-lex-dec-literal
         (input (append
                 (abnf::tree->string
                  (car (caddr (abnf::tree-nonleaf->branches tree))))
                 rest)))
        (:instance len-of-lex-*-dec-digit/underscore-<= (input rest)))
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (caddr (abnf::tree-nonleaf->branches tree)))
             element rules))))

; The lexer succeeds on a float literal that is a maximal lexeme,
; satisfies [SC14], and is not followed by an exponent letter [SC7].

(defruledl lex-lexeme-succeeds-when-float-literal
  (implies (and (cst-matchp tree "float-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest)
                (implies (equal (car (last (abnf::tree->string tree))) #x2e)
                         (number-period-follower-okp ver rest))
                (not (prefixp (list #x65) rest))
                (not (prefixp (list #x45) rest)))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-lexeme-succeeds-when-lex-token-succeeds
           first-of-tree->string-when-float-literal
           nat-listp-of-tree->string-when-cst-matchp$
           exponent-letter-ahead-p)
  :use (lex-token-succeeds-when-float-literal-and-conditions
        (:instance lex-token-succeeds-when-float-literal-and-conditions
                   (rest nil))
        lex-dec-literal-fails-after-float-period-when-maximal
        rest-of-dec-items-after-float-fraction-when-maximal)
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Integer literals: the function for integer literals.

; When no character that can continue an identifier starts an input,
; no digit, underscore, exponent letter, or suffix does.

(defruledl consequences-of-not-identifier-continue-ahead-p
  (implies (and (nat-listp rest)
                (not (identifier-continue-ahead-p ver rest)))
           (and (reserrp (mv-nth 0 (lex-dec-digit rest)))
                (equal (mv-nth 1 (lex-*-bin-digit/underscore rest)) rest)
                (equal (mv-nth 1 (lex-*-oct-digit/underscore rest)) rest)
                (equal (mv-nth 1 (lex-*-hex-digit/underscore rest)) rest)
                (not (exponent-letter-ahead-p rest))
                (equal (mv-nth 1 (lex-option-suffix-no-e ver rest)) rest)
                (equal (mv-nth 1 (lex-option-suffix-no-hex-digit ver rest)) rest)))
  :enable (identifier-continue-ahead-p
           lex-identifier-continue
           lex-ascii-letter
           lex-dec-digit
           lex-bin-digit
           lex-oct-digit
           lex-hex-digit
           lex-bin-digit/underscore
           lex-oct-digit/underscore
           lex-hex-digit/underscore
           lex-option-suffix-no-e
           lex-suffix-no-e
           lex-ascii-letter-no-e
           lex-option-suffix-no-hex-digit
           lex-suffix-no-hex-digit
           lex-ascii-letter-no-hex-digit
           lex-non-ascii-identifier-start
           lex-non-ascii-identifier-continue
           exponent-letter-ahead-p
           abnf::parse-next
           parse-ichars-when-caseless-chars
           abnf::not-reserrp-when-treep
           prefixp
           nfix)
  :expand ((lex-*-bin-digit/underscore rest)
           (lex-*-oct-digit/underscore rest)
           (lex-*-hex-digit/underscore rest)))

; What the function for an optional suffix leaves
; starts with a character that can continue an identifier
; only if the function leaves its whole input.

(defruledl lex-option-suffix-no-e-when-leaves-identifier-continue
  (implies (identifier-continue-ahead-p
            ver (mv-nth 1 (lex-option-suffix-no-e ver input)))
           (equal (mv-nth 1 (lex-option-suffix-no-e ver input))
                  (nat-list-fix input)))
  :enable (lex-option-suffix-no-e
           lex-suffix-no-e
           identifier-continue-ahead-p
           lex-identifier-continue-fails-after-repetition))

(defruledl lex-option-suffix-no-hex-digit-when-leaves-identifier-continue
  (implies (identifier-continue-ahead-p
            ver (mv-nth 1 (lex-option-suffix-no-hex-digit ver input)))
           (equal (mv-nth 1 (lex-option-suffix-no-hex-digit ver input))
                  (nat-list-fix input)))
  :enable (lex-option-suffix-no-hex-digit
           lex-suffix-no-hex-digit
           identifier-continue-ahead-p
           lex-identifier-continue-fails-after-repetition))

; Small facts about the first characters of suffixes.

(defruledl not-number-period-ahead-p-when-first-is-identifier-continue
  (implies (and (nat-listp x)
                (consp x)
                (identifier-continue-code-p ver (car x)))
           (not (number-period-ahead-p ver x)))
  :enable (number-period-ahead-p
           identifier-continue-code-p-when-ascii
           prefixp))

(defruledl lex-dec-digit-when-not-dec-digit/underscore-code-p
  (implies (and (consp x)
                (natp (car x))
                (not (dec-digit/underscore-code-p (car x))))
           (reserrp (mv-nth 0 (lex-dec-digit x))))
  :enable (dec-digit/underscore-code-p
           lex-dec-digit-when-not-dec-digit))

(defruledl lex-dec-digit-when-not-hex-digit/underscore-code-p
  (implies (and (consp x)
                (natp (car x))
                (not (hex-digit/underscore-code-p (car x))))
           (reserrp (mv-nth 0 (lex-dec-digit x))))
  :enable (hex-digit/underscore-code-p
           lex-dec-digit-when-not-dec-digit))

(defruledl not-exponent-letter-code-p-when-not-hex-digit/underscore-code-p
  (implies (not (hex-digit/underscore-code-p c))
           (not (exponent-letter-code-p c)))
  :enable (hex-digit/underscore-code-p
           exponent-letter-code-p))

(defruledl identifier-continue-code-p-of-car-when-identifier-continue-codes-p
  (implies (and (identifier-continue-codes-p ver x)
                (consp x))
           (identifier-continue-code-p ver (car x)))
  :enable identifier-continue-codes-p)

(defruledl not-equal-of-append-when-consp
  (implies (and (consp x)
                (<= (len y) (len z)))
           (not (equal y (append x z))))
  :use (:instance acl2::len-of-append (x x) (y z))
  :enable len
  :disable (acl2::len-of-append
            acl2::len-of-cdr))

(progn
  (def-identifier-continue-codes-when-tree-match "ascii-letter-no-hex-digit")
  (def-identifier-continue-codes-when-tree-match "suffix-no-hex-digit"
    :sc4 t
    :enable (identifier-continue-codes-p-when-ascii-letter-no-hex-digit
             identifier-continue-codes-p-when-non-ascii-identifier-start
             identifier-continue-codes-p-when-identifier-continue-list))
  (def-identifier-continue-codes-when-tree-match "[ suffix-no-hex-digit ]"
    :name identifier-continue-codes-p-when-option-suffix-no-hex-digit
    :sc4 t
    :enable (inline-groups
             identifier-continue-codes-p-when-suffix-no-hex-digit)))

; A literal with a radix prefix, and an optional suffix:
; a theorem about the strings of the two trees.
; With a suffix, the function succeeds.
; Without, it succeeds if the remaining input does not start with
; a character that can continue an identifier,
; nor with a period that would belong to the literal [SC7].

(local
 (defmacro def-lex-integer-literal-succeeds-of-radix-literal-and-suffix
     (radix suffix pred &key enable)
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
                                  " ]")))
     `(defruledl ,(acl2::packn-pos
                   (list 'lex-integer-literal-succeeds-of- radix
                         '-literal-and-suffix)
                   pos)
        (b* ((call (lex-integer-literal
                    ver (append (abnf::tree->string h)
                            (append (abnf::tree->string x) rest)))))
          (implies (and (cst-matchp h ,rule)
                        (cst-matchp x ,option-rule)
                        (cst-identifier-chars-okp ver x)
                        (nat-listp rest)
                        (implies (not (consp (abnf::tree->string x)))
                                 (and (not (identifier-continue-ahead-p ver rest))
                                      (not (number-period-ahead-p ver rest)))))
                   (not (reserrp (mv-nth 0 call)))))
        :cases ((consp (abnf::tree->string x)))
        :enable
        (lex-integer-literal
         ,(acl2::packn-pos
           (list 'start-of-tree->string-when- radix '-literal) pos)
         ,(acl2::packn-pos (list lit-fn '-succeeds-when-tree-match) pos)
         ,(acl2::packn-pos (list lit-fn '-when-tree-match) pos)
         ,(acl2::packn-pos (list option-fn '-when-tree-match) pos)
         ,(acl2::packn-pos (list 'not- pred '-when-option- suffix) pos)
         ,(acl2::packn-pos (list items-fn '-when-not-item) pos)
         ,(acl2::packn-pos (list 'lex-dec-digit-when-not- pred '-code-p) pos)
         ,(acl2::packn-pos
           (list 'identifier-continue-codes-p-when-option- suffix) pos)
         exponent-letter-ahead-p-of-append-when-consp
         identifier-continue-code-p-of-car-when-identifier-continue-codes-p
         not-number-period-ahead-p-when-first-is-identifier-continue
         consequences-of-not-identifier-continue-ahead-p
         nat-listp-of-tree->string-when-cst-matchp$
         abnf::not-reserrp-when-treep
         ,@enable)
        :disable (acl2::prefixp-of-append-arg2)
        :use ((:instance
               ,(acl2::packn-pos
                 (list option-fn '-when-leaves-identifier-continue) pos)
               (input (append (abnf::tree->string x) rest)))
              (:instance
               ,(acl2::packn-pos (list option-fn '-when-tree-match) pos)
               (tree x))
              (:instance
               not-equal-of-append-when-consp
               (x (abnf::tree->string x))
               (z rest)
               (y (mv-nth 1 (,option-fn ver
                                        (append (abnf::tree->string x)
                                                rest))))))))))

(local
 (progn
   (def-lex-integer-literal-succeeds-of-radix-literal-and-suffix
     bin suffix-no-e dec-digit/underscore
     :enable (not-exponent-letter-when-option-suffix-no-e))
   (def-lex-integer-literal-succeeds-of-radix-literal-and-suffix
     oct suffix-no-e dec-digit/underscore
     :enable (not-exponent-letter-when-option-suffix-no-e))
   (def-lex-integer-literal-succeeds-of-radix-literal-and-suffix
     hex suffix-no-hex-digit hex-digit/underscore
     :enable (not-exponent-letter-code-p-when-not-hex-digit/underscore-code-p))))

; A decimal literal, and an optional suffix.
; The string must not start with a radix prefix [SC7]:
; the function would lex a literal in that radix, or fail.
; With a suffix, the function then succeeds.
; Without, it succeeds if the remaining input does not start with
; a digit or underscore, a suffix, or an exponent letter.

(defrulel lex-option-suffix-no-e-when-radix-letter
  (implies (and (nat-listp rest)
                (consp rest)
                (member-equal (car rest) '(#x62 #x6f #x78)))
           (< (len (mv-nth 1 (lex-option-suffix-no-e ver rest)))
              (len rest)))
  :rule-classes nil
  :enable (lex-option-suffix-no-e
           lex-suffix-no-e
           lex-ascii-letter-no-e
           abnf::parse-next
           abnf::not-reserrp-when-treep
           nfix)
  :use ((:instance len-of-lex-*-identifier-continue-<= (input (cdr rest))))
  :disable len-of-lex-*-identifier-continue-<=)

(defruledl not-exponent-letter-ahead-p-when-first-is-not-exponent-letter
  (implies (and (nat-listp x)
                (not (exponent-letter-code-p (car x))))
           (not (exponent-letter-ahead-p x)))
  :enable (exponent-letter-ahead-p
           exponent-letter-code-p
           prefixp))

(defruledl lex-integer-literal-succeeds-of-dec-literal-and-suffix
  (b* ((call (lex-integer-literal
              ver (append (abnf::tree->string d)
                      (append (abnf::tree->string x) rest)))))
    (implies (and (cst-matchp d "dec-literal")
                  (cst-matchp x "[ suffix-no-e ]")
                  (cst-identifier-chars-okp ver x)
                  (nat-listp rest)
                  (not (radix-prefix-p (append (abnf::tree->string d)
                                               (abnf::tree->string x))))
                  (implies (not (consp (abnf::tree->string x)))
                           (and (equal (mv-nth 1 (lex-*-dec-digit/underscore
                                                  rest))
                                       rest)
                                (equal (mv-nth 1 (lex-option-suffix-no-e ver rest))
                                       rest)
                                (not (exponent-letter-ahead-p rest)))))
             (not (reserrp (mv-nth 0 call)))))
  :cases ((consp (abnf::tree->string x)))
  :enable (lex-integer-literal
           radix-prefix-p
           lex-dec-literal-when-tree-match
           lex-option-suffix-no-e-when-tree-match
           not-dec-digit/underscore-when-option-suffix-no-e
           not-exponent-letter-when-option-suffix-no-e
           lex-*-dec-digit/underscore-when-not-item
           exponent-letter-ahead-p-of-append-when-consp
           not-exponent-letter-ahead-p-when-first-is-not-exponent-letter
           start-of-tree->string-when-dec-literal
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep)
  :use (lex-option-suffix-no-e-when-radix-letter
        (:instance lex-dec-literal-when-tree-match (tree d) (rest nil))
        (:instance lex-dec-literal-when-tree-match
                   (tree d)
                   (rest (abnf::tree->string x)))
        (:instance start-of-tree->string-when-dec-literal (tree d)))
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

; The theorem for a tree for an integer literal.
; The conditions are stated on the tree:
; whether its digits are a decimal literal
; (the first subtree is then a group that holds one),
; and whether it has a suffix.

(defruledl not-dec-literal-when-bin-literal
  (implies (cst-matchp tree "bin-literal")
           (not (cst-matchp tree "dec-literal")))
  :enable cst-matchp$
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))))

(defruledl not-dec-literal-when-oct-literal
  (implies (cst-matchp tree "oct-literal")
           (not (cst-matchp tree "dec-literal")))
  :enable cst-matchp$
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))))

(local
 (defmacro integer-literal-dec-shape-p (tree)
   `(cst-matchp (car (car (abnf::tree-nonleaf->branches
                           (car (car (abnf::tree-nonleaf->branches ,tree))))))
                "dec-literal")))

(local
 (defmacro integer-literal-suffix-string (tree)
   `(abnf::tree->string (car (cadr (abnf::tree-nonleaf->branches ,tree))))))

(local
 (def-lex-succeeds-when-tree-match lex-integer-literal "integer-literal"
   :sc4 t
   :hyp (and (nat-listp rest)
             (implies
              (integer-literal-dec-shape-p tree)
              (and (not (radix-prefix-p (abnf::tree->string tree)))
                   (implies
                    (not (consp (integer-literal-suffix-string tree)))
                    (and (equal (mv-nth 1 (lex-*-dec-digit/underscore rest))
                                rest)
                         (equal (mv-nth 1 (lex-option-suffix-no-e ver rest))
                                rest)
                         (not (exponent-letter-ahead-p rest))))))
             (implies (and (not (integer-literal-dec-shape-p tree))
                           (not (consp (integer-literal-suffix-string tree))))
                      (and (not (identifier-continue-ahead-p ver rest))
                           (not (number-period-ahead-p ver rest)))))
   :enable (tree-match-element-p-of-group
            tree->string-when-no-rulename
            not-tree-match-element-p-of-rulename-when-leafterm
            lex-integer-literal-succeeds-of-dec-literal-and-suffix
            lex-integer-literal-succeeds-of-bin-literal-and-suffix
            lex-integer-literal-succeeds-of-oct-literal-and-suffix
            lex-integer-literal-succeeds-of-hex-literal-and-suffix)
   :disable (lex-integer-literal abnf::tree->string)
   :use ((:instance not-dec-literal-first-subtree-when-hex-literal
                    (tree (car (car (abnf::tree-nonleaf->branches tree)))))
         (:instance
          not-dec-literal-when-bin-literal
          (tree (car (car (abnf::tree-nonleaf->branches
                           (car (car (abnf::tree-nonleaf->branches tree))))))))
         (:instance
          not-dec-literal-when-oct-literal
          (tree (car (car (abnf::tree-nonleaf->branches
                           (car (car (abnf::tree-nonleaf->branches
                                      tree)))))))))
   :expand ((abnf::tree->string tree))))

; On the string of a tree for an integer literal,
; the function for tokens calls the function for integer literals
; if no float literal is ahead:
; that is so for a literal with a radix prefix or with a suffix;
; for a decimal literal without a suffix,
; it is so if no digit or underscore, exponent letter,
; or period that would belong to the literal follows.

(defruledl not-float-literal-ahead-p-of-dec-literal-and-suffix
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp x "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver x)
                (nat-listp rest)
                (implies (not (consp (abnf::tree->string x)))
                         (and (equal (mv-nth 1 (lex-*-dec-digit/underscore
                                                rest))
                                     rest)
                              (not (exponent-letter-ahead-p rest))
                              (not (number-period-ahead-p ver rest)))))
           (not (float-literal-ahead-p
                 ver (append (abnf::tree->string d)
                         (append (abnf::tree->string x) rest)))))
  :cases ((consp (abnf::tree->string x)))
  :enable (float-literal-ahead-p
           lex-dec-literal-when-tree-match
           lex-*-dec-digit/underscore-when-not-item
           not-dec-digit/underscore-when-option-suffix-no-e
           not-exponent-letter-when-option-suffix-no-e
           exponent-letter-ahead-p-of-append-when-consp
           not-exponent-letter-ahead-p-when-first-is-not-exponent-letter
           identifier-continue-codes-p-when-option-suffix-no-e
           identifier-continue-code-p-of-car-when-identifier-continue-codes-p
           not-number-period-ahead-p-when-first-is-identifier-continue
           nat-listp-of-tree->string-when-cst-matchp$)
  :use ((:instance lex-dec-literal-when-tree-match (tree d) (rest nil))
        (:instance lex-dec-literal-when-tree-match
                   (tree d)
                   (rest (abnf::tree->string x)))))

(defruledl not-float-literal-ahead-p-when-integer-literal
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (implies (and (integer-literal-dec-shape-p tree)
                              (not (consp (integer-literal-suffix-string
                                           tree))))
                         (and (equal (mv-nth 1 (lex-*-dec-digit/underscore
                                                rest))
                                     rest)
                              (not (exponent-letter-ahead-p rest))
                              (not (number-period-ahead-p ver rest)))))
           (not (float-literal-ahead-p
                 ver (append (abnf::tree->string tree) rest))))
  :enable (tree-matching
           identifier-chars-of-subtrees
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           not-float-literal-ahead-p-of-bin-literal
           not-float-literal-ahead-p-of-oct-literal
           not-float-literal-ahead-p-of-hex-literal
           not-float-literal-ahead-p-of-dec-literal-and-suffix)
  :disable (abnf::tree->string
            acl2::append-of-cons
            acl2::append-of-cons-arg1)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl lex-token-succeeds-when-integer-literal-and-conditions
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (implies
                 (integer-literal-dec-shape-p tree)
                 (and (not (radix-prefix-p (abnf::tree->string tree)))
                      (implies
                       (not (consp (integer-literal-suffix-string tree)))
                       (and (equal (mv-nth 1 (lex-*-dec-digit/underscore rest))
                                   rest)
                            (equal (mv-nth 1 (lex-option-suffix-no-e ver rest))
                                   rest)
                            (not (exponent-letter-ahead-p rest))
                            (not (number-period-ahead-p ver rest))))))
                (implies (and (not (integer-literal-dec-shape-p tree))
                              (not (consp (integer-literal-suffix-string
                                           tree))))
                         (and (not (identifier-continue-ahead-p ver rest))
                              (not (number-period-ahead-p ver rest)))))
           (not (reserrp (mv-nth 0 (lex-token
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-token
           abnf::parse-next
           nfix
           lex-integer-literal-succeeds-when-tree-match
           not-float-literal-ahead-p-when-integer-literal
           first-of-tree->string-when-integer-literal
           prefixp-of-cons-and-append-when-first-differs
           nat-listp-of-tree->string-when-cst-matchp$
           abnf::not-reserrp-when-treep
           acl2::not-reserrp-when-natp)
  :use ((:instance lex-integer-literal-succeeds-when-tree-match (rest nil))
        (:instance not-float-literal-ahead-p-when-integer-literal (rest nil)))
  :disable (prefix-case-splitters
            acl2::prefixp-of-append-arg2))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Integer literals: the candidates.

; An integer literal made of a decimal literal and an optional suffix,
; and a float literal made of a decimal literal and a period.
; Each is a valid lexeme CST;
; for the second, [SC14] is a condition on the input after it.

(local
 (define integer-of-dec ((d abnf::treep) (s abnf::treep))
   :returns (tree abnf::treep)
   (abnf::make-tree-nonleaf
    :rulename? (abnf::rulename "integer-literal")
    :branches (list (list (abnf::make-tree-nonleaf
                           :rulename? nil
                           :branches (list (list d))))
                    (list s)))))

(defruledl cst-matchp-of-integer-of-dec
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp s "[ suffix-no-e ]"))
           (cst-matchp (integer-of-dec d s) "integer-literal"))
  :enable (integer-of-dec
           cst-matchp
           tree-match-of-make-tree-nonleaf-elem
           tree-match-element-p-when-cst-matchp$
           tree-match-element-p-of-group
           abnf::tree-list-terminatedp
           abnf::tree-list-list-terminatedp
           abnf::tree-list-list-match-alternation-p
           abnf::tree-list-list-match-concatenation-p
           abnf::tree-list-match-repetition-p
           abnf::tree-list-match-element-p
           abnf::numrep-match-repeat-range-p)
  :expand ((:free (r b) (abnf::tree-terminatedp (abnf::tree-nonleaf r b)))))

(defruledl tree->string-of-integer-of-dec
  (equal (abnf::tree->string (integer-of-dec d s))
         (append (abnf::tree->string d) (abnf::tree->string s)))
  :enable (integer-of-dec
           abnf::tree-list->string
           abnf::tree-list-list->string)
  :expand ((:free (r b) (abnf::tree->string (abnf::tree-nonleaf r b)))))

(defruledl cst-identifier-chars-okp-of-integer-of-dec
  (implies (and (cst-identifier-chars-okp ver d)
                (cst-identifier-chars-okp ver s))
           (cst-identifier-chars-okp ver (integer-of-dec d s)))
  :enable (integer-of-dec
           identifier-char-cst-okp))

(defruledl not-slash-car-of-tree->string-of-integer-of-dec
  (implies (cst-matchp d "dec-literal")
           (not (equal (car (abnf::tree->string (integer-of-dec d s))) #x2f)))
  :enable tree->string-of-integer-of-dec
  :use (:instance start-of-tree->string-when-dec-literal (tree d)))

(defruledl candidate-of-integer-of-dec
  (implies (and (cst-matchp d "dec-literal")
                (cst-matchp s "[ suffix-no-e ]")
                (cst-identifier-chars-okp ver d)
                (cst-identifier-chars-okp ver s))
           (and (lexeme-cst-okp ver (lexeme-of-token (integer-of-dec d s)))
                (lexeme-cst-float-period-okp
                 ver (lexeme-of-token (integer-of-dec d s)) rest)))
  :enable (cst-matchp-of-integer-of-dec
           cst-identifier-chars-okp-of-integer-of-dec
           not-slash-car-of-tree->string-of-integer-of-dec)
  :use ((:instance lexeme-cst-okp-of-lexeme-of-token-when-integer-literal
                   (tree (integer-of-dec d s)))))

(local
 (define float-with-period ((d abnf::treep))
   :returns (tree abnf::treep)
   (abnf::make-tree-nonleaf
    :rulename? (abnf::rulename "float-literal")
    :branches (list (list d)
                    (list (abnf::tree-leafterm (list #x2e)))))))

(defruledl cst-matchp-of-float-with-period
  (implies (cst-matchp d "dec-literal")
           (cst-matchp (float-with-period d) "float-literal"))
  :enable (float-with-period
           cst-matchp
           tree-match-of-make-tree-nonleaf-elem
           tree-match-element-p-when-cst-matchp$
           tree-match-element-p-of-char-val
           tree-match-char-val-p-of-insensitive
           abnf::tree-terminatedp
           abnf::tree-list-terminatedp
           abnf::tree-list-list-terminatedp
           abnf::tree-list-list-match-alternation-p
           abnf::tree-list-list-match-concatenation-p
           abnf::tree-list-match-repetition-p
           abnf::tree-list-match-element-p
           abnf::numrep-match-repeat-range-p))

(defruledl tree->string-of-float-with-period
  (equal (abnf::tree->string (float-with-period d))
         (append (abnf::tree->string d) (list #x2e)))
  :enable (float-with-period
           abnf::tree->string
           abnf::tree-list->string
           abnf::tree-list-list->string))

(defruledl cst-identifier-chars-okp-of-float-with-period
  (implies (cst-identifier-chars-okp ver d)
           (cst-identifier-chars-okp ver (float-with-period d)))
  :enable (float-with-period
           cst-identifier-chars-okp
           identifier-char-cst-okp))

(defruledl not-slash-car-of-tree->string-of-float-with-period
  (implies (cst-matchp d "dec-literal")
           (not (equal (car (abnf::tree->string (float-with-period d))) #x2f)))
  :enable tree->string-of-float-with-period
  :use (:instance start-of-tree->string-when-dec-literal (tree d)))

(defruledl candidate-of-float-with-period
  (implies (and (cst-matchp d "dec-literal")
                (cst-identifier-chars-okp ver d)
                (number-period-follower-okp ver rest))
           (and (lexeme-cst-okp ver (lexeme-of-token (float-with-period d)))
                (lexeme-cst-float-period-okp
                 ver (lexeme-of-token (float-with-period d)) rest)))
  :enable (cst-matchp-of-float-with-period
           cst-identifier-chars-okp-of-float-with-period
           not-slash-car-of-tree->string-of-float-with-period)
  :use ((:instance lexeme-cst-okp-of-lexeme-of-token-when-float-literal
                   (tree (float-with-period d)))))

; After a decimal literal without a suffix that is a maximal lexeme,
; there is no digit or underscore (the candidate has the longer digits),
; and no suffix (the candidate has the suffix).
; The candidate with the longer digits has the empty suffix,
; which the function for the suffix gives on no input;
; the version of Unicode is a variable here,
; so the function is opened on that input, not evaluated,
; and so is the condition [SC4] on the empty suffix.

(defruledl dec-integer-followers-when-maximal
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp ver tree)
                (integer-literal-dec-shape-p tree)
                (not (consp (integer-literal-suffix-string tree)))
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest))
           (and (equal (mv-nth 1 (lex-*-dec-digit/underscore rest)) rest)
                (equal (mv-nth 1 (lex-option-suffix-no-e ver rest)) rest)))
  :enable (tree-matching
           cst-identifier-chars-okp
           identifier-chars-of-subtrees
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           tree->string-of-lexeme-of-token
           tree->string-of-integer-of-dec
           cst-identifier-chars-okp-of-lexing-functions
           lex-dec-literal-when-tree-match
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable (abnf::tree->string
            input-decomposition-of-lex-dec-literal
            input-decomposition-of-lex-option-suffix-no-e
            cst-matchp-of-lex-dec-literal
            cst-matchp-of-lex-option-suffix-no-e)
  :use ((:instance not-dec-literal-first-subtree-when-hex-literal
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        ;; longer digits
        (:instance
         rest-when-maximal-and-candidate
         (tree2 (lexeme-of-token
                 (integer-of-dec
                  (mv-nth 0 (lex-dec-literal
                             (append
                              (abnf::tree->string
                               (car (car (abnf::tree-nonleaf->branches
                                          (car (car (abnf::tree-nonleaf->branches
                                                     tree)))))))
                              rest)))
                  (mv-nth 0 (lex-option-suffix-no-e ver nil)))))
         (rest2 (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance
         candidate-of-integer-of-dec
         (d (mv-nth 0 (lex-dec-literal
                       (append
                        (abnf::tree->string
                         (car (car (abnf::tree-nonleaf->branches
                                    (car (car (abnf::tree-nonleaf->branches
                                               tree)))))))
                        rest))))
         (s (mv-nth 0 (lex-option-suffix-no-e ver nil)))
         (rest (mv-nth 1 (lex-*-dec-digit/underscore rest))))
        (:instance
         cst-matchp-of-lex-dec-literal
         (input (append
                 (abnf::tree->string
                  (car (car (abnf::tree-nonleaf->branches
                             (car (car (abnf::tree-nonleaf->branches
                                        tree)))))))
                 rest)))
        (:instance
         input-decomposition-of-lex-dec-literal
         (input (append
                 (abnf::tree->string
                  (car (car (abnf::tree-nonleaf->branches
                             (car (car (abnf::tree-nonleaf->branches
                                        tree)))))))
                 rest)))
        (:instance cst-matchp-of-lex-option-suffix-no-e (input nil))
        (:instance len-of-lex-*-dec-digit/underscore-<= (input rest))
        ;; a suffix
        (:instance
         rest-when-maximal-and-candidate
         (tree2 (lexeme-of-token
                 (integer-of-dec
                  (car (car (abnf::tree-nonleaf->branches
                             (car (car (abnf::tree-nonleaf->branches tree))))))
                  (mv-nth 0 (lex-option-suffix-no-e ver rest)))))
         (rest2 (mv-nth 1 (lex-option-suffix-no-e ver rest))))
        (:instance
         candidate-of-integer-of-dec
         (d (car (car (abnf::tree-nonleaf->branches
                       (car (car (abnf::tree-nonleaf->branches tree)))))))
         (s (mv-nth 0 (lex-option-suffix-no-e ver rest)))
         (rest (mv-nth 1 (lex-option-suffix-no-e ver rest))))
        (:instance cst-matchp-of-lex-option-suffix-no-e (input rest))
        (:instance input-decomposition-of-lex-option-suffix-no-e (input rest))
        (:instance len-of-lex-option-suffix-no-e-<= (input rest)))
  :expand ((abnf::tree->string tree)
           (lex-option-suffix-no-e ver nil)
           (lex-suffix-no-e ver nil)
           (lex-non-ascii-identifier-start ver nil)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; And there is no period that would belong to the literal:
; the candidate is the float literal with that period.

(defruledl cdr-is-not-self
  (implies (consp x)
           (not (equal (cdr x) x)))
  :use (:instance (:theorem (implies (consp x)
                                     (< (len (cdr x)) (len x)))))
  :enable len
  :disable acl2::len-of-cdr)

(defruledl no-period-after-dec-integer-when-maximal
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp ver tree)
                (integer-literal-dec-shape-p tree)
                (not (consp (integer-literal-suffix-string tree)))
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest))
           (not (number-period-ahead-p ver rest)))
  :enable (tree-matching
           identifier-chars-of-subtrees
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           tree->string-of-lexeme-of-token
           tree->string-of-float-with-period
           number-period-ahead-p-is-period-and-follower-okp
           prefixp-of-singleton
           cdr-is-not-self
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable (abnf::tree->string)
  :use ((:instance not-dec-literal-first-subtree-when-hex-literal
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance
         rest-when-maximal-and-candidate
         (tree2 (lexeme-of-token
                 (float-with-period
                  (car (car (abnf::tree-nonleaf->branches
                             (car (car (abnf::tree-nonleaf->branches
                                        tree)))))))))
         (rest2 (cdr rest)))
        (:instance
         candidate-of-float-with-period
         (d (car (car (abnf::tree-nonleaf->branches
                       (car (car (abnf::tree-nonleaf->branches tree)))))))
         (rest (cdr rest))))
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; After a literal with a radix prefix and no suffix
; that is a maximal lexeme,
; no character that can continue an identifier follows.
; The string of the literal is "0", a letter,
; and characters that can continue an identifier;
; so is the text that goes on over the character that follows.
; That text is the decimal literal 0 with a suffix
; (which [SC7] rejects as a lexeme, but it is a valid lexeme CST):
; the candidate.

(defruled identifier-continue-codes-p-of-cons-of-code
  (equal (identifier-continue-codes-p ver (cons a x))
         (and (identifier-continue-code-p ver a)
              (identifier-continue-codes-p ver x)))
  :enable identifier-continue-codes-p)

(def-identifier-continue-codes-when-tree-match "\"_\""
  :name identifier-continue-codes-p-when-underscore)

(defruled identifier-continue-codes-p-when-underscore-list
  (implies (cst-list-elem-matchp trees "\"_\"")
           (identifier-continue-codes-p ver (abnf::tree-list->string trees)))
  :induct (len trees)
  :enable (tree-matching
           identifier-continue-codes-p-of-append
           identifier-continue-codes-p-of-nil
           identifier-continue-codes-p-when-underscore
           (:induction len))
  :disable tree-matching-openers)

(defmacro def-identifier-continue-codes-when-radix-literal (radix
                                                            &key digit-enable)
  (b* ((r (acl2::string-downcase (symbol-name radix)))
       (digit-rule (concatenate 'string r "-digit"))
       (item-rule (concatenate 'string "( " r "-digit / \"_\" )"))
       (lit-rule (concatenate 'string r "-literal"))
       (pos 'lex-whitespace-char)
       (digit-thm (acl2::packn-pos
                   (list 'identifier-continue-codes-p-when- radix '-digit)
                   pos))
       (item-thm (acl2::packn-pos
                  (list 'identifier-continue-codes-p-when- radix '-item)
                  pos))
       (list-thm (acl2::packn-pos
                  (list 'identifier-continue-codes-p-when- radix '-item-list)
                  pos)))
    `(progn
       (def-identifier-continue-codes-when-tree-match ,digit-rule
         :enable ,digit-enable)
       (def-identifier-continue-codes-when-tree-match ,item-rule
         :name ,item-thm
         :enable (inline-groups ,digit-thm))
       (defruled ,list-thm
         (implies (cst-list-elem-matchp trees ,item-rule)
                  (identifier-continue-codes-p
                   ver (abnf::tree-list->string trees)))
         :induct (len trees)
         :enable (tree-matching
                  identifier-continue-codes-p-of-append
                  identifier-continue-codes-p-of-nil
                  ,item-thm
                  (:induction len))
         :disable tree-matching-openers)
       (def-identifier-continue-codes-when-tree-match ,lit-rule
         :enable (,digit-thm
                  ,list-thm
                  identifier-continue-codes-p-when-underscore-list
                  identifier-continue-codes-p-of-cons-of-code)))))

(progn
  (def-identifier-continue-codes-when-radix-literal bin)
  (def-identifier-continue-codes-when-radix-literal oct)
  (def-identifier-continue-codes-when-radix-literal hex
    :digit-enable (identifier-continue-codes-p-when-dec-digit)))

(defruledl cons-of-car-and-append-of-cdr
  (implies (consp s)
           (equal (cons (car s) (append (cdr s) rest))
                  (append s rest)))
  :enable append)

(defruledl no-identifier-continue-after-radix-string-when-maximal
  (implies (and (nat-listp s)
                (nat-listp rest)
                (consp s)
                (equal (car s) #x30)
                (consp (cdr s))
                (member-equal (cadr s) '(#x62 #x6f #x78))
                (identifier-continue-codes-p ver s)
                (lexeme-cst-maximal-p ver tree0 rest)
                (equal (abnf::tree->string tree0) s))
           (not (identifier-continue-ahead-p ver rest)))
  :enable (tree->string-of-lexeme-of-token
           tree->string-of-integer-of-dec
           cst-identifier-chars-okp-of-lexing-functions
           identifier-continue-codes-p)
  :disable (input-decomposition-of-lex-option-suffix-no-e
            cst-matchp-of-lex-option-suffix-no-e)
  :use (cons-of-car-and-append-of-cdr
        (:instance
         rest-when-maximal-and-candidate
         (tree tree0)
         (tree2 (lexeme-of-token
                 (integer-of-dec
                  (mv-nth 0 (lex-dec-literal (list #x30)))
                  (mv-nth 0 (lex-option-suffix-no-e ver (append (cdr s) rest))))))
         (rest2 (mv-nth 1 (lex-option-suffix-no-e ver (append (cdr s) rest)))))
        (:instance
         candidate-of-integer-of-dec
         (d (mv-nth 0 (lex-dec-literal (list #x30))))
         (s (mv-nth 0 (lex-option-suffix-no-e ver (append (cdr s) rest))))
         (rest (mv-nth 1 (lex-option-suffix-no-e ver (append (cdr s) rest)))))
        (:instance cst-matchp-of-lex-option-suffix-no-e
                   (input (append (cdr s) rest)))
        (:instance input-decomposition-of-lex-option-suffix-no-e
                   (input (append (cdr s) rest)))
        (:instance
         identifier-continue-code-p-of-car-when-overlap
         (x (cdr s))
         (s (abnf::tree->string
             (mv-nth 0 (lex-option-suffix-no-e ver (append (cdr s) rest)))))
         (out (mv-nth 1 (lex-option-suffix-no-e ver (append (cdr s) rest)))))
        (:instance
         identifier-continue-ahead-p-when-identifier-continue-code-p
         (input (mv-nth 1 (lex-option-suffix-no-e ver (append (cdr s) rest)))))
        (:instance lex-option-suffix-no-e-when-leaves-identifier-continue
                   (input (append (cdr s) rest)))
        (:instance lex-option-suffix-no-e-when-radix-letter
                   (rest (append (cdr s) rest)))))

(defrulel radix-integer-string-facts
  (implies (and (cst-matchp tree "integer-literal")
                (not (integer-literal-dec-shape-p tree))
                (not (consp (integer-literal-suffix-string tree))))
           (b* ((s (abnf::tree->string tree)))
             (and (consp s)
                  (equal (car s) #x30)
                  (consp (cdr s))
                  (member-equal (cadr s) '(#x62 #x6f #x78))
                  (identifier-continue-codes-p ver s))))
  :rule-classes nil
  :enable (tree-matching
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           start-of-tree->string-when-bin-literal
           start-of-tree->string-when-oct-literal
           start-of-tree->string-when-hex-literal
           identifier-continue-codes-p-when-bin-literal
           identifier-continue-codes-p-when-oct-literal
           identifier-continue-codes-p-when-hex-literal
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl no-identifier-continue-after-radix-integer-when-maximal
  (implies (and (cst-matchp tree "integer-literal")
                (not (integer-literal-dec-shape-p tree))
                (not (consp (integer-literal-suffix-string tree)))
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest))
           (not (identifier-continue-ahead-p ver rest)))
  :enable nat-listp-of-tree->string-when-cst-matchp$
  :use (radix-integer-string-facts
        (:instance no-identifier-continue-after-radix-string-when-maximal
                   (s (abnf::tree->string tree))
                   (tree0 tree))))

; The lexer succeeds on an integer literal that is a maximal lexeme
; and satisfies the three parts of [SC7]:
; a decimal literal, with its suffix, does not start with a radix prefix;
; a literal with a radix prefix and no suffix is not followed by
; a period that would belong to it;
; and no exponent letter follows.

(defruledl lex-lexeme-succeeds-when-integer-literal
  (implies (and (cst-matchp tree "integer-literal")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest)
                (implies (integer-literal-dec-shape-p tree)
                         (not (radix-prefix-p (abnf::tree->string tree))))
                (implies (and (not (integer-literal-dec-shape-p tree))
                              (not (consp (integer-literal-suffix-string
                                           tree))))
                         (not (number-period-ahead-p ver rest)))
                (not (prefixp (list #x65) rest))
                (not (prefixp (list #x45) rest)))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lex-lexeme-succeeds-when-lex-token-succeeds
           first-of-tree->string-when-integer-literal
           nat-listp-of-tree->string-when-cst-matchp$
           exponent-letter-ahead-p)
  :use (lex-token-succeeds-when-integer-literal-and-conditions
        (:instance lex-token-succeeds-when-integer-literal-and-conditions
                   (rest nil))
        dec-integer-followers-when-maximal
        no-period-after-dec-integer-when-maximal
        no-identifier-continue-after-radix-integer-when-maximal)
  :disable (acl2::prefixp-of-cons-right
            acl2::prefixp-of-append-arg2
            acl2::len-of-cdr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Raw literals.

; The function for a raw literal counts the "#" after the prefix,
; and lexes the content with that number n:
; n "#", a double quote, the body up to the first terminator
; (a double quote followed by n "#"), that double quote, and n "#".
; It succeeds on the string of every tree for the content.
; That string consists of some number k of "#", a double quote,
; characters that the rule for the kind allows, a double quote, and k "#".
; So the count is k, and the function for the body finds a terminator
; at the closing double quote of the tree, if not before.
; Where it finds one before, it takes a shorter content than the tree has.
; This does not happen for a tree that satisfies [SC10]:
; then the function takes the content of the tree,
; as proved in lexer-correctness, and goes on to the suffix of the tree.

; A double quote followed by n "#" is a terminator.

(defruledl raw-terminator-p-of-quote-and-pounds
  (implies (natp n)
           (raw-terminator-p n (cons #x22 (append (acl2::repeat n #x23) rest))))
  :enable (raw-terminator-p nfix)
  :prep-lemmas
  ((defrule lemma
     (prefixp (acl2::repeat n a) (append (acl2::repeat n a) rest))
     :induct (acl2::repeat n a)
     :enable (acl2::repeat prefixp))
   (defrule lemma2
     (nat-listp (acl2::repeat n #x23))
     :induct (acl2::repeat n #x23)
     :enable (acl2::repeat))))

; The strings of trees for the characters of a body are natural numbers.

(defruledl nat-listp-of-tree-list->string-when-cst-list-elem-matchp$
  (implies (cst-list-elem-matchp$ trees elem)
           (nat-listp (abnf::tree-list->string trees)))
  :enable (cst-list-elem-matchp$
           abnf::nat-listp-of-tree-list->string-when-terminated))

; The string of a tree for the content.
; The rule for the content is recursive:
; a tree is either a double quote, characters, and a double quote,
; or a "#", a tree for the content, and a "#".
; This function returns the trees for the characters,
; given the number of "#" on each side.

(local
 (defund-nx raw-content-chars (k tree)
   (if (zp k)
       (cadr (abnf::tree-nonleaf->branches tree))
     (raw-content-chars (1- k)
                        (car (cadr (abnf::tree-nonleaf->branches tree)))))))

; The induction for that string: on the number of "#",
; into the inner tree, with one more "#" after it.

(local
 (defun raw-content-tree-induction (k tree rest)
   (declare (xargs :measure (nfix k)
                   :hints (("Goal" :in-theory (enable nfix zp)))))
   (if (zp k)
       (list tree rest)
     (raw-content-tree-induction
      (1- k)
      (car (cadr (abnf::tree-nonleaf->branches tree)))
      (cons #x23 rest)))))

(defruledl tree->string-when-dquote
  (implies (cst-matchp tree "dquote")
           (equal (abnf::tree->string tree) (list #x22)))
  :enable (tree-matching)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl append-of-repeat-and-singleton
  (equal (append (acl2::repeat k a) (list a))
         (cons a (acl2::repeat k a)))
  :induct (acl2::repeat k a)
  :enable (acl2::repeat append))

(defrulel enclosed-in-one-more-hash
  (implies (and (not (zp k))
                (equal s (append (acl2::repeat (+ -1 k) #x23)
                                 (cons #x22
                                       (append c
                                               (cons #x22
                                                     (acl2::repeat (+ -1 k)
                                                                   #x23)))))))
           (equal (cons #x23 (append s (list #x23)))
                  (append (acl2::repeat k #x23)
                          (cons #x22
                                (append c
                                        (cons #x22
                                              (acl2::repeat k #x23)))))))
  :rule-classes nil
  :enable (append-of-repeat-and-singleton zp)
  :expand ((acl2::repeat k #x23)))

; The number of "#" that the function for a raw literal counts
; is the number that the specification counts in the content,
; which [SC10] limits to 255.

(defruledl count-leading-hashes-of-append-when-quote-after-pounds
  (implies (and (nat-listp s)
                (equal (nth (leading-pound-count s) s) #x22))
           (equal (count-leading-hashes (append s rest))
                  (leading-pound-count s)))
  :induct (leading-pound-count s)
  :enable (leading-pound-count count-leading-hashes prefixp nth append))

(defruledl count-leading-hashes-of-append-when-raw-content-string-p
  (implies (and (nat-listp s)
                (raw-content-string-p s))
           (<= (count-leading-hashes (append s rest)) 255))
  :enable (raw-content-string-p
           count-leading-hashes-of-append-when-quote-after-pounds))

; The theorems for one kind of raw literal:
; the function for the body succeeds on characters of the kind
; followed by a terminator;
; where it succeeds, a terminator follows what it takes;
; so the function for the content, with k "#" still to take on each side
; in a literal with n, succeeds on k "#", a double quote, and such a body,
; and leaves the other n - k "#" of the terminator;
; a tree for the content has one of the two forms of the rule,
; and so its string has the form above,
; with k the number of "#" that start it;
; so the function for the content succeeds on the string of the tree;
; and so the function for the literal succeeds,
; leaves no underscore if none follows the literal [SC11],
; and the functions for tokens and for lexemes succeed.

(local
 (defmacro def-raw-literal-succeeds (prefix content-rule literal-rule
                                            char-fn char-rule)
   (b* ((body-fn (acl2::packn-pos (list 'lex- prefix '-body) 'lex-token))
        (content-fn (acl2::packn-pos (list 'lex- prefix '-content)
                                     'lex-token))
        (literal-fn (acl2::packn-pos (list 'lex- prefix '-literal)
                                     'lex-token))
        (char-thm (acl2::packn-pos (list char-fn '-when-tree-match)
                                   'lex-token))
        (terminator-thm (acl2::packn-pos
                         (list 'raw-terminator-p-after- body-fn) 'lex-token))
        (rest-thm (acl2::packn-pos
                   (list 'rest-input-of- content-fn
                         '-when-raw-content-string-p)
                   'lex-token))
        (start-thm (acl2::packn-pos
                    (list 'start-of-tree->string-when-
                          (acl2::string-upcase literal-rule))
                    'lex-token))
        (body-thm (acl2::packn-pos
                   (list body-fn '-succeeds-when-tree-list-match) 'lex-token))
        (content-thm (acl2::packn-pos (list content-fn '-succeeds)
                                      'lex-token))
        (alternatives-thm (acl2::packn-pos
                           (list prefix '-content-alternatives) 'lex-token))
        (shape-thm (acl2::packn-pos (list prefix '-content-shape)
                                    'lex-token))
        (when-shape-thm (acl2::packn-pos
                         (list content-fn '-succeeds-when-shape) 'lex-token))
        (content-tree-thm (acl2::packn-pos
                           (list content-fn '-succeeds-when-tree-match)
                           'lex-token))
        (count '(count-leading-hashes
                 (append (abnf::tree->string tree) rest)))
        (sc10-hyp '(raw-content-string-p
                    (abnf::tree-list->string
                     (cadr (abnf::tree-nonleaf->branches tree))))))
     `(progn
        (defruledl ,body-thm
          (implies (and (cst-list-elem-matchp trees ,char-rule)
                        (natp n)
                        (nat-listp rest))
                   (not (reserrp
                         (mv-nth 0 (,body-fn
                                    n
                                    (append (abnf::tree-list->string trees)
                                            (cons #x22
                                                  (append (acl2::repeat n #x23)
                                                          rest))))))))
          :induct (len trees)
          :enable (tree-matching
                   ,char-thm
                   raw-terminator-p-of-quote-and-pounds
                   abnf::not-reserrp-when-tree-listp
                   abnf::treep-when-result-not-error
                   abnf::tree-listp-when-result-not-error
                   (:induction len))
          :disable (tree-matching-openers abnf::tree->string)
          :expand ((,body-fn n (cons #x22 (append (acl2::repeat n #x23) rest)))
                   (,body-fn n
                             (append (abnf::tree->string (car trees))
                                     (append (abnf::tree-list->string
                                              (cdr trees))
                                             (cons #x22
                                                   (append (acl2::repeat n #x23)
                                                           rest)))))))
        (defruledl ,terminator-thm
          (b* (((mv trees rest-input) (,body-fn n input)))
            (implies (not (reserrp trees))
                     (raw-terminator-p n rest-input)))
          :induct (,body-fn n input)
          :enable ,body-fn)
        (defruledl ,content-thm
          (implies (and (natp k)
                        (natp n)
                        (<= k n)
                        (nat-listp z)
                        (not (reserrp (mv-nth 0 (,body-fn n z)))))
                   (b* ((call (,content-fn k
                                           n
                                           (append (acl2::repeat k #x23)
                                                   (cons #x22 z)))))
                     (and (not (reserrp (mv-nth 0 call)))
                          (prefixp (acl2::repeat (- n k) #x23)
                                   (mv-nth 1 call)))))
          :induct (acl2::repeat k #x23)
          :enable (acl2::repeat
                   ,content-fn
                   lex-dquote
                   abnf::parse-next
                   parse-ichars-when-caseless-chars
                   raw-terminator-p
                   abnf::not-reserrp-when-treep
                   prefixp
                   nthcdr
                   nfix
                   zp
                   fix)
          :hints ('(:use ((:instance ,terminator-thm (input z))))))
        (defrulel ,alternatives-thm
          (implies (cst-matchp tree ,content-rule)
                   (b* ((branches (abnf::tree-nonleaf->branches tree))
                        (sub (car (cadr branches)))
                        (count ,count))
                     (if (equal count 0)
                         (and (equal (abnf::tree->string tree)
                                     (cons #x22
                                           (append (abnf::tree-list->string
                                                    (cadr branches))
                                                   (list #x22))))
                              (cst-list-elem-matchp (cadr branches)
                                                    ,char-rule))
                       (and (equal (abnf::tree->string tree)
                                   (cons #x23
                                         (append (abnf::tree->string sub)
                                                 (list #x23))))
                            (cst-matchp sub ,content-rule)
                            (equal (count-leading-hashes
                                    (append (abnf::tree->string sub)
                                            (cons #x23 rest)))
                                   (+ -1 count))))))
          :rule-classes nil
          :enable (tree-matching
                   tree->string-when-dquote
                   tree->string-when-leafterm
                   fix)
          :disable (abnf::tree->string)
          :expand ((abnf::tree->string tree)
                   (:free (a y) (count-leading-hashes (cons a y)))
                   (:free (element rules)
                    (abnf::tree-match-element-p tree element rules))
                   (abnf::tree-terminatedp tree)))
        (defruledl ,shape-thm
          (implies (and (cst-matchp tree ,content-rule)
                        (natp k)
                        (equal ,count k))
                   (and (equal (abnf::tree->string tree)
                               (append
                                (acl2::repeat k #x23)
                                (cons #x22
                                      (append (abnf::tree-list->string
                                               (raw-content-chars k tree))
                                              (cons #x22
                                                    (acl2::repeat k #x23))))))
                        (cst-list-elem-matchp (raw-content-chars k tree)
                                              ,char-rule)))
          :induct (raw-content-tree-induction k tree rest)
          :enable (zp)
          :disable (abnf::tree->string acl2::equal-of-append-repeat)
          :expand ((:free (k) (raw-content-chars k tree))
                   (acl2::repeat 0 #x23))
          :hints ('(:use (,alternatives-thm
                          (:instance
                           enclosed-in-one-more-hash
                           (s (abnf::tree->string
                               (car (cadr (abnf::tree-nonleaf->branches
                                           tree)))))
                           (c (abnf::tree-list->string
                               (raw-content-chars
                                (+ -1 k)
                                (car (cadr (abnf::tree-nonleaf->branches
                                            tree)))))))))))
        (defrulel ,when-shape-thm
          (implies (and (equal s (append
                                  (acl2::repeat k #x23)
                                  (cons #x22
                                        (append c
                                                (cons #x22
                                                      (acl2::repeat k #x23))))))
                        (natp k)
                        (nat-listp c)
                        (nat-listp rest)
                        (not (reserrp
                              (mv-nth 0 (,body-fn
                                         k
                                         (append c
                                                 (cons #x22
                                                       (append
                                                        (acl2::repeat k #x23)
                                                        rest))))))))
                   (not (reserrp (mv-nth 0 (,content-fn
                                            k k (append s rest))))))
          :rule-classes nil
          :use (:instance ,content-thm
                          (n k)
                          (z (append c
                                     (cons #x22
                                           (append (acl2::repeat k #x23)
                                                   rest))))))
        (defruledl ,content-tree-thm
          (implies (and (cst-matchp tree ,content-rule)
                        (nat-listp rest))
                   (not (reserrp
                         (mv-nth 0 (,content-fn
                                    ,count
                                    ,count
                                    (append (abnf::tree->string tree) rest))))))
          :enable nat-listp-of-tree-list->string-when-cst-list-elem-matchp$
          :disable (abnf::tree->string)
          :use ((:instance ,shape-thm (k ,count))
                (:instance ,body-thm
                           (n ,count)
                           (trees (raw-content-chars ,count tree)))
                (:instance ,when-shape-thm
                           (s (abnf::tree->string tree))
                           (k ,count)
                           (c (abnf::tree-list->string
                               (raw-content-chars ,count tree))))))
        (def-lex-succeeds-when-tree-match ,literal-fn ,literal-rule
          :ver t
          :hyp (and (nat-listp rest)
                    ,sc10-hyp)
          :enable (,content-tree-thm
                   count-leading-hashes-of-append-when-raw-content-string-p
                   nat-listp-of-tree->string-when-cst-matchp$))
        (def-no-underscore-after-literal ,literal-fn ,literal-rule
          :hyp ,sc10-hyp
          :enable (,content-tree-thm
                   count-leading-hashes-of-append-when-raw-content-string-p
                   ,rest-thm
                   nat-listp-of-tree->string-when-cst-matchp$))
        (def-lex-token-succeeds-when-literal ,literal-rule ,literal-fn
          :hyp ,sc10-hyp)
        (def-lex-lexeme-succeeds-when-token-kind ,literal-rule
          :hyps (,sc10-hyp
                 (not (prefixp (list #x5f) rest)))
          :use (,start-thm))))))

(local
 (progn
   (def-raw-literal-succeeds raw-string
     "raw-string-content" "raw-string-literal"
     lex-raw-string-char "raw-string-char")
   (def-raw-literal-succeeds raw-byte-string
     "raw-byte-string-content" "raw-byte-string-literal"
     lex-ascii-for-raw "ascii-for-raw")
   (def-raw-literal-succeeds raw-c-string
     "raw-c-string-content" "raw-c-string-literal"
     lex-raw-c-string-char "raw-c-string-char")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tokens: all the kinds.

; The theorems above for identifiers, lifetimes, and punctuation,
; with the maximality of the lexeme stated on the tree itself.

(defruledl lex-lexeme-succeeds-when-identifier-or-keyword-maximal
  (implies (and (cst-matchp tree "identifier-or-keyword")
                (cst-identifier-chars-okp ver tree)
                (lexeme-cst-maximal-p ver tree rest)
                (not (prefixp (list #x23) rest))
                (not (prefixp (list #x27) rest))
                (not (prefixp (list #x22) rest))
                (nat-listp rest))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :use (:instance lex-lexeme-succeeds-when-identifier-or-keyword (tree0 tree)))

(defruledl lex-lexeme-succeeds-when-lifetime-token-maximal
  (implies (and (cst-matchp tree "lifetime-token")
                (cst-identifier-chars-okp ver tree)
                (lexeme-cst-maximal-p ver tree rest)
                (not (prefixp (list #x27) rest))
                (implies (not (prefixp (list #x27 #x72 #x23)
                                       (abnf::tree->string tree)))
                         (not (prefixp (list #x23) rest)))
                (nat-listp rest))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :use (:instance lex-lexeme-succeeds-when-lifetime-token (tree0 tree)))

(defruledl lex-lexeme-succeeds-when-punctuation-maximal
  (implies (and (cst-matchp tree "punctuation")
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest)
                (implies (equal (abnf::tree->string tree) (list #x5f))
                         (and (not (prefixp (list #x23) rest))
                              (not (prefixp (list #x27) rest))
                              (not (prefixp (list #x22) rest))))
                (implies (equal (abnf::tree->string tree) (list #x2f))
                         (not (prefixp (list #x2a) rest))))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :use (:instance lex-lexeme-succeeds-when-punctuation (tree0 tree)))

; The conditions of the theorems for the kinds of tokens,
; other than validity and maximality,
; as one predicate on the tree for the kind and the remaining input.
; It chooses the conditions by the rule name of the tree,
; so that the proofs for one kind do not split on the others.
; The conditions are: [SC9], [SC10], and [SC13] on the tree;
; and what must not follow it, by [SC7], [SC8], [SC11], [SC12],
; [SC14], and [SC16].

(local
 (defund-nx token-conditions-p (ver sub rest)
   (b* ((name (abnf::tree-nonleaf->rulename? sub))
        (items2 (cadr (abnf::tree-nonleaf->branches sub)))
        (items3 (caddr (abnf::tree-nonleaf->branches sub)))
        (s (abnf::tree->string sub))
        (no-underscore (not (prefixp (list #x5f) rest)))
        (no-prefix-chars (and (not (prefixp (list #x23) rest))
                              (not (prefixp (list #x27) rest))
                              (not (prefixp (list #x22) rest))))
        (no-exponent (and (not (prefixp (list #x65) rest))
                          (not (prefixp (list #x45) rest)))))
     (cond ((equal name (abnf::rulename "identifier-or-keyword"))
            no-prefix-chars)
           ((equal name (abnf::rulename "lifetime-token"))
            (and (not (prefixp (list #x27) rest))
                 (implies (not (prefixp (list #x27 #x72 #x23) s))
                          (not (prefixp (list #x23) rest)))))
           ((equal name (abnf::rulename "char-literal"))
            (and (unicode-escape-subs-okp items2 nil)
                 no-underscore))
           ((equal name (abnf::rulename "byte-literal"))
            no-underscore)
           ((equal name (abnf::rulename "string-literal"))
            (and (string-continues-maximal-p items2)
                 (unicode-escape-subs-okp items2 nil)
                 no-underscore))
           ((equal name (abnf::rulename "byte-string-literal"))
            (and (string-continues-maximal-p items3)
                 no-underscore))
           ((equal name (abnf::rulename "c-string-literal"))
            (and (string-continues-maximal-p items3)
                 (unicode-escape-subs-okp items3 t)
                 no-underscore))
           ((member-equal name
                          (list (abnf::rulename "raw-string-literal")
                                (abnf::rulename "raw-byte-string-literal")
                                (abnf::rulename "raw-c-string-literal")))
            (and (raw-content-string-p (abnf::tree-list->string items2))
                 no-underscore))
           ((equal name (abnf::rulename "integer-literal"))
            (and no-exponent
                 (implies (integer-literal-dec-shape-p sub)
                          (not (radix-prefix-p s)))
                 (implies (and (not (integer-literal-dec-shape-p sub))
                               (not (consp (integer-literal-suffix-string
                                            sub))))
                          (not (number-period-ahead-p ver rest)))))
           ((equal name (abnf::rulename "float-literal"))
            (and no-exponent
                 (implies (equal (car (last s)) #x2e)
                          (number-period-follower-okp ver rest))))
           ((equal name (abnf::rulename "punctuation"))
            (and (implies (equal s (list #x5f))
                          no-prefix-chars)
                 (implies (equal s (list #x2f))
                          (not (prefixp (list #x2a) rest)))))
           (t t)))))

(local
 (defmacro def-lex-lexeme-succeeds-when-token-conditions (rule &key thm)
   (b* ((thm (or thm
                 (acl2::packn-pos (list 'lex-lexeme-succeeds-when-
                                        (acl2::string-upcase rule))
                                  'lex-token))))
     `(defruledl ,(acl2::packn-pos (list 'lex-lexeme-succeeds-when-
                                         (acl2::string-upcase rule)
                                         '-and-token-conditions)
                                   'lex-token)
        (implies (and (cst-matchp sub ,rule)
                      (cst-identifier-chars-okp ver sub)
                      (nat-listp rest)
                      (lexeme-cst-maximal-p ver sub rest)
                      (token-conditions-p ver sub rest))
                 (not (reserrp (mv-nth 0 (lex-lexeme
                                          ver (append (abnf::tree->string sub)
                                                  rest))))))
        :enable token-conditions-p
        :use ((:instance ,thm (tree sub))
              (:instance rulename-when-cst-matchp$
                         (tree sub)
                         (elem (abnf::element-rulename
                                (abnf::rulename ,rule)))))))))

(local
 (progn
   (def-lex-lexeme-succeeds-when-token-conditions "identifier-or-keyword"
     :thm lex-lexeme-succeeds-when-identifier-or-keyword-maximal)
   (def-lex-lexeme-succeeds-when-token-conditions "raw-identifier")
   (def-lex-lexeme-succeeds-when-token-conditions "lifetime-token"
     :thm lex-lexeme-succeeds-when-lifetime-token-maximal)
   (def-lex-lexeme-succeeds-when-token-conditions "char-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "byte-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "string-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "byte-string-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "c-string-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "raw-string-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "raw-byte-string-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "raw-c-string-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "integer-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "float-literal")
   (def-lex-lexeme-succeeds-when-token-conditions "punctuation"
     :thm lex-lexeme-succeeds-when-punctuation-maximal)
   (def-lex-lexeme-succeeds-when-token-conditions "delimiter")))

; A tree for a token is a tree for one of the fifteen kinds.

(defruledl lex-lexeme-succeeds-when-token
  (implies (and (cst-matchp tree "token")
                (cst-identifier-chars-okp ver tree)
                (nat-listp rest)
                (lexeme-cst-maximal-p ver tree rest)
                (token-conditions-p
                 ver (car (car (abnf::tree-nonleaf->branches tree))) rest))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable
  (tree-matching
   identifier-chars-of-subtrees
   lex-lexeme-succeeds-when-identifier-or-keyword-and-token-conditions
   lex-lexeme-succeeds-when-raw-identifier-and-token-conditions
   lex-lexeme-succeeds-when-lifetime-token-and-token-conditions
   lex-lexeme-succeeds-when-char-literal-and-token-conditions
   lex-lexeme-succeeds-when-byte-literal-and-token-conditions
   lex-lexeme-succeeds-when-string-literal-and-token-conditions
   lex-lexeme-succeeds-when-byte-string-literal-and-token-conditions
   lex-lexeme-succeeds-when-c-string-literal-and-token-conditions
   lex-lexeme-succeeds-when-raw-string-literal-and-token-conditions
   lex-lexeme-succeeds-when-raw-byte-string-literal-and-token-conditions
   lex-lexeme-succeeds-when-raw-c-string-literal-and-token-conditions
   lex-lexeme-succeeds-when-integer-literal-and-token-conditions
   lex-lexeme-succeeds-when-float-literal-and-token-conditions
   lex-lexeme-succeeds-when-punctuation-and-token-conditions
   lex-lexeme-succeeds-when-delimiter-and-token-conditions)
  :use ((:instance lexeme-cst-maximal-p-when-same-string
                   (tree0 tree)
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))))
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; From the specification to the conditions on a token.

; The specification states its conditions on a lexeme CST,
; by looking for the kinds of tokens that they are about.
; For a lexeme that holds a token of each kind,
; the conjuncts of lexing-okp give the conditions above.

; The value of a unicode escape in an item, as the specification
; computes it, is the value of the digits of the escape;
; so the condition [SC9] on the items is the one used above.

(defruledl unicode-escape-item-value-when-unicode-escape-sub
  (implies (and (equal (abnf::tree-kind item) :nonleaf)
                (not (abnf::tree-nonleaf->rulename? item))
                (equal (len (abnf::tree-nonleaf->branches item)) 1)
                (equal (len (car (abnf::tree-nonleaf->branches item))) 1)
                (cst-matchp (car (car (abnf::tree-nonleaf->branches item)))
                            "unicode-escape"))
           (equal (unicode-escape-item-value item)
                  (unicode-escape-sub-value item)))
  :enable (unicode-escape-item-value
           check-tree-utilities
           check-tree-utilities-3-4-5
           tree-matching)
  :disable (abnf::tree->string)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches item)))
             element rules))
           (abnf::tree-terminatedp
            (car (car (abnf::tree-nonleaf->branches item))))))

(local
 (defmacro def-unicode-escape-subs-okp-when-items-okp (name &rest rule-strings)
   `(defruledl ,name
      (implies (and (cst-list-elem-matchp+ items ,@rule-strings)
                    (unicode-escape-items-okp items nonzerop))
               (unicode-escape-subs-okp items nonzerop))
      :induct (len items)
      :enable (tree-matching
               inline-groups
               unicode-escape-items-okp
               unicode-escape-subs-okp
               unicode-escape-item-value-when-unicode-escape-sub
               (:induction len))
      :disable (abnf::tree->string)
      :expand ((unicode-escape-items-okp items nonzerop)
               (unicode-escape-subs-okp items nonzerop)
               (:free (e r) (abnf::tree-list-match-element-p items e r))
               (abnf::tree-list-terminatedp items)))))

(local
 (progn
   (def-unicode-escape-subs-okp-when-items-okp
     unicode-escape-subs-okp-when-string-literal-items
     "( string-literal-char / quote-escape / ascii-escape"
     " / unicode-escape / string-continue )")
   (def-unicode-escape-subs-okp-when-items-okp
     unicode-escape-subs-okp-when-c-string-literal-items
     "( c-string-literal-char / c-byte-escape"
     " / unicode-escape / string-continue )")))

(defruledl unicode-escape-subs-okp-when-char-literal-item
  (implies
   (and (equal (len items) 1)
        (cst-matchp
         (car items)
         "( char-literal-char / quote-escape / ascii-escape / unicode-escape )")
        (unicode-escape-items-okp items nil))
   (unicode-escape-subs-okp items nil))
  :enable (tree-matching
           inline-groups
           unicode-escape-items-okp
           unicode-escape-subs-okp
           unicode-escape-item-value-when-unicode-escape-sub)
  :disable (abnf::tree->string)
  :expand ((unicode-escape-items-okp items nil)
           (unicode-escape-subs-okp items nil)
           (unicode-escape-subs-okp (cdr items) nil)))

; This macro generates the theorem for a kind of token:
; the conjuncts of lexing-okp that are about that kind,
; given as hypotheses on the lexeme CST,
; imply the conditions on the tree for the token.
; The proof opens the matching of the lexeme and of the token,
; and, when the last argument says so, of the tree for the kind.

(local
 (defmacro def-token-conditions-bridge (rule hyps
                                             &key
                                             enable use expand disable
                                             open-kind)
   (b* ((sub '(car (car (abnf::tree-nonleaf->branches
                         (car (car (abnf::tree-nonleaf->branches tree))))))))
     `(defruledl ,(acl2::packn-pos (list 'token-conditions-p-when-lexeme-of-
                                         (acl2::string-upcase rule))
                                   'lex-token)
        (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
             (sub (car (car (abnf::tree-nonleaf->branches tok)))))
          (implies (and (cst-matchp tree "lexeme")
                        (cst-matchp tok "token")
                        (cst-matchp sub ,rule)
                        ,@hyps
                        (nat-listp rest))
                   (token-conditions-p ver sub rest)))
        :enable (token-conditions-p
                 check-tree-utilities
                 check-tree-utilities-3-4-5
                 tree-matching
                 ,@enable)
        :disable (,@disable)
        :use ((:instance rulename-when-cst-matchp$
                         (tree ,sub)
                         (elem (abnf::element-rulename (abnf::rulename ,rule))))
              ,@use)
        :expand ((:free (element rules)
                  (abnf::tree-match-element-p tree element rules))
                 (abnf::tree-terminatedp tree)
                 (:free (element rules)
                  (abnf::tree-match-element-p
                   (car (car (abnf::tree-nonleaf->branches tree)))
                   element rules))
                 (abnf::tree-terminatedp
                  (car (car (abnf::tree-nonleaf->branches tree))))
                 ,@(and open-kind
                        `((:free (element rules)
                           (abnf::tree-match-element-p ,sub element rules))
                          (abnf::tree-terminatedp ,sub)))
                 ,@expand)))))

(local
 (progn
   (def-token-conditions-bridge "raw-identifier" nil)
   (def-token-conditions-bridge "delimiter" nil)
   (def-token-conditions-bridge "identifier-or-keyword"
     ((lexeme-cst-reserved-prefix-okp tree rest))
     :enable (lexeme-cst-reserved-prefix-okp
              identifier-or-keyword-lexeme-cst-p))
   (def-token-conditions-bridge "punctuation"
     ((lexeme-cst-reserved-prefix-okp tree rest)
      (lexeme-cst-unclosed-comment-okp tree rest))
     :enable (lexeme-cst-reserved-prefix-okp
              underscore-lexeme-cst-p
              lexeme-cst-unclosed-comment-okp
              slash-lexeme-cst-p))
   (def-token-conditions-bridge "byte-literal"
     ((lexeme-cst-literal-underscore-okp tree rest))
     :enable (lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p))
   (def-token-conditions-bridge "float-literal"
     ((lexeme-cst-float-period-okp ver tree rest)
      (lexeme-cst-reserved-number-okp ver tree rest))
     :enable (lexeme-cst-float-period-okp
              float-period-lexeme-cst-p
              lexeme-cst-reserved-number-okp
              number-literal-lexeme-cst-p))
   (def-token-conditions-bridge "raw-string-literal"
     ((lexeme-cst-raw-termination-okp tree)
      (lexeme-cst-literal-underscore-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-raw-termination-okp
              raw-content-branch-okp
              lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p))
   (def-token-conditions-bridge "raw-byte-string-literal"
     ((lexeme-cst-raw-termination-okp tree)
      (lexeme-cst-literal-underscore-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-raw-termination-okp
              raw-content-branch-okp
              lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p))
   (def-token-conditions-bridge "raw-c-string-literal"
     ((lexeme-cst-raw-termination-okp tree)
      (lexeme-cst-literal-underscore-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-raw-termination-okp
              raw-content-branch-okp
              lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p))
   (def-token-conditions-bridge "byte-string-literal"
     ((lexeme-cst-string-continues-okp tree)
      (lexeme-cst-literal-underscore-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-string-continues-okp
              lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p))
   (def-token-conditions-bridge "string-literal"
     ((lexeme-cst-string-continues-okp tree)
      (lexeme-cst-unicode-escapes-okp tree)
      (lexeme-cst-literal-underscore-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-string-continues-okp
              lexeme-cst-unicode-escapes-okp
              unicode-escape-subs-okp-when-string-literal-items
              lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p))
   (def-token-conditions-bridge "c-string-literal"
     ((lexeme-cst-string-continues-okp tree)
      (lexeme-cst-unicode-escapes-okp tree)
      (lexeme-cst-literal-underscore-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-string-continues-okp
              lexeme-cst-unicode-escapes-okp
              unicode-escape-subs-okp-when-c-string-literal-items
              lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p))
   (def-token-conditions-bridge "char-literal"
     ((lexeme-cst-unicode-escapes-okp tree)
      (lexeme-cst-literal-underscore-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-unicode-escapes-okp
              lexeme-cst-literal-underscore-okp
              char-or-string-literal-lexeme-cst-p)
     :use ((:instance
            unicode-escape-subs-okp-when-char-literal-item
            (items (cadr (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches
                                     (car (car (abnf::tree-nonleaf->branches
                                                tree))))))))))))
   (def-token-conditions-bridge "lifetime-token"
     ((lexeme-cst-lifetime-quote-okp tree rest)
      (lexeme-cst-reserved-prefix-okp tree rest))
     :open-kind t
     :enable (lexeme-cst-lifetime-quote-okp
              lifetime-lexeme-cst-p
              lexeme-cst-reserved-prefix-okp
              non-raw-lifetime-lexeme-cst-p
              start-of-tree->string-when-raw-lifetime
              tree->string-when-leafterm
              not-tree-match-element-p-of-rulename-when-leafterm)
     :disable (abnf::tree->string)
     :expand ((abnf::tree->string
               (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree))))))))
     :use ((:instance
            rulename-when-cst-matchp$
            (tree (car (car (abnf::tree-nonleaf->branches
                             (car (car (abnf::tree-nonleaf->branches
                                        (car (car (abnf::tree-nonleaf->branches
                                                   tree))))))))))
            (elem (abnf::element-rulename (abnf::rulename "raw-lifetime"))))))))

; Integer literals.
; The specification states the second part of [SC7] on the string
; (see radix-literal-string-p):
; a literal with a radix prefix and no suffix has such a string,
; since its digits are digits and underscores.
; And it states the first part on the CST with a decimal literal
; (see dec-integer-literal-lexeme-cst-p).

(defruledl digits/underscores-p-of-append-2
  (equal (digits/underscores-p (append x y) hexp)
         (and (digits/underscores-p x hexp)
              (digits/underscores-p y hexp)))
  :induct (len x)
  :enable (digits/underscores-p append (:induction len))
  :expand ((digits/underscores-p x hexp)
           (:free (a b) (digits/underscores-p (cons a b) hexp))))

(defruledl digits/underscores-p-when-dec-digit
  (implies (cst-matchp tree "dec-digit")
           (digits/underscores-p (abnf::tree->string tree) hexp))
  :enable (tree-matching
           digits/underscores-p)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (a b) (digits/underscores-p (cons a b) hexp))))

(defruledl digits/underscores-p-when-underscore
  (implies (cst-matchp tree "\"_\"")
           (digits/underscores-p (abnf::tree->string tree) hexp))
  :enable (tree-matching
           digits/underscores-p)
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (a b) (digits/underscores-p (cons a b) hexp))))

(defruledl digits/underscores-p-when-underscore-list
  (implies (cst-list-elem-matchp trees "\"_\"")
           (digits/underscores-p (abnf::tree-list->string trees) hexp))
  :induct (len trees)
  :enable (tree-matching
           digits/underscores-p-of-append-2
           digits/underscores-p-when-underscore
           (:induction len))
  :disable tree-matching-openers
  :expand ((digits/underscores-p nil hexp)))

(local
 (defmacro def-radix-literal-string-p-when-radix-literal (radix hexp
                                                          &key digit-enable)
   (b* ((r (acl2::string-downcase (symbol-name radix)))
        (digit-rule (concatenate 'string r "-digit"))
        (item-rule (concatenate 'string "( " r "-digit / \"_\" )"))
        (lit-rule (concatenate 'string r "-literal"))
        (pos 'lex-whitespace-char)
        (digit-thm (acl2::packn-pos
                    (list 'digits/underscores-p-when- radix '-digit) pos))
        (item-thm (acl2::packn-pos
                   (list 'digits/underscores-p-when- radix '-item) pos))
        (list-thm (acl2::packn-pos
                   (list 'digits/underscores-p-when- radix '-item-list) pos)))
     `(progn
        (defruledl ,digit-thm
          (implies (cst-matchp tree ,digit-rule)
                   (digits/underscores-p (abnf::tree->string tree) ,hexp))
          :enable (tree-matching
                   digits/underscores-p
                   ,@digit-enable)
          :expand ((:free (element rules)
                    (abnf::tree-match-element-p tree element rules))
                   (abnf::tree-terminatedp tree)
                   (:free (a b) (digits/underscores-p (cons a b) ,hexp))))
        (defruledl ,item-thm
          (implies (cst-matchp tree ,item-rule)
                   (digits/underscores-p (abnf::tree->string tree) ,hexp))
          :enable (tree-matching
                   inline-groups
                   digits/underscores-p
                   ,digit-thm)
          :expand ((:free (element rules)
                    (abnf::tree-match-element-p tree element rules))
                   (abnf::tree-terminatedp tree)
                   (:free (a b) (digits/underscores-p (cons a b) ,hexp))))
        (defruledl ,list-thm
          (implies (cst-list-elem-matchp trees ,item-rule)
                   (digits/underscores-p (abnf::tree-list->string trees)
                                         ,hexp))
          :induct (len trees)
          :enable (tree-matching
                   digits/underscores-p-of-append-2
                   ,item-thm
                   (:induction len))
          :disable tree-matching-openers
          :expand ((digits/underscores-p nil ,hexp)))
        (defruledl ,(acl2::packn-pos
                     (list 'radix-literal-string-p-when- radix '-literal) pos)
          (implies (cst-matchp tree ,lit-rule)
                   (radix-literal-string-p (abnf::tree->string tree)))
          :enable (tree-matching
                   radix-literal-string-p
                   digits/underscores-p-of-append-2
                   digits/underscores-p-when-underscore-list
                   ,digit-thm
                   ,list-thm
                   nat-listp-of-tree->string-when-cst-matchp$
                   prefixp)
          :expand ((:free (element rules)
                    (abnf::tree-match-element-p tree element rules))
                   (abnf::tree-terminatedp tree)))))))

(local
 (progn
   (def-radix-literal-string-p-when-radix-literal bin nil)
   (def-radix-literal-string-p-when-radix-literal oct nil)
   (def-radix-literal-string-p-when-radix-literal hex t
     :digit-enable (digits/underscores-p-when-dec-digit))))

(defruledl radix-literal-string-p-when-radix-integer-literal
  (implies (and (cst-matchp tree "integer-literal")
                (not (integer-literal-dec-shape-p tree))
                (not (consp (integer-literal-suffix-string tree))))
           (radix-literal-string-p (abnf::tree->string tree)))
  :enable (tree-matching
           tree-match-element-p-of-group
           tree->string-when-no-rulename
           not-tree-match-element-p-of-rulename-when-leafterm
           radix-literal-string-p-when-bin-literal
           radix-literal-string-p-when-oct-literal
           radix-literal-string-p-when-hex-literal
           nat-listp-of-tree->string-when-cst-matchp$)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

; A lexeme that holds an integer literal:
; see integer-lexeme-facts
; and dec-integer-literal-lexeme-cst-p-when-dec-shape,
; in the book about maximal munch.

(defruledl token-conditions-p-when-lexeme-of-integer-literal
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
       (sub (car (car (abnf::tree-nonleaf->branches tok)))))
    (implies (and (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (cst-matchp sub "integer-literal")
                  (lexeme-cst-reserved-number-okp ver tree rest)
                  (nat-listp rest))
             (token-conditions-p ver sub rest)))
  :enable (token-conditions-p
           lexeme-cst-reserved-number-okp
           number-period-ahead-p-is-period-and-follower-okp
           prefixp-of-singleton)
  :use (integer-lexeme-facts
        dec-integer-literal-lexeme-cst-p-when-dec-shape
        (:instance
         radix-literal-string-p-when-radix-integer-literal
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree))))))))))

; A lexeme that holds a token of any kind.

(defruledl not-leafrule-when-tree-terminatedp
  (implies (abnf::tree-terminatedp x)
           (not (equal (abnf::tree-kind x) :leafrule)))
  :expand (abnf::tree-terminatedp x))

(defruledl token-conditions-p-when-lexeme-of-token
  (b* ((tok (car (car (abnf::tree-nonleaf->branches tree))))
       (sub (car (car (abnf::tree-nonleaf->branches tok)))))
    (implies (and (cst-matchp tree "lexeme")
                  (cst-matchp tok "token")
                  (lexeme-cst-raw-termination-okp tree)
                  (lexeme-cst-string-continues-okp tree)
                  (lexeme-cst-unicode-escapes-okp tree)
                  (lexeme-cst-float-period-okp ver tree rest)
                  (lexeme-cst-reserved-number-okp ver tree rest)
                  (lexeme-cst-reserved-prefix-okp tree rest)
                  (lexeme-cst-literal-underscore-okp tree rest)
                  (lexeme-cst-lifetime-quote-okp tree rest)
                  (lexeme-cst-unclosed-comment-okp tree rest)
                  (nat-listp rest))
             (token-conditions-p ver sub rest)))
  :enable (tree-matching
           token-conditions-p-when-lexeme-of-identifier-or-keyword
           token-conditions-p-when-lexeme-of-raw-identifier
           token-conditions-p-when-lexeme-of-lifetime-token
           token-conditions-p-when-lexeme-of-char-literal
           token-conditions-p-when-lexeme-of-byte-literal
           token-conditions-p-when-lexeme-of-string-literal
           token-conditions-p-when-lexeme-of-byte-string-literal
           token-conditions-p-when-lexeme-of-c-string-literal
           token-conditions-p-when-lexeme-of-raw-string-literal
           token-conditions-p-when-lexeme-of-raw-byte-string-literal
           token-conditions-p-when-lexeme-of-raw-c-string-literal
           token-conditions-p-when-lexeme-of-integer-literal
           token-conditions-p-when-lexeme-of-float-literal
           token-conditions-p-when-lexeme-of-punctuation
           token-conditions-p-when-lexeme-of-delimiter)
  :disable (abnf::tree->string)
  :use ((:instance not-leafrule-when-tree-terminatedp
                   (x (car (car (abnf::tree-nonleaf->branches tree))))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches tree)))
             element rules))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; One lexeme.

; A doc comment that satisfies [SC3] has no carriage return:
; the lexemes subject to the condition are those that hold
; a comment of one of the four doc kinds.

(defruledl no-carriage-return-when-lexeme-of-doc-comment
  (b* ((com (car (car (abnf::tree-nonleaf->branches tree))))
       (sub (car (car (abnf::tree-nonleaf->branches com)))))
    (implies (and (cst-matchp tree "lexeme")
                  (cst-matchp com "comment")
                  (lexeme-cst-doc-comment-cr-okp tree)
                  (not (cst-matchp sub "line-comment"))
                  (not (cst-matchp sub "block-comment")))
             (not (member-equal #xd (abnf::tree->string tree)))))
  :enable (lexeme-cst-doc-comment-cr-okp
           doc-comment-lexeme-cst-p
           check-tree-utilities
           tree-matching)
  :disable (abnf::tree->string)
  :use ((:instance not-leafrule-when-tree-terminatedp
                   (x (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance
         rulename-when-cst-matchp$
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree)))))))
         (elem (abnf::element-rulename (abnf::rulename "outer-line-doc"))))
        (:instance
         rulename-when-cst-matchp$
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree)))))))
         (elem (abnf::element-rulename (abnf::rulename "inner-line-doc"))))
        (:instance
         rulename-when-cst-matchp$
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree)))))))
         (elem (abnf::element-rulename (abnf::rulename "outer-block-doc"))))
        (:instance
         rulename-when-cst-matchp$
         (tree (car (car (abnf::tree-nonleaf->branches
                          (car (car (abnf::tree-nonleaf->branches tree)))))))
         (elem (abnf::element-rulename (abnf::rulename "inner-block-doc")))))
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)
           (:free (element rules)
            (abnf::tree-match-element-p
             (car (car (abnf::tree-nonleaf->branches tree)))
             element rules))))

; A tree for a lexeme holds whitespace, a comment, or a token,
; and has the string of that subtree.

(defrulel lexeme-facts
  (b* ((sub (car (car (abnf::tree-nonleaf->branches tree)))))
    (implies (cst-matchp tree "lexeme")
             (and (equal (abnf::tree->string tree)
                         (abnf::tree->string sub))
                  (or (cst-matchp sub "whitespace")
                      (cst-matchp sub "comment")
                      (cst-matchp sub "token"))
                  (implies (cst-identifier-chars-okp ver tree)
                           (cst-identifier-chars-okp ver sub)))))
  :rule-classes nil
  :enable (tree-matching
           identifier-chars-of-subtrees)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl cst-matchp-of-lexeme-when-lexeme-cst-p
  (implies (lexeme-cst-p tree)
           (cst-matchp tree "lexeme"))
  :enable (lexeme-cst-p cst-matchp$))

; The condition [SC2] in lexeme-cst-okp is a cross-check:
; every lexeme CST satisfies it.
; A lexeme CST whose string starts with /* holds a block comment,
; whose string is one complete block comment (see above, for a comment).
; Whitespace and tokens do not start with /*:
; of the tokens, only punctuation starts with a slash,
; and no punctuation has a star after it.

(local
 (defmacro def-not-slash-first (rule &key enable)
   `(def-first-of-tree->string ,rule
      (not (equal first #x2f))
      :name ,(acl2::packn-pos (list 'not-slash-first-when-
                                    (acl2::string-upcase rule))
                              'lex-whitespace-char)
      :enable ,enable)))

(local
 (progn
   (def-not-slash-first "whitespace-char")
   (def-not-slash-first "whitespace"
     :enable (not-slash-first-when-whitespace-char))
   (def-not-slash-first "ascii-letter")
   (def-not-slash-first "non-ascii-identifier-start")
   (def-not-slash-first "identifier-start"
     :enable (not-slash-first-when-ascii-letter
              not-slash-first-when-non-ascii-identifier-start))
   (def-not-slash-first "identifier-or-keyword"
     :enable (not-slash-first-when-identifier-start))
   (def-not-slash-first "raw-identifier")
   (def-not-slash-first "raw-lifetime")
   (def-not-slash-first "lifetime-token"
     :enable (not-slash-first-when-raw-lifetime))
   (def-not-slash-first "char-literal")
   (def-not-slash-first "byte-literal")
   (def-not-slash-first "dquote")
   (def-not-slash-first "string-literal"
     :enable (not-slash-first-when-dquote))
   (def-not-slash-first "byte-string-literal")
   (def-not-slash-first "c-string-literal")
   (def-not-slash-first "raw-string-literal")
   (def-not-slash-first "raw-byte-string-literal")
   (def-not-slash-first "raw-c-string-literal")
   (def-not-slash-first "dec-digit")
   (def-not-slash-first "dec-literal"
     :enable (not-slash-first-when-dec-digit))
   (def-not-slash-first "float-literal"
     :enable (not-slash-first-when-dec-literal))
   (def-not-slash-first "delimiter")))

(defruledl not-slash-first-when-integer-literal
  (implies (cst-matchp tree "integer-literal")
           (and (consp (abnf::tree->string tree))
                (not (equal (car (abnf::tree->string tree)) #x2f))))
  :use first-of-tree->string-when-integer-literal)

(defruledl not-star-second-when-punctuation
  (implies (and (cst-matchp tree "punctuation")
                (equal (car (abnf::tree->string tree)) #x2f))
           (not (equal (cadr (abnf::tree->string tree)) #x2a)))
  :enable tree-matching
  :expand ((:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruledl not-slash-star-when-token
  (implies (cst-matchp tree "token")
           (not (prefixp '(#x2f #x2a) (abnf::tree->string tree))))
  :enable (tree-matching
           not-star-second-when-punctuation
           not-slash-first-when-identifier-or-keyword
           not-slash-first-when-raw-identifier
           not-slash-first-when-lifetime-token
           not-slash-first-when-char-literal
           not-slash-first-when-byte-literal
           not-slash-first-when-string-literal
           not-slash-first-when-byte-string-literal
           not-slash-first-when-c-string-literal
           not-slash-first-when-raw-string-literal
           not-slash-first-when-raw-byte-string-literal
           not-slash-first-when-raw-c-string-literal
           not-slash-first-when-integer-literal
           not-slash-first-when-float-literal
           not-slash-first-when-delimiter)
  :disable (abnf::tree->string)
  :expand ((abnf::tree->string tree)
           (:free (element rules)
            (abnf::tree-match-element-p tree element rules))
           (abnf::tree-terminatedp tree)))

(defruled block-comment-string-p-of-tree->string-when-lexeme-cst-p
  :short "A lexeme CST whose string starts with @('/*')
          has the string of one complete block comment [SC2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the conjunct for [SC2] in @(tsee lexeme-cst-okp)
     follows from the grammar:
     it is a cross-check of the rules for block comments,
     not a restriction of the valid lexemes.
     Only a block comment starts with @('/*'),
     and the string of a CST for a block comment
     is one complete block comment
     (see @(tsee block-comment-string-p-of-tree->string-when-block-comment))."))
  (implies (and (lexeme-cst-p tree)
                (prefixp '(#x2f #x2a) (abnf::tree->string tree)))
           (block-comment-string-p (abnf::tree->string tree)))
  :enable (cst-matchp-of-lexeme-when-lexeme-cst-p
           prefixp)
  :use (lexeme-facts
        (:instance not-slash-first-when-whitespace
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance block-comment-string-p-of-tree->string-when-comment
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance not-slash-star-when-token
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))))

; The characters of a lexeme CST are Unicode scalar values,
; as are those of every tree of the grammar.

(defruledl scalar-value-listp-of-tree->string-when-lexeme-cst-okp
  (implies (lexeme-cst-okp ver tree)
           (unicode::scalar-value-listp (abnf::tree->string tree)))
  :enable (lexeme-cst-okp
           cst-matchp-of-lexeme-when-lexeme-cst-p)
  :use (:instance scalar-value-listp-of-tree->string-when-cst-matchp$
                  (elem (abnf::element-rulename (abnf::rulename "lexeme")))))

; The theorem for one lexeme:
; on the string of a lexeme CST followed by the remaining input,
; where the two satisfy the conjuncts of lexing-okp for one lexeme,
; the lexer succeeds.
; The characters of the remaining input are Unicode scalar values.

(defruled lex-lexeme-succeeds-when-lexeme-conditions
  (implies (and (lexeme-cst-okp ver tree)
                (lexeme-cst-maximal-p ver tree rest)
                (lexeme-cst-doc-comment-cr-okp tree)
                (lexeme-cst-unicode-escapes-okp tree)
                (lexeme-cst-float-period-okp ver tree rest)
                (lexeme-cst-reserved-number-okp ver tree rest)
                (lexeme-cst-reserved-prefix-okp tree rest)
                (lexeme-cst-literal-underscore-okp tree rest)
                (lexeme-cst-lifetime-quote-okp tree rest)
                (lexeme-cst-unclosed-comment-okp tree rest)
                (nat-listp rest)
                (unicode::scalar-value-listp rest))
           (not (reserrp (mv-nth 0 (lex-lexeme
                                    ver (append (abnf::tree->string tree) rest))))))
  :enable (lexeme-cst-okp
           cst-matchp-of-lexeme-when-lexeme-cst-p)
  :use (lexeme-facts
        scalar-value-listp-of-tree->string-when-lexeme-cst-okp
        (:instance lex-lexeme-succeeds-when-whitespace
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance lex-lexeme-succeeds-when-comment
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        (:instance lex-lexeme-succeeds-when-token
                   (tree (car (car (abnf::tree-nonleaf->branches tree)))))
        no-carriage-return-when-lexeme-of-doc-comment
        token-conditions-p-when-lexeme-of-token
        (:instance lexeme-cst-maximal-p-when-same-string
                   (tree0 tree)
                   (tree (car (car (abnf::tree-nonleaf->branches tree))))))
  :disable (abnf::tree->string))

; And the lexeme that the lexer returns has the string of the CST:
; it is a valid lexeme CST (see lexer-correctness),
; the lexer leaves at most the remaining input (see lexer-maximal-munch),
; and the CST is maximal;
; so the lexer leaves exactly the remaining input.

(defruledl nat-listp-of-tree->string-when-lexeme-cst-okp
  (implies (lexeme-cst-okp ver tree)
           (nat-listp (abnf::tree->string tree)))
  :enable (lexeme-cst-okp
           cst-matchp-of-lexeme-when-lexeme-cst-p
           nat-listp-of-tree->string-when-cst-matchp$))

(defruledl rest-of-lex-lexeme-when-lexeme-conditions
  (implies (and (lexeme-cst-okp ver tree)
                (lexeme-cst-maximal-p ver tree rest)
                (lexeme-cst-doc-comment-cr-okp tree)
                (lexeme-cst-unicode-escapes-okp tree)
                (lexeme-cst-float-period-okp ver tree rest)
                (lexeme-cst-reserved-number-okp ver tree rest)
                (lexeme-cst-reserved-prefix-okp tree rest)
                (lexeme-cst-literal-underscore-okp tree rest)
                (lexeme-cst-lifetime-quote-okp tree rest)
                (lexeme-cst-unclosed-comment-okp tree rest)
                (nat-listp rest)
                (unicode::scalar-value-listp rest))
           (and (not (reserrp
                      (mv-nth 0 (lex-lexeme
                                 ver (append (abnf::tree->string tree) rest)))))
                (equal (mv-nth 1 (lex-lexeme
                                  ver (append (abnf::tree->string tree) rest)))
                       rest)))
  :enable (nat-listp-of-tree->string-when-lexeme-cst-okp
           abnf::treep-when-result-not-error)
  :disable (input-decomposition-of-lex-lexeme
            lexeme-cst-okp-of-lex-lexeme
            lexeme-cst-float-period-okp-of-lex-lexeme)
  :use (lex-lexeme-succeeds-when-lexeme-conditions
        (:instance rest-when-maximal-and-candidate
                   (tree2 (mv-nth 0 (lex-lexeme
                                     ver (append (abnf::tree->string tree) rest))))
                   (rest2 (mv-nth 1 (lex-lexeme
                                     ver (append (abnf::tree->string tree) rest)))))
        (:instance lexeme-cst-okp-of-lex-lexeme
                   (input (append (abnf::tree->string tree) rest)))
        (:instance lexeme-cst-float-period-okp-of-lex-lexeme
                   (input (append (abnf::tree->string tree) rest)))
        (:instance input-decomposition-of-lex-lexeme
                   (input (append (abnf::tree->string tree) rest)))
        lex-lexeme-when-lexeme-cst-okp))

; And the lexeme that the lexer returns is the CST:
; the lexer takes exactly the string of the CST,
; and then it returns the CST
; (see lex-lexeme-tree-when-lexeme-cst-okp, in the book about maximal munch).
; That theorem needs the first clause of [SC7] of the CST,
; which is part of the conjunct of the specification
; about the reserved forms of numbers.

(defruledl number-literal-lexeme-cst-p-when-dec-integer-literal-lexeme-cst-p
  (implies (dec-integer-literal-lexeme-cst-p tree)
           (number-literal-lexeme-cst-p tree))
  :enable (dec-integer-literal-lexeme-cst-p
           number-literal-lexeme-cst-p
           abnf::check-tree-nonleaf-2
           abnf::check-tree-nonleaf
           abnf::check-tree-nonleaf?))

(defruledl tree-of-lex-lexeme-when-lexeme-conditions
  (implies (and (lexeme-cst-okp ver tree)
                (lexeme-cst-maximal-p ver tree rest)
                (lexeme-cst-doc-comment-cr-okp tree)
                (lexeme-cst-unicode-escapes-okp tree)
                (lexeme-cst-float-period-okp ver tree rest)
                (lexeme-cst-reserved-number-okp ver tree rest)
                (lexeme-cst-reserved-prefix-okp tree rest)
                (lexeme-cst-literal-underscore-okp tree rest)
                (lexeme-cst-lifetime-quote-okp tree rest)
                (lexeme-cst-unclosed-comment-okp tree rest)
                (nat-listp rest)
                (unicode::scalar-value-listp rest))
           (equal (mv-nth 0 (lex-lexeme
                             ver (append (abnf::tree->string tree) rest)))
                  (abnf::tree-fix tree)))
  :enable (lexeme-cst-reserved-number-okp
           lexeme-cst-okp
           number-literal-lexeme-cst-p-when-dec-integer-literal-lexeme-cst-p)
  :use (rest-of-lex-lexeme-when-lexeme-conditions
        lex-lexeme-tree-when-lexeme-cst-okp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; All the lexemes.

; The lexer lexes one lexeme after another.
; On an input with a correct lexing, it takes the first lexeme of the lexing
; and goes on from the input after it, of which
; the other lexemes are a correct lexing: so it takes the whole input,
; and the lexemes that it returns are the ones of the lexing.

(defruledl nthcdr-of-1+-len
  (implies (consp y)
           (equal (nthcdr (+ 1 (len x)) y)
                  (nthcdr (len x) (cdr y))))
  :enable (nthcdr zp fix)
  :expand ((nthcdr (+ 1 (len x)) y)))

(defruledl append-of-prefix-and-nthcdr
  (implies (and (prefixp x y)
                (true-listp x))
           (equal (append x (nthcdr (len x) y))
                  y))
  :induct (two-lists-induction x y)
  :enable (prefixp append len nthcdr-of-1+-len)
  :disable acl2::len-of-cdr)

; An input with a correct lexing consists of Unicode scalar values,
; since the lexemes do and they cover the input.

(defruledl scalar-value-listp-when-prefix-and-rest
  (implies (and (prefixp x y)
                (unicode::scalar-value-listp x)
                (unicode::scalar-value-listp (nthcdr (len x) y)))
           (unicode::scalar-value-listp y))
  :induct (two-lists-induction x y)
  :enable (prefixp len nthcdr-of-1+-len)
  :disable acl2::len-of-cdr)

(defruledl scalar-value-listp-when-lexing-okp
  (implies (and (lexing-okp ver trees input)
                (nat-listp input))
           (unicode::scalar-value-listp input))
  :induct (lexing-okp ver trees input)
  :enable (lexing-okp
           scalar-value-listp-of-tree->string-when-lexeme-cst-okp)
  :hints ('(:use ((:instance
                   scalar-value-listp-when-prefix-and-rest
                   (x (abnf::tree->string (car (abnf::tree-list-fix trees))))
                   (y input))))))

(defruledl lex-*-lexeme-when-lexing-okp
  (implies (and (lexing-okp ver trees input)
                (nat-listp input))
           (not (consp (mv-nth 1 (lex-*-lexeme ver input)))))
  :induct (lexing-okp ver trees input)
  :enable (lexing-okp
           nat-listp-of-tree->string-when-lexeme-cst-okp
           append-of-prefix-and-nthcdr)
  :expand ((lex-*-lexeme ver input))
  :hints ('(:use ((:instance
                   rest-of-lex-lexeme-when-lexeme-conditions
                   (tree (car (abnf::tree-list-fix trees)))
                   (rest (nthcdr (len (abnf::tree->string
                                       (car (abnf::tree-list-fix trees))))
                                 input)))
                  (:instance
                   scalar-value-listp-when-lexing-okp
                   (trees (cdr (abnf::tree-list-fix trees)))
                   (input (nthcdr (len (abnf::tree->string
                                        (car (abnf::tree-list-fix trees))))
                                  input)))))))

; The lexer takes no lexeme from the empty input,
; which ends the lexing.
; The version of Unicode is a variable here,
; so the lexer is not evaluated on that input.

(defruledl reserrp-of-lex-lexeme-of-nil
  (reserrp (mv-nth 0 (lex-lexeme ver nil)))
  :use (:instance len-of-lex-lexeme-< (input nil)))

(defruledl trees-of-lex-*-lexeme-when-lexing-okp
  (implies (and (lexing-okp ver trees input)
                (nat-listp input))
           (equal (mv-nth 0 (lex-*-lexeme ver input))
                  (abnf::tree-list-fix trees)))
  :induct (lexing-okp ver trees input)
  :enable (lexing-okp
           nat-listp-of-tree->string-when-lexeme-cst-okp
           append-of-prefix-and-nthcdr
           reserrp-of-lex-lexeme-of-nil)
  :expand ((lex-*-lexeme ver input)
           (lex-*-lexeme ver nil))
  :hints ('(:use ((:instance
                   rest-of-lex-lexeme-when-lexeme-conditions
                   (tree (car (abnf::tree-list-fix trees)))
                   (rest (nthcdr (len (abnf::tree->string
                                       (car (abnf::tree-list-fix trees))))
                                 input)))
                  (:instance
                   tree-of-lex-lexeme-when-lexeme-conditions
                   (tree (car (abnf::tree-list-fix trees)))
                   (rest (nthcdr (len (abnf::tree->string
                                       (car (abnf::tree-list-fix trees))))
                                 input)))
                  (:instance
                   scalar-value-listp-when-lexing-okp
                   (trees (cdr (abnf::tree-list-fix trees)))
                   (input (nthcdr (len (abnf::tree->string
                                        (car (abnf::tree-list-fix trees))))
                                  input)))))))

(defrule lexemize-rust-succeeds-when-lexing-okp
  :short "The lexer succeeds on every input that has a correct lexing."
  :long
  (xdoc::topstring
   (xdoc::p
    "If some list of lexeme CSTs satisfies the specification
     @(tsee lexing-okp) for an input,
     then @(tsee lexemize-rust) does not fail on that input.
     The theorem has no hypothesis on the input:
     an input that has a correct lexing
     consists of Unicode scalar values,
     because the lexemes cover it and their characters are such
     (see @(tsee scalar-value-listp-of-tree->string-when-cst-matchp$)).")
   (xdoc::p
    "With @(tsee lexing-okp-of-lexemize-rust),
     which says that the result of the lexer, when it does not fail,
     is a correct lexing,
     this gives that the lexer succeeds on exactly the inputs
     that have a correct lexing.")
   (xdoc::p
    "The proof is by cases on the kind of the first lexeme
     of the given lexing,
     with the conjuncts of the specification for that lexeme:
     see @('lex-lexeme-succeeds-when-lexeme-conditions').
     Each way in which the lexer fails
     contradicts one of them.
     Either a side condition that rejects an input
     ([SC3], [SC7], [SC8], [SC9], [SC11], [SC12], [SC16]) does not hold,
     or the lexeme is not maximal [SC1]:
     then a longer valid lexeme CST is exhibited,
     made from what the lexer has lexed when it fails."))
  (implies (lexing-okp ver trees input)
           (not (reserrp (lexemize-rust ver input))))
  :enable (lexemize-rust
           abnf::not-reserrp-when-tree-listp)
  :use (:instance lex-*-lexeme-when-lexing-okp
                  (input (nat-list-fix input))))

(defrule lexeme-cst-list->strings-of-lexemize-rust-when-lexing-okp
  :short "The lexer returns the lexemes of every correct lexing of its input,
          as to their strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a list of lexeme CSTs satisfies the specification
     @(tsee lexing-okp) for an input,
     then the lexemes that @(tsee lexemize-rust) returns
     have the same strings, in the same order
     (see @(tsee lexeme-cst-list->strings)).
     This follows from the theorem that the lexer succeeds,
     @(tsee lexemize-rust-succeeds-when-lexing-okp);
     from the theorem that its result is a correct lexing,
     @(tsee lexing-okp-of-lexemize-rust);
     and from the uniqueness of correct lexings,
     @(tsee equal-of-lexeme-cst-list->strings-when-lexing-okp).")
   (xdoc::p
    "This is about the strings of the CSTs.
     The CSTs themselves are the same too:
     see @(tsee lexemize-rust-when-lexing-okp)."))
  (implies (lexing-okp ver trees input)
           (equal (lexeme-cst-list->strings (lexemize-rust ver input))
                  (lexeme-cst-list->strings trees)))
  :use (lexemize-rust-succeeds-when-lexing-okp
        lexing-okp-of-lexemize-rust
        (:instance equal-of-lexeme-cst-list->strings-when-lexing-okp
                   (trees1 (lexemize-rust ver input))
                   (trees2 trees)))
  :disable (lexemize-rust-succeeds-when-lexing-okp
            lexing-okp-of-lexemize-rust))

; The list of CSTs is a free variable of this theorem as a rewrite rule,
; so the theorem is disabled.

(defruled lexemize-rust-when-lexing-okp
  :short "The lexer returns every correct lexing of its input."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a list of lexeme CSTs satisfies the specification
     @(tsee lexing-okp) for an input,
     then @(tsee lexemize-rust) returns that list
     (the list as fixed by @('abnf::tree-list-fix'),
     since the specification fixes its arguments).
     So the specification determines the lexeme CSTs of an input,
     and not just their strings:
     an input has at most one correct lexing
     (see @(tsee equal-of-tree-list-fix-when-lexing-okp)),
     and the lexical grammar, with its side conditions, is not ambiguous.")
   (xdoc::p
    "The proof is by induction on the lexing.
     On the string of the first lexeme followed by the rest of the input,
     the lexer succeeds and takes exactly that string
     (see @(tsee lexemize-rust-succeeds-when-lexing-okp));
     and when the lexer takes exactly the string of a valid lexeme CST,
     it returns that CST
     (see @(tsee lex-lexeme-tree-when-lexeme-cst-okp)).
     The latter rests on a theorem of the same form
     for each lexing function:
     see @(see lexer-tree-completeness)."))
  (implies (lexing-okp ver trees input)
           (equal (lexemize-rust ver input)
                  (abnf::tree-list-fix trees)))
  :enable (lexemize-rust)
  :use ((:instance lex-*-lexeme-when-lexing-okp
                   (input (nat-list-fix input)))
        (:instance trees-of-lex-*-lexeme-when-lexing-okp
                   (input (nat-list-fix input)))))

(defrule equal-of-tree-list-fix-when-lexing-okp
  :short "An input has at most one correct lexing."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two lists of lexeme CSTs that satisfy the specification
     @(tsee lexing-okp) for the same input are the same list:
     each is the list that the lexer returns
     (see @(tsee lexemize-rust-when-lexing-okp)).
     The theorem @(tsee equal-of-lexeme-cst-list->strings-when-lexing-okp),
     which is about the strings of the lexemes,
     follows from the specification alone;
     this one goes through the lexer."))
  (implies (and (lexing-okp ver trees1 input)
                (lexing-okp ver trees2 input))
           (equal (abnf::tree-list-fix trees1)
                  (abnf::tree-list-fix trees2)))
  :rule-classes nil
  :use ((:instance lexemize-rust-when-lexing-okp (trees trees1))
        (:instance lexemize-rust-when-lexing-okp (trees trees2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled scalar-value-listp-of-input-when-lexing-okp
  :short "An input that has a correct lexing
          consists of Unicode scalar values."
  :long
  (xdoc::topstring
   (xdoc::p
    "The lexemes of a correct lexing cover the input,
     and the characters of a lexeme CST are Unicode scalar values
     (see @(tsee scalar-value-listp-of-tree->string-when-cst-matchp$)).
     The specification @(tsee lexing-okp) takes its input
     as a list of natural numbers, which this theorem refers to."))
  (implies (lexing-okp ver trees input)
           (unicode::scalar-value-listp (nat-list-fix input)))
  :use (:instance scalar-value-listp-when-lexing-okp
                  (input (nat-list-fix input))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The string of a tree for the content of a raw literal, for the tokenizer.

; The string determines its parts:
; the number k of "#" that start it,
; and the characters between the double quotes,
; which are what is left when k "#" and a double quote
; are taken from each end.
; The tokenizer takes these parts from the string
; (see abs-raw-content-nats);
; this theorem says that they give back the string.
; It follows from the shape of the string, proved above for each kind.

(local (include-book "kestrel/lists-light/take" :dir :system))

(defruledl butlast-of-append-when-short
  (implies (<= (nfix n) (len b))
           (equal (butlast (append a b) n)
                  (append a (butlast b n))))
  :enable (butlast nfix fix))

(defruledl butlast-when-len-at-most
  (implies (<= (len x) (nfix n))
           (equal (butlast x n) nil))
  :enable (butlast nfix))

(defruledl butlast-of-nthcdr-of-raw-content-shape
  (implies (and (natp k)
                (true-listp c))
           (equal (butlast (nthcdr (+ 1 k)
                                   (append (acl2::repeat k a)
                                           (cons q
                                                 (append c
                                                         (cons q
                                                               (acl2::repeat
                                                                k a))))))
                           (+ 1 k))
                  c))
  :enable (butlast-of-append-when-short
           butlast-when-len-at-most
           nfix))

(defruled tree->string-when-raw-content
  (implies (or (cst-matchp tree "raw-string-content")
               (cst-matchp tree "raw-byte-string-content")
               (cst-matchp tree "raw-c-string-content"))
           (b* ((s (abnf::tree->string tree))
                (k (count-leading-hashes s)))
             (equal (append (acl2::repeat k #x23)
                            (cons #x22
                                  (append (butlast (nthcdr (+ 1 k) s) (+ 1 k))
                                          (cons #x22 (acl2::repeat k #x23)))))
                    s)))
  :enable (nat-listp-of-tree->string-when-cst-matchp$)
  :disable (abnf::tree->string)
  :use ((:instance raw-string-content-shape
                   (k (count-leading-hashes (abnf::tree->string tree)))
                   (rest nil))
        (:instance raw-byte-string-content-shape
                   (k (count-leading-hashes (abnf::tree->string tree)))
                   (rest nil))
        (:instance raw-c-string-content-shape
                   (k (count-leading-hashes (abnf::tree->string tree)))
                   (rest nil))
        (:instance butlast-of-nthcdr-of-raw-content-shape
                   (k (count-leading-hashes (abnf::tree->string tree)))
                   (a #x23)
                   (q #x22)
                   (c (abnf::tree-list->string
                       (raw-content-chars
                        (count-leading-hashes (abnf::tree->string tree))
                        tree))))))
