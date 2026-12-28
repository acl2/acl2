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

(include-book "projects/abnf/parsing-tools/primitives-defresult" :dir :system)

(include-book "std/basic/two-nats-measure" :dir :system)
(include-book "std/lists/prefixp" :dir :system)

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

; The :no-function nil is needed because fty::reserrf and fty::reserrf-push
; (used pervasively in this defresult-style book) expand to terms
; that mention __function__, which define binds
; only when :no-function is nil.
(acl2::controlled-configuration :no-function nil)

; These rules bridge the fty::defresult idiom to the underlying types:
; a result that is not an error is a value of the ok type.
; They are needed throughout this book,
; for guard verification and return type theorems.
(local (in-theory (enable acl2::natp-when-result-not-error
                          acl2::nat-listp-when-result-not-error
                          abnf::treep-when-result-not-error
                          abnf::tree-listp-when-result-not-error)))

; These trivial bridges let arithmetic guard obligations
; (rationalp, acl2-numberp, integerp)
; be discharged from natp facts that arrive via rewriting
; (in particular via natp-when-result-not-error above).
; The C lexer (c/syntax/lexer.lisp) defines the same three rules,
; there enabled via per-function guard hints;
; here they are enabled book-wide instead.
(local (defrule rationalp-when-natp
         (implies (natp x) (rationalp x))))
(local (defrule acl2-numberp-when-natp
         (implies (natp x) (acl2-numberp x))))
(local (defrule integerp-when-natp
         (implies (natp x) (integerp x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ lexer
  :parents (syntax-for-tools)
  :short "An executable lexer for Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "The lexer turns a sequence of Unicode scalar values
     (natural numbers; see @(see input-format)
     for how they come from the bytes of a source file)
     into a sequence of lexeme concrete syntax trees (CSTs)
     of the ABNF lexical grammar (see @(see grammar)).
     The lexing functions follow the @(tsee fty::defresult) style
     of the ABNF library's "
    (xdoc::seetopic "abnf::parsing-primitives-defresult"
                    "parsing primitives")
    ": each takes a list of natural numbers as input,
     and returns a CST (or list of CSTs) or an error,
     along with the remaining input.")
   (xdoc::p
    "There is one lexing function per grammar rule,
     plus functions for repetitions and anonymous groups,
     and dispatch functions that choose alternatives by
     looking ahead a few characters.
     The extra-grammatical side conditions
     (see @(see extra-grammatical-restrictions))
     are implemented at their points of relevance:
     [SC2] block comment closing is inherent in
     the recursive structure of the block comment lexing functions;
     [SC3] rejects a doc comment that contains a carriage return,
     once the comment is lexed;
     [SC4] holds because a non-ASCII character
     is taken as a character of an identifier
     only if it has the Unicode property
     @('XID_Start') or @('XID_Continue') that its place requires,
     in a version of Unicode that the lexing functions take
     as their first argument;
     [SC7] makes integer literal lexing commit to
     a radix after @('0b'), @('0o'), or @('0x'),
     and rejects a literal with a radix prefix that continues like
     a float literal or with a character of an identifier,
     and an exponent without digits;
     [SC8] rejects an identifier, or a lone underscore,
     immediately followed by @('#'), a single quote, or a double quote,
     and a lifetime other than a raw one immediately followed by @('#');
     [SC9] rejects unicode escapes that do not denote
     Unicode scalar values (or that denote NUL, in C strings);
     [SC10] ends a raw literal at its first terminator
     and bounds the number of @('#') delimiting it;
     [SC11] rejects a character or string literal
     immediately followed by an underscore;
     [SC12] rejects a lifetime
     immediately followed by a single quote;
     [SC13] holds because the whitespace of a string continuation
     is lexed by a greedy repetition;
     and [SC14] lets a period after a decimal literal
     belong to a float literal only if
     no period, underscore, or start of an identifier follows it.
     Maximal munch [SC1] is implemented by
     greedy repetitions and longest-first dispatch.")
   (xdoc::p
    "Lexing is edition-independent:
     the grammar has a single @('identifier-or-keyword') rule,
     and the edition-dependent classification of keywords [SC6]
     happens in the tokenizer, which maps lexeme CSTs to tokens.
     Lexing depends on the version of Rust
     only through the version of Unicode,
     which says which characters an identifier may have [SC4]
     and which the tokenizer gives to the lexer
     (see @(tsee identifier-unicode-version)).
     The functions that do not lex an identifier,
     a lifetime, or the suffix of a literal,
     nor look ahead for one,
     do not take the version of Unicode.")
   (xdoc::p
    "Two side conditions that reject an input
     are not checked here but in the tokenizer,
     so the lexer accepts what they reject:
     a raw identifier or a raw lifetime
     named @('crate'), @('self'), @('super'), or @('Self') [SC5],
     which is an error in both supported editions, 2021 and 2024;
     and a @('#') immediately followed by
     another @('#') or by a double quote [SC15],
     which is an error in edition 2024 only.
     Accordingly, the specification of the lexer, @(tsee lexing-okp),
     does not include these two conditions;
     @(tsee lexing-in-edition-okp) adds them.")
   (xdoc::p
    "Each lexing function comes with several kinds of theorems:
     linear rules bounding the length of the remaining input;
     input decomposition theorems, saying that
     the string at the fringe of the returned CST
     followed by the remaining input
     is the original input;
     and grammar soundness theorems, saying that
     the returned CST is terminated and matches the grammar rule
     (stated via the @('cst-matchp') predicates
     generated by @(tsee abnf::deftreeops),
     with separate terminatedness theorems
     in the form needed to compose the proofs).
     That lexing results satisfy
     the declarative specification @(tsee lexing-okp)
     is proved in @(see lexer-correctness)
     and, for maximal munch [SC1], in @(see lexer-maximal-munch).
     That the lexer succeeds on every input
     that has a lexing satisfying that specification
     is proved in @(see lexer-completeness).")
   (xdoc::p
    "The lexer aims at being clearly correct rather than fast;
     a faster lexer (e.g. using a stobj for the input)
     can later be proved equivalent to this one.")
   (xdoc::h3 "Validation against rustc")
   (xdoc::p
    "The theorems above
     relate the lexer to our grammar and its side conditions.
     That the grammar and the side conditions describe
     the inputs that rustc lexes is not something to prove:
     it is tested, by comparing the lexer and the tokenizer
     with rustc on the same inputs.
     The comparison is with the lexing stage of rustc alone:
     an input that rustc rejects while lexing it,
     like @('0b12') or @('1e'), must fail here;
     and an input that rustc rejects only later,
     like @('\"a\"b'), a string literal with a suffix, must lex here.
     See @(see differential-testing)
     for how the comparison is made and what it has found."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection parsing-primitive-theorems
  :short "Additional theorems about the ABNF parsing primitives."
  :long
  (xdoc::topstring
   (xdoc::p
    "The "
    (xdoc::seetopic "abnf::parsing-primitives-defresult"
                    "parsing primitives")
    " come with linear rules about the length of the remaining input,
     but not with input decomposition, tree matching, or terminatedness
     theorems, which our lexing functions need;
     we supply them here.
     These are candidates for adding to the ABNF library itself."))

  ;; result/value disjointness:

  (defruled not-reserrp-when-treep
    (implies (abnf::treep x)
             (not (reserrp x)))
    :enable (abnf::treep reserrp))

  ;; input decomposition:

  (defruled input-decomposition-of-parse-next
    (b* (((mv nat? rest-input) (abnf::parse-next input)))
      (implies (not (reserrp nat?))
               (equal (cons nat? rest-input)
                      (nat-list-fix input))))
    :enable abnf::parse-next)

  (defruled input-decomposition-of-parse-direct
    (b* (((mv tree rest-input) (abnf::parse-direct nats input)))
      (implies (not (reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-direct
             abnf::tree->string
             input-decomposition-of-parse-direct-aux
             acl2::nat-listp-when-result-not-error)
    :prep-lemmas
    ((defruled input-decomposition-of-parse-direct-aux
       (b* (((mv nats1 rest-input) (abnf::parse-direct-aux nats input)))
         (implies (not (reserrp nats1))
                  (equal (append nats1 rest-input)
                         (nat-list-fix input))))
       :induct t
       :enable (abnf::parse-direct-aux
                abnf::parse-next))))

  (defruled input-decomposition-of-parse-range
    (b* (((mv tree rest-input) (abnf::parse-range min max input)))
      (implies (not (reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-range
             abnf::parse-next
             abnf::tree->string))

  (defruled input-decomposition-of-parse-ichars
    (b* (((mv tree rest-input) (abnf::parse-ichars chars input)))
      (implies (not (reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-ichars
             abnf::tree->string
             input-decomposition-of-parse-ichars-aux
             acl2::nat-listp-when-result-not-error)
    :prep-lemmas
    ((defruled input-decomposition-of-parse-ichars-aux
       (b* (((mv nats rest-input) (abnf::parse-ichars-aux chars input)))
         (implies (not (reserrp nats))
                  (equal (append nats rest-input)
                         (nat-list-fix input))))
       :induct t
       :enable (abnf::parse-ichars-aux
                abnf::parse-next))))

  (defruled input-decomposition-of-parse-schars
    (b* (((mv tree rest-input) (abnf::parse-schars chars input)))
      (implies (not (reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-schars
             abnf::tree->string
             input-decomposition-of-parse-schars-aux
             acl2::nat-listp-when-result-not-error)
    :prep-lemmas
    ((defruled input-decomposition-of-parse-schars-aux
       (b* (((mv nats rest-input) (abnf::parse-schars-aux chars input)))
         (implies (not (reserrp nats))
                  (equal (append nats rest-input)
                         (nat-list-fix input))))
       :induct t
       :enable (abnf::parse-schars-aux
                abnf::parse-next))))

  ;; tree matching:

  (defruled tree-match-of-parse-range
    (b* (((mv tree &) (abnf::parse-range min max input)))
      (implies (not (reserrp tree))
               (abnf::tree-match-element-p
                tree
                (abnf::element-num-val (abnf::num-val-range base min max))
                rules)))
    :enable (abnf::parse-range
             abnf::parse-next
             abnf::tree-match-element-p
             abnf::tree-match-num-val-p))

  (defruled tree-match-of-parse-ichars
    (b* (((mv tree &) (abnf::parse-ichars chars input)))
      (implies (not (reserrp tree))
               (abnf::tree-match-element-p
                tree
                (abnf::element-char-val
                 (abnf::char-val-insensitive iprefix chars))
                rules)))
    :enable (abnf::parse-ichars
             abnf::tree-match-element-p
             abnf::tree-match-char-val-p
             tree-match-of-parse-ichars-aux)
    :prep-lemmas
    ((defruled tree-match-of-parse-ichars-aux
       (b* (((mv nats &) (abnf::parse-ichars-aux chars input)))
         (implies (not (reserrp nats))
                  (abnf::nats-match-insensitive-chars-p nats chars)))
       :induct t
       :enable (abnf::parse-ichars-aux
                abnf::nats-match-insensitive-chars-p))))

  (defruled tree-match-of-parse-schars
    (b* (((mv tree &) (abnf::parse-schars chars input)))
      (implies (not (reserrp tree))
               (abnf::tree-match-element-p
                tree
                (abnf::element-char-val (abnf::char-val-sensitive chars))
                rules)))
    :enable (abnf::parse-schars
             abnf::tree-match-element-p
             abnf::tree-match-char-val-p
             tree-match-of-parse-schars-aux)
    :prep-lemmas
    ((defruled tree-match-of-parse-schars-aux
       (b* (((mv nats &) (abnf::parse-schars-aux chars input)))
         (implies (not (reserrp nats))
                  (abnf::nats-match-sensitive-chars-p nats chars)))
       :induct t
       :enable (abnf::parse-schars-aux
                abnf::nats-match-sensitive-chars-p))))

  ;; The -elem variants have an (equal elem ...) hypothesis
  ;; relieved by evaluation, for the same reason as
  ;; the -elem variants in tree-construction-theorems (which see).

  (defruled tree-match-of-parse-ichars-elem
    (b* (((mv tree &) (abnf::parse-ichars chars input)))
      (implies (and (equal elem
                           (abnf::element-char-val
                            (abnf::char-val-insensitive nil chars)))
                    (not (reserrp tree)))
               (abnf::tree-match-element-p tree elem rules)))
    :hints (("Goal" :use (:instance tree-match-of-parse-ichars
                                    (iprefix nil))
                    :in-theory (theory 'acl2::minimal-theory))))

  (defruled tree-match-of-parse-schars-elem
    (b* (((mv tree &) (abnf::parse-schars chars input)))
      (implies (and (equal elem
                           (abnf::element-char-val
                            (abnf::char-val-sensitive chars)))
                    (not (reserrp tree)))
               (abnf::tree-match-element-p tree elem rules)))
    :hints (("Goal" :use tree-match-of-parse-schars
                    :in-theory (theory 'acl2::minimal-theory))))

  ;; terminatedness:

  (defruled tree-terminatedp-of-parse-range
    (b* (((mv tree &) (abnf::parse-range min max input)))
      (implies (not (reserrp tree))
               (abnf::tree-terminatedp tree)))
    :enable (abnf::parse-range
             abnf::tree-terminatedp))

  (defruled tree-terminatedp-of-parse-ichars
    (b* (((mv tree &) (abnf::parse-ichars chars input)))
      (implies (not (reserrp tree))
               (abnf::tree-terminatedp tree)))
    :enable (abnf::parse-ichars
             abnf::tree-terminatedp))

  (defruled tree-terminatedp-of-parse-schars
    (b* (((mv tree &) (abnf::parse-schars chars input)))
      (implies (not (reserrp tree))
               (abnf::tree-terminatedp tree)))
    :enable (abnf::parse-schars
             abnf::tree-terminatedp)))

(local (in-theory (enable not-reserrp-when-treep)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection tree-construction-theorems
  :short "Theorems for building CSTs that match grammar elements."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems generated by @(tsee abnf::deftreeops)
     go in the destruction direction:
     from a tree matching a rule name
     to properties of its constituents.
     The lexing functions need the construction direction:
     a non-leaf tree matches a rule name (or group or option element)
     if its branches match the corresponding alternation.
     This is essentially the definition of
     @(tsee abnf::tree-match-element-p),
     specialized to our grammar.")
   (xdoc::p
    "The @('-elem') variants have an @('(equal elem ...)') hypothesis
     instead of an element constructor in the conclusion:
     in proofs about the lexing functions,
     the element appears as a quoted constant
     (the @('cst-matchp') predicates expand to
     constant elements parsed from
     the ABNF concrete syntax notation),
     which does not unify with a constructor term;
     the hypothesis is instead relieved by evaluation.
     These theorems are also candidates for
     @(tsee abnf::deftreeops) to generate."))

  (defruled tree-match-of-make-tree-nonleaf
    (implies (and (abnf::rulenamep rulename)
                  (abnf::tree-list-list-match-alternation-p
                   branches
                   (abnf::lookup-rulename rulename *lexical-grammar*)
                   *lexical-grammar*))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? rulename
                                       :branches branches)
              (abnf::element-rulename rulename)
              *lexical-grammar*))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf rulename branches)
              (abnf::element-rulename rulename)
              *lexical-grammar*)))

  (defruled tree-match-of-make-tree-nonleaf-elem
    (implies (and (abnf::rulenamep rulename)
                  (equal elem (abnf::element-rulename rulename))
                  (abnf::tree-list-list-match-alternation-p
                   branches
                   (abnf::lookup-rulename rulename *lexical-grammar*)
                   *lexical-grammar*))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? rulename
                                       :branches branches)
              elem
              *lexical-grammar*))
    :hints (("Goal" :use tree-match-of-make-tree-nonleaf
                    :in-theory (theory 'acl2::minimal-theory))))

  (defruled tree-match-of-make-tree-nonleaf-group
    (implies (abnf::tree-list-list-match-alternation-p
              branches alt *lexical-grammar*)
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              (abnf::element-group alt)
              *lexical-grammar*))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf nil branches)
              (abnf::element-group alt)
              *lexical-grammar*)))

  (defruled tree-match-of-make-tree-nonleaf-group-elem
    (implies (and (equal (abnf::element-kind elem) :group)
                  (abnf::tree-list-list-match-alternation-p
                   branches
                   (abnf::element-group->get elem)
                   *lexical-grammar*))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              elem
              *lexical-grammar*))
    :use (:instance tree-match-of-make-tree-nonleaf-group
                    (alt (abnf::element-group->get elem))))

  (defruled tree-match-of-make-tree-nonleaf-option
    (implies (or (abnf::tree-list-list-match-alternation-p
                  branches alt *lexical-grammar*)
                 (equal branches nil))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              (abnf::element-option alt)
              *lexical-grammar*))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf nil branches)
              (abnf::element-option alt)
              *lexical-grammar*)
             (abnf::tree-match-element-p
              '(:nonleaf nil nil)
              (abnf::element-option alt)
              *lexical-grammar*)))

  (defruled tree-match-of-make-tree-nonleaf-option-elem
    (implies (and (equal (abnf::element-kind elem) :option)
                  (or (abnf::tree-list-list-match-alternation-p
                       branches
                       (abnf::element-option->get elem)
                       *lexical-grammar*)
                      (equal branches nil)))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              elem
              *lexical-grammar*))
    :use (:instance tree-match-of-make-tree-nonleaf-option
                    (alt (abnf::element-option->get elem)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cst-matchp-bridge-theorems
  :short "Theorems bridging the @('cst-matchp') predicates
          to their tree matching content."
  :long
  (xdoc::topstring
   (xdoc::p
    "A lexing function's grammar soundness theorem
     states @('cst-matchp') of the returned tree,
     which conjoins terminatedness and matching.
     A caller's soundness proof needs the matching conjunct
     in @(tsee abnf::tree-match-element-p) form,
     because that is the form in which the obligation arises
     when unfolding the matching of the caller's larger tree.
     These rules extract the conjuncts by backchaining."))

  (defruled tree-match-element-p-when-cst-matchp$
    (implies (cst-matchp$ tree elem)
             (abnf::tree-match-element-p tree elem *lexical-grammar*))
    :enable cst-matchp$)

  (defruled tree-list-match-repetition-p-when-cst-list-rep-matchp$
    (implies (cst-list-rep-matchp$ trees rep)
             (abnf::tree-list-match-repetition-p trees
                                                 rep
                                                 *lexical-grammar*))
    :enable cst-list-rep-matchp$)

  (defruled tree-list-match-element-p-when-cst-list-elem-matchp$
    (implies (cst-list-elem-matchp$ trees elem)
             (abnf::tree-list-match-element-p trees
                                              elem
                                              *lexical-grammar*))
    :enable cst-list-elem-matchp$))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection def-lex-char-class
  :short "Event macro to define a lexing function for
          a character class rule."
  :long
  (xdoc::topstring
   (xdoc::p
    "Several rules of the lexical grammar are character classes:
     alternations of single-character numeric values (and ranges).
     Their lexing functions are all instances of one pattern:
     read the next character,
     check that it satisfies the class condition,
     and build a CST with the character as a terminal leaf.
     This macro generates the lexing function and its theorems
     from the rule name and the class condition
     (a term over the variable @('nat')).
     With @(':ver t'), the condition may also refer to
     the variable @('ver'), a version of Unicode,
     which the function then takes as its first argument.")
   (xdoc::p
    "The generated theorems are the standard ones
     (see @(see lexer)):
     length bounds, input decomposition,
     terminatedness, and grammar soundness."))

  (defmacro def-lex-char-class (rulename condition &key ver)
    (b* ((fn-name (acl2::packn-pos (list 'lex- (acl2::string-upcase rulename))
                                   'lex-whitespace-char))
         (ver-formals (and ver '((ver unicode::versionp))))
         (len<=-thm (acl2::packn-pos (list 'len-of- fn-name '-<=) fn-name))
         (len<-thm (acl2::packn-pos (list 'len-of- fn-name '-<) fn-name))
         (decomp-thm (acl2::packn-pos (list 'input-decomposition-of- fn-name)
                                      fn-name))
         (term-thm (acl2::packn-pos (list 'tree-terminatedp-of- fn-name)
                                    fn-name))
         (match-thm (acl2::packn-pos (list 'cst-matchp-of- fn-name) fn-name)))
      `(define ,fn-name (,@ver-formals (input nat-listp))
         :returns (mv (tree abnf::tree-resultp)
                      (rest-input nat-listp))
         :short ,(acl2::concatenate 'acl2::string "Lex a @('" rulename "').")
         (b* (((mv nat? input1) (abnf::parse-next input))
              ((when (reserrp nat?))
               (mv (reserrf-push nat?) (nat-list-fix input)))
              (nat (lnfix nat?))
              ((unless ,condition)
               (mv (reserrf (list :found nat :required ,rulename))
                   (nat-list-fix input))))
           (mv (abnf::make-tree-nonleaf
                :rulename? (abnf::rulename ,rulename)
                :branches (list (list (abnf::tree-leafterm (list nat)))))
               input1))
         ///
         (defret ,len<=-thm
           (<= (len rest-input) (len input))
           :rule-classes :linear)
         (defret ,len<-thm
           (implies (not (reserrp tree))
                    (< (len rest-input) (len input)))
           :rule-classes :linear)
         (defret ,decomp-thm
           (implies (not (reserrp tree))
                    (equal (append (abnf::tree->string tree) rest-input)
                           (nat-list-fix input)))
           :hints (("Goal" :in-theory (enable abnf::parse-next
                                              abnf::tree->string))))
         (defret ,match-thm
           (implies (not (reserrp tree))
                    (cst-matchp tree ,rulename))
           :hints (("Goal"
                    :in-theory
                    (enable abnf::parse-next
                            cst-matchp
                            tree-match-of-make-tree-nonleaf-elem
                            abnf::tree-terminatedp
                            abnf::tree-list-terminatedp
                            abnf::tree-list-list-terminatedp
                            abnf::tree-list-list-match-alternation-p
                            abnf::tree-list-list-match-concatenation-p
                            abnf::tree-list-match-repetition-p
                            abnf::tree-match-element-p
                            abnf::tree-match-num-val-p))))
         (defret ,term-thm
           (implies (not (reserrp tree))
                    (abnf::tree-terminatedp tree))
           :hints (("Goal" :use ,match-thm
                           :in-theory (enable cst-matchp))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(def-lex-char-class "whitespace-char"
  (or (eql nat #x9) ; horizontal tab
      (eql nat #xa) ; line feed
      (eql nat #xb) ; vertical tab
      (eql nat #xc) ; form feed
      (eql nat #xd) ; carriage return
      (eql nat #x20) ; space
      (eql nat #x85) ; next line
      (eql nat #x200e) ; left-to-right mark
      (eql nat #x200f) ; right-to-left mark
      (eql nat #x2028) ; line separator
      (eql nat #x2029))) ; paragraph separator

(def-lex-char-class "ascii-letter"
  (or (and (<= #x41 nat) (<= nat #x5a))
      (and (<= #x61 nat) (<= nat #x7a))))

(def-lex-char-class "ascii-letter-no-e"
  (or (and (<= #x41 nat) (<= nat #x44))
      (and (<= #x46 nat) (<= nat #x5a))
      (and (<= #x61 nat) (<= nat #x64))
      (and (<= #x66 nat) (<= nat #x7a))))

(def-lex-char-class "ascii-letter-no-hex-digit"
  (or (and (<= #x47 nat) (<= nat #x5a))
      (and (<= #x67 nat) (<= nat #x7a))))

; The two rules for the non-ASCII characters of identifiers
; allow every non-ASCII character;
; the side condition [SC4] requires the Unicode property
; XID_Start of a character of the first rule,
; and XID_Continue of a character of the second,
; in the version of Unicode that the lexing functions take.
; The lexing functions test the range of the rule first,
; and then the property, which is looked up in a table.
; A character without the property is not an error here:
; the function fails, and then its caller ends the identifier
; before that character, or tries something else.

(defrulel code-point-p-when-natp-and-at-most-10ffff
  (implies (and (natp nat)
                (<= nat #x10ffff))
           (unicode::code-point-p nat))
  :enable unicode::code-point-p)

(def-lex-char-class "non-ascii-identifier-start"
  (and (or (and (<= #x80 nat) (<= nat #xd7ff))
           (and (<= #xe000 nat) (<= nat #x10ffff)))
       (unicode::xid-start-p nat ver))
  :ver t)

(def-lex-char-class "non-ascii-identifier-continue"
  (and (or (and (<= #x80 nat) (<= nat #xd7ff))
           (and (<= #xe000 nat) (<= nat #x10ffff)))
       (unicode::xid-continue-p nat ver))
  :ver t)

(def-lex-char-class "dec-digit"
  (and (<= #x30 nat) (<= nat #x39)))

(def-lex-char-class "bin-digit"
  (and (<= #x30 nat) (<= nat #x31)))

(def-lex-char-class "oct-digit"
  (and (<= #x30 nat) (<= nat #x37)))

(def-lex-char-class "not-lf"
  (or (<= nat #x9)
      (and (<= #xb nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "not-slash-bang-lf"
  (or (<= nat #x9)
      (and (<= #xb nat) (<= nat #x20))
      (and (<= #x22 nat) (<= nat #x2e))
      (and (<= #x30 nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "not-slash-lf"
  (or (<= nat #x9)
      (and (<= #xb nat) (<= nat #x2e))
      (and (<= #x30 nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "not-star-slash"
  (or (<= nat #x29)
      (and (<= #x2b nat) (<= nat #x2e))
      (and (<= #x30 nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "not-star-bang-slash"
  (or (<= nat #x20)
      (and (<= #x22 nat) (<= nat #x29))
      (and (<= #x2b nat) (<= nat #x2e))
      (and (<= #x30 nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-hex-digit ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('hex-digit')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This rule is not a plain character class:
     its first alternative is the rule name @('dec-digit'),
     so for a decimal digit the CST has a @('dec-digit') subtree."))
  (b* (((mv tree1 input1) (lex-dec-digit input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "hex-digit")
             :branches (list (list tree1)))
            input1))
       ((mv nat? input1) (abnf::parse-next input))
       ((when (reserrp nat?))
        (mv (reserrf-push nat?) (nat-list-fix input)))
       (nat (lnfix nat?))
       ((unless (or (and (<= #x41 nat) (<= nat #x46))
                    (and (<= #x61 nat) (<= nat #x66))))
        (mv (reserrf (list :found nat :required "hex-digit"))
            (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "hex-digit")
         :branches (list (list (abnf::tree-leafterm (list nat)))))
        input1))
  ///

  (defret len-of-lex-hex-digit-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-hex-digit-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-hex-digit
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::parse-next
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-hex-digit
    (implies (not (reserrp tree))
             (cst-matchp tree "hex-digit"))
    :hints (("Goal"
             :in-theory
             (enable abnf::parse-next
                     cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-dec-digit
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-match-element-p
                     abnf::tree-match-num-val-p))))

  (defret tree-terminatedp-of-lex-hex-digit
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-hex-digit
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-identifier-start ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('identifier-start')."
  (b* (((mv tree1 input1) (lex-ascii-letter input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "identifier-start")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-non-ascii-identifier-start ver input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "identifier-start")
         :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-identifier-start-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-identifier-start-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-identifier-start
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-identifier-start
    (implies (not (reserrp tree))
             (cst-matchp tree "identifier-start"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-ascii-letter
                     tree-terminatedp-of-lex-non-ascii-identifier-start
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p))))

  (defret tree-terminatedp-of-lex-identifier-start
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-identifier-start
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-identifier-continue ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('identifier-continue')."
  (b* (((mv tree1 input1) (lex-ascii-letter input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "identifier-continue")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-dec-digit input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "identifier-continue")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "_" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "identifier-continue")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-non-ascii-identifier-continue ver input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "identifier-continue")
             :branches (list (list tree1)))
            input1)))
    (mv (reserrf (list :found (list-head-for-error input)
                       :required "identifier-continue"))
        (nat-list-fix input)))
  :prepwork
  ((define list-head-for-error ((input nat-listp))
     :returns (head nat-listp)
     :parents nil
     (if (consp input)
         (list (lnfix (car input)))
       nil)))
  ///

  (defret len-of-lex-identifier-continue-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-identifier-continue-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-identifier-continue
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-identifier-continue
    (implies (not (reserrp tree))
             (cst-matchp tree "identifier-continue"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-ascii-letter
                     tree-terminatedp-of-lex-dec-digit
                     tree-terminatedp-of-lex-non-ascii-identifier-continue
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p))))

  (defret tree-terminatedp-of-lex-identifier-continue
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-identifier-continue
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection def-lex-repetition
  :short "Event macro to define a greedy lexing function for
          a @('*') repetition of an element."
  :long
  (xdoc::topstring
   (xdoc::p
    "Given a lexing function for an element
     (a rule name or an anonymous group),
     this macro generates a lexing function that
     lexes as many instances of the element as possible [SC1],
     returning the list of their CSTs;
     it never fails (zero instances yield @('nil')).
     With @(':ver t'), the lexing function of the element
     takes a version of Unicode as its first argument,
     and so does the generated function.")
   (xdoc::p
    "The generated theorems are the standard ones (see @(see lexer)),
     with the grammar soundness ones in two forms:
     matching of the list against the element
     and against the whole @('*') repetition."))

  (defmacro def-lex-repetition (fn-name elem-fn elem-string rep-string
                                        &key ver)
    (b* ((ver-formals (and ver '((ver unicode::versionp))))
         (ver-args (and ver '(ver)))
         (len<=-thm (acl2::packn-pos (list 'len-of- fn-name '-<=) fn-name))
         (decomp-thm (acl2::packn-pos (list 'input-decomposition-of- fn-name)
                                      fn-name))
         (term-thm (acl2::packn-pos (list 'tree-list-terminatedp-of- fn-name)
                                    fn-name))
         (elem-match-thm (acl2::packn-pos (list 'cst-list-elem-matchp-of-
                                               fn-name)
                                          fn-name))
         (rep-match-thm (acl2::packn-pos (list 'cst-list-rep-matchp-of-
                                              fn-name)
                                         fn-name))
         (callee-match-thm (acl2::packn-pos (list 'cst-matchp-of- elem-fn)
                                            fn-name))
         (callee-term-thm (acl2::packn-pos (list 'tree-terminatedp-of-
                                                elem-fn)
                                           fn-name)))
      `(define ,fn-name (,@ver-formals (input nat-listp))
         :returns (mv (trees abnf::tree-listp)
                      (rest-input nat-listp))
         :short ,(acl2::concatenate 'acl2::string
                                    "Lex a @('" rep-string "').")
         :measure (len input)
         (b* (((mv tree input1) (,elem-fn ,@ver-args input))
              ((when (reserrp tree)) (mv nil (nat-list-fix input)))
              ((mv trees input2) (,fn-name ,@ver-args input1)))
           (mv (cons tree trees) input2))
         ///
         (defret ,len<=-thm
           (<= (len rest-input) (len input))
           :rule-classes :linear
           :hints (("Goal" :induct t :in-theory (enable ,fn-name))))
         (defret ,decomp-thm
           (equal (append (abnf::tree-list->string trees) rest-input)
                  (nat-list-fix input))
           :hints (("Goal"
                    :induct t
                    :in-theory (enable ,fn-name
                                       abnf::tree-list->string))))
         (defret ,term-thm
           (abnf::tree-list-terminatedp trees)
           :hints (("Goal"
                    :induct t
                    :in-theory (enable ,fn-name
                                       ,callee-term-thm
                                       abnf::tree-list-terminatedp))))
         (defret ,elem-match-thm
           (cst-list-elem-matchp trees ,elem-string)
           :hints (("Goal"
                    :induct t
                    :in-theory
                    (enable ,fn-name
                            cst-list-elem-matchp
                            tree-match-element-p-when-cst-matchp$
                            ,callee-match-thm
                            ,callee-term-thm
                            abnf::tree-list-match-element-p
                            abnf::tree-list-terminatedp))))
         (defret ,rep-match-thm
           (cst-list-rep-matchp trees ,rep-string)
           :hints (("Goal"
                    :in-theory
                    (enable cst-list-rep-matchp
                            tree-list-match-element-p-when-cst-list-elem-matchp$
                            abnf::tree-list-match-repetition-p
                            abnf::numrep-match-repeat-range-p))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(def-lex-repetition lex-*-whitespace-char
  lex-whitespace-char "whitespace-char" "*whitespace-char")

(def-lex-repetition lex-*-identifier-continue
  lex-identifier-continue "identifier-continue" "*identifier-continue"
  :ver t)

(def-lex-repetition lex-*-not-lf
  lex-not-lf "not-lf" "*not-lf")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-whitespace ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('whitespace')."
  (b* (((mv tree1 input1) (lex-whitespace-char input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees input2) (lex-*-whitespace-char input1)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "whitespace")
         :branches (list (cons tree1 trees)))
        input2))
  ///

  (defret len-of-lex-whitespace-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-whitespace-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-whitespace
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-whitespace
    (implies (not (reserrp tree))
             (cst-matchp tree "whitespace"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-terminatedp-of-lex-whitespace-char
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-whitespace
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-whitespace
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-identifier-or-keyword ((ver unicode::versionp)
                                   (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('identifier-or-keyword')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two alternatives are dispatched on the first character:
     an ASCII letter starts the first alternative,
     an underscore (which must be followed by
     at least one @('identifier-continue')) the second one.
     A lone underscore is not an identifier
     (it is a punctuation token),
     so if no @('identifier-continue') follows the underscore
     lexing fails here."))
  (b* (((mv tree1 input1) (lex-identifier-start ver input))
       ((when (not (reserrp tree1)))
        (b* (((mv trees2 input2) (lex-*-identifier-continue ver input1)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "identifier-or-keyword")
               :branches (list (list tree1) trees2))
              input2)))
       ((mv tree1 input1) (abnf::parse-ichars "_" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-identifier-continue ver input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv trees3 input3) (lex-*-identifier-continue ver input2)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "identifier-or-keyword")
         :branches (list (list tree1) (cons tree2 trees3)))
        input3))
  ///

  (defret len-of-lex-identifier-or-keyword-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-identifier-or-keyword-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-identifier-or-keyword
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-identifier-or-keyword
    (implies (not (reserrp tree))
             (cst-matchp tree "identifier-or-keyword"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-identifier-start
                     tree-terminatedp-of-lex-identifier-continue
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-identifier-or-keyword
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-identifier-or-keyword
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-raw-identifier ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('raw-identifier')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The [SC5] exclusions
     (a raw identifier must not be
     @('crate'), @('self'), @('super'), or @('Self'))
     are enforced in the tokenizer,
     which inspects the identifier text;
     here we lex any @('r#') followed by
     an @('identifier-or-keyword')."))
  (b* (((mv tree1 input1) (abnf::parse-schars "r#" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-identifier-or-keyword ver input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "raw-identifier")
         :branches (list (list tree1) (list tree2)))
        input2))
  ///

  (defret len-of-lex-raw-identifier-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-raw-identifier-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-raw-identifier
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-raw-identifier
    (implies (not (reserrp tree))
             (cst-matchp tree "raw-identifier"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-identifier-or-keyword
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-raw-identifier
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-raw-identifier
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-raw-lifetime ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('raw-lifetime')."
  :long
  (xdoc::topstring
   (xdoc::p
    "As for raw identifiers,
     the [SC5] exclusions are enforced in the tokenizer."))
  (b* (((mv tree1 input1) (abnf::parse-schars "'r#" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-identifier-or-keyword ver input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "raw-lifetime")
         :branches (list (list tree1) (list tree2)))
        input2))
  ///

  (defret len-of-lex-raw-lifetime-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-raw-lifetime-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-raw-lifetime
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-raw-lifetime
    (implies (not (reserrp tree))
             (cst-matchp tree "raw-lifetime"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-identifier-or-keyword
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-raw-lifetime
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-raw-lifetime
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-lifetime-token ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('lifetime-token')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A raw lifetime is attempted first,
     since its @('r') would otherwise lex
     as the identifier of a shorter lifetime;
     then a single quote followed by an identifier or keyword;
     then the placeholder lifetime @(''_').
     The side conditions [SC8] and [SC12] on what may follow
     are checked by @(tsee lex-token)."))
  (b* ((input (nat-list-fix input))
       ((mv tree input1) (lex-raw-lifetime ver input))
       ((when (not (reserrp tree)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "lifetime-token")
             :branches (list (list tree)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "'" input))
       ((when (reserrp tree1)) (mv (reserrf-push tree1) input))
       ((mv tree2 input2) (lex-identifier-or-keyword ver input1))
       ((when (not (reserrp tree2)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "lifetime-token")
             :branches (list (list tree1) (list tree2)))
            input2))
       ((mv tree input1) (abnf::parse-ichars "'_" input))
       ((when (reserrp tree)) (mv (reserrf-push tree) input)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "lifetime-token")
         :branches (list (list tree)))
        input1))
  ///

  (defret len-of-lex-lifetime-token-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-lifetime-token-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-lifetime-token
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-lifetime-token
    (implies (not (reserrp tree))
             (cst-matchp tree "lifetime-token"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-identifier-or-keyword
                     tree-terminatedp-of-lex-raw-lifetime
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-lifetime-token
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-lifetime-token
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection def-lex-digit/underscore-fns
  :short "Event macros to define the lexing functions for
          the digit-or-underscore groups of the integer literal rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each of the rules
     @('dec-literal'), @('bin-literal'),
     @('oct-literal'), and @('hex-literal')
     uses an anonymous group @('( <radix>-digit / \"_\" )').
     For each radix, we generate
     a lexing function for one group instance, and
     (separately, via @(tsee def-lex-repetition))
     a lexing function for @('*') repetitions of the group."))

  (defmacro def-lex-digit/underscore-group (fn-name digit-fn group-string)
    (b* ((len<=-thm (acl2::packn-pos (list 'len-of- fn-name '-<=) fn-name))
         (len<-thm (acl2::packn-pos (list 'len-of- fn-name '-<) fn-name))
         (decomp-thm (acl2::packn-pos (list 'input-decomposition-of- fn-name)
                                      fn-name))
         (term-thm (acl2::packn-pos (list 'tree-terminatedp-of- fn-name)
                                    fn-name))
         (match-thm (acl2::packn-pos (list 'cst-matchp-of- fn-name) fn-name))
         (digit-match-thm (acl2::packn-pos (list 'cst-matchp-of- digit-fn)
                                           fn-name))
         (digit-term-thm (acl2::packn-pos (list 'tree-terminatedp-of-
                                               digit-fn)
                                          fn-name)))
      `(define ,fn-name ((input nat-listp))
         :returns (mv (tree abnf::tree-resultp)
                      (rest-input nat-listp))
         :short ,(acl2::concatenate 'acl2::string
                                    "Lex a @('" group-string "').")
         (b* (((mv tree1 input1) (,digit-fn input))
              ((when (not (reserrp tree1)))
               (mv (abnf::make-tree-nonleaf
                    :rulename? nil
                    :branches (list (list tree1)))
                   input1))
              ((mv tree1 input1) (abnf::parse-ichars "_" input))
              ((when (reserrp tree1))
               (mv (reserrf-push tree1) (nat-list-fix input))))
           (mv (abnf::make-tree-nonleaf
                :rulename? nil
                :branches (list (list tree1)))
               input1))
         ///
         (defret ,len<=-thm
           (<= (len rest-input) (len input))
           :rule-classes :linear)
         (defret ,len<-thm
           (implies (not (reserrp tree))
                    (< (len rest-input) (len input)))
           :rule-classes :linear)
         (defret ,decomp-thm
           (implies (not (reserrp tree))
                    (equal (append (abnf::tree->string tree) rest-input)
                           (nat-list-fix input)))
           :hints (("Goal"
                    :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))
         (defret ,match-thm
           (implies (not (reserrp tree))
                    (cst-matchp tree ,group-string))
           :hints (("Goal"
                    :in-theory
                    (enable cst-matchp
                            tree-match-of-make-tree-nonleaf-group-elem
                            tree-match-element-p-when-cst-matchp$
                            tree-match-of-parse-ichars-elem
                            tree-terminatedp-of-parse-ichars
                            ,digit-match-thm
                            ,digit-term-thm
                            abnf::tree-terminatedp
                            abnf::tree-list-terminatedp
                            abnf::tree-list-list-terminatedp
                            abnf::tree-list-list-match-alternation-p
                            abnf::tree-list-list-match-concatenation-p
                            abnf::tree-list-match-repetition-p
                            abnf::tree-list-match-element-p
                            abnf::numrep-match-repeat-range-p))))
         (defret ,term-thm
           (implies (not (reserrp tree))
                    (abnf::tree-terminatedp tree))
           :hints (("Goal" :use ,match-thm
                           :in-theory (enable cst-matchp))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(def-lex-digit/underscore-group lex-dec-digit/underscore
  lex-dec-digit "( dec-digit / \"_\" )")

(def-lex-digit/underscore-group lex-bin-digit/underscore
  lex-bin-digit "( bin-digit / \"_\" )")

(def-lex-digit/underscore-group lex-oct-digit/underscore
  lex-oct-digit "( oct-digit / \"_\" )")

(def-lex-digit/underscore-group lex-hex-digit/underscore
  lex-hex-digit "( hex-digit / \"_\" )")

(def-lex-repetition lex-*-dec-digit/underscore
  lex-dec-digit/underscore "( dec-digit / \"_\" )" "*( dec-digit / \"_\" )")

(def-lex-repetition lex-*-bin-digit/underscore
  lex-bin-digit/underscore "( bin-digit / \"_\" )" "*( bin-digit / \"_\" )")

(def-lex-repetition lex-*-oct-digit/underscore
  lex-oct-digit/underscore "( oct-digit / \"_\" )" "*( oct-digit / \"_\" )")

(def-lex-repetition lex-*-hex-digit/underscore
  lex-hex-digit/underscore "( hex-digit / \"_\" )" "*( hex-digit / \"_\" )")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The underscores before the first digit of
; a literal with a radix prefix, and of an exponent.

(define lex-underscore ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('\"_\"') element."
  (b* (((mv tree input1) (abnf::parse-ichars "_" input))
       ((when (reserrp tree))
        (mv (reserrf-push tree) (nat-list-fix input))))
    (mv tree input1))
  ///

  (defret len-of-lex-underscore-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-underscore-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-underscore
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars))))

  (defret cst-matchp-of-lex-underscore
    (implies (not (reserrp tree))
             (cst-matchp tree "\"_\""))
    :hints (("Goal" :in-theory (enable cst-matchp
                                       tree-match-of-parse-ichars-elem
                                       tree-terminatedp-of-parse-ichars))))

  (defret tree-terminatedp-of-lex-underscore
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-underscore
                    :in-theory (enable cst-matchp)))))

(def-lex-repetition lex-*-underscore
  lex-underscore "\"_\"" "*\"_\"")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-dec-literal ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('dec-literal')."
  (b* (((mv tree1 input1) (lex-dec-digit input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-dec-digit/underscore input1)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "dec-literal")
         :branches (list (list tree1) trees2))
        input2))
  ///

  (defret len-of-lex-dec-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-dec-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-dec-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-dec-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "dec-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-terminatedp-of-lex-dec-digit
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-dec-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-dec-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection def-lex-radix-literal
  :short "Event macro to define the lexing functions for
          the radix-prefixed integer literal rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules @('bin-literal'), @('oct-literal'), and @('hex-literal')
     all have the form")
   (xdoc::codeblock
    "x-literal = prefix *\"_\" x-digit *( x-digit / \"_\" )")
   (xdoc::p
    "Lexing commits to the radix after the prefix [SC7]:
     the underscores before the first digit
     are the first repetition,
     the first digit is the mandatory element,
     and everything after it (digits and underscores, greedily)
     is the second repetition.
     If there is no digit, lexing fails
     (e.g. @('0b') and @('0b_') do not lex, per [SC7]).
     If a decimal digit immediately follows the literal
     (e.g. @('0b102')), lexing also fails:
     this is a reserved form [SC7]."))

  (defmacro def-lex-radix-literal (fn-name
                                   prefix-string
                                   rulename
                                   underscores-fn
                                   digit-fn
                                   items-fn)
    (b* ((len<=-thm (acl2::packn-pos (list 'len-of- fn-name '-<=) fn-name))
         (len<-thm (acl2::packn-pos (list 'len-of- fn-name '-<) fn-name))
         (decomp-thm (acl2::packn-pos (list 'input-decomposition-of- fn-name)
                                      fn-name))
         (term-thm (acl2::packn-pos (list 'tree-terminatedp-of- fn-name)
                                    fn-name))
         (match-thm (acl2::packn-pos (list 'cst-matchp-of- fn-name) fn-name))
         (underscores-decomp-thm (acl2::packn-pos
                                  (list 'input-decomposition-of-
                                        underscores-fn)
                                  fn-name))
         (underscores-term-thm (acl2::packn-pos
                                (list 'tree-list-terminatedp-of-
                                      underscores-fn)
                                fn-name))
         (underscores-match-thm (acl2::packn-pos
                                 (list 'cst-list-elem-matchp-of-
                                       underscores-fn)
                                 fn-name))
         (digit-match-thm (acl2::packn-pos (list 'cst-matchp-of- digit-fn)
                                           fn-name))
         (digit-term-thm (acl2::packn-pos (list 'tree-terminatedp-of-
                                               digit-fn)
                                          fn-name))
         (items-rep-match-thm (acl2::packn-pos
                               (list 'cst-list-rep-matchp-of- items-fn)
                               fn-name)))
      `(define ,fn-name ((input nat-listp))
         :returns (mv (tree abnf::tree-resultp)
                      (rest-input nat-listp))
         :short ,(acl2::concatenate 'acl2::string
                                    "Lex a @('" rulename "').")
         (b* (((mv tree-prefix input1) (abnf::parse-schars ,prefix-string
                                                           input))
              ((when (reserrp tree-prefix))
               (mv (reserrf-push tree-prefix) (nat-list-fix input)))
              ((mv trees-lead input2) (,underscores-fn input1))
              ((mv tree-digit input3) (,digit-fn input2))
              ((when (reserrp tree-digit)) ; [SC7]: no digits
               (mv (reserrf (list :no-digits-after ,prefix-string))
                   (nat-list-fix input)))
              ((mv trees-tail input4) (,items-fn input3))
              ((mv tree-probe &) (lex-dec-digit input4))
              ((when (not (reserrp tree-probe))) ; [SC7]: reserved form
               (mv (reserrf (list :decimal-digit-after ,rulename))
                   (nat-list-fix input))))
           (mv (abnf::make-tree-nonleaf
                :rulename? (abnf::rulename ,rulename)
                :branches (list (list tree-prefix)
                                trees-lead
                                (list tree-digit)
                                trees-tail))
               input4))
         ///
         (defret ,len<=-thm
           (<= (len rest-input) (len input))
           :rule-classes :linear)
         (defret ,len<-thm
           (implies (not (reserrp tree))
                    (< (len rest-input) (len input)))
           :rule-classes :linear)
         (defret ,decomp-thm
           (implies (not (reserrp tree))
                    (equal (append (abnf::tree->string tree) rest-input)
                           (nat-list-fix input)))
           :hints (("Goal"
                    :in-theory (enable input-decomposition-of-parse-schars
                                       ,underscores-decomp-thm
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))
         (defret ,match-thm
           (implies (not (reserrp tree))
                    (cst-matchp tree ,rulename))
           :hints (("Goal"
                    :in-theory
                    (enable cst-matchp
                            tree-match-of-make-tree-nonleaf-elem
                            tree-match-element-p-when-cst-matchp$
                            tree-list-match-element-p-when-cst-list-elem-matchp$
                            tree-list-match-repetition-p-when-cst-list-rep-matchp$
                            tree-match-of-parse-schars-elem
                            tree-terminatedp-of-parse-schars
                            ,underscores-term-thm
                            ,underscores-match-thm
                            ,digit-match-thm
                            ,digit-term-thm
                            ,items-rep-match-thm
                            abnf::tree-terminatedp
                            abnf::tree-list-terminatedp
                            abnf::tree-list-list-terminatedp
                            abnf::tree-list-list-match-alternation-p
                            abnf::tree-list-list-match-concatenation-p
                            abnf::tree-list-match-repetition-p
                            abnf::tree-list-match-element-p
                            abnf::numrep-match-repeat-range-p))))
         (defret ,term-thm
           (implies (not (reserrp tree))
                    (abnf::tree-terminatedp tree))
           :hints (("Goal" :use ,match-thm
                           :in-theory (enable cst-matchp))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(def-lex-radix-literal lex-bin-literal
  "0b" "bin-literal"
  lex-*-underscore lex-bin-digit lex-*-bin-digit/underscore)

(def-lex-radix-literal lex-oct-literal
  "0o" "oct-literal"
  lex-*-underscore lex-oct-digit lex-*-oct-digit/underscore)

(def-lex-radix-literal lex-hex-literal
  "0x" "hex-literal"
  lex-*-underscore lex-hex-digit lex-*-hex-digit/underscore)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-suffix-no-e ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('suffix-no-e')."
  (b* (((mv tree1 input1) (lex-ascii-letter-no-e input))
       ((mv tree1 input1) (if (reserrp tree1)
                              (lex-non-ascii-identifier-start ver input)
                            (mv tree1 input1)))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-identifier-continue ver input1)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "suffix-no-e")
         :branches (list (list tree1) trees2))
        input2))
  ///

  (defret len-of-lex-suffix-no-e-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-suffix-no-e-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-suffix-no-e
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-suffix-no-e
    (implies (not (reserrp tree))
             (cst-matchp tree "suffix-no-e"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-terminatedp-of-lex-ascii-letter-no-e
                     tree-terminatedp-of-lex-non-ascii-identifier-start
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-suffix-no-e
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-suffix-no-e
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-suffix-no-hex-digit ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('suffix-no-hex-digit')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the suffix of a hexadecimal literal,
     which does not start with a hexadecimal digit:
     see @(tsee lex-integer-literal)."))
  (b* (((mv tree1 input1) (lex-ascii-letter-no-hex-digit input))
       ((mv tree1 input1) (if (reserrp tree1)
                              (lex-non-ascii-identifier-start ver input)
                            (mv tree1 input1)))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-identifier-continue ver input1)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "suffix-no-hex-digit")
         :branches (list (list tree1) trees2))
        input2))
  ///

  (defret len-of-lex-suffix-no-hex-digit-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-suffix-no-hex-digit-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-suffix-no-hex-digit
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-suffix-no-hex-digit
    (implies (not (reserrp tree))
             (cst-matchp tree "suffix-no-hex-digit"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-terminatedp-of-lex-ascii-letter-no-hex-digit
                     tree-terminatedp-of-lex-non-ascii-identifier-start
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-suffix-no-hex-digit
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-suffix-no-hex-digit
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What ties this macro to this book is its grammar match theorem.
; That theorem is stated with cst-matchp, the predicate that deftreeops
; generates for our lexical grammar, and its proof uses two lemmas of this
; book: tree-match-of-make-tree-nonleaf-option-elem, which mentions our
; grammar but holds for any list of rules, and
; tree-match-element-p-when-cst-matchp$, which follows from the definition
; of cst-matchp$.  So a version for any grammar would take the deftreeops
; prefix and the grammar as parameters.  The generated function, and its
; length and input decomposition theorems, do not depend on the grammar.
;
; The macro also assumes that the function for the content of the option
; has the theorems that the lexing functions of this book have, under the
; names used here: input-decomposition-of-..., cst-matchp-of-..., and
; tree-terminatedp-of-....  The ABNF library's defdefparse generates
; functions like this one, for options with any content, but only with
; the length theorem; neither its functions nor the parsing primitives
; have the other theorems.  A general form of this macro would be those
; generators with these theorems added.

(defsection def-lex-option
  :short "Event macro to define a lexing function for
          an option that holds one rule."
  :long
  (xdoc::topstring
   (xdoc::p
    "Given a lexing function for a rule,
     this macro generates a lexing function for
     the option @('[ rule ]'), which never fails:
     if the rule does not lex, the option is empty.
     We use it for the optional suffixes of literals,
     whose lexing functions take a version of Unicode
     as their first argument, as the generated function does.")
   (xdoc::p
    "The generated theorems are the standard ones (see @(see lexer)),
     without hypotheses, since the function never fails;
     there is no strict length bound,
     since the function may consume no input."))

  (defmacro def-lex-option (fn-name elem-fn option-string)
    (b* ((len<=-thm (acl2::packn-pos (list 'len-of- fn-name '-<=) fn-name))
         (decomp-thm (acl2::packn-pos (list 'input-decomposition-of- fn-name)
                                      fn-name))
         (term-thm (acl2::packn-pos (list 'tree-terminatedp-of- fn-name)
                                    fn-name))
         (match-thm (acl2::packn-pos (list 'cst-matchp-of- fn-name) fn-name))
         (elem-term-thm (acl2::packn-pos (list 'tree-terminatedp-of- elem-fn)
                                         fn-name)))
      `(define ,fn-name ((ver unicode::versionp) (input nat-listp))
         :returns (mv (tree abnf::treep)
                      (rest-input nat-listp))
         :short ,(acl2::concatenate 'acl2::string
                                    "Lex a @('" option-string "').")
         (b* (((mv tree1 input1) (,elem-fn ver input))
              ((when (reserrp tree1))
               (mv (abnf::make-tree-nonleaf :rulename? nil :branches nil)
                   (nat-list-fix input))))
           (mv (abnf::make-tree-nonleaf :rulename? nil
                                        :branches (list (list tree1)))
               input1))
         ///
         (defret ,len<=-thm
           (<= (len rest-input) (len input))
           :rule-classes :linear)
         (defret ,decomp-thm
           (equal (append (abnf::tree->string tree) rest-input)
                  (nat-list-fix input))
           :hints (("Goal" :in-theory (enable abnf::tree->string
                                              abnf::tree-list->string
                                              abnf::tree-list-list->string))))
         (defret ,match-thm
           (cst-matchp tree ,option-string)
           :hints (("Goal"
                    :in-theory
                    (enable cst-matchp
                            tree-match-of-make-tree-nonleaf-option-elem
                            tree-match-element-p-when-cst-matchp$
                            ,elem-term-thm
                            abnf::tree-terminatedp
                            abnf::tree-list-terminatedp
                            abnf::tree-list-list-terminatedp
                            abnf::tree-list-list-match-alternation-p
                            abnf::tree-list-list-match-concatenation-p
                            abnf::tree-list-match-repetition-p
                            abnf::tree-list-match-element-p
                            abnf::numrep-match-repeat-range-p))))
         (defret ,term-thm
           (abnf::tree-terminatedp tree)
           :hints (("Goal" :use ,match-thm
                           :in-theory (enable cst-matchp))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(def-lex-option lex-option-suffix-no-e
  lex-suffix-no-e "[ suffix-no-e ]")

(def-lex-option lex-option-suffix-no-hex-digit
  lex-suffix-no-hex-digit "[ suffix-no-hex-digit ]")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define exponent-letter-ahead-p ((input nat-listp))
  :returns (yes/no booleanp)
  :short "Check if the input starts with @('e') or @('E')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the digits of a decimal literal,
     one of these letters starts the exponent of a float literal,
     which must then have at least one digit [SC7]."))
  (b* ((input (nat-list-fix input)))
    (or (prefixp (list #x65) input) ; e
        (prefixp (list #x45) input)))) ; E

;;;;;;;;;;;;;;;;;;;;

(define number-period-ahead-p ((ver unicode::versionp) (input nat-listp))
  :returns (yes/no booleanp)
  :short "Check if the input starts with a period
          that belongs to the number literal before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the digits of a number literal,
     a period belongs to the literal
     unless it is immediately followed by
     another period (as in the range @('1..2')),
     an underscore,
     or an @('identifier-start') (as in the method call @('1.max(2)')).
     After a decimal literal, a period that belongs to the literal
     makes it a float literal [SC14];
     after a literal with a radix prefix,
     it makes a reserved form [SC7]."))
  (b* ((input (nat-list-fix input))
       ((unless (prefixp (list #x2e) input)) nil) ; .
       (input1 (cdr input))
       ((when (prefixp (list #x2e) input1)) nil) ; .
       ((when (prefixp (list #x5f) input1)) nil) ; _
       ((mv tree &) (lex-identifier-start ver input1)))
    (reserrp tree)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define identifier-continue-ahead-p ((ver unicode::versionp)
                                     (input nat-listp))
  :returns (yes/no booleanp)
  :short "Check if the input starts with a character
          that can continue an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "After a number literal with a radix prefix, and its suffix if any,
     such a character makes a reserved form [SC7]:
     see @(tsee lex-integer-literal)."))
  (b* (((mv tree &) (lex-identifier-continue ver input)))
    (not (reserrp tree))))

;;;;;;;;;;;;;;;;;;;;

(define lex-integer-literal ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('integer-literal')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The radix is committed based on
     the first two characters [SC7]:
     @('0b'), @('0o'), and @('0x') select their radix,
     and anything else (starting with a decimal digit)
     is a decimal literal.
     After the digits, an optional suffix is lexed.")
   (xdoc::p
    "The rule has two alternatives,
     and the tree has the shape of one of them.
     A hexadecimal literal is followed by
     an optional @('suffix-no-hex-digit'):
     its digits extend as far as they can,
     so that @('0x1f') is the digits @('1f') without a suffix,
     and what follows them is not a hexadecimal digit.
     A literal in another radix is in a group,
     followed by an optional @('suffix-no-e').")
   (xdoc::p
    "Two more reserved forms [SC7] are rejected here,
     according to what follows the digits.
     If it is @('e') or @('E'), lexing fails:
     after a binary or octal literal
     this would be a float literal with a radix prefix
     (e.g. @('0b1e5'); in a hexadecimal literal,
     @('e') and @('E') are digits);
     after a decimal literal it starts an exponent,
     so the text is a float literal if anything
     (see @(tsee lex-float-literal)), not an integer literal.
     If it is a period that belongs to the literal
     (see @(tsee number-period-ahead-p))
     and the literal has a radix prefix, lexing fails as well
     (e.g. @('0x1.5')).
     After a decimal literal, such a period also makes a float literal,
     but here we just leave it in the remaining input:
     @(tsee lex-token) calls this function
     only when no float literal starts the input.")
   (xdoc::p
    "A third reserved form [SC7] is rejected
     according to what follows the literal, with its suffix if it has one.
     If the literal has a radix prefix,
     and a character that can continue an identifier follows it,
     lexing fails.
     Such a character is a non-ASCII one
     that can continue an identifier and cannot start one,
     like a combining mark:
     it does not start a suffix, so the literal has no suffix,
     and every other character that continues an identifier
     is taken by the digits or by the suffix, or is rejected above.
     The text up to that character and beyond
     is not a literal in the radix of its prefix,
     but it is the decimal literal @('0') with a suffix,
     which is a reserved form.
     (No token starts with such a character,
     so the input would be rejected anyway, at the next token.)"))
  (b* ((input (nat-list-fix input))
       (hexp (prefixp (list #x30 #x78) input)) ; "0x"
       (radix-prefix-p (or hexp
                           (prefixp (list #x30 #x62) input) ; "0b"
                           (prefixp (list #x30 #x6f) input))) ; "0o"
       ((mv lit-tree input1)
        (cond (hexp (lex-hex-literal input))
              ((prefixp (list #x30 #x62) input) ; "0b"
               (lex-bin-literal input))
              ((prefixp (list #x30 #x6f) input) ; "0o"
               (lex-oct-literal input))
              (t (lex-dec-literal input))))
       ((when (reserrp lit-tree))
        (mv (reserrf-push lit-tree) input))
       ((when (exponent-letter-ahead-p input1)) ; [SC7]
        (mv (reserrf (list :exponent-letter-after-integer-literal
                           (abnf::tree->string lit-tree)))
            input))
       ((when (and radix-prefix-p
                   (number-period-ahead-p ver input1))) ; [SC7]
        (mv (reserrf (list :period-after-literal-with-radix-prefix
                           (abnf::tree->string lit-tree)))
            input))
       ((when hexp)
        (b* (((mv suffix-tree input2)
              (lex-option-suffix-no-hex-digit ver input1))
             ((when (identifier-continue-ahead-p ver input2)) ; [SC7]
              (mv (reserrf
                   (list :identifier-character-after-literal-with-radix-prefix
                         (abnf::tree->string lit-tree)))
                  input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "integer-literal")
               :branches (list (list lit-tree)
                               (list suffix-tree)))
              input2)))
       (group-tree (abnf::make-tree-nonleaf
                    :rulename? nil
                    :branches (list (list lit-tree))))
       ((mv suffix-tree input2) (lex-option-suffix-no-e ver input1))
       ((when (and radix-prefix-p
                   (identifier-continue-ahead-p ver input2))) ; [SC7]
        (mv (reserrf
             (list :identifier-character-after-literal-with-radix-prefix
                   (abnf::tree->string lit-tree)))
            input)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "integer-literal")
         :branches (list (list group-tree)
                         (list suffix-tree)))
        input2))
  ///

  (defret len-of-lex-integer-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-integer-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-integer-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-integer-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "integer-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-dec-literal
                     tree-terminatedp-of-lex-bin-literal
                     tree-terminatedp-of-lex-oct-literal
                     tree-terminatedp-of-lex-hex-literal
                     tree-terminatedp-of-lex-option-suffix-no-e
                     tree-terminatedp-of-lex-option-suffix-no-hex-digit
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-integer-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-integer-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;
; Float literals.
;
; The functions below follow the grammar's "Float literals" section.
; [SC14] (a float literal that ends with its period) is checked
; by number-period-ahead-p, defined with the integer literals above.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-exponent-letter ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('( %s\"e\" / %s\"E\" )')."
  (b* (((mv tree1 input1) (abnf::parse-schars "e" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-schars "E" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf :rulename? nil
                                 :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-exponent-letter-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-exponent-letter-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-exponent-letter
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-exponent-letter
    (implies (not (reserrp tree))
             (cst-matchp tree "( %s\"e\" / %s\"E\" )"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-schars
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-exponent-letter
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-exponent-letter
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-option-sign ((input nat-listp))
  :returns (mv (tree abnf::treep)
               (rest-input nat-listp))
  :short "Lex a @('[ \"+\" / \"-\" ]')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This never fails:
     if no sign follows,
     the option is empty."))
  (b* (((mv tree1 input1) (abnf::parse-ichars "+" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "-" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1)))
    (mv (abnf::make-tree-nonleaf :rulename? nil :branches nil)
        (nat-list-fix input)))
  ///

  (defret len-of-lex-option-sign-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-option-sign
    (equal (append (abnf::tree->string tree) rest-input)
           (nat-list-fix input))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-option-sign
    (cst-matchp tree "[ \"+\" / \"-\" ]")
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-option-elem
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-option-sign
    (abnf::tree-terminatedp tree)
    :hints (("Goal" :use cst-matchp-of-lex-option-sign
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-float-exponent ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('float-exponent')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the exponent letter and the optional sign,
     the digits are lexed as in the radix-prefixed integer literals
     (see @(tsee def-lex-radix-literal)):
     the underscores before the first digit
     are the first repetition,
     the first digit is the mandatory element,
     and everything after it (digits and underscores, greedily)
     is the second repetition.
     If there is no digit, lexing fails:
     an exponent without digits is a reserved form [SC7],
     which the callers reject."))
  (b* (((mv tree-letter input1) (lex-exponent-letter input))
       ((when (reserrp tree-letter))
        (mv (reserrf-push tree-letter) (nat-list-fix input)))
       ((mv tree-sign input2) (lex-option-sign input1))
       ((mv trees-lead input3) (lex-*-underscore input2))
       ((mv tree-digit input4) (lex-dec-digit input3))
       ((when (reserrp tree-digit))
        (mv (reserrf (list :no-digits-in-exponent)) (nat-list-fix input)))
       ((mv trees-tail input5) (lex-*-dec-digit/underscore input4)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "float-exponent")
         :branches (list (list tree-letter)
                         (list tree-sign)
                         trees-lead
                         (list tree-digit)
                         trees-tail))
        input5))
  ///

  (defret len-of-lex-float-exponent-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-float-exponent-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-float-exponent
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal"
             :in-theory
             (enable input-decomposition-of-lex-*-underscore
                     abnf::tree->string
                     abnf::tree-list->string
                     abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-float-exponent
    (implies (not (reserrp tree))
             (cst-matchp tree "float-exponent"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-terminatedp-of-lex-exponent-letter
                     tree-terminatedp-of-lex-option-sign
                     tree-list-terminatedp-of-lex-*-underscore
                     cst-list-elem-matchp-of-lex-*-underscore
                     cst-matchp-of-lex-dec-digit
                     tree-terminatedp-of-lex-dec-digit
                     cst-list-rep-matchp-of-lex-*-dec-digit/underscore
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-float-exponent
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-float-exponent
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-suffix-no-underscore ((ver unicode::versionp)
                                  (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('suffix-no-underscore')."
  (b* (((mv tree1 input1) (lex-identifier-start ver input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-identifier-continue ver input1)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "suffix-no-underscore")
         :branches (list (list tree1) trees2))
        input2))
  ///

  (defret len-of-lex-suffix-no-underscore-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-suffix-no-underscore-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-suffix-no-underscore
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-suffix-no-underscore
    (implies (not (reserrp tree))
             (cst-matchp tree "suffix-no-underscore"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-terminatedp-of-lex-identifier-start
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-suffix-no-underscore
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-suffix-no-underscore
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(def-lex-option lex-option-suffix-no-underscore
  lex-suffix-no-underscore "[ suffix-no-underscore ]")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-float-literal ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('float-literal')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the decimal literal that starts it,
     a float literal continues in one of two ways.")
   (xdoc::p
    "If @('e') or @('E') follows, an exponent must follow,
     and then an optional suffix
     (the third alternative of the rule, without a fraction).
     If no exponent lexes, lexing fails:
     the text is a reserved form [SC7], e.g. @('1e') or @('2em').")
   (xdoc::p
    "If a period that belongs to the literal follows
     (see @(tsee number-period-ahead-p)),
     we try to lex a decimal literal after it, as the fraction.
     Without a fraction, the float literal ends with the period
     (the first alternative, subject to [SC14]).
     With a fraction, if @('e') or @('E') follows it,
     an exponent must follow, as above,
     and then an optional suffix
     (the third alternative, with a fraction);
     otherwise an optional suffix follows the fraction
     (the second alternative).")
   (xdoc::p
    "If neither follows, lexing fails:
     the decimal literal starts an integer literal instead.
     So this function does what rustc's lexer does after the digits:
     it decides between a float and an integer literal
     from the next one or two characters,
     and after deciding for a float literal
     it never goes back to an integer literal."))
  (b* ((input (nat-list-fix input))
       ((mv tree-int input1) (lex-dec-literal input))
       ((when (reserrp tree-int)) (mv (reserrf-push tree-int) input))
       ((when (exponent-letter-ahead-p input1))
        (b* (((mv tree-exp input2) (lex-float-exponent input1))
             ((when (reserrp tree-exp)) ; [SC7]
              (mv (reserrf-push tree-exp) input))
             ((mv tree-suffix input3)
              (lex-option-suffix-no-underscore ver input2)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "float-literal")
               :branches (list (list tree-int)
                               (list (abnf::make-tree-nonleaf
                                      :rulename? nil
                                      :branches nil))
                               (list tree-exp)
                               (list tree-suffix)))
              input3)))
       ((unless (number-period-ahead-p ver input1)) ; [SC14]
        (mv (reserrf (list :not-a-float-literal
                           (abnf::tree->string tree-int)))
            input))
       ((mv tree-period input2) (abnf::parse-ichars "." input1))
       ((when (reserrp tree-period)) (mv (reserrf-push tree-period) input))
       ((mv tree-frac input3) (lex-dec-literal input2))
       ((when (reserrp tree-frac))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "float-literal")
             :branches (list (list tree-int)
                             (list tree-period)))
            input2))
       ((when (exponent-letter-ahead-p input3))
        (b* (((mv tree-exp input4) (lex-float-exponent input3))
             ((when (reserrp tree-exp)) ; [SC7]
              (mv (reserrf-push tree-exp) input))
             ((mv tree-suffix input5)
              (lex-option-suffix-no-underscore ver input4)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "float-literal")
               :branches (list (list tree-int)
                               (list (abnf::make-tree-nonleaf
                                      :rulename? nil
                                      :branches (list (list tree-period)
                                                      (list tree-frac))))
                               (list tree-exp)
                               (list tree-suffix)))
              input5)))
       ((mv tree-suffix input4) (lex-option-suffix-no-e ver input3)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "float-literal")
         :branches (list (list tree-int)
                         (list tree-period)
                         (list tree-frac)
                         (list tree-suffix)))
        input4))
  ///

  (defret len-of-lex-float-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-float-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-float-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-float-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "float-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-make-tree-nonleaf-option-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-dec-literal
                     tree-terminatedp-of-lex-float-exponent
                     tree-terminatedp-of-lex-option-suffix-no-e
                     tree-terminatedp-of-lex-option-suffix-no-underscore
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-float-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-float-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define float-literal-ahead-p ((ver unicode::versionp) (input nat-listp))
  :returns (yes/no booleanp)
  :short "Check if the number literal that starts the input
          is a float literal rather than an integer literal."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the case if, after the decimal literal that starts the input,
     there is @('e') or @('E'),
     or a period that belongs to the literal
     (see @(tsee number-period-ahead-p)).
     This is the test on which @(tsee lex-float-literal)
     goes on to lex a float literal, or else fails,
     so @(tsee lex-token) uses it to choose between
     that function and @(tsee lex-integer-literal).
     The test is false for a literal with a radix prefix:
     the decimal literal is then @('0'),
     followed by @('b'), @('o'), or @('x')."))
  (b* (((mv tree input1) (lex-dec-literal input))
       ((when (reserrp tree)) nil))
    (or (exponent-letter-ahead-p input1)
        (number-period-ahead-p ver input1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;
; Character and string literals.
;
; The character classes, suffixes, escapes, and literal rules below follow
; the grammar's "Character and string literals" section.  [SC9] (unicode
; escape values) is checked where unicode escapes are lexed, and [SC10] (raw
; string termination) in the raw literal bodies and their hash count.

(def-lex-char-class "nonzero-hex-digit"
  (or (and (<= #x31 nat) (<= nat #x39))
      (and (<= #x41 nat) (<= nat #x46))
      (and (<= #x61 nat) (<= nat #x66))))

(def-lex-char-class "dquote"
  (eql nat #x22))

(def-lex-char-class "lf"
  (eql nat #xa))

(def-lex-char-class "skipped-whitespace-char"
  (or (eql nat #x9) ; horizontal tab
      (eql nat #xa) ; line feed
      (eql nat #xd) ; carriage return
      (eql nat #x20))) ; space

(def-lex-char-class "char-literal-char"
  (or (<= nat #x8)
      (and (<= #xb nat) (<= nat #xc))
      (and (<= #xe nat) (<= nat #x26))
      (and (<= #x28 nat) (<= nat #x5b))
      (and (<= #x5d nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "string-literal-char"
  (or (<= nat #xc)
      (and (<= #xe nat) (<= nat #x21))
      (and (<= #x23 nat) (<= nat #x5b))
      (and (<= #x5d nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "c-string-literal-char"
  (or (and (<= #x1 nat) (<= nat #xc))
      (and (<= #xe nat) (<= nat #x21))
      (and (<= #x23 nat) (<= nat #x5b))
      (and (<= #x5d nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "raw-string-char"
  (or (<= nat #xc)
      (and (<= #xe nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "raw-c-string-char"
  (or (and (<= #x1 nat) (<= nat #xc))
      (and (<= #xe nat) (<= nat #xd7ff))
      (and (<= #xe000 nat) (<= nat #x10ffff))))

(def-lex-char-class "ascii-for-char"
  (or (<= nat #x8)
      (and (<= #xb nat) (<= nat #xc))
      (and (<= #xe nat) (<= nat #x26))
      (and (<= #x28 nat) (<= nat #x5b))
      (and (<= #x5d nat) (<= nat #x7f))))

(def-lex-char-class "ascii-for-string"
  (or (<= nat #xc)
      (and (<= #xe nat) (<= nat #x21))
      (and (<= #x23 nat) (<= nat #x5b))
      (and (<= #x5d nat) (<= nat #x7f))))

(def-lex-char-class "ascii-for-raw"
  (or (<= nat #xc)
      (and (<= #xe nat) (<= nat #x7f))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-suffix ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('suffix')."
  (b* (((mv tree1 input1) (lex-identifier-or-keyword ver input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "suffix")
         :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-suffix-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-suffix-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-suffix
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-suffix
    (implies (not (reserrp tree))
             (cst-matchp tree "suffix"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-identifier-or-keyword
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p))))

  (defret tree-terminatedp-of-lex-suffix
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-suffix
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(def-lex-option lex-option-suffix
  lex-suffix "[ suffix ]")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-quote-escape ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('quote-escape')."
  (b* (((mv tree1 input1) (abnf::parse-ichars "\\'" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "quote-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-dquote input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "quote-escape")
         :branches (list (list tree1) (list tree2)))
        input2))
  ///

  (defret len-of-lex-quote-escape-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-quote-escape-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-quote-escape
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-quote-escape
    (implies (not (reserrp tree))
             (cst-matchp tree "quote-escape"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-dquote
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-quote-escape
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-quote-escape
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(def-lex-repetition lex-*-skipped-whitespace-char
  lex-skipped-whitespace-char
  "skipped-whitespace-char" "*skipped-whitespace-char")

;;;;;;;;;;;;;;;;;;;;

(define lex-string-continue ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('string-continue')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the backslash and the line feed,
     the continuation takes the whole run of
     tabs, line feeds, carriage returns, and spaces that follows [SC13],
     which rustc skips when it evaluates the literal.
     This is the only place in a literal
     where a carriage return may occur."))
  (b* (((mv tree1 input1) (abnf::parse-ichars "\\" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-lf input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv trees3 input3) (lex-*-skipped-whitespace-char input2)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "string-continue")
         :branches (list (list tree1) (list tree2) trees3))
        input3))
  ///

  (defret len-of-lex-string-continue-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-string-continue-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-string-continue
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-string-continue
    (implies (not (reserrp tree))
             (cst-matchp tree "string-continue"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-lf
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-string-continue
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-string-continue
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-ascii-escape ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('ascii-escape')."
  (b* (((mv tree1 input1) (abnf::parse-schars "\\x" input))
       ((when (not (reserrp tree1)))
        (b* (((mv tree2 input2) (lex-oct-digit input1))
             ((when (reserrp tree2))
              (mv (reserrf-push tree2) (nat-list-fix input)))
             ((mv tree3 input3) (lex-hex-digit input2))
             ((when (reserrp tree3))
              (mv (reserrf-push tree3) (nat-list-fix input))))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "ascii-escape")
               :branches (list (list tree1) (list tree2) (list tree3)))
              input3)))
       ((mv tree1 input1) (abnf::parse-schars "\\n" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "ascii-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-schars "\\r" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "ascii-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-schars "\\t" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "ascii-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\\\" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "ascii-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\0" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "ascii-escape")
         :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-ascii-escape-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-ascii-escape-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-ascii-escape
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-ascii-escape
    (implies (not (reserrp tree))
             (cst-matchp tree "ascii-escape"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-oct-digit
                     tree-terminatedp-of-lex-hex-digit
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-ascii-escape
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-ascii-escape
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-byte-escape ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('byte-escape')."
  (b* (((mv tree1 input1) (abnf::parse-schars "\\x" input))
       ((when (not (reserrp tree1)))
        (b* (((mv tree2 input2) (lex-hex-digit input1))
             ((when (reserrp tree2))
              (mv (reserrf-push tree2) (nat-list-fix input)))
             ((mv tree3 input3) (lex-hex-digit input2))
             ((when (reserrp tree3))
              (mv (reserrf-push tree3) (nat-list-fix input))))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "byte-escape")
               :branches (list (list tree1) (list tree2) (list tree3)))
              input3)))
       ((mv tree1 input1) (abnf::parse-schars "\\n" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-schars "\\r" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-schars "\\t" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\\\" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\0" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\'" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-dquote input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "byte-escape")
         :branches (list (list tree1) (list tree2)))
        input2))
  ///

  (defret len-of-lex-byte-escape-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-byte-escape-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-byte-escape
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-byte-escape
    (implies (not (reserrp tree))
             (cst-matchp tree "byte-escape"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-hex-digit
                     tree-terminatedp-of-lex-dquote
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-byte-escape
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-byte-escape
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-c-byte-escape ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('c-byte-escape')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This excludes @('\\0') and @('\\x00'),
     which would put a NUL inside a C string."))
  (b* (((mv tree1 input1) (abnf::parse-schars "\\x" input))
       ((when (not (reserrp tree1)))
        (b* (((mv tree2 input2) (lex-nonzero-hex-digit input1))
             ((when (not (reserrp tree2)))
              (b* (((mv tree3 input3) (lex-hex-digit input2))
                   ((when (reserrp tree3))
                    (mv (reserrf-push tree3) (nat-list-fix input))))
                (mv (abnf::make-tree-nonleaf
                     :rulename? (abnf::rulename "c-byte-escape")
                     :branches (list (list tree1)
                                     (list (abnf::make-tree-nonleaf
                                            :rulename? nil
                                            :branches (list (list tree2)
                                                            (list tree3))))))
                    input3)))
             ((mv tree2 input2) (abnf::parse-ichars "0" input1))
             ((when (reserrp tree2))
              (mv (reserrf-push tree2) (nat-list-fix input)))
             ((mv tree3 input3) (lex-nonzero-hex-digit input2))
             ((when (reserrp tree3))
              (mv (reserrf-push tree3) (nat-list-fix input))))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "c-byte-escape")
               :branches (list (list tree1)
                               (list (abnf::make-tree-nonleaf
                                      :rulename? nil
                                      :branches (list (list tree2)
                                                      (list tree3))))))
              input3)))
       ((mv tree1 input1) (abnf::parse-schars "\\n" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "c-byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-schars "\\r" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "c-byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-schars "\\t" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "c-byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\\\" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "c-byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\'" input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "c-byte-escape")
             :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (abnf::parse-ichars "\\" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-dquote input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "c-byte-escape")
         :branches (list (list tree1) (list tree2)))
        input2))
  ///

  (defret len-of-lex-c-byte-escape-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-c-byte-escape-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-c-byte-escape
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-c-byte-escape
    (implies (not (reserrp tree))
             (cst-matchp tree "c-byte-escape"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-hex-digit
                     tree-terminatedp-of-lex-nonzero-hex-digit
                     tree-terminatedp-of-lex-dquote
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-c-byte-escape
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-c-byte-escape
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-hex-digit-underscores ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('( hex-digit *\"_\" )') group."
  (b* (((mv tree1 input1) (lex-hex-digit input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-underscore input1)))
    (mv (abnf::make-tree-nonleaf :rulename? nil
                                 :branches (list (list tree1) trees2))
        input2))
  ///

  (defret len-of-lex-hex-digit-underscores-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-hex-digit-underscores-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-hex-digit-underscores
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-hex-digit-underscores
    (implies (not (reserrp tree))
             (cst-matchp tree "( hex-digit *\"_\" )"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-terminatedp-of-lex-hex-digit
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-hex-digit-underscores
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-hex-digit-underscores
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-unicode-escape-groups ((n natp) (input nat-listp))
  :returns (mv (trees abnf::tree-listp)
               (rest-input nat-listp))
  :short "Lex at most @('n') @('( hex-digit *\"_\" )') groups,
          as many as possible."
  :measure (nfix n)
  :hooks nil
  (b* (((when (zp n)) (mv nil (nat-list-fix input)))
       ((mv tree input1) (lex-hex-digit-underscores input))
       ((when (reserrp tree)) (mv nil (nat-list-fix input)))
       ((mv trees input2) (lex-unicode-escape-groups (1- n) input1)))
    (mv (cons tree trees) input2))
  ///

  (defret len-of-lex-unicode-escape-groups-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear
    :hints (("Goal" :induct t)))

  (defret len-of-lex-unicode-escape-groups.trees
    (<= (len trees) (nfix n))
    :rule-classes :linear
    :hints (("Goal" :induct t)))

  (defret input-decomposition-of-lex-unicode-escape-groups
    (equal (append (abnf::tree-list->string trees) rest-input)
           (nat-list-fix input))
    :hints (("Goal" :induct t
                    :in-theory (enable abnf::tree-list->string))))

  (defret tree-list-terminatedp-of-lex-unicode-escape-groups
    (abnf::tree-list-terminatedp trees)
    :hints (("Goal" :induct t
                    :in-theory (enable abnf::tree-list-terminatedp))))

  (defret cst-list-elem-matchp-of-lex-unicode-escape-groups
    (cst-list-elem-matchp trees "( hex-digit *\"_\" )")
    :hints (("Goal"
             :induct t
             :in-theory
             (enable cst-list-elem-matchp
                     tree-match-element-p-when-cst-matchp$
                     abnf::tree-list-match-element-p
                     abnf::tree-list-terminatedp)))))

;;;;;;;;;;;;;;;;;;;;

(define hex-digits-value ((nats nat-listp) (acc natp))
  :returns (value natp
                  :hints (("Goal" :induct t
                                  :in-theory (enable natp))))
  :short "Value of the hexadecimal digits in a list of characters,
          ignoring the other characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "Applied to the characters of a @('unicode-escape'),
     this yields the escaped value:
     the other characters are
     @('\\'), @('u'), @('{'), @('_'), and @('}'),
     none of which is a hexadecimal digit."))
  (b* (((when (endp nats)) (lnfix acc))
       (c (lnfix (car nats)))
       (acc (lnfix acc))
       (acc (cond ((and (<= #x30 c) (<= c #x39)) (+ (* 16 acc) (- c #x30)))
                  ((and (<= #x41 c) (<= c #x46)) (+ (* 16 acc) (- c #x37)))
                  ((and (<= #x61 c) (<= c #x66)) (+ (* 16 acc) (- c #x57)))
                  (t acc))))
    (hex-digits-value (cdr nats) acc))
  :guard-hints (("Goal" :in-theory (enable natp)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define lex-unicode-escape ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('unicode-escape')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After one required group,
     at most five more are lexed,
     so that a seventh digit makes
     the closing brace fail to lex.
     The escaped value must be a Unicode scalar value [SC9]."))
  (b* (((mv tree1 input1) (abnf::parse-schars "\\u{" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-hex-digit-underscores input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv trees3 input3) (lex-unicode-escape-groups 5 input2))
       ((mv tree4 input4) (abnf::parse-ichars "}" input3))
       ((when (reserrp tree4))
        (mv (reserrf-push tree4) (nat-list-fix input)))
       (value (hex-digits-value
               (abnf::tree-list->string (cons tree2 trees3)) 0))
       ((unless (and (<= value #x10ffff)
                     (not (and (<= #xd800 value) (<= value #xdfff)))))
        (mv (reserrf (list :invalid-unicode-escape value)) ; [SC9]
            (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "unicode-escape")
         :branches (list (list tree1) (cons tree2 trees3) (list tree4)))
        input4))
  ///

  (defret len-of-lex-unicode-escape-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-unicode-escape-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-unicode-escape
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-unicode-escape
    (implies (not (reserrp tree))
             (cst-matchp tree "unicode-escape"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-hex-digit-underscores
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-unicode-escape
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-unicode-escape
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-c-unicode-escape ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('unicode-escape') in a C string."
  :long
  (xdoc::topstring
   (xdoc::p
    "In a C string the escaped value must also be nonzero [SC9]."))
  (b* (((mv tree input1) (lex-unicode-escape input))
       ((when (reserrp tree))
        (mv (reserrf-push tree) (nat-list-fix input)))
       ((when (eql (hex-digits-value (abnf::tree->string tree) 0) 0))
        (mv (reserrf (list :nul-in-c-string-escape)) ; [SC9]
            (nat-list-fix input))))
    (mv tree input1))
  ///

  (defret len-of-lex-c-unicode-escape-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-c-unicode-escape-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-c-unicode-escape
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input))))

  (defret cst-matchp-of-lex-c-unicode-escape
    (implies (not (reserrp tree))
             (cst-matchp tree "unicode-escape")))

  (defret tree-terminatedp-of-lex-c-unicode-escape
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-char-literal-item ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a
          @('( char-literal-char / quote-escape
               / ascii-escape / unicode-escape )')."
  (b* (((mv tree1 input1) (lex-char-literal-char input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-quote-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-ascii-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-unicode-escape input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf :rulename? nil
                                 :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-char-literal-item-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-char-literal-item-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-char-literal-item
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-char-literal-item
    (implies (not (reserrp tree))
             (cst-matchp tree "( char-literal-char / quote-escape / ascii-escape / unicode-escape )"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-char-literal-char
                     tree-terminatedp-of-lex-quote-escape
                     tree-terminatedp-of-lex-ascii-escape
                     tree-terminatedp-of-lex-unicode-escape
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-char-literal-item
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-char-literal-item
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-byte-literal-item ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('( ascii-for-char / byte-escape )')."
  (b* (((mv tree1 input1) (lex-ascii-for-char input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-byte-escape input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf :rulename? nil
                                 :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-byte-literal-item-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-byte-literal-item-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-byte-literal-item
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-byte-literal-item
    (implies (not (reserrp tree))
             (cst-matchp tree "( ascii-for-char / byte-escape )"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-ascii-for-char
                     tree-terminatedp-of-lex-byte-escape
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-byte-literal-item
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-byte-literal-item
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-string-literal-item ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a
          @('( string-literal-char / quote-escape / ascii-escape
               / unicode-escape / string-continue )')."
  (b* (((mv tree1 input1) (lex-string-literal-char input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-quote-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-ascii-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-unicode-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-string-continue input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf :rulename? nil
                                 :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-string-literal-item-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-string-literal-item-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-string-literal-item
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-string-literal-item
    (implies (not (reserrp tree))
             (cst-matchp tree "( string-literal-char / quote-escape / ascii-escape / unicode-escape / string-continue )"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-string-literal-char
                     tree-terminatedp-of-lex-quote-escape
                     tree-terminatedp-of-lex-ascii-escape
                     tree-terminatedp-of-lex-unicode-escape
                     tree-terminatedp-of-lex-string-continue
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-string-literal-item
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-string-literal-item
                    :in-theory (enable cst-matchp)))))

(def-lex-repetition lex-*-string-literal-item
  lex-string-literal-item
  "( string-literal-char / quote-escape / ascii-escape / unicode-escape / string-continue )"
  "*( string-literal-char / quote-escape / ascii-escape / unicode-escape / string-continue )")

;;;;;;;;;;;;;;;;;;;;

(define lex-byte-string-literal-item ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('( ascii-for-string / byte-escape / string-continue )')."
  (b* (((mv tree1 input1) (lex-ascii-for-string input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-byte-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-string-continue input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf :rulename? nil
                                 :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-byte-string-literal-item-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-byte-string-literal-item-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-byte-string-literal-item
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-byte-string-literal-item
    (implies (not (reserrp tree))
             (cst-matchp tree "( ascii-for-string / byte-escape / string-continue )"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-ascii-for-string
                     tree-terminatedp-of-lex-byte-escape
                     tree-terminatedp-of-lex-string-continue
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-byte-string-literal-item
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-byte-string-literal-item
                    :in-theory (enable cst-matchp)))))

(def-lex-repetition lex-*-byte-string-literal-item
  lex-byte-string-literal-item
  "( ascii-for-string / byte-escape / string-continue )"
  "*( ascii-for-string / byte-escape / string-continue )")

;;;;;;;;;;;;;;;;;;;;

(define lex-c-string-literal-item ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a
          @('( c-string-literal-char / c-byte-escape
               / unicode-escape / string-continue )')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Unicode escapes are lexed by @(tsee lex-c-unicode-escape),
     which also rejects a zero value [SC9]."))
  (b* (((mv tree1 input1) (lex-c-string-literal-char input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-c-byte-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-c-unicode-escape input))
       ((when (not (reserrp tree1)))
        (mv (abnf::make-tree-nonleaf :rulename? nil
                                     :branches (list (list tree1)))
            input1))
       ((mv tree1 input1) (lex-string-continue input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf :rulename? nil
                                 :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-c-string-literal-item-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-c-string-literal-item-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-c-string-literal-item
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-c-string-literal-item
    (implies (not (reserrp tree))
             (cst-matchp tree "( c-string-literal-char / c-byte-escape / unicode-escape / string-continue )"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-c-string-literal-char
                     tree-terminatedp-of-lex-c-byte-escape
                     tree-terminatedp-of-lex-c-unicode-escape
                     tree-terminatedp-of-lex-string-continue
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-c-string-literal-item
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-c-string-literal-item
                    :in-theory (enable cst-matchp)))))

(def-lex-repetition lex-*-c-string-literal-item
  lex-c-string-literal-item
  "( c-string-literal-char / c-byte-escape / unicode-escape / string-continue )"
  "*( c-string-literal-char / c-byte-escape / unicode-escape / string-continue )")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-char-literal ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('char-literal')."
  (b* (((mv tree1 input1) (abnf::parse-ichars "'" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-char-literal-item input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv tree3 input3) (abnf::parse-ichars "'" input2))
       ((when (reserrp tree3))
        (mv (reserrf-push tree3) (nat-list-fix input)))
       ((mv tree4 input4) (lex-option-suffix ver input3)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "char-literal")
         :branches (list (list tree1) (list tree2) (list tree3) (list tree4)))
        input4))
  ///

  (defret len-of-lex-char-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-char-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-char-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-char-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "char-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-char-literal-item
                     tree-terminatedp-of-lex-option-suffix
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-char-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-char-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-byte-literal ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('byte-literal')."
  (b* (((mv tree1 input1) (abnf::parse-schars "b'" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-byte-literal-item input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv tree3 input3) (abnf::parse-ichars "'" input2))
       ((when (reserrp tree3))
        (mv (reserrf-push tree3) (nat-list-fix input)))
       ((mv tree4 input4) (lex-option-suffix ver input3)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "byte-literal")
         :branches (list (list tree1) (list tree2) (list tree3) (list tree4)))
        input4))
  ///

  (defret len-of-lex-byte-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-byte-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-byte-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-byte-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "byte-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-byte-literal-item
                     tree-terminatedp-of-lex-option-suffix
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-byte-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-byte-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-string-literal ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('string-literal')."
  (b* (((mv tree1 input1) (lex-dquote input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-string-literal-item input1))
       ((mv tree3 input3) (lex-dquote input2))
       ((when (reserrp tree3))
        (mv (reserrf-push tree3) (nat-list-fix input)))
       ((mv tree4 input4) (lex-option-suffix ver input3)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "string-literal")
         :branches (list (list tree1) trees2 (list tree3) (list tree4)))
        input4))
  ///

  (defret len-of-lex-string-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-string-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-string-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-string-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "string-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-terminatedp-of-lex-dquote
                     tree-terminatedp-of-lex-option-suffix
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-string-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-string-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-byte-string-literal ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('byte-string-literal')."
  (b* (((mv tree1 input1) (abnf::parse-schars "b" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-dquote input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv trees3 input3) (lex-*-byte-string-literal-item input2))
       ((mv tree4 input4) (lex-dquote input3))
       ((when (reserrp tree4))
        (mv (reserrf-push tree4) (nat-list-fix input)))
       ((mv tree5 input5) (lex-option-suffix ver input4)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "byte-string-literal")
         :branches (list (list tree1) (list tree2) trees3
                         (list tree4) (list tree5)))
        input5))
  ///

  (defret len-of-lex-byte-string-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-byte-string-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-byte-string-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-byte-string-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "byte-string-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-dquote
                     tree-terminatedp-of-lex-option-suffix
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-byte-string-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-byte-string-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;

(define lex-c-string-literal ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('c-string-literal')."
  (b* (((mv tree1 input1) (abnf::parse-schars "c" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-dquote input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv trees3 input3) (lex-*-c-string-literal-item input2))
       ((mv tree4 input4) (lex-dquote input3))
       ((when (reserrp tree4))
        (mv (reserrf-push tree4) (nat-list-fix input)))
       ((mv tree5 input5) (lex-option-suffix ver input4)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "c-string-literal")
         :branches (list (list tree1) (list tree2) trees3
                         (list tree4) (list tree5)))
        input5))
  ///

  (defret len-of-lex-c-string-literal-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-c-string-literal-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-c-string-literal
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-schars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-c-string-literal
    (implies (not (reserrp tree))
             (cst-matchp tree "c-string-literal"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-schars-elem
                     tree-terminatedp-of-parse-schars
                     tree-terminatedp-of-lex-dquote
                     tree-terminatedp-of-lex-option-suffix
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-c-string-literal
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-c-string-literal
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define count-leading-hashes ((input nat-listp))
  :returns (n natp)
  :short "Number of @('#') characters at the start of the input."
  (if (and (consp input)
           (eql (lnfix (car input)) #x23))
      (1+ (count-leading-hashes (cdr input)))
    0)
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define raw-terminator-p ((n natp) (input nat-listp))
  :returns (yes/no booleanp)
  :short "Check if the input starts with a double quote
          followed by @('n') @('#') characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is where a raw literal with @('n') @('#') characters
     before its opening double quote ends [SC10]."))
  (b* ((input (nat-list-fix input)))
    (and (consp input)
         (eql (car input) #x22)
         (prefixp (acl2::repeat (lnfix n) #x23) (cdr input))
         t))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(defsection def-lex-raw-content
  :short "Event macro to define the lexing functions for
          the body and content of a raw literal."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each of the rules
     @('raw-string-content'), @('raw-byte-string-content'),
     and @('raw-c-string-content')
     has the form
     @('dquote *<char> dquote / \"#\" <content> \"#\"').
     For each, this macro generates
     a function that lexes the body,
     stopping at the first double quote
     followed by the given number @('n') of @('#') [SC10],
     and a function that lexes the content
     with @('k') @('#') still to be consumed at each end,
     mirroring the recursion in the rule."))

  (defmacro def-lex-raw-content (prefix content-rule char-fn char-rule)
    (b* ((body-fn (acl2::packn-pos (list 'lex- prefix '-body) 'lex-dquote))
         (content-fn (acl2::packn-pos (list 'lex- prefix '-content)
                                      'lex-dquote))
         (char-term-thm (acl2::packn-pos (list 'tree-terminatedp-of- char-fn)
                                         'lex-dquote))
         (char-match-thm (acl2::packn-pos (list 'cst-matchp-of- char-fn)
                                          'lex-dquote))
         (rep-string (acl2::concatenate 'acl2::string "*" char-rule))
         (body-len-thm (acl2::packn-pos (list 'len-of- body-fn) 'lex-dquote))
         (body-decomp-thm (acl2::packn-pos (list 'input-decomposition-of-
                                                 body-fn)
                                           'lex-dquote))
         (body-term-thm (acl2::packn-pos (list 'tree-list-terminatedp-of-
                                               body-fn)
                                         'lex-dquote))
         (body-elem-thm (acl2::packn-pos (list 'cst-list-elem-matchp-of-
                                               body-fn)
                                         'lex-dquote))
         (body-rep-thm (acl2::packn-pos (list 'cst-list-rep-matchp-of-
                                              body-fn)
                                        'lex-dquote))
         (content-len<=-thm (acl2::packn-pos (list 'len-of- content-fn '-<=)
                                             'lex-dquote))
         (content-len<-thm (acl2::packn-pos (list 'len-of- content-fn '-<)
                                            'lex-dquote))
         (content-decomp-thm (acl2::packn-pos (list 'input-decomposition-of-
                                                    content-fn)
                                              'lex-dquote))
         (content-match-thm (acl2::packn-pos (list 'cst-matchp-of- content-fn)
                                             'lex-dquote))
         (content-term-thm (acl2::packn-pos (list 'tree-terminatedp-of-
                                                  content-fn)
                                            'lex-dquote)))
      `(progn

         (define ,body-fn ((n natp) (input nat-listp))
           :returns (mv (trees abnf::tree-list-resultp)
                        (rest-input nat-listp))
           :short ,(acl2::concatenate 'acl2::string
                                      "Lex the body of a @('" content-rule
                                      "'), up to its terminator [SC10].")
           :measure (len input)
           :hooks nil
           (b* ((input (nat-list-fix input))
                ((when (raw-terminator-p n input)) (mv nil input))
                ((mv tree input1) (,char-fn input))
                ((when (reserrp tree)) (mv (reserrf-push tree) input))
                ((mv trees input2) (,body-fn n input1))
                ((when (reserrp trees)) (mv (reserrf-push trees) input)))
             (mv (cons tree trees) input2))
           ///
           (defret ,body-len-thm
             (<= (len rest-input) (len input))
             :rule-classes :linear
             :hints (("Goal" :induct t)))
           (defret ,body-decomp-thm
             (implies (not (reserrp trees))
                      (equal (append (abnf::tree-list->string trees)
                                     rest-input)
                             (nat-list-fix input)))
             :hints (("Goal" :induct t
                             :in-theory (enable abnf::tree-list->string))))
           (defret ,body-term-thm
             (implies (not (reserrp trees))
                      (abnf::tree-list-terminatedp trees))
             :hints (("Goal" :induct t
                             :in-theory (enable abnf::tree-list-terminatedp
                                                ,char-term-thm))))
           (defret ,body-elem-thm
             (implies (not (reserrp trees))
                      (cst-list-elem-matchp trees ,char-rule))
             :hints (("Goal"
                      :induct t
                      :in-theory
                      (enable cst-list-elem-matchp
                              tree-match-element-p-when-cst-matchp$
                              ,char-match-thm
                              ,char-term-thm
                              abnf::tree-list-match-element-p
                              abnf::tree-list-terminatedp))))
           (defret ,body-rep-thm
             (implies (not (reserrp trees))
                      (cst-list-rep-matchp trees ,rep-string))
             :hints (("Goal"
                      :in-theory
                      (enable cst-list-rep-matchp
                              tree-list-match-element-p-when-cst-list-elem-matchp$
                              abnf::tree-list-match-repetition-p
                              abnf::numrep-match-repeat-range-p)))))

         (define ,content-fn ((k natp) (n natp) (input nat-listp))
           :returns (mv (tree abnf::tree-resultp)
                        (rest-input nat-listp))
           :short ,(acl2::concatenate 'acl2::string
                                      "Lex a @('" content-rule
                                      "') with @('k') @('#') at each end,
                                       in a literal delimited by
                                       @('n') @('#').")
           :measure (nfix k)
           :hooks nil
           :verify-guards :after-returns
           (b* (((when (zp k))
                 (b* (((mv tree1 input1) (lex-dquote input))
                      ((when (reserrp tree1))
                       (mv (reserrf-push tree1) (nat-list-fix input)))
                      ((mv trees2 input2) (,body-fn n input1))
                      ((when (reserrp trees2))
                       (mv (reserrf-push trees2) (nat-list-fix input)))
                      ((mv tree3 input3) (lex-dquote input2))
                      ((when (reserrp tree3))
                       (mv (reserrf-push tree3) (nat-list-fix input))))
                   (mv (abnf::make-tree-nonleaf
                        :rulename? (abnf::rulename ,content-rule)
                        :branches (list (list tree1) trees2 (list tree3)))
                       input3)))
                ((mv tree1 input1) (abnf::parse-ichars "#" input))
                ((when (reserrp tree1))
                 (mv (reserrf-push tree1) (nat-list-fix input)))
                ((mv tree2 input2) (,content-fn (1- k) n input1))
                ((when (reserrp tree2))
                 (mv (reserrf-push tree2) (nat-list-fix input)))
                ((mv tree3 input3) (abnf::parse-ichars "#" input2))
                ((when (reserrp tree3))
                 (mv (reserrf-push tree3) (nat-list-fix input))))
             (mv (abnf::make-tree-nonleaf
                  :rulename? (abnf::rulename ,content-rule)
                  :branches (list (list tree1) (list tree2) (list tree3)))
                 input3))
           ///
           (defret ,content-len<=-thm
             (<= (len rest-input) (len input))
             :rule-classes :linear
             :hints (("Goal" :induct t)))
           (defret ,content-len<-thm
             (implies (not (reserrp tree))
                      (< (len rest-input) (len input)))
             :rule-classes :linear
             :hints (("Goal" :induct t)))
           (defret ,content-decomp-thm
             (implies (not (reserrp tree))
                      (equal (append (abnf::tree->string tree) rest-input)
                             (nat-list-fix input)))
             :hints (("Goal"
                      :induct t
                      :in-theory (enable input-decomposition-of-parse-ichars
                                         abnf::tree->string
                                         abnf::tree-list->string
                                         abnf::tree-list-list->string))))
           (defret ,content-match-thm
             (implies (not (reserrp tree))
                      (cst-matchp tree ,content-rule))
             :hints (("Goal"
                      :induct t
                      :in-theory
                      (enable cst-matchp
                              tree-match-of-make-tree-nonleaf-elem
                              tree-match-element-p-when-cst-matchp$
                              tree-list-match-repetition-p-when-cst-list-rep-matchp$
                              tree-match-of-parse-ichars-elem
                              tree-terminatedp-of-parse-ichars
                              tree-terminatedp-of-lex-dquote
                              abnf::tree-terminatedp
                              abnf::tree-list-terminatedp
                              abnf::tree-list-list-terminatedp
                              abnf::tree-list-list-match-alternation-p
                              abnf::tree-list-list-match-concatenation-p
                              abnf::tree-list-match-repetition-p
                              abnf::tree-list-match-element-p
                              abnf::numrep-match-repeat-range-p))))
           (defret ,content-term-thm
             (implies (not (reserrp tree))
                      (abnf::tree-terminatedp tree))
             :hints (("Goal" :use ,content-match-thm
                             :in-theory (enable cst-matchp)))))))))

(def-lex-raw-content raw-string "raw-string-content"
  lex-raw-string-char "raw-string-char")

(def-lex-raw-content raw-byte-string "raw-byte-string-content"
  lex-ascii-for-raw "ascii-for-raw")

(def-lex-raw-content raw-c-string "raw-c-string-content"
  lex-raw-c-string-char "raw-c-string-char")

;;;;;;;;;;;;;;;;;;;;

(defsection def-lex-raw-literal
  :short "Event macro to define the lexing function for a raw literal."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each of the rules
     @('raw-string-literal'), @('raw-byte-string-literal'),
     and @('raw-c-string-literal')
     consists of a prefix, a content, and an optional suffix.
     The number of @('#') before the opening double quote
     is counted up front, and must not exceed 255 [SC10].
     Because of the suffix,
     the generated function takes a version of Unicode
     as its first argument."))

  (defmacro def-lex-raw-literal (fn-name rule prefix content-fn)
    (b* ((len<=-thm (acl2::packn-pos (list 'len-of- fn-name '-<=) fn-name))
         (len<-thm (acl2::packn-pos (list 'len-of- fn-name '-<) fn-name))
         (decomp-thm (acl2::packn-pos (list 'input-decomposition-of- fn-name)
                                      fn-name))
         (match-thm (acl2::packn-pos (list 'cst-matchp-of- fn-name) fn-name))
         (term-thm (acl2::packn-pos (list 'tree-terminatedp-of- fn-name)
                                    fn-name))
         (content-term-thm (acl2::packn-pos (list 'tree-terminatedp-of-
                                                  content-fn)
                                            fn-name)))
      `(define ,fn-name ((ver unicode::versionp) (input nat-listp))
         :returns (mv (tree abnf::tree-resultp)
                      (rest-input nat-listp))
         :short ,(acl2::concatenate 'acl2::string "Lex a @('" rule "').")
         (b* (((mv tree1 input1) (abnf::parse-schars ,prefix input))
              ((when (reserrp tree1))
               (mv (reserrf-push tree1) (nat-list-fix input)))
              (n (count-leading-hashes input1))
              ((when (> n 255))
               (mv (reserrf (list :too-many-raw-string-hashes n)) ; [SC10]
                   (nat-list-fix input)))
              ((mv tree2 input2) (,content-fn n n input1))
              ((when (reserrp tree2))
               (mv (reserrf-push tree2) (nat-list-fix input)))
              ((mv tree3 input3) (lex-option-suffix ver input2)))
           (mv (abnf::make-tree-nonleaf
                :rulename? (abnf::rulename ,rule)
                :branches (list (list tree1) (list tree2) (list tree3)))
               input3))
         ///
         (defret ,len<=-thm
           (<= (len rest-input) (len input))
           :rule-classes :linear)
         (defret ,len<-thm
           (implies (not (reserrp tree))
                    (< (len rest-input) (len input)))
           :rule-classes :linear)
         (defret ,decomp-thm
           (implies (not (reserrp tree))
                    (equal (append (abnf::tree->string tree) rest-input)
                           (nat-list-fix input)))
           :hints (("Goal" :in-theory (enable input-decomposition-of-parse-schars
                                              abnf::tree->string
                                              abnf::tree-list->string
                                              abnf::tree-list-list->string))))
         (defret ,match-thm
           (implies (not (reserrp tree))
                    (cst-matchp tree ,rule))
           :hints (("Goal"
                    :in-theory
                    (enable cst-matchp
                            tree-match-of-make-tree-nonleaf-elem
                            tree-match-element-p-when-cst-matchp$
                            tree-match-of-parse-schars-elem
                            tree-terminatedp-of-parse-schars
                            ,content-term-thm
                            tree-terminatedp-of-lex-option-suffix
                            abnf::tree-terminatedp
                            abnf::tree-list-terminatedp
                            abnf::tree-list-list-terminatedp
                            abnf::tree-list-list-match-alternation-p
                            abnf::tree-list-list-match-concatenation-p
                            abnf::tree-list-match-repetition-p
                            abnf::tree-list-match-element-p
                            abnf::numrep-match-repeat-range-p))))
         (defret ,term-thm
           (implies (not (reserrp tree))
                    (abnf::tree-terminatedp tree))
           :hints (("Goal" :use ,match-thm
                           :in-theory (enable cst-matchp))))))))

(def-lex-raw-literal lex-raw-string-literal
  "raw-string-literal" "r" lex-raw-string-content)

(def-lex-raw-literal lex-raw-byte-string-literal
  "raw-byte-string-literal" "br" lex-raw-byte-string-content)

(def-lex-raw-literal lex-raw-c-string-literal
  "raw-c-string-literal" "cr" lex-raw-c-string-content)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-punctuation-string ((chars stringp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a specific punctuation string
          into a @('punctuation') CST."
  (b* (((mv tree1 input1) (abnf::parse-ichars chars input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "punctuation")
         :branches (list (list tree1)))
        input1))
  ///

  (defret len-of-lex-punctuation-string-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-punctuation-string-<
    (implies (and (not (reserrp tree))
                  (consp (acl2::explode chars)))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-punctuation-string
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-punctuation ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('punctuation')."
  :long
  (xdoc::topstring
   (xdoc::p
    "We dispatch on the first character,
     and within each dispatch arm we try
     longer punctuation strings before shorter ones,
     to satisfy maximal munch [SC1]
     (e.g. @('>>=') lexes as one token,
     not as @('>') or @('>>') followed by more).")
   (xdoc::p
    "Note that @('/') is handled here,
     but the comment starts @('//') and @('/*')
     are recognized by the lexeme dispatch before
     punctuation lexing is tried,
     so no special care for them is needed here."))
  (b* ((input (nat-list-fix input))
       ((unless (consp input))
        (mv (reserrf (list :end-of-input :required "punctuation")) input))
       (nat (lnfix (car input))))
    (case nat
      (#x2b (lex-punctuation-cascade (list "+=" "+") input)) ; +
      (#x2d (lex-punctuation-cascade (list "->" "-=" "-") input)) ; -
      (#x2a (lex-punctuation-cascade (list "*=" "*") input)) ; *
      (#x2f (lex-punctuation-cascade (list "/=" "/") input)) ; /
      (#x25 (lex-punctuation-cascade (list "%=" "%") input)) ; %
      (#x5e (lex-punctuation-cascade (list "^=" "^") input)) ; ^
      (#x21 (lex-punctuation-cascade (list "!=" "!") input)) ; !
      (#x26 (lex-punctuation-cascade (list "&&" "&=" "&") input)) ; &
      (#x7c (lex-punctuation-cascade (list "||" "|=" "|") input)) ; |
      (#x3c (lex-punctuation-cascade (list "<<=" "<<" "<=" "<-" "<")
                                     input)) ; <
      (#x3e (lex-punctuation-cascade (list ">>=" ">>" ">=" ">") input)) ; >
      (#x3d (lex-punctuation-cascade (list "==" "=>" "=") input)) ; =
      (#x40 (lex-punctuation-cascade (list "@") input)) ; @
      (#x5f (lex-punctuation-cascade (list "_") input)) ; _
      (#x2e (lex-punctuation-cascade (list "..=" "..." ".." ".") input)) ; .
      (#x2c (lex-punctuation-cascade (list ",") input)) ; ,
      (#x3b (lex-punctuation-cascade (list ";") input)) ; ;
      (#x3a (lex-punctuation-cascade (list "::" ":") input)) ; :
      (#x23 (lex-punctuation-cascade (list "#") input)) ; #
      (#x24 (lex-punctuation-cascade (list "$") input)) ; $
      (#x3f (lex-punctuation-cascade (list "?") input)) ; ?
      (#x7e (lex-punctuation-cascade (list "~") input)) ; ~
      (t (mv (reserrf (list :found nat :required "punctuation")) input))))
  :prepwork
  ((define lex-punctuation-cascade ((stringlist string-listp)
                                    (input nat-listp))
     :returns (mv (tree abnf::tree-resultp)
                  (rest-input nat-listp))
     :parents nil
     :guard-hints (("Goal" :in-theory (enable string-listp)))
     :measure (len stringlist)
     (b* ((stringlist (string-list-fix stringlist))
          ((when (atom stringlist))
           (mv (reserrf (list :no-punctuation-matched))
               (nat-list-fix input)))
          ((mv tree input1) (lex-punctuation-string (car stringlist) input))
          ((when (not (reserrp tree))) (mv tree input1)))
       (lex-punctuation-cascade (cdr stringlist) input))
     ///
     (defret len-of-lex-punctuation-cascade-<=
       (<= (len rest-input) (len input))
       :rule-classes :linear
       :hints (("Goal"
                :induct t
                :in-theory (enable lex-punctuation-cascade))))
     (defret input-decomposition-of-lex-punctuation-cascade
       (implies (not (reserrp tree))
                (equal (append (abnf::tree->string tree) rest-input)
                       (nat-list-fix input)))
       :hints (("Goal"
                :induct t
                :in-theory
                (enable lex-punctuation-cascade
                        input-decomposition-of-lex-punctuation-string))))))
  ///

  (defret len-of-lex-punctuation-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-punctuation-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear
    :hints (("Goal"
             :in-theory (enable lex-punctuation-cascade
                                lex-punctuation-string))))

  (defret input-decomposition-of-lex-punctuation
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal"
             :in-theory
             (enable input-decomposition-of-lex-punctuation-cascade))))

  (defret cst-matchp-of-lex-punctuation
    (implies (not (reserrp tree))
             (cst-matchp tree "punctuation"))
    :hints (("Goal"
             :in-theory
             (enable lex-punctuation-cascade
                     lex-punctuation-string
                     cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-punctuation
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-punctuation
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-delimiter ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('delimiter')."
  (b* (((mv nat? input1) (abnf::parse-next input))
       ((when (reserrp nat?))
        (mv (reserrf-push nat?) (nat-list-fix input)))
       (nat (lnfix nat?))
       ((unless (or (eql nat #x28) ; (
                    (eql nat #x29) ; )
                    (eql nat #x5b) ; [
                    (eql nat #x5d) ; ]
                    (eql nat #x7b) ; {
                    (eql nat #x7d))) ; }
        (mv (reserrf (list :found nat :required "delimiter"))
            (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "delimiter")
         :branches (list (list (abnf::tree-leafterm (list nat)))))
        input1))
  ///

  (defret len-of-lex-delimiter-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-delimiter-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-delimiter
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::parse-next
                                       abnf::tree->string))))

  (defret cst-matchp-of-lex-delimiter
    (implies (not (reserrp tree))
             (cst-matchp tree "delimiter"))
    :hints (("Goal"
             :in-theory
             (enable abnf::parse-next
                     cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-match-element-p
                     abnf::tree-match-char-val-p))))

  (defret tree-terminatedp-of-lex-delimiter
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-delimiter
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-inner-line-doc ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('inner-line-doc')."
  (b* (((mv tree1 input1) (abnf::parse-ichars "//!" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-not-lf input1)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "inner-line-doc")
         :branches (list (list tree1) trees2))
        input2))
  ///

  (defret len-of-lex-inner-line-doc-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-inner-line-doc-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-inner-line-doc
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-inner-line-doc
    (implies (not (reserrp tree))
             (cst-matchp tree "inner-line-doc"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-inner-line-doc
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-inner-line-doc
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-outer-line-doc ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('outer-line-doc')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the @('///'), the optional content part
     requires a @('not-slash-lf') character first;
     if it is absent (e.g. at end of line),
     the option CST is empty."))
  (b* (((mv tree1 input1) (abnf::parse-ichars "///" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-not-slash-lf input1))
       ((when (reserrp tree2)) ; empty option
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "outer-line-doc")
             :branches (list (list tree1)
                             (list (abnf::make-tree-nonleaf
                                    :rulename? nil
                                    :branches nil))))
            input1))
       ((mv trees3 input3) (lex-*-not-lf input2)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "outer-line-doc")
         :branches (list (list tree1)
                         (list (abnf::make-tree-nonleaf
                                :rulename? nil
                                :branches (list (list tree2) trees3)))))
        input3))
  ///

  (defret len-of-lex-outer-line-doc-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-outer-line-doc-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-outer-line-doc
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-outer-line-doc
    (implies (not (reserrp tree))
             (cst-matchp tree "outer-line-doc"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-make-tree-nonleaf-option-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-not-slash-lf
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-outer-line-doc
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-outer-line-doc
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-line-comment ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('line-comment')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the @('//'), the optional content part starts with
     either a character that is not @('/'), @('!'), or a line feed,
     or a second @('//');
     the latter makes @('////...') a plain line comment
     (see the grammar and @(tsee lex-comment))."))
  (b* (((mv tree1 input1) (abnf::parse-ichars "//" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-not-slash-bang-lf input1))
       ((mv tree2 input2) (if (reserrp tree2)
                              (abnf::parse-ichars "//" input1)
                            (mv tree2 input2)))
       ((when (reserrp tree2)) ; empty option
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "line-comment")
             :branches (list (list tree1)
                             (list (abnf::make-tree-nonleaf
                                    :rulename? nil
                                    :branches nil))))
            input1))
       (group-tree (abnf::make-tree-nonleaf
                    :rulename? nil
                    :branches (list (list tree2))))
       ((mv trees3 input3) (lex-*-not-lf input2)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "line-comment")
         :branches (list (list tree1)
                         (list (abnf::make-tree-nonleaf
                                :rulename? nil
                                :branches (list (list group-tree) trees3)))))
        input3))
  ///

  (defret len-of-lex-line-comment-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-line-comment-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-line-comment
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-line-comment
    (implies (not (reserrp tree))
             (cst-matchp tree "line-comment"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-of-make-tree-nonleaf-option-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-not-slash-bang-lf
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-line-comment
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-line-comment
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The stars and slashes within a block comment.

(define lex-block-star ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('\"*\"') element within a block comment."
  :long
  (xdoc::topstring
   (xdoc::p
    "A @('*') immediately followed by a @('/') closes a comment,
     so it is not one of these elements: the function fails on it."))
  (b* ((input (nat-list-fix input))
       ((when (prefixp (list #x2a #x2f) input)) ; */
        (mv (reserrf (list :found "*/" :required "*")) input))
       ((mv tree input1) (abnf::parse-ichars "*" input))
       ((when (reserrp tree))
        (mv (reserrf-push tree) input)))
    (mv tree input1))
  ///

  (defret len-of-lex-block-star-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-block-star-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-block-star
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars))))

  (defret cst-matchp-of-lex-block-star
    (implies (not (reserrp tree))
             (cst-matchp tree "\"*\""))
    :hints (("Goal" :in-theory (enable cst-matchp
                                       tree-match-of-parse-ichars-elem
                                       tree-terminatedp-of-parse-ichars))))

  (defret tree-terminatedp-of-lex-block-star
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-block-star
                    :in-theory (enable cst-matchp)))))

(def-lex-repetition lex-*-block-star
  lex-block-star "\"*\"" "*\"*\"")

;;;;;;;;;;;;;;;;;;;;

(define lex-block-slash ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('\"/\"') element within a block comment."
  :long
  (xdoc::topstring
   (xdoc::p
    "A @('/') immediately followed by a @('*') opens a nested comment,
     so it is not one of these elements: the function fails on it."))
  (b* ((input (nat-list-fix input))
       ((when (prefixp (list #x2f #x2a) input)) ; /*
        (mv (reserrf (list :found "/*" :required "/")) input))
       ((mv tree input1) (abnf::parse-ichars "/" input))
       ((when (reserrp tree))
        (mv (reserrf-push tree) input)))
    (mv tree input1))
  ///

  (defret len-of-lex-block-slash-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-block-slash-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-block-slash
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars))))

  (defret cst-matchp-of-lex-block-slash
    (implies (not (reserrp tree))
             (cst-matchp tree "\"/\""))
    :hints (("Goal" :in-theory (enable cst-matchp
                                       tree-match-of-parse-ichars-elem
                                       tree-terminatedp-of-parse-ichars))))

  (defret tree-terminatedp-of-lex-block-slash
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-block-slash
                    :in-theory (enable cst-matchp)))))

(def-lex-repetition lex-*-block-slash
  lex-block-slash "\"/\"" "*\"/\"")

;;;;;;;;;;;;;;;;;;;;

(define lex-block-star-run ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('block-star-run')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the stars within a block comment that do not close it,
     with the character after them,
     which is neither a @('*') nor a @('/').
     The function fails on the stars before a closing @('*/'):
     the last of them is not one of these elements
     (see @(tsee lex-block-star)),
     and no character other than @('*') and @('/')
     follows the others."))
  (b* (((mv tree1 input1) (lex-block-star input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-block-star input1))
       ((mv tree3 input3) (lex-not-star-slash input2))
       ((when (reserrp tree3))
        (mv (reserrf-push tree3) (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "block-star-run")
         :branches (list (cons tree1 trees2) (list tree3)))
        input3))
  ///

  (defret len-of-lex-block-star-run-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-block-star-run-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-block-star-run
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal"
             :in-theory
             (enable input-decomposition-of-lex-*-block-star
                     abnf::tree->string
                     abnf::tree-list->string
                     abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-block-star-run
    (implies (not (reserrp tree))
             (cst-matchp tree "block-star-run"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     cst-matchp-of-lex-block-star
                     tree-terminatedp-of-lex-block-star
                     cst-list-elem-matchp-of-lex-*-block-star
                     tree-list-terminatedp-of-lex-*-block-star
                     tree-terminatedp-of-lex-not-star-slash
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-block-star-run
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-block-star-run
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines lex-block-comment-or-doc-fns
  :short "Lexing functions for (nested) block comments."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rust block comments nest,
     so these functions are mutually recursive:
     a @('block-comment-or-doc') contains @('block-item')s,
     and a @('block-item') may be a @('block-comment-or-doc').
     The rule @('block-comment-or-doc')
     is for a block comment of any kind,
     as it occurs nested in another.
     The block comments that are lexemes,
     plain ones and doc comments, have rules of their own,
     which also use @('block-item');
     see @(tsee lex-block-comment),
     @(tsee lex-outer-block-doc), and @(tsee lex-inner-block-doc).
     An item that starts with @('/*') is always a nested comment,
     as in rustc.
     An item does not start with @('*/'),
     which closes the current comment
     (see @(tsee lex-block-star)),
     so the item repetition stops there at the latest;
     it stops before the stars that precede a closing @('*/'),
     which the function for a comment takes after the items.
     This is the scan of [SC2]
     (see @(see extra-grammatical-restrictions)).")
   (xdoc::p
    "The termination measure pairs the input length with
     a rank that orders the functions at equal input length;
     the item repetition recurses only when
     the item consumed some input,
     which the @(tsee mbt) test makes available
     to the termination proof.
     Guard verification is deferred until
     the length theorems are available.")
   (xdoc::p
    "The function for a @('block-slash-run') is one of these functions
     because the slashes may be followed by a nested comment:
     the last slash before a @('*') opens that comment
     (see @(tsee lex-block-slash)),
     and the slashes before it are the run."))
  :verify-guards nil

  (define lex-block-comment-or-doc ((input nat-listp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :measure (acl2::two-nats-measure (len input) 0)
    (b* (((mv tree-open input1) (abnf::parse-ichars "/*" input))
         ((when (reserrp tree-open))
          (mv (reserrf-push tree-open) (nat-list-fix input)))
         ((mv trees-items input2) (lex-*-block-item input1))
         ((mv trees-stars input3) (lex-*-block-star input2))
         ((mv tree-close input4) (abnf::parse-ichars "*/" input3))
         ((when (reserrp tree-close))
          (mv (reserrf (list :unclosed-block-comment))
              (nat-list-fix input))))
      (mv (abnf::make-tree-nonleaf
           :rulename? (abnf::rulename "block-comment-or-doc")
           :branches (list (list tree-open)
                           trees-items
                           trees-stars
                           (list tree-close)))
          input4)))

  (define lex-block-slash-run ((input nat-listp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :measure (acl2::two-nats-measure (len input) 1)
    (b* (((mv tree1 input1) (lex-block-slash input))
         ((when (reserrp tree1))
          (mv (reserrf-push tree1) (nat-list-fix input)))
         ((mv trees2 input2) (lex-*-block-slash input1))
         ((mv tree3 input3) (lex-not-star-slash input2))
         ((when (not (reserrp tree3)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "block-slash-run")
               :branches (list (cons tree1 trees2)
                               (list (abnf::make-tree-nonleaf
                                      :rulename? nil
                                      :branches (list (list tree3))))))
              input3))
         ((mv tree3 input3) (lex-block-comment-or-doc input2))
         ((when (reserrp tree3))
          (mv (reserrf-push tree3) (nat-list-fix input))))
      (mv (abnf::make-tree-nonleaf
           :rulename? (abnf::rulename "block-slash-run")
           :branches (list (cons tree1 trees2)
                           (list (abnf::make-tree-nonleaf
                                  :rulename? nil
                                  :branches (list (list tree3))))))
          input3)))

  (define lex-block-item ((input nat-listp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :measure (acl2::two-nats-measure (len input) 2)
    (b* ((input (nat-list-fix input))
         ((when (prefixp (list #x2f #x2a) input)) ; starts with /*
          (b* (((mv tree input1) (lex-block-comment-or-doc input))
               ((when (reserrp tree)) (mv (reserrf-push tree) input)))
            (mv (abnf::make-tree-nonleaf
                 :rulename? (abnf::rulename "block-item")
                 :branches (list (list tree)))
                input1)))
         ((mv tree input1) (lex-not-star-slash input))
         ((when (not (reserrp tree)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "block-item")
               :branches (list (list tree)))
              input1))
         ((mv tree input1) (lex-block-star-run input))
         ((when (not (reserrp tree)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "block-item")
               :branches (list (list tree)))
              input1))
         ((mv tree input1) (lex-block-slash-run input))
         ((when (reserrp tree)) (mv (reserrf-push tree) input)))
      (mv (abnf::make-tree-nonleaf
           :rulename? (abnf::rulename "block-item")
           :branches (list (list tree)))
          input1)))

  (define lex-*-block-item ((input nat-listp))
    :returns (mv (trees abnf::tree-listp)
                 (rest-input nat-listp))
    :measure (acl2::two-nats-measure (len input) 3)
    (b* ((input (nat-list-fix input))
         ((mv tree input1) (lex-block-item input))
         ((when (reserrp tree)) (mv nil input))
         ((unless (mbt (< (len input1) (len input)))) (mv nil input))
         ((mv trees input2) (lex-*-block-item input1)))
      (mv (cons tree trees) input2)))

  ///

  (std::defret-mutual len-of-lex-block-comment-or-doc-fns-<=
    (defret len-of-lex-block-comment-or-doc-<=
      (<= (len rest-input) (len input))
      :rule-classes :linear
      :fn lex-block-comment-or-doc)
    (defret len-of-lex-block-slash-run-<=
      (<= (len rest-input) (len input))
      :rule-classes :linear
      :fn lex-block-slash-run)
    (defret len-of-lex-block-item-<=
      (<= (len rest-input) (len input))
      :rule-classes :linear
      :fn lex-block-item)
    (defret len-of-lex-*-block-item-<=
      (<= (len rest-input) (len input))
      :rule-classes :linear
      :fn lex-*-block-item)
    :hints (("Goal"
             :expand ((lex-block-comment-or-doc input)
                      (lex-block-slash-run input)
                      (lex-block-item input)
                      (lex-*-block-item input))
             :in-theory (enable lex-block-comment-or-doc
                                lex-block-slash-run
                                lex-block-item
                                lex-*-block-item))))

  (std::defret-mutual len-of-lex-block-comment-or-doc-fns-<
    (defret len-of-lex-block-comment-or-doc-<
      (implies (not (reserrp tree))
               (< (len rest-input) (len input)))
      :rule-classes :linear
      :fn lex-block-comment-or-doc)
    (defret len-of-lex-block-slash-run-<
      (implies (not (reserrp tree))
               (< (len rest-input) (len input)))
      :rule-classes :linear
      :fn lex-block-slash-run)
    (defret len-of-lex-block-item-<
      (implies (not (reserrp tree))
               (< (len rest-input) (len input)))
      :rule-classes :linear
      :fn lex-block-item)
    (defret len-of-lex-*-block-item-<-trivial
      t
      :rule-classes nil
      :fn lex-*-block-item)
    :hints (("Goal"
             :expand ((lex-block-comment-or-doc input)
                      (lex-block-slash-run input)
                      (lex-block-item input)
                      (lex-*-block-item input))
             :in-theory (enable lex-block-comment-or-doc
                                lex-block-slash-run
                                lex-block-item
                                lex-*-block-item))))

  (verify-guards lex-block-comment-or-doc)

  (std::defret-mutual input-decomposition-of-lex-block-comment-or-doc-fns
    (defret input-decomposition-of-lex-block-comment-or-doc
      (implies (not (reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input)))
      :fn lex-block-comment-or-doc)
    (defret input-decomposition-of-lex-block-slash-run
      (implies (not (reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input)))
      :fn lex-block-slash-run)
    (defret input-decomposition-of-lex-block-item
      (implies (not (reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input)))
      :fn lex-block-item)
    (defret input-decomposition-of-lex-*-block-item
      (equal (append (abnf::tree-list->string trees) rest-input)
             (nat-list-fix input))
      :fn lex-*-block-item)
    :hints (("Goal"
             :expand ((lex-block-comment-or-doc input)
                      (lex-block-slash-run input)
                      (lex-block-item input)
                      (lex-*-block-item input))
             :in-theory (enable lex-block-comment-or-doc
                                lex-block-slash-run
                                lex-block-item
                                lex-*-block-item
                                input-decomposition-of-parse-ichars
                                input-decomposition-of-lex-*-block-star
                                input-decomposition-of-lex-*-block-slash
                                abnf::tree->string
                                abnf::tree-list->string
                                abnf::tree-list-list->string))))

  (std::defret-mutual cst-matchp-of-lex-block-comment-or-doc-fns
    (defret cst-matchp-of-lex-block-comment-or-doc
      (implies (not (reserrp tree))
               (cst-matchp tree "block-comment-or-doc"))
      :fn lex-block-comment-or-doc)
    (defret cst-matchp-of-lex-block-slash-run
      (implies (not (reserrp tree))
               (cst-matchp tree "block-slash-run"))
      :fn lex-block-slash-run)
    (defret cst-matchp-of-lex-block-item
      (implies (not (reserrp tree))
               (cst-matchp tree "block-item"))
      :fn lex-block-item)
    (defret cst-list-elem-matchp-of-lex-*-block-item
      (cst-list-elem-matchp trees "block-item")
      :fn lex-*-block-item)
    :hints (("Goal"
             :expand ((lex-block-comment-or-doc input)
                      (lex-block-slash-run input)
                      (lex-block-item input)
                      (lex-*-block-item input))
             :in-theory
             (enable lex-block-comment-or-doc
                     lex-block-slash-run
                     lex-block-item
                     lex-*-block-item
                     cst-matchp
                     cst-list-elem-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-make-tree-nonleaf-group-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-not-star-slash
                     cst-matchp-of-lex-block-star-run
                     tree-terminatedp-of-lex-block-star-run
                     cst-matchp-of-lex-block-slash
                     tree-terminatedp-of-lex-block-slash
                     cst-list-elem-matchp-of-lex-*-block-slash
                     tree-list-terminatedp-of-lex-*-block-slash
                     cst-list-elem-matchp-of-lex-*-block-star
                     tree-list-terminatedp-of-lex-*-block-star
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-block-comment-or-doc
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :fn lex-block-comment-or-doc
    :hints (("Goal" :use cst-matchp-of-lex-block-comment-or-doc
                    :in-theory (enable cst-matchp))))

  (defret tree-terminatedp-of-lex-block-slash-run
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :fn lex-block-slash-run
    :hints (("Goal" :use cst-matchp-of-lex-block-slash-run
                    :in-theory (enable cst-matchp))))

  (defret tree-terminatedp-of-lex-block-item
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :fn lex-block-item
    :hints (("Goal" :use cst-matchp-of-lex-block-item
                    :in-theory (enable cst-matchp))))

  (defret tree-list-terminatedp-of-lex-*-block-item
    (abnf::tree-list-terminatedp trees)
    :fn lex-*-block-item
    :hints (("Goal" :use cst-list-elem-matchp-of-lex-*-block-item
                    :in-theory (enable cst-list-elem-matchp))))

  (defret cst-list-rep-matchp-of-lex-*-block-item
    (cst-list-rep-matchp trees "*block-item")
    :fn lex-*-block-item
    :hints (("Goal"
             :in-theory
             (enable cst-list-rep-matchp
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     abnf::tree-list-match-repetition-p
                     abnf::numrep-match-repeat-range-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-block-first-item ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('block-first-item')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what a plain block comment has right after its @('/*'),
     unless only stars come before its closing @('*/'):
     a nested block comment, if the input starts with @('/*');
     otherwise a character other than @('*'), @('!'), and @('/');
     otherwise two or more stars
     and a character other than @('*') and @('/'),
     that is, a @('*') and a @('block-star-run');
     otherwise a @('block-slash-run').
     The function fails on the stars before a closing @('*/'),
     as the function for a @('block-star-run') does
     (see @(tsee lex-block-star-run)):
     those stars are not a first item."))
  (b* ((input (nat-list-fix input))
       ((when (prefixp (list #x2f #x2a) input)) ; /*
        (b* (((mv tree input1) (lex-block-comment-or-doc input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "block-first-item")
               :branches (list (list tree)))
              input1)))
       ((mv tree input1) (lex-not-star-bang-slash input))
       ((when (not (reserrp tree)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "block-first-item")
             :branches (list (list tree)))
            input1))
       ((mv tree-star input1) (lex-block-star input))
       ((when (not (reserrp tree-star)))
        (b* (((mv tree-run input2) (lex-block-star-run input1))
             ((when (reserrp tree-run)) (mv (reserrf-push tree-run) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "block-first-item")
               :branches (list (list tree-star) (list tree-run)))
              input2)))
       ((mv tree input1) (lex-block-slash-run input))
       ((when (reserrp tree)) (mv (reserrf-push tree) input)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "block-first-item")
         :branches (list (list tree)))
        input1))
  ///

  (defret len-of-lex-block-first-item-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-block-first-item-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-block-first-item
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-block-first-item
    (implies (not (reserrp tree))
             (cst-matchp tree "block-first-item"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-block-comment-or-doc
                     tree-terminatedp-of-lex-not-star-bang-slash
                     cst-matchp-of-lex-block-star
                     tree-terminatedp-of-lex-block-star
                     cst-matchp-of-lex-block-star-run
                     tree-terminatedp-of-lex-block-star-run
                     cst-matchp-of-lex-block-slash-run
                     tree-terminatedp-of-lex-block-slash-run
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-block-first-item
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-block-first-item
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-block-comment ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('block-comment')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a block comment that is not a doc comment.
     After the @('/*') there is a first item and other items,
     or neither:
     the function for the first item fails
     when only stars come before the closing @('*/'),
     as in @('/**/') and @('/***/').
     The items after the first one, the stars before the closing @('*/'),
     and the closing @('*/')
     are lexed as in every block comment
     (see @(tsee lex-block-comment-or-doc-fns))."))
  (b* (((mv tree1 input1) (abnf::parse-ichars "/*" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree-first input2) (lex-block-first-item input1))
       ((mv tree2 input3)
        (if (reserrp tree-first)
            (mv (abnf::make-tree-nonleaf :rulename? nil :branches nil)
                input1)
          (b* (((mv trees-items input3) (lex-*-block-item input2)))
            (mv (abnf::make-tree-nonleaf
                 :rulename? nil
                 :branches (list (list tree-first) trees-items))
                input3))))
       ((mv trees3 input4) (lex-*-block-star input3))
       ((mv tree4 input5) (abnf::parse-ichars "*/" input4))
       ((when (reserrp tree4))
        (mv (reserrf (list :unclosed-block-comment))
            (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "block-comment")
         :branches (list (list tree1) (list tree2) trees3 (list tree4)))
        input5))
  ///

  (defret len-of-lex-block-comment-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-block-comment-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-block-comment
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-lex-*-block-star
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-block-comment
    (implies (not (reserrp tree))
             (cst-matchp tree "block-comment"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-of-make-tree-nonleaf-option-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-block-first-item
                     cst-list-elem-matchp-of-lex-*-block-star
                     tree-list-terminatedp-of-lex-*-block-star
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-block-comment
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-block-comment
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-outer-block-doc ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('outer-block-doc')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the @('/**'), there must be a character
     other than @('*') and @('/'):
     with a @('*') there the comment is a plain one,
     and a @('/') there ends the plain comment @('/**/').
     The items, the stars before the closing @('*/'),
     and the closing @('*/')
     are lexed as in every block comment
     (see @(tsee lex-block-comment-or-doc-fns))."))
  (b* (((mv tree1 input1) (abnf::parse-ichars "/**" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv tree2 input2) (lex-not-star-slash input1))
       ((when (reserrp tree2))
        (mv (reserrf-push tree2) (nat-list-fix input)))
       ((mv trees3 input3) (lex-*-block-item input2))
       ((mv trees4 input4) (lex-*-block-star input3))
       ((mv tree5 input5) (abnf::parse-ichars "*/" input4))
       ((when (reserrp tree5))
        (mv (reserrf (list :unclosed-block-comment))
            (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "outer-block-doc")
         :branches (list (list tree1)
                         (list tree2)
                         trees3
                         trees4
                         (list tree5)))
        input5))
  ///

  (defret len-of-lex-outer-block-doc-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-outer-block-doc-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-outer-block-doc
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-lex-*-block-star
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-outer-block-doc
    (implies (not (reserrp tree))
             (cst-matchp tree "outer-block-doc"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     tree-terminatedp-of-lex-not-star-slash
                     cst-list-elem-matchp-of-lex-*-block-star
                     tree-list-terminatedp-of-lex-*-block-star
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-outer-block-doc
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-outer-block-doc
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-inner-block-doc ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex an @('inner-block-doc')."
  :long
  (xdoc::topstring
   (xdoc::p
    "After the @('/*!'), the items, the stars before the closing @('*/'),
     and the closing @('*/')
     are lexed as in every block comment
     (see @(tsee lex-block-comment-or-doc-fns))."))
  (b* (((mv tree1 input1) (abnf::parse-ichars "/*!" input))
       ((when (reserrp tree1))
        (mv (reserrf-push tree1) (nat-list-fix input)))
       ((mv trees2 input2) (lex-*-block-item input1))
       ((mv trees3 input3) (lex-*-block-star input2))
       ((mv tree4 input4) (abnf::parse-ichars "*/" input3))
       ((when (reserrp tree4))
        (mv (reserrf (list :unclosed-block-comment))
            (nat-list-fix input))))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "inner-block-doc")
         :branches (list (list tree1) trees2 trees3 (list tree4)))
        input4))
  ///

  (defret len-of-lex-inner-block-doc-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-inner-block-doc-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-inner-block-doc
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable input-decomposition-of-parse-ichars
                                       input-decomposition-of-lex-*-block-star
                                       abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-inner-block-doc
    (implies (not (reserrp tree))
             (cst-matchp tree "inner-block-doc"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-list-match-element-p-when-cst-list-elem-matchp$
                     cst-list-elem-matchp-of-lex-*-block-star
                     tree-list-terminatedp-of-lex-*-block-star
                     tree-list-match-repetition-p-when-cst-list-rep-matchp$
                     tree-match-of-parse-ichars-elem
                     tree-terminatedp-of-parse-ichars
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-inner-block-doc
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-inner-block-doc
                    :in-theory (enable cst-matchp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define doc-comment-cr-p ((tree abnf::treep))
  :returns (yes/no booleanp)
  :short "Check if the text of a doc comment CST
          has a carriage return [SC3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc rejects a doc comment, line or block,
     that contains a carriage return.
     The rules for doc comments let them extend over one,
     so this check is made on the lexed doc comment:
     the comment does not end before the carriage return
     (see @(tsee lex-comment))."))
  (and (member-equal #xd (abnf::tree->string tree)) t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-comment ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('comment')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The alternative is chosen by lookahead,
     which realizes rustc's classification of comments
     (and maximal munch [SC1], for
     the @('//') / @('///') / @('//!') / @('////') quirks):
     @('/*!') starts an inner block doc comment;
     @('/**') starts an outer block doc comment
     if the next character is neither @('*') nor @('/');
     any other @('/*') starts a plain block comment;
     @('//!') starts an inner line doc comment;
     @('///') starts an outer line doc comment,
     unless a fourth @('/') follows,
     in which case the (longer) plain line comment wins;
     any other @('//') starts a plain line comment.")
   (xdoc::p
    "A doc comment of any of the four kinds
     is rejected if it contains a carriage return [SC3]
     (see @(tsee doc-comment-cr-p))."))
  (b* ((input (nat-list-fix input))
       ((when (prefixp (list #x2f #x2a #x21) input)) ; /*!
        (b* (((mv tree input1) (lex-inner-block-doc input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input))
             ((when (doc-comment-cr-p tree))
              (mv (reserrf (list :carriage-return-in-doc-comment)) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "comment")
               :branches (list (list tree)))
              input1)))
       ((when (and (prefixp (list #x2f #x2a #x2a) input) ; /**
                   (not (prefixp (list #x2f #x2a #x2a #x2a) input)) ; not /***
                   (not (prefixp (list #x2f #x2a #x2a #x2f) input)))) ; not /**/
        (b* (((mv tree input1) (lex-outer-block-doc input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input))
             ((when (doc-comment-cr-p tree))
              (mv (reserrf (list :carriage-return-in-doc-comment)) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "comment")
               :branches (list (list tree)))
              input1)))
       ((when (prefixp (list #x2f #x2a) input)) ; /*
        (b* (((mv tree input1) (lex-block-comment input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "comment")
               :branches (list (list tree)))
              input1)))
       ((when (prefixp (list #x2f #x2f #x21) input)) ; //!
        (b* (((mv tree input1) (lex-inner-line-doc input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input))
             ((when (doc-comment-cr-p tree))
              (mv (reserrf (list :carriage-return-in-doc-comment)) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "comment")
               :branches (list (list tree)))
              input1)))
       ((when (and (prefixp (list #x2f #x2f #x2f) input)
                   (not (prefixp (list #x2f #x2f #x2f #x2f) input)))) ; ///
        (b* (((mv tree input1) (lex-outer-line-doc input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input))
             ((when (doc-comment-cr-p tree))
              (mv (reserrf (list :carriage-return-in-doc-comment)) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "comment")
               :branches (list (list tree)))
              input1)))
       ((mv tree input1) (lex-line-comment input))
       ((when (reserrp tree)) (mv (reserrf-push tree) input)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "comment")
         :branches (list (list tree)))
        input1))
  ///

  (defret len-of-lex-comment-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-comment-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-comment
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-comment
    (implies (not (reserrp tree))
             (cst-matchp tree "comment"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-block-comment
                     tree-terminatedp-of-lex-outer-block-doc
                     tree-terminatedp-of-lex-inner-block-doc
                     tree-terminatedp-of-lex-inner-line-doc
                     tree-terminatedp-of-lex-outer-line-doc
                     tree-terminatedp-of-lex-line-comment
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-comment
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-comment
                    :in-theory
                    (union-theories (theory 'acl2::minimal-theory)
                                    '((:definition cst-matchp$)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-token ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('token')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The alternative is chosen by lookahead at the first characters:
     a single quote starts a character literal or, failing that,
     a lifetime (a character literal that lexes is always longer
     than a lifetime starting at the same quote);
     a double quote starts a string literal;
     the literal prefixes
     @('b') followed by a quote,
     @('br') or @('cr') followed by a double quote or @('#'),
     @('c') followed by a double quote,
     and @('r') followed by a double quote or @('#')
     attempt the corresponding literal first;
     then @('r#') attempts a raw identifier,
     falling back to an identifier
     (which for e.g. @('r#1') lexes @('r')
     and then fails via [SC8] below,
     since @('1') is not an identifier start);
     a non-ASCII character can only start an identifier or keyword,
     which it does if it has the property @('XID_Start') [SC4];
     a letter starts an identifier or keyword;
     an underscore starts an identifier if
     an identifier-continue character follows,
     otherwise it is punctuation;
     a decimal digit starts a number literal,
     which is a float literal or an integer literal
     according to what follows its first digits
     (see @(tsee float-literal-ahead-p));
     a bracket character is a delimiter;
     anything else is attempted as punctuation.")
   (xdoc::p
    "After lexing a (non-raw) identifier or keyword,
     or a lone underscore,
     the reserved prefix side condition [SC8] applies:
     if the next character is @('#'), @('''), or @('\"'),
     the input is rejected
     (e.g. @('foo#bar'), @('_x#'), and @('_#') do not lex
     in the supported editions).
     Genuine raw identifiers are not affected,
     because @('r#') followed by an identifier start
     lexes as a raw identifier;
     nor are valid literals with prefixes,
     which lex as single literals.
     A literal with a prefix that fails to lex
     (e.g. a byte string containing a unicode escape)
     falls back to the identifier,
     which [SC8] then rejects.")
   (xdoc::p
    "After lexing a character, byte, or string literal (of any kind),
     the side condition [SC11] applies:
     if the next character is @('_'), the input is rejected
     (e.g. @('\"Foo\"_') does not lex,
     while @('\"Foo\"__') lexes as a literal with suffix @('__')).
     A suffix has already been lexed greedily,
     so such an underscore is not followed by
     an identifier-continue character.")
   (xdoc::p
    "After lexing a lifetime,
     the side condition [SC12] applies:
     if the next character is a single quote, the input is rejected
     (e.g. @(''ab''), which rustc reads as
     a character literal with two characters).
     So does the lifetime case of [SC8]:
     if the lifetime is not raw and the next character is @('#'),
     the input is rejected (e.g. @(''a#'), and also @(''r#1'),
     which is the lifetime @(''r') followed by @('#')).
     The text of a raw lifetime starts with @(''r#'),
     which the text of no other lifetime does."))
  (b* ((input (nat-list-fix input))
       ((mv nat? &) (abnf::parse-next input))
       ((when (reserrp nat?))
        (mv (reserrf-push nat?) input))
       (nat (lnfix nat?))
       ((when (eql nat #x27)) ; '
        (b* (((mv char-tree input1) (lex-char-literal ver input))
             ((when (not (reserrp char-tree)))
              (if (prefixp (list #x5f) input1) ; _ [SC11]
                  (mv (reserrf (list :underscore-literal-suffix
                                     (abnf::tree->string char-tree)))
                      input)
                (mv (abnf::make-tree-nonleaf
                     :rulename? (abnf::rulename "token")
                     :branches (list (list char-tree)))
                    input1)))
             ((mv tree input1) (lex-lifetime-token ver input))
             ((when (reserrp tree)) (mv (reserrf-push char-tree) input))
             (string (abnf::tree->string tree))
             ((when (prefixp (list #x27) input1)) ; ' [SC12]
              (mv (reserrf (list :lifetime-followed-by-quote string))
                  input))
             ((when (and (prefixp (list #x23) input1) ; # [SC8]
                         (not (prefixp (list #x27 #x72 #x23) string))))
              (mv (reserrf (list :reserved-prefix string)) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "token")
               :branches (list (list tree)))
              input1)))
       ((when (eql nat #x22)) ; "
        (b* (((mv tree input1) (lex-string-literal ver input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input))
             ((when (prefixp (list #x5f) input1)) ; _ [SC11]
              (mv (reserrf (list :underscore-literal-suffix
                                 (abnf::tree->string tree)))
                  input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "token")
               :branches (list (list tree)))
              input1)))
       ((mv tree input1)
        (cond ((prefixp (list #x62 #x27) input) ; b'
               (lex-byte-literal ver input))
              ((prefixp (list #x62 #x22) input) ; b"
               (lex-byte-string-literal ver input))
              ((or (prefixp (list #x62 #x72 #x22) input) ; br"
                   (prefixp (list #x62 #x72 #x23) input)) ; br#
               (lex-raw-byte-string-literal ver input))
              ((prefixp (list #x63 #x22) input) ; c"
               (lex-c-string-literal ver input))
              ((or (prefixp (list #x63 #x72 #x22) input) ; cr"
                   (prefixp (list #x63 #x72 #x23) input)) ; cr#
               (lex-raw-c-string-literal ver input))
              ((or (prefixp (list #x72 #x22) input) ; r"
                   (prefixp (list #x72 #x23) input)) ; r#
               (lex-raw-string-literal ver input))
              (t (mv (reserrf :no-prefixed-literal) input))))
       ((when (and (not (reserrp tree))
                   (prefixp (list #x5f) input1))) ; _ [SC11]
        (mv (reserrf (list :underscore-literal-suffix
                           (abnf::tree->string tree)))
            input))
       ((when (not (reserrp tree)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "token")
             :branches (list (list tree)))
            input1))
       ((when (prefixp (list #x72 #x23) input)) ; r#
        (b* (((mv tree input1) (lex-raw-identifier ver input))
             ((when (not (reserrp tree)))
              (mv (abnf::make-tree-nonleaf
                   :rulename? (abnf::rulename "token")
                   :branches (list (list tree)))
                  input1)))
          (lex-token-identifier-or-keyword ver input)))
       ((when (<= #x80 nat)) ; non-ASCII: an identifier or keyword, if a token
        (lex-token-identifier-or-keyword ver input))
       ((when (or (and (<= #x41 nat) (<= nat #x5a)) ; letter
                  (and (<= #x61 nat) (<= nat #x7a))
                  (eql nat #x5f))) ; underscore
        (b* (((mv id-tree &) (lex-identifier-or-keyword ver input))
             ((when (not (reserrp id-tree)))
              ;; identifier or keyword, unless a reserved prefix [SC8]
              (lex-token-identifier-or-keyword ver input))
             ;; lone underscore: punctuation, unless a reserved prefix [SC8]
             ((mv tree input1) (lex-punctuation input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input))
             ((when (or (prefixp (list #x23) input1) ; # [SC8]
                        (prefixp (list #x27) input1) ; ' [SC8]
                        (prefixp (list #x22) input1))) ; " [SC8]
              (mv (reserrf (list :reserved-prefix (list #x5f))) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "token")
               :branches (list (list tree)))
              input1)))
       ((when (and (<= #x30 nat) (<= nat #x39))) ; digit
        (b* (((mv tree input1) (if (float-literal-ahead-p ver input)
                                   (lex-float-literal ver input)
                                 (lex-integer-literal ver input)))
             ((when (reserrp tree)) (mv (reserrf-push tree) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "token")
               :branches (list (list tree)))
              input1)))
       ((when (or (eql nat #x28) (eql nat #x29) ; ( )
                  (eql nat #x5b) (eql nat #x5d) ; [ ]
                  (eql nat #x7b) (eql nat #x7d))) ; { }
        (b* (((mv tree input1) (lex-delimiter input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "token")
               :branches (list (list tree)))
              input1)))
       ((mv tree input1) (lex-punctuation input))
       ((when (reserrp tree)) (mv (reserrf-push tree) input)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "token")
         :branches (list (list tree)))
        input1))
  :prepwork
  ((define lex-token-identifier-or-keyword ((ver unicode::versionp)
                                            (input nat-listp))
     :returns (mv (tree abnf::tree-resultp)
                  (rest-input nat-listp))
     :parents nil
     (b* ((input (nat-list-fix input))
          ((mv tree input1) (lex-identifier-or-keyword ver input))
          ((when (reserrp tree)) (mv (reserrf-push tree) input))
          ((when (or (prefixp (list #x23) input1) ; # [SC8]
                     (prefixp (list #x27) input1) ; ' [SC8]
                     (prefixp (list #x22) input1))) ; " [SC8]
           (mv (reserrf (list :reserved-prefix
                              (abnf::tree->string tree)))
               input)))
       (mv (abnf::make-tree-nonleaf
            :rulename? (abnf::rulename "token")
            :branches (list (list tree)))
           input1))
     ///
     (defret len-of-lex-token-identifier-or-keyword-<=
       (<= (len rest-input) (len input))
       :rule-classes :linear)
     (defret len-of-lex-token-identifier-or-keyword-<
       (implies (not (reserrp tree))
                (< (len rest-input) (len input)))
       :rule-classes :linear)
     (defret input-decomposition-of-lex-token-identifier-or-keyword
       (implies (not (reserrp tree))
                (equal (append (abnf::tree->string tree) rest-input)
                       (nat-list-fix input)))
       :hints (("Goal" :in-theory (enable abnf::tree->string
                                          abnf::tree-list->string
                                          abnf::tree-list-list->string))))
     (defret cst-matchp-of-lex-token-identifier-or-keyword
       (implies (not (reserrp tree))
                (cst-matchp tree "token"))
       :hints (("Goal"
                :in-theory
                (enable cst-matchp
                        tree-match-of-make-tree-nonleaf-elem
                        tree-match-element-p-when-cst-matchp$
                        tree-terminatedp-of-lex-identifier-or-keyword
                        abnf::tree-terminatedp
                        abnf::tree-list-terminatedp
                        abnf::tree-list-list-terminatedp
                        abnf::tree-list-list-match-alternation-p
                        abnf::tree-list-list-match-concatenation-p
                        abnf::tree-list-match-repetition-p
                        abnf::tree-list-match-element-p
                        abnf::numrep-match-repeat-range-p))))
     (defret tree-terminatedp-of-lex-token-identifier-or-keyword
       (implies (not (reserrp tree))
                (abnf::tree-terminatedp tree))
       :hints (("Goal" :use cst-matchp-of-lex-token-identifier-or-keyword
                       :in-theory
                       (union-theories (theory 'acl2::minimal-theory)
                                       '((:definition cst-matchp$))))))))
  ///

  (defret len-of-lex-token-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable abnf::parse-next))))

  (defret len-of-lex-token-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable abnf::parse-next))))

  (defret input-decomposition-of-lex-token
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-token
    (implies (not (reserrp tree))
             (cst-matchp tree "token"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-raw-identifier
                     tree-terminatedp-of-lex-lifetime-token
                     tree-terminatedp-of-lex-char-literal
                     tree-terminatedp-of-lex-byte-literal
                     tree-terminatedp-of-lex-string-literal
                     tree-terminatedp-of-lex-byte-string-literal
                     tree-terminatedp-of-lex-c-string-literal
                     tree-terminatedp-of-lex-raw-string-literal
                     tree-terminatedp-of-lex-raw-byte-string-literal
                     tree-terminatedp-of-lex-raw-c-string-literal
                     tree-terminatedp-of-lex-integer-literal
                     tree-terminatedp-of-lex-float-literal
                     tree-terminatedp-of-lex-punctuation
                     tree-terminatedp-of-lex-delimiter
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-token
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-token
                    :in-theory
                    (union-theories (theory 'acl2::minimal-theory)
                                    '((:definition cst-matchp$)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lex-lexeme ((ver unicode::versionp) (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Lex a @('lexeme')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Whitespace is attempted first
     (it fails immediately on a non-whitespace character);
     then, if the input starts with @('//') or @('/*'),
     a comment is lexed (it cannot be a token);
     otherwise a token is lexed."))
  (b* (((mv tree input1) (lex-whitespace input))
       ((when (not (reserrp tree)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "lexeme")
             :branches (list (list tree)))
            input1))
       (input (nat-list-fix input))
       ((when (or (prefixp (list #x2f #x2f) input)
                  (prefixp (list #x2f #x2a) input)))
        (b* (((mv tree input1) (lex-comment input))
             ((when (reserrp tree)) (mv (reserrf-push tree) input)))
          (mv (abnf::make-tree-nonleaf
               :rulename? (abnf::rulename "lexeme")
               :branches (list (list tree)))
              input1)))
       ((mv tree input1) (lex-token ver input))
       ((when (reserrp tree)) (mv (reserrf-push tree) input)))
    (mv (abnf::make-tree-nonleaf
         :rulename? (abnf::rulename "lexeme")
         :branches (list (list tree)))
        input1))
  ///

  (defret len-of-lex-lexeme-<=
    (<= (len rest-input) (len input))
    :rule-classes :linear)

  (defret len-of-lex-lexeme-<
    (implies (not (reserrp tree))
             (< (len rest-input) (len input)))
    :rule-classes :linear)

  (defret input-decomposition-of-lex-lexeme
    (implies (not (reserrp tree))
             (equal (append (abnf::tree->string tree) rest-input)
                    (nat-list-fix input)))
    :hints (("Goal" :in-theory (enable abnf::tree->string
                                       abnf::tree-list->string
                                       abnf::tree-list-list->string))))

  (defret cst-matchp-of-lex-lexeme
    (implies (not (reserrp tree))
             (cst-matchp tree "lexeme"))
    :hints (("Goal"
             :in-theory
             (enable cst-matchp
                     tree-match-of-make-tree-nonleaf-elem
                     tree-match-element-p-when-cst-matchp$
                     tree-terminatedp-of-lex-whitespace
                     tree-terminatedp-of-lex-comment
                     tree-terminatedp-of-lex-token
                     abnf::tree-terminatedp
                     abnf::tree-list-terminatedp
                     abnf::tree-list-list-terminatedp
                     abnf::tree-list-list-match-alternation-p
                     abnf::tree-list-list-match-concatenation-p
                     abnf::tree-list-match-repetition-p
                     abnf::tree-list-match-element-p
                     abnf::numrep-match-repeat-range-p))))

  (defret tree-terminatedp-of-lex-lexeme
    (implies (not (reserrp tree))
             (abnf::tree-terminatedp tree))
    :hints (("Goal" :use cst-matchp-of-lex-lexeme
                    :in-theory
                    (union-theories (theory 'acl2::minimal-theory)
                                    '((:definition cst-matchp$)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(def-lex-repetition lex-*-lexeme
  lex-lexeme "lexeme" "*lexeme"
  :ver t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lexemize-rust ((ver unicode::versionp) (input nat-listp))
  :returns (trees abnf::tree-list-resultp)
  :short "Lex the input into a list of lexeme CSTs."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the top-level lexing function:
     it lexes as many lexemes as possible [SC1],
     and it fails if any input remains.")
   (xdoc::p
    "The returned CSTs are terminated,
     they match the @('lexeme') rule,
     and their strings concatenate to the input:
     see the theorems below.
     The further properties in @(tsee lexing-okp)
     are proved in @(see lexer-correctness)
     and, for maximal munch [SC1], in @(see lexer-maximal-munch).
     Conversely, this function succeeds on every input
     that has a lexing satisfying @(tsee lexing-okp):
     see @(see lexer-completeness).")
   (xdoc::p
    "An input that lexes is not yet lexically valid:
     the tokenizer rejects a lexing with
     a raw identifier or a raw lifetime that has an excluded name [SC5],
     and, in edition 2024, one with a reserved guard [SC15]
     (see @(tsee lexing-in-edition-okp))."))
  (b* (((mv trees rest-input) (lex-*-lexeme ver input))
       ((when (consp rest-input))
        (reserrf (list :cannot-lex-rest-of-input rest-input))))
    trees)
  ///

  (defret tree-list-terminatedp-of-lexemize-rust
    (implies (not (reserrp trees))
             (abnf::tree-list-terminatedp trees)))

  (defret cst-list-elem-matchp-of-lexemize-rust
    (implies (not (reserrp trees))
             (cst-list-elem-matchp trees "lexeme")))

  (defret input-coverage-of-lexemize-rust
    (implies (not (reserrp trees))
             (equal (abnf::tree-list->string trees)
                    (nat-list-fix input)))
    :hints (("Goal"
             :use (input-decomposition-of-lex-*-lexeme
                   nat-listp-of-lex-*-lexeme.rest-input)
             :in-theory (disable input-decomposition-of-lex-*-lexeme
                                 nat-listp-of-lex-*-lexeme.rest-input)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lexemize-rust-from-string ((ver unicode::versionp) (string stringp))
  :returns (trees abnf::tree-list-resultp)
  :short "Lex an ACL2 string into a list of lexeme CSTs."
  :long
  (xdoc::topstring
   (xdoc::p
    "The string's character codes become the input;
     since ACL2 characters have codes below 256,
     this covers all ASCII inputs.
     Non-ASCII whitespace, identifiers, comment content, and literal content
     need Unicode input, i.e. a call of @(tsee lexemize-rust)
     on code points.
     The code points of a source file are obtained from its bytes
     with the functions of @(see input-format)."))
  (lexemize-rust ver (acl2::string=>nats (str-fix string))))
