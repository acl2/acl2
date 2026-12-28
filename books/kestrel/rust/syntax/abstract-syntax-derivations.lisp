; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "abstract-syntax-tokens")
(include-book "syntactic-grammar")
(include-book "lexer")
(include-book "input-format")

(include-book "std/basic/two-nats-measure" :dir :system)

(local (include-book "kestrel/arithmetic-light/fix" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ abstract-syntax-derivations
  :parents (syntax-for-tools)
  :short "Derivations of abstract syntax trees in the grammar of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "The derivation of an abstract syntax tree
     is a tree of the ABNF library (see @(see abnf::trees))
     whose nodes are named by the rules of the syntactic grammar
     (see @(tsee *syntactic-grammar*)),
     those that choose included, on the way down to a constructor,
     and whose leaves are the tokens of the abstract syntax tree.
     A keyword or a punctuation token is a leaf of its characters,
     as the grammar writes it.
     An identifier, a lifetime, a literal, and a doc comment
     are the tree of their text in the lexical grammar,
     which is the tree of the lexeme that the lexer makes of that text
     (see @(tsee token-lexical-tree)).")
   (xdoc::p
    "The derivation has a clause for each constructor,
     like the function from abstract syntax trees to their token trees
     (see @(see abstract-syntax-tokens)),
     and it follows the rule of the constructor in the grammar,
     part for part.
     Where a fixtype stands for more than one rule,
     the place of the construct says which:
     a type is derived from @('type') where it may have bounds
     and from @('type-no-bounds') where it may not,
     and an expression from the rule of its place.")
   (xdoc::p
    "That the derivation of a tree matches the grammar
     (see @(tsee *grammar*) and @(tsee derivation-matches-p))
     checks the tree against the grammar,
     with the reading that the abstract syntax gives it.
     The tests check it on every tree that the parser returns.
     That the derivation of every grammatical tree matches the grammar
     (see @(see grammaticality)) is a theorem to prove.")
   (xdoc::p
    "At this time, the derivation covers the constructs
     that the predicates of grammaticality cover;
     on the other constructs, its trees do not match the grammar."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The notation of the clauses.

(define no-tree ()
  :returns (tree abnf::treep)
  :short "A tree that stands for a part that a derivation cannot give."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is an empty leaf of terminals,
     which matches no rule of the grammar."))
  (abnf::tree-leafterm nil))

(define string-leaf ((text stringp))
  :returns (tree abnf::treep)
  :short "The leaf of the characters of a string,
          as the grammar writes a keyword or a punctuation token."
  (abnf::tree-leafterm (string=>nats (str-fix text))))

(define rule-node ((name stringp) (branches abnf::tree-list-listp))
  :returns (tree abnf::treep)
  :short "The tree of a rule, with its branches."
  (abnf::make-tree-nonleaf :rulename? (abnf::rulename name)
                           :branches branches))

(define group-node ((branches abnf::tree-list-listp))
  :returns (tree abnf::treep)
  :short "The tree of a group, with its branches."
  (abnf::make-tree-nonleaf :rulename? nil :branches branches))

(define option-node ((present booleanp) (branches abnf::tree-list-listp))
  :returns (tree abnf::treep)
  :short "The tree of an option:
          with its branches if the part is there, without branches if not."
  (abnf::make-tree-nonleaf :rulename? nil
                           :branches (if present
                                         (abnf::tree-list-list-fix branches)
                                       nil)))

(define first-tree ((trees abnf::tree-listp))
  :returns (tree abnf::treep)
  :short "The first of some trees, if there is one."
  (if (consp trees)
      (abnf::tree-fix (car trees))
    (no-tree)))

(define rest-trees ((trees abnf::tree-listp))
  :returns (rest abnf::tree-listp)
  :short "The trees after the first."
  (abnf::tree-list-fix (cdr trees)))

(define last-tree ((trees abnf::tree-listp))
  :returns (tree abnf::treep)
  :short "The last of some trees, if there is one."
  (cond ((atom trees) (no-tree))
        ((atom (cdr trees)) (abnf::tree-fix (car trees)))
        (t (last-tree (cdr trees)))))

(define but-last-trees ((trees abnf::tree-listp))
  :returns (but-last abnf::tree-listp)
  :short "The trees before the last."
  (cond ((atom trees) nil)
        ((atom (cdr trees)) nil)
        (t (cons (abnf::tree-fix (car trees))
                 (but-last-trees (cdr trees))))))

(define tree-first-branch ((tree abnf::treep))
  :returns (first abnf::treep)
  :short "The tree of the first branch of a tree with one branch,
          such as the alternative under the tree of a rule that chooses."
  (if (equal (abnf::tree-kind tree) :nonleaf)
      (b* ((branches (abnf::tree-nonleaf->branches tree)))
        (if (and (consp branches)
                 (consp (car branches)))
            (abnf::tree-fix (car (car branches)))
          (no-tree)))
    (no-tree)))

(define sep-groups ((sep stringp) (trees abnf::tree-listp))
  :returns (groups abnf::tree-listp)
  :short "The trees of a repetition @('*( sep element )'),
          for elements with the given trees."
  (if (endp trees)
      nil
    (cons (group-node (list (list (string-leaf sep))
                            (list (abnf::tree-fix (car trees)))))
          (sep-groups sep (cdr trees)))))

(define groups-with-sep ((trees abnf::tree-listp) (sep stringp))
  :returns (groups abnf::tree-listp)
  :short "The trees of a repetition @('*( element sep )'),
          for elements with the given trees."
  (if (endp trees)
      nil
    (cons (group-node (list (list (abnf::tree-fix (car trees)))
                            (list (string-leaf sep))))
          (groups-with-sep (cdr trees) sep))))

(define optional-sep ((present booleanp) (sep stringp))
  :returns (tree abnf::treep)
  :short "The tree of an optional separator @('[ sep ]')."
  (option-node present (list (list (string-leaf sep)))))

(define sep-list-branches ((trees abnf::tree-listp)
                           (final-sep booleanp)
                           (sep stringp))
  :returns (branches abnf::tree-list-listp)
  :short "The branches of @('element *( sep element ) [ sep ]'),
          for elements with the given trees, one or more."
  (list (list (first-tree trees))
        (sep-groups sep (rest-trees trees))
        (list (optional-sep final-sep sep))))

(define optional-last-branches ((trees abnf::tree-listp)
                                (final-sep booleanp)
                                (sep stringp))
  :returns (branches abnf::tree-list-listp)
  :short "The branches of @('*( element sep ) [ element ]'),
          for elements with the given trees."
  :long
  (xdoc::topstring
   (xdoc::p
    "With a separator after the last element, or without elements,
     every element is in a group;
     otherwise, the last one is in the option."))
  (if (or final-sep (atom trees))
      (list (groups-with-sep trees sep)
            (list (option-node nil nil)))
    (list (groups-with-sep (but-last-trees trees) sep)
          (list (option-node t (list (list (last-tree trees))))))))

(define angle-list-branches ((trees abnf::tree-listp) (final-comma booleanp))
  :returns (branches abnf::tree-list-listp)
  :short "The branches of
          @('\"<\" \">\" / \"<\" *( element \",\" ) element [ \",\" ] \">\"'),
          for elements with the given trees."
  (if (atom trees)
      (list (list (string-leaf "<"))
            (list (string-leaf ">")))
    (list (list (string-leaf "<"))
          (groups-with-sep (but-last-trees trees) ",")
          (list (last-tree trees))
          (list (optional-sep final-comma ","))
          (list (string-leaf ">")))))

(define single ((tree abnf::treep))
  :returns (branches abnf::tree-list-listp)
  :short "The branches of a rule or group with one part, which is a tree."
  (list (list (abnf::tree-fix tree))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The leaves for tokens with text of their own.

(define token-lexical-tree ((token tokenp))
  :returns (tree abnf::treep)
  :short "The tree of the text of a token in the lexical grammar."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the token (see @(tsee token-text)),
     decoded from UTF-8, lexes as one lexeme,
     whose tree is a tree of @('lexeme'),
     with a tree of @('token') or of @('comment') under it,
     with the tree of the rule for the kind of token under that:
     @('identifier-or-keyword'), @('char-literal'), @('outer-line-doc'),
     and so on.
     That last tree is the result.
     If the text does not lex as one lexeme,
     the result does not match the grammar.")
   (xdoc::p
    "The text is lexed in the latest version of Unicode
     that a supported version of Rust uses
     (see @(tsee unicode-version)),
     whose tables accept the identifiers of every supported version."))
  (b* ((codes (utf-8-string-to-code-points (token-text token)))
       ((when (reserrp codes)) (no-tree))
       (lexemes (lexemize-rust (unicode-version) codes))
       ((when (reserrp lexemes)) (no-tree))
       ((unless (and (consp lexemes)
                     (atom (cdr lexemes))))
        (no-tree)))
    (tree-first-branch (tree-first-branch (car lexemes))))
  :guard-hints (("Goal" :in-theory (enable abnf::tree-listp-when-result-not-error
                                           acl2::nat-listp-when-result-not-error))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes outside the clique.

(define identifier-derivation ((x identifierp))
  :returns (tree abnf::treep)
  :short "Derivation of an identifier, from @('identifier')."
  (b* (((identifier x) x))
    (rule-node "identifier"
               (single (token-lexical-tree
                        (token-ident x.name x.raw x.spelling))))))

(define lifetime-derivation ((x lifetimep))
  :returns (tree abnf::treep)
  :short "Derivation of a lifetime, from @('lifetime')."
  (b* (((lifetime x) x))
    (rule-node "lifetime"
               (single (token-lexical-tree
                        (token-lifetime x.name x.raw x.spelling))))))

(define lifetime-list-derivations ((x lifetime-listp))
  :returns (trees abnf::tree-listp)
  :short "Derivations of lifetimes."
  (if (endp x)
      nil
    (cons (lifetime-derivation (car x))
          (lifetime-list-derivations (cdr x)))))

(define path-ident-segment-alternative ((x path-ident-segmentp))
  :returns (tree abnf::treep)
  :short "The tree of the alternative of a path identifier segment."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('$crate') is not in the grammar of source text."))
  (path-ident-segment-case x
                           :identifier (identifier-derivation x.identifier)
                           :super (string-leaf "super")
                           :self-lower (string-leaf "self")
                           :self-upper (string-leaf "Self")
                           :crate (string-leaf "crate")
                           :dollar-crate (no-tree)))

(define path-ident-segment-derivation ((x path-ident-segmentp))
  :returns (tree abnf::treep)
  :short "Derivation of a path identifier segment,
          from @('path-ident-segment')."
  (rule-node "path-ident-segment" (single (path-ident-segment-alternative x))))

(define simple-path-segment-derivation ((x path-ident-segmentp))
  :returns (tree abnf::treep)
  :short "Derivation of a segment of a simple path,
          from @('simple-path-segment')."
  (rule-node "simple-path-segment" (single (path-ident-segment-alternative x))))

(define simple-path-segment-list-derivations ((x path-ident-segment-listp))
  :returns (trees abnf::tree-listp)
  :short "Derivations of segments of a simple path."
  (if (endp x)
      nil
    (cons (simple-path-segment-derivation (car x))
          (simple-path-segment-list-derivations (cdr x)))))

(define simple-path-derivation ((x simple-pathp))
  :returns (tree abnf::treep)
  :short "Derivation of a simple path, from @('simple-path')."
  (b* (((simple-path x) x)
       (segments (simple-path-segment-list-derivations x.segments)))
    (rule-node "simple-path"
               (list (list (optional-sep x.leading-colons "::"))
                     (list (first-tree segments))
                     (sep-groups "::" (rest-trees segments))))))

(define lifetime-bounds-derivation ((x lifetime-boundsp))
  :returns (tree abnf::treep)
  :short "Derivation of lifetime bounds, from @('lifetime-bounds')."
  (b* (((lifetime-bounds x) x))
    (rule-node "lifetime-bounds"
               (optional-last-branches (lifetime-list-derivations x.lifetimes)
                                       x.final-plus
                                       "+"))))

(define use-bound-generic-arg-derivation ((x use-bound-generic-argp))
  :returns (tree abnf::treep)
  :short "Derivation of an argument of a use bound,
          from @('use-bound-generic-arg')."
  (rule-node "use-bound-generic-arg"
             (single (use-bound-generic-arg-case
                      x
                      :lifetime (lifetime-derivation x.lifetime)
                      :identifier (identifier-derivation x.identifier)
                      :self-upper (string-leaf "Self")))))

(define use-bound-generic-arg-list-derivations
  ((x use-bound-generic-arg-listp))
  :returns (trees abnf::tree-listp)
  :short "Derivations of arguments of a use bound."
  (if (endp x)
      nil
    (cons (use-bound-generic-arg-derivation (car x))
          (use-bound-generic-arg-list-derivations (cdr x)))))

(define abi-derivation ((x abip))
  :returns (tree abnf::treep)
  :short "Derivation of an ABI, from @('abi')."
  (rule-node "abi"
             (single (token-lexical-tree
                      (token-lit (lit-str (abi->literal x)))))))

(define item-safety-derivation ((x item-safetyp))
  :returns (tree abnf::treep)
  :short "Derivation of an item safety qualifier, from @('item-safety')."
  (rule-node "item-safety"
             (single (string-leaf (item-safety-case x
                                                    :safe "safe"
                                                    :unsafe "unsafe")))))

(define function-type-qualifiers-derivation
  ((x function-type-qualifiersp))
  :returns (tree abnf::treep)
  :short "Derivation of the qualifiers of a function pointer type,
          from @('function-type-qualifiers')."
  (b* (((function-type-qualifiers x) x))
    (rule-node "function-type-qualifiers"
               (list (list (option-node
                            (and x.safety t)
                            (single
                             (item-safety-option-case
                              x.safety
                              :some (item-safety-derivation x.safety.val)
                              :none (no-tree)))))
                     (list (option-node
                            x.extern
                            (list (list (string-leaf "extern"))
                                  (list (option-node
                                         (and x.abi t)
                                         (single
                                          (abi-option-case
                                           x.abi
                                           :some (abi-derivation x.abi.val)
                                           :none (no-tree))))))))))))

(defines token-tree-derivations
  :short "Derivations of token trees."

  (define delim-token-tree-derivation ((x token-treep))
    :returns (tree abnf::treep)
    :short "Derivation of a delimited token tree,
            from @('delim-token-tree')."
    (token-tree-case
     x
     :leaf (no-tree)
     :delimited (rule-node
                 "delim-token-tree"
                 (list (list (string-leaf
                              (token-text (token-open-delim x.delim))))
                       (token-tree-list-derivations x.trees)
                       (list (string-leaf
                              (token-text (token-close-delim x.delim)))))))
    :measure (two-nats-measure (token-tree-count x) 0))

  (define token-tree-derivation ((x token-treep))
    :returns (tree abnf::treep)
    :short "Derivation of a token tree, from @('token-tree')."
    (token-tree-case
     x
     :leaf (rule-node "token-tree"
                      (single (token-lexical-tree
                               (token+span->token x.token))))
     :delimited (rule-node "token-tree"
                           (single (delim-token-tree-derivation x))))
    :measure (two-nats-measure (token-tree-count x) 1))

  (define token-tree-list-derivations ((x token-tree-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of token trees."
    (if (endp x)
        nil
      (cons (token-tree-derivation (car x))
            (token-tree-list-derivations (cdr x))))
    :measure (two-nats-measure (token-tree-list-count x) 0))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual token-tree-derivations))

(define literal-expression-derivation ((x literalp))
  :returns (tree abnf::treep)
  :short "Derivation of the literal of a literal expression,
          from @('literal-expression')."
  (rule-node "literal-expression"
             (single (literal-case
                      x
                      :lit (token-lexical-tree (token-lit x.lit))
                      :bool (string-leaf (if x.value "true" "false"))))))

(define literal-pattern-derivation ((negative booleanp) (literal literalp))
  :returns (tree abnf::treep)
  :short "Derivation of a literal pattern, from @('literal-pattern')."
  (rule-node "literal-pattern"
             (list (list (optional-sep negative "-"))
                   (list (literal-expression-derivation literal)))))

(define tuple-index-derivation ((x tuple-indexp))
  :returns (tree abnf::treep)
  :short "Derivation of a tuple index, from @('tuple-index')."
  (rule-node "tuple-index"
             (single (token-lexical-tree
                      (token-lit (tuple-index->literal x))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Trees built from the trees of the parts.
; They have their tests here, not in the clique below,
; so that the tests do not rule its recursive calls.

(define type-place ((tree abnf::treep) (allow-plus booleanp))
  :returns (tree1 abnf::treep)
  :short "The tree of an alternative of @('type-no-bounds'),
          from @('type') where a type may have bounds,
          and from @('type-no-bounds') where it may not."
  (b* ((no-bounds (rule-node "type-no-bounds" (single tree))))
    (if allow-plus
        (rule-node "type" (single no-bounds))
      no-bounds)))

(define bounds-tree ((bounds abnf::tree-listp) (final-plus booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('type-param-bounds'),
          from the trees of the bounds, one or more."
  (rule-node "type-param-bounds" (sep-list-branches bounds final-plus "+")))

(define optional-bounds ((bounds abnf::tree-listp) (final-plus booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('[ type-param-bounds ]'),
          from the trees of the bounds, which may be none."
  (option-node (consp bounds) (single (bounds-tree bounds final-plus))))

(define trait-object-type-tree ((dyn booleanp)
                                (paren-use booleanp)
                                (bounds abnf::tree-listp)
                                (final-plus booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('trait-object-type'),
          from the trees of the bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('paren-use') says that the first bound is a use bound
     in parentheses.
     Its tree is the tree of @('type-param-bound'),
     with the tree of @('use-bound') under it."))
  (cond (dyn (rule-node "trait-object-type"
                        (list (list (string-leaf "dyn"))
                              (list (optional-bounds bounds final-plus)))))
        (paren-use (rule-node
                    "trait-object-type"
                    (list (list (string-leaf "("))
                          (list (tree-first-branch (first-tree bounds)))
                          (list (string-leaf ")"))
                          (list (string-leaf "+"))
                          (list (optional-bounds (rest-trees bounds)
                                                 final-plus)))))
        (t (rule-node "trait-object-type"
                      (single (bounds-tree bounds final-plus))))))

(define one-bound-tree ((keyword stringp)
                        (keyword-present booleanp)
                        (rule stringp)
                        (bounds abnf::tree-listp))
  :returns (tree abnf::treep)
  :short "The tree of @('impl-trait-type-one-bound')
          or @('trait-object-type-one-bound'),
          from the trees of the bounds, one or none."
  :long
  (xdoc::topstring
   (xdoc::p
    "With its keyword, @('impl') or @('dyn'),
     the tree has the keyword and an optional bound;
     without it, which is only for a trait object type,
     the tree has the alternative under the tree of the bound."))
  (if keyword-present
      (rule-node rule
                 (list (list (string-leaf keyword))
                       (list (option-node (consp bounds)
                                          (single (first-tree bounds))))))
    (rule-node rule (single (tree-first-branch (first-tree bounds))))))

(define tuple-type-tree ((elements abnf::tree-listp) (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('tuple-type'), from the trees of the elements."
  (if (atom elements)
      (rule-node "tuple-type"
                 (list (list (string-leaf "("))
                       (list (string-leaf ")"))))
    (rule-node "tuple-type"
               (append (list (list (string-leaf "(")))
                       (optional-last-branches elements final-comma ",")
                       (list (list (string-leaf ")")))))))

(define function-parameters-tree ((rule stringp)
                                  (self abnf::treep)
                                  (self-present booleanp)
                                  (params abnf::tree-listp)
                                  (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('function-parameters')
          or @('function-parameters-with-names'), whichever @('rule') is,
          from the trees of the self parameter and the other parameters."
  (if (atom params)
      (rule-node rule
                 (list (list (abnf::tree-fix self))
                       (list (optional-sep final-comma ","))))
    (rule-node rule
               (list (list (option-node self-present
                                        (list (list (abnf::tree-fix self))
                                              (list (string-leaf ",")))))
                     (list (first-tree params))
                     (sep-groups "," (rest-trees params))
                     (list (optional-sep final-comma ","))))))

(define optional-function-parameters ((rule stringp)
                                      (self abnf::treep)
                                      (self-present booleanp)
                                      (params abnf::tree-listp)
                                      (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('[ function-parameters ]')
          or @('[ function-parameters-with-names ]'),
          whichever @('rule') is."
  (option-node (or self-present (consp params))
               (single (function-parameters-tree rule
                                                 self
                                                 self-present
                                                 params
                                                 final-comma))))

(define where-clause-tree ((items abnf::tree-listp) (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('where-clause'), from the trees of the items."
  (rule-node "where-clause"
             (cons (list (string-leaf "where"))
                   (optional-last-branches items final-comma ","))))

(define attributes-trees ((attrs abnf::tree-listp))
  :returns (trees abnf::tree-listp)
  :short "The trees of @('*outer-attribute') or @('*inner-attribute'),
          which are the trees of the attributes."
  (abnf::tree-list-fix attrs))

(define visibility-derivation ((x visibilityp))
  :returns (tree abnf::treep)
  :short "Derivation of a visibility, from @('visibility')."
  (visibility-case
   x
   :pub (rule-node "visibility" (single (string-leaf "pub")))
   :pub-crate (rule-node "visibility" (list (list (string-leaf "pub"))
                                            (list (string-leaf "("))
                                            (list (string-leaf "crate"))
                                            (list (string-leaf ")"))))
   :pub-self (rule-node "visibility" (list (list (string-leaf "pub"))
                                           (list (string-leaf "("))
                                           (list (string-leaf "self"))
                                           (list (string-leaf ")"))))
   :pub-super (rule-node "visibility" (list (list (string-leaf "pub"))
                                            (list (string-leaf "("))
                                            (list (string-leaf "super"))
                                            (list (string-leaf ")"))))
   :pub-in (rule-node "visibility" (list (list (string-leaf "pub"))
                                         (list (string-leaf "("))
                                         (list (string-leaf "in"))
                                         (list (simple-path-derivation x.path))
                                         (list (string-leaf ")"))))))

(define visibility-option-tree ((x visibility-optionp))
  :returns (tree abnf::treep)
  :short "The tree of @('[ visibility ]')."
  (visibility-option-case x
                          :some (option-node t (single (visibility-derivation
                                                        x.val)))
                          :none (option-node nil nil)))

(define function-qualifiers-derivation ((x function-qualifiersp))
  :returns (tree abnf::treep)
  :short "Derivation of the qualifiers of a function,
          from @('function-qualifiers')."
  (b* (((function-qualifiers x) x))
    (rule-node "function-qualifiers"
               (list (list (optional-sep x.const "const"))
                     (list (optional-sep x.async "async"))
                     (list (option-node
                            (and x.safety t)
                            (single
                             (item-safety-option-case
                              x.safety
                              :some (item-safety-derivation x.safety.val)
                              :none (no-tree)))))
                     (list (option-node
                            x.extern
                            (list (list (string-leaf "extern"))
                                  (list (option-node
                                         (and x.abi t)
                                         (single
                                          (abi-option-case
                                           x.abi
                                           :some (abi-derivation x.abi.val)
                                           :none (no-tree))))))))))))

(define identifier-or-underscore-alternative ((x identifier-or-underscorep))
  :returns (tree abnf::treep)
  :short "The tree of @('( identifier / \"_\" )') under its group."
  (identifier-or-underscore-case x
                                 :identifier (identifier-derivation
                                              x.identifier)
                                 :underscore (string-leaf "_")))

(define rename-option-branches ((x identifier-or-underscore-optionp))
  :returns (branches abnf::tree-list-listp)
  :short "The branches of @('%s\"as\" ( identifier / \"_\" )'),
          if there is a name."
  (identifier-or-underscore-option-case
   x
   :some (list (list (string-leaf "as"))
               (list (group-node (single (identifier-or-underscore-alternative
                                          x.val)))))
   :none nil))

(define crate-ref-derivation ((x path-ident-segmentp))
  :returns (tree abnf::treep)
  :short "Derivation of a crate reference, from @('crate-ref')."
  (rule-node "crate-ref"
             (single (path-ident-segment-case
                      x
                      :identifier (identifier-derivation x.identifier)
                      :self-lower (string-leaf "self")
                      :otherwise (no-tree)))))

(define use-tree-prefix-option ((prefix simple-path-optionp)
                                (colons booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('[ [ simple-path ] \"::\" ]') in a use tree."
  (option-node (or (and prefix t) colons)
               (list (list (option-node
                            (and prefix t)
                            (single (simple-path-option-case
                                     prefix
                                     :some (simple-path-derivation prefix.val)
                                     :none (no-tree)))))
                     (list (string-leaf "::")))))

(defines use-tree-derivations
  :short "Derivations of use trees."

  (define use-tree-derivation ((x use-treep))
    :returns (tree abnf::treep)
    :short "Derivation of a use tree, from @('use-tree')."
    (use-tree-case
     x
     :glob (rule-node "use-tree"
                      (list (list (use-tree-prefix-option x.prefix x.colons))
                            (list (string-leaf "*"))))
     :nested (rule-node "use-tree"
                        (list (list (use-tree-prefix-option x.prefix x.colons))
                              (list (string-leaf "{"))
                              (list (option-node
                                     (consp x.trees)
                                     (sep-list-branches
                                      (use-tree-list-derivations x.trees)
                                      x.final-comma
                                      ",")))
                              (list (string-leaf "}"))))
     :simple (rule-node "use-tree"
                        (list (list (simple-path-derivation x.path))
                              (list (option-node
                                     (and x.rename t)
                                     (rename-option-branches x.rename))))))
    :measure (use-tree-count x))

  (define use-tree-list-derivations ((x use-tree-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of use trees."
    (if (endp x)
        nil
      (cons (use-tree-derivation (car x))
            (use-tree-list-derivations (cdr x))))
    :measure (use-tree-list-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual use-tree-derivations))

(define macro-body-branches ((tree token-treep))
  :returns (branches abnf::tree-list-listp)
  :short "The branches of a delimited group
          followed by @(';') if it is in parentheses or brackets,
          as in @('\"(\" *token-tree \")\" \";\"')."
  (token-tree-case
   tree
   :leaf (single (no-tree))
   :delimited (append (list (list (string-leaf
                                   (token-text (token-open-delim tree.delim))))
                            (token-tree-list-derivations tree.trees)
                            (list (string-leaf
                                   (token-text
                                    (token-close-delim tree.delim)))))
                      (if (macro-tree-semicolon-p tree)
                          (list (list (string-leaf ";")))
                        nil))))

(define type-path-segment-idents ((segs type-path-segment-listp))
  :returns (idents path-ident-segment-listp)
  :short "The identifiers of the segments of a type path."
  (if (endp segs)
      nil
    (cons (type-path-segment->ident (car segs))
          (type-path-segment-idents (cdr segs)))))

(define type-path-simple-path-derivation ((path type-pathp))
  :returns (tree abnf::treep)
  :short "Derivation of a type path whose segments have no arguments,
          from @('simple-path')."
  (simple-path-derivation
   (make-simple-path :info (type-path->info path)
                     :leading-colons (type-path->leading-colons path)
                     :segments (type-path-segment-idents
                                (type-path->segments path)))))

(define sep-list-option-tree ((rule stringp)
                              (trees abnf::tree-listp)
                              (final-sep booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('[ rule ]'),
          where @('rule') is @('element *( \",\" element ) [ \",\" ]'),
          for elements with the given trees."
  (option-node (consp trees)
               (single (rule-node rule
                                  (sep-list-branches trees final-sep ",")))))

(define item-tree ((place symbolp)
                   (attrs abnf::tree-listp)
                   (vis abnf::treep)
                   (macro booleanp)
                   (kind abnf::treep))
  :returns (tree abnf::treep)
  :short "The tree of an item, from the trees of its outer attributes,
          of its optional visibility, and of its kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('vis') is the tree of @('[ visibility ]').
     @('macro') says whether the item is a macro invocation item
     or a @('macro_rules!') definition, which have no visibility.
     In a trait or an implementation (@('place') is @(':associated')),
     the tree is one of @('associated-item');
     in an extern block (@(':external')), of @('external-item');
     elsewhere, of @('item')."))
  (b* ((place (acl2::symbol-fix place)))
    (if (member-eq place '(:associated :external))
        (rule-node (if (eq place :associated) "associated-item" "external-item")
                   (list (attributes-trees attrs)
                         (list (group-node
                                (if macro
                                    (single kind)
                                  (list (list (abnf::tree-fix vis))
                                        (list (group-node (single kind)))))))))
      (rule-node "item"
                 (list (attributes-trees attrs)
                       (list (group-node
                              (single
                               (if macro
                                   (rule-node "macro-item" (single kind))
                                 (rule-node "vis-item"
                                            (list (list (abnf::tree-fix vis))
                                                  (list (group-node
                                                         (single
                                                          kind))))))))))))))

(define range-pattern-p ((x pattern-no-top-altp))
  :returns (yes/no booleanp)
  :short "Check if a pattern without alternatives at the top
          is a range pattern."
  (and (member-eq (pattern-no-top-alt-kind x)
                  '(:range-exclusive-pattern
                    :range-inclusive-pattern
                    :range-from-pattern
                    :range-to-exclusive-pattern
                    :range-to-inclusive-pattern
                    :obsolete-range-pattern))
       t))

(define pattern-no-top-alt-tree ((tree abnf::treep) (range booleanp))
  :returns (tree1 abnf::treep)
  :short "The tree of @('pattern-no-top-alt'),
          from the tree of the rule of a constructor."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule of the constructor is an alternative of @('range-pattern')
     if @('range') holds, and of @('pattern-without-range') otherwise."))
  (rule-node "pattern-no-top-alt"
             (single (rule-node (if range
                                    "range-pattern"
                                  "pattern-without-range")
                                (single tree)))))

(define reference-operand-tree ((tree abnf::treep) (obsolete booleanp))
  :returns (tree1 abnf::treep)
  :short "The tree of @('( pattern-without-range / obsolete-range-pattern )')
          in @('reference-pattern'),
          from the tree of the rule of the constructor of the pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule is @('obsolete-range-pattern') if @('obsolete') holds,
     and an alternative of @('pattern-without-range') otherwise."))
  (group-node (single (if obsolete
                          (abnf::tree-fix tree)
                        (rule-node "pattern-without-range" (single tree))))))

(define rest-pattern-tree ()
  :returns (tree abnf::treep)
  :short "The tree of @('rest-pattern')."
  (rule-node "rest-pattern" (single (string-leaf ".."))))

(define range-pattern-tree ((rule stringp)
                            (lower abnf::treep)
                            (op stringp)
                            (upper abnf::treep))
  :returns (tree abnf::treep)
  :short "The tree of a range pattern with two bounds,
          from the trees of the bounds."
  (rule-node rule (list (list (abnf::tree-fix lower))
                        (list (string-leaf op))
                        (list (abnf::tree-fix upper)))))

(define struct-pattern-tree ((path abnf::treep)
                             (fields abnf::tree-listp)
                             (final-comma booleanp)
                             (et-cetera booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('struct-pattern'),
          from the trees of the path and of the fields."
  (b* ((et-cetera-tree (rule-node "struct-pattern-et-cetera"
                                  (single (string-leaf ".."))))
       (elements
        (if (consp fields)
            (rule-node
             "struct-pattern-elements"
             (list (list (rule-node "struct-pattern-fields"
                                    (list (list (first-tree fields))
                                          (sep-groups "," (rest-trees fields)))))
                   (list (option-node (or final-comma et-cetera)
                                      (if et-cetera
                                          (list (list (string-leaf ","))
                                                (list et-cetera-tree))
                                        (single (string-leaf ",")))))))
          (rule-node "struct-pattern-elements" (single et-cetera-tree)))))
    (rule-node "struct-pattern"
               (list (list (abnf::tree-fix path))
                     (list (string-leaf "{"))
                     (list (option-node (or (consp fields) et-cetera)
                                        (single elements)))
                     (list (string-leaf "}"))))))

(define tuple-struct-pattern-tree ((path abnf::treep)
                                   (items abnf::tree-listp)
                                   (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('tuple-struct-pattern'),
          from the trees of the path and of the items."
  (rule-node "tuple-struct-pattern"
             (list (list (abnf::tree-fix path))
                   (list (string-leaf "("))
                   (list (option-node
                          (consp items)
                          (single (rule-node "tuple-struct-items"
                                             (sep-list-branches items
                                                                final-comma
                                                                ",")))))
                   (list (string-leaf ")")))))

(define tuple-pattern-tree ((items abnf::tree-listp) (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('tuple-pattern'), from the trees of the items."
  :long
  (xdoc::topstring
   (xdoc::p
    "One item without a comma after it is a rest pattern alone
     (see @(tsee tuple-pattern-items-okp)),
     whose tree in @('tuple-pattern-items') is that of @('rest-pattern')."))
  (rule-node
   "tuple-pattern"
   (list (list (string-leaf "("))
         (list (option-node
                (consp items)
                (single
                 (rule-node "tuple-pattern-items"
                            (cond ((consp (rest-trees items))
                                   (list (list (first-tree items))
                                         (sep-groups "," (rest-trees items))
                                         (list (optional-sep final-comma ","))))
                                  (final-comma
                                   (list (list (first-tree items))
                                         (list (string-leaf ","))))
                                  (t (single (rest-pattern-tree))))))))
         (list (string-leaf ")")))))

(define slice-pattern-tree ((items abnf::tree-listp) (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('slice-pattern'), from the trees of the items."
  (rule-node "slice-pattern"
             (list (list (string-leaf "["))
                   (list (option-node
                          (consp items)
                          (single (rule-node "slice-pattern-items"
                                             (sep-list-branches items
                                                                final-comma
                                                                ",")))))
                   (list (string-leaf "]")))))

(define expression-without-block-tree ((attrs abnf::tree-listp)
                                      (tree abnf::treep))
  :returns (tree1 abnf::treep)
  :short "The tree of @('expression-without-block'),
          from the trees of the outer attributes
          and of the rule of the constructor."
  (rule-node "expression-without-block"
             (list (attributes-trees attrs)
                   (list (group-node (single tree))))))

(define expression-with-block-tree ((attrs abnf::tree-listp)
                                   (tree abnf::treep))
  :returns (tree1 abnf::treep)
  :short "The tree of @('expression-with-block'),
          from the trees of the outer attributes
          and of the rule of the constructor."
  (rule-node "expression-with-block"
             (list (attributes-trees attrs)
                   (list (group-node (single tree))))))

(define operator-expression-tree ((tree abnf::treep))
  :returns (tree1 abnf::treep)
  :short "The tree of @('operator-expression'),
          from the tree of the rule of the constructor."
  (rule-node "operator-expression" (single tree)))

(define range-expression-tree ((tree abnf::treep))
  :returns (tree1 abnf::treep)
  :short "The tree of @('range-expression'),
          from the tree of the rule of the constructor."
  (rule-node "range-expression" (single tree)))

(define binary-tree ((rule stringp)
                     (left abnf::treep)
                     (op stringp)
                     (right abnf::treep))
  :returns (tree abnf::treep)
  :short "The tree of a rule of a binary operator,
          from the trees of the operands."
  (rule-node rule (list (list (abnf::tree-fix left))
                        (list (string-leaf op))
                        (list (abnf::tree-fix right)))))

(define arithmetic-operator-text ((op arithmetic-or-logical-operatorp))
  :returns (text stringp)
  :short "The text of an arithmetic or logical operator."
  (arithmetic-or-logical-operator-case op
                                       :add "+"
                                       :sub "-"
                                       :mul "*"
                                       :div "/"
                                       :rem "%"
                                       :bit-and "&"
                                       :bit-or "|"
                                       :bit-xor "^"
                                       :shl "<<"
                                       :shr ">>"))

(define comparison-operator-text ((op comparison-operatorp))
  :returns (text stringp)
  :short "The text of a comparison operator."
  (comparison-operator-case op
                            :eq "=="
                            :ne "!="
                            :gt ">"
                            :lt "<"
                            :ge ">="
                            :le "<="))

(define borrow-expression-tree ((and-and booleanp)
                                (raw booleanp)
                                (mut booleanp)
                                (operand abnf::treep))
  :returns (tree abnf::treep)
  :short "The tree of @('borrow-expression'), from the tree of the operand."
  (rule-node "borrow-expression"
             (append (single (group-node (single (string-leaf (if and-and
                                                                   "&&"
                                                                 "&")))))
                     (cond (raw (list (list (string-leaf "raw"))
                                      (list (string-leaf (if mut
                                                             "mut"
                                                           "const")))))
                           (mut (single (string-leaf "mut")))
                           (t nil))
                     (single operand))))

(define call-params-option ((args abnf::tree-listp) (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('[ call-params ]'), from the trees of the arguments."
  (option-node (consp args)
               (single (rule-node "call-params"
                                  (sep-list-branches args final-comma ",")))))

(define tuple-expression-tree ((elements abnf::tree-listp)
                               (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('tuple-expression'), from the trees of the elements."
  (rule-node "tuple-expression"
             (list (list (string-leaf "("))
                   (list (option-node
                          (consp elements)
                          (single (rule-node "tuple-elements"
                                             (optional-last-branches
                                              elements
                                              final-comma
                                              ",")))))
                   (list (string-leaf ")")))))

(define array-elements-list-tree ((elements abnf::tree-listp)
                                  (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('array-elements') with elements separated by commas,
          from the trees of the elements."
  (rule-node "array-elements" (sep-list-branches elements final-comma ",")))

(define tuple-index-after-dot-tree ((x tuple-indexp))
  :returns (tree abnf::treep)
  :short "The tree of @('( tuple-index / float-literal )')
          in @('tuple-indexing-expression')."
  (b* ((lit (tuple-index->literal x)))
    (group-node (single (if (lit-case lit :int)
                            (tuple-index-derivation x)
                          (token-lexical-tree (token-lit lit)))))))

(define struct-expr-struct-tree ((path abnf::treep)
                                 (fields abnf::tree-listp)
                                 (base abnf::tree-listp)
                                 (rest booleanp)
                                 (final-comma booleanp))
  :returns (tree abnf::treep)
  :short "The tree of @('struct-expression') with a @('struct-expr-struct'),
          from the trees of the path, of the fields,
          and of the base, if there is one (@('rest') is @('..'))."
  (b* ((base-tree (rule-node "struct-base"
                             (list (list (string-leaf ".."))
                                   (list (option-node (consp base)
                                                      (single (first-tree
                                                               base)))))))
       (contents
        (if (consp fields)
            (rule-node
             "struct-expr-fields"
             (list (list (first-tree fields))
                   (sep-groups "," (rest-trees fields))
                   (list (group-node
                          (if rest
                              (list (list (string-leaf ","))
                                    (list base-tree))
                            (single (optional-sep final-comma ",")))))))
          base-tree)))
    (rule-node "struct-expression"
               (single
                (rule-node "struct-expr-struct"
                           (list (list (abnf::tree-fix path))
                                 (list (string-leaf "{"))
                                 (list (option-node (or (consp fields) rest)
                                                    (single contents)))
                                 (list (string-leaf "}"))))))))

(define closure-expression-tree ((async booleanp)
                                 (move booleanp)
                                 (or-or booleanp)
                                 (params abnf::tree-listp)
                                 (final-comma booleanp)
                                 (return-type abnf::tree-listp)
                                 (body abnf::treep))
  :returns (tree abnf::treep)
  :short "The tree of @('closure-expression'),
          from the trees of the parameters, of the return type,
          if there is one, and of the body,
          which is that of a block expression if there is a return type."
  (rule-node
   "closure-expression"
   (list (list (optional-sep async "async"))
         (list (optional-sep move "move"))
         (list (group-node
                (if or-or
                    (single (string-leaf "||"))
                  (list (list (string-leaf "|"))
                        (list (option-node
                               (consp params)
                               (single (rule-node "closure-parameters"
                                                  (sep-list-branches
                                                   params
                                                   final-comma
                                                   ",")))))
                        (list (string-leaf "|"))))))
         (list (group-node
                (if (consp return-type)
                    (list (list (string-leaf "->"))
                          (list (first-tree return-type))
                          (list (abnf::tree-fix body)))
                  (single body)))))))

(define with-block-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is one of @('expression-with-block')."
  (and (member-eq (expression-kind x)
                  '(:block-expression
                    :const-block-expression
                    :unsafe-block-expression
                    :infinite-loop-expression
                    :predicate-loop-expression
                    :iterator-loop-expression
                    :label-block-expression
                    :if-expression
                    :match-expression))
       t))

(define loop-label-tree ((label lifetimep))
  :returns (tree abnf::treep)
  :short "The tree of @('loop-label'), from a label."
  (rule-node "loop-label" (list (list (lifetime-derivation label))
                                (list (string-leaf ":")))))

(define loop-expression-tree ((label lifetime-optionp) (tree abnf::treep))
  :returns (tree1 abnf::treep)
  :short "The tree of @('loop-expression') for a loop,
          from its optional label and the tree of the rule of the loop."
  (rule-node "loop-expression"
             (list (list (lifetime-option-case
                          label
                          :some (option-node t (single (loop-label-tree
                                                        label.val)))
                          :none (option-node nil nil)))
                   (list (group-node (single tree))))))

(define first-bound-paren-use-p ((bounds type-param-bound-listp))
  :returns (yes/no booleanp)
  :short "Check if the first of some bounds is a use bound in parentheses."
  (and (consp bounds)
       (b* ((bound (car bounds)))
         (type-param-bound-case bound
                                :use-bound bound.paren
                                :otherwise nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The flag function of the clique has the normalized definitions,
; in which a test in an argument of a function is lifted out of the call,
; as the test of an optional component in OPTION-NODE is.
; So its measure conjecture has a clause for each case of such tests,
; and its proof needs the clauses of each recursive call merged into one,
; which the count of the component proves.
; ACL2 merges them, by subsumption and replacement,
; only when the clauses are not more than a limit, 500 by default,
; which the clique exceeds.
; The setting, in the acl2-defaults-table, is not exported from the book.

(set-case-split-limitations '(nil 100))

(defines abstract-syntax-derivation-functions
  :short "Derivations of the fixtypes of the clique."
  :long
  (xdoc::topstring
   (xdoc::p
    "The choices among the constructors are in the arguments
     of the functions that build the trees,
     so their tests rule the recursive calls
     only with @(':ruler-extenders :all')."))
  :ruler-extenders :all

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Expressions.

  (define expression-derivation ((x expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of an expression, from @('expression')."
    (rule-node "expression"
               (single (if (with-block-p x)
                           (expression-with-block-derivation x)
                         (expression-without-block-derivation x))))
    :measure (two-nats-measure (expression-count x) 2))

  (define expression-with-block-derivation ((x expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of an expression with a block,
            from @('expression-with-block')."
    (expression-case
     x
     :block-expression
     (expression-with-block-tree (attribute-list-derivations x.attrs)
                                 (block-expression-derivation x.block))
     :const-block-expression
     (expression-with-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "const-block-expression"
                 (list (list (string-leaf "const"))
                       (list (block-expression-derivation x.block)))))
     :unsafe-block-expression
     (expression-with-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "unsafe-block-expression"
                 (list (list (string-leaf "unsafe"))
                       (list (block-expression-derivation x.block)))))
     :infinite-loop-expression
     (expression-with-block-tree
      (attribute-list-derivations x.attrs)
      (loop-expression-tree
       x.label
       (rule-node "infinite-loop-expression"
                  (list (list (string-leaf "loop"))
                        (list (block-expression-derivation x.block))))))
     :predicate-loop-expression
     (expression-with-block-tree
      (attribute-list-derivations x.attrs)
      (loop-expression-tree
       x.label
       (rule-node "predicate-loop-expression"
                  (list (list (string-leaf "while"))
                        (list (conditions-derivation x.conditions))
                        (list (block-expression-derivation x.block))))))
     :iterator-loop-expression
     (expression-with-block-tree
      (attribute-list-derivations x.attrs)
      (loop-expression-tree
       x.label
       (rule-node "iterator-loop-expression"
                  (list (list (string-leaf "for"))
                        (list (pattern-derivation x.pattern))
                        (list (string-leaf "in"))
                        (list (expression-derivation x.iterator))
                        (list (block-expression-derivation x.block))))))
     :label-block-expression
     (expression-with-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "loop-expression"
                 (list (list (loop-label-tree x.label))
                       (list (rule-node "label-block-expression"
                                        (single (block-expression-derivation
                                                 x.block)))))))
     :if-expression
     (expression-with-block-tree (attribute-list-derivations x.attrs)
                                 (if-derivation x))
     :match-expression
     (expression-with-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "match-expression"
                 (list (list (string-leaf "match"))
                       (list (rule-node "scrutinee"
                                        (single (expression-derivation
                                                 x.scrutinee))))
                       (list (string-leaf "{"))
                       (attributes-trees
                        (attribute-list-derivations x.inner-attrs))
                       (list (option-node
                              (consp x.arms)
                              (single
                               (rule-node
                                "match-arms"
                                (cons (match-arm-group-derivations x.arms)
                                      (match-arm-last-branches x.arms))))))
                       (list (string-leaf "}")))))
     :otherwise (no-tree))
    :measure (two-nats-measure (expression-count x) 1))

  (define if-derivation ((x expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of an if expression, from @('if-expression')."
    (expression-case
     x
     :if-expression
     (rule-node "if-expression"
                (list (list (string-leaf "if"))
                      (list (conditions-derivation x.conditions))
                      (list (block-expression-derivation x.block))
                      (list (else-derivation x.else))))
     :otherwise (no-tree))
    :measure (two-nats-measure (expression-count x) 0))

  (define else-derivation ((x expression-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the optional @('else') and branch
            of an if expression:
            the option after the block of @('if-expression')."
    (expression-option-case
     x
     :some (option-node
            t
            (list (list (string-leaf "else"))
                  (list (group-node
                         (single
                          (expression-case
                           x.val
                           :block-expression (block-expression-derivation
                                              (expression-block-expression->block
                                               x.val))
                           :otherwise (if-derivation x.val)))))))
     :none (option-node nil nil))
    :measure (two-nats-measure (expression-option-count x) 0))

  (define expression-without-block-derivation ((x expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of an expression without a block,
            from @('expression-without-block')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A call of a path, @('S(1)'), is a call expression,
       and a path alone is a path expression:
       the abstract syntax has no constructor
       for @('struct-expr-tuple') and @('struct-expr-unit')."))
    (expression-case
     x
     :literal-expression
     (expression-without-block-tree (attribute-list-derivations x.attrs)
                                    (literal-expression-derivation x.literal))
     :path-expression
     (expression-without-block-tree (attribute-list-derivations x.attrs)
                                    (path-expression-derivation x.path))
     :borrow-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (borrow-expression-tree x.and-and
                               x.raw
                               x.mut
                               (expression-derivation x.expression))))
     :dereference-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (rule-node "dereference-expression"
                  (list (list (string-leaf "*"))
                        (list (expression-derivation x.expression))))))
     :error-propagation-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (rule-node "error-propagation-expression"
                  (list (list (expression-derivation x.expression))
                        (list (string-leaf "?"))))))
     :negation-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (rule-node "negation-expression"
                  (list (list (string-leaf
                               (negation-operator-case x.operator
                                                       :neg "-"
                                                       :not "!")))
                        (list (expression-derivation x.expression))))))
     :arithmetic-or-logical-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (binary-tree "arithmetic-or-logical-expression"
                    (expression-derivation x.left)
                    (arithmetic-operator-text x.operator)
                    (expression-derivation x.right))))
     :comparison-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (binary-tree "comparison-expression"
                    (expression-derivation x.left)
                    (comparison-operator-text x.operator)
                    (expression-derivation x.right))))
     :lazy-boolean-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (binary-tree "lazy-boolean-expression"
                    (expression-derivation x.left)
                    (lazy-boolean-operator-case x.operator
                                                :or "||"
                                                :and "&&")
                    (expression-derivation x.right))))
     :type-cast-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (rule-node "type-cast-expression"
                  (list (list (expression-derivation x.expression))
                        (list (string-leaf "as"))
                        (list (type-derivation x.type nil))))))
     :assignment-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (binary-tree "assignment-expression"
                    (expression-derivation x.left)
                    "="
                    (expression-derivation x.right))))
     :compound-assignment-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (operator-expression-tree
       (binary-tree "compound-assignment-expression"
                    (expression-derivation x.left)
                    (str::cat (arithmetic-operator-text x.operator) "=")
                    (expression-derivation x.right))))
     :grouped-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "grouped-expression"
                 (list (list (string-leaf "("))
                       (list (expression-derivation x.expression))
                       (list (string-leaf ")")))))
     :array-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "array-expression"
                 (list (list (string-leaf "["))
                       (list (option-node
                              (and x.elements t)
                              (single (array-elements-option-derivation
                                       x.elements))))
                       (list (string-leaf "]")))))
     :await-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "await-expression"
                 (list (list (expression-derivation x.expression))
                       (list (string-leaf "."))
                       (list (string-leaf "await")))))
     :index-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "index-expression"
                 (list (list (expression-derivation x.expression))
                       (list (string-leaf "["))
                       (list (expression-derivation x.index))
                       (list (string-leaf "]")))))
     :tuple-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (tuple-expression-tree (expression-list-derivations x.elements)
                             x.final-comma))
     :tuple-indexing-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "tuple-indexing-expression"
                 (list (list (expression-derivation x.expression))
                       (list (string-leaf "."))
                       (list (tuple-index-after-dot-tree x.index)))))
     :struct-expr-struct
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (struct-expr-struct-tree
       (path-in-expression-derivation x.path)
       (struct-expr-field-list-derivations x.fields)
       (if x.base
           (list (expression-option-derivation x.base))
         nil)
       (or (and x.base t) x.et-cetera)
       x.final-comma))
     :call-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "call-expression"
                 (list (list (expression-derivation x.function))
                       (list (string-leaf "("))
                       (list (call-params-option
                              (expression-list-derivations x.arguments)
                              x.final-comma))
                       (list (string-leaf ")")))))
     :method-call-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "method-call-expression"
                 (list (list (expression-derivation x.receiver))
                       (list (string-leaf "."))
                       (list (path-expr-segment-derivation x.segment))
                       (list (string-leaf "("))
                       (list (call-params-option
                              (expression-list-derivations x.arguments)
                              x.final-comma))
                       (list (string-leaf ")")))))
     :field-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "field-expression"
                 (list (list (expression-derivation x.expression))
                       (list (string-leaf "."))
                       (list (path-ident-segment-derivation x.name)))))
     :closure-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (closure-expression-tree
       x.async
       x.move
       x.or-or
       (closure-param-list-derivations x.parameters)
       x.final-comma
       (if x.return-type
           (list (type-option-derivation x.return-type))
         nil)
       (if x.return-type
           (expression-case x.body
                            :block-expression (block-expression-derivation
                                               x.body.block)
                            :otherwise (no-tree))
         (expression-derivation x.body))))
     :async-block-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "async-block-expression"
                 (list (list (string-leaf "async"))
                       (list (optional-sep x.move "move"))
                       (list (block-expression-derivation x.block)))))
     :continue-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "continue-expression"
                 (list (list (string-leaf "continue"))
                       (list (option-node
                              (and x.label t)
                              (single (lifetime-option-case
                                       x.label
                                       :some (lifetime-derivation x.label.val)
                                       :none (no-tree))))))))
     :break-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "break-expression"
                 (list (list (string-leaf "break"))
                       (list (option-node
                              (and x.label t)
                              (single (lifetime-option-case
                                       x.label
                                       :some (lifetime-derivation x.label.val)
                                       :none (no-tree)))))
                       (list (option-node
                              (and x.expression t)
                              (single (expression-option-derivation
                                       x.expression)))))))
     :range-expr
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (range-expression-tree
       (binary-tree "range-expr"
                    (expression-derivation x.lower)
                    ".."
                    (expression-derivation x.upper))))
     :range-from-expr
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (range-expression-tree
       (rule-node "range-from-expr"
                  (list (list (expression-derivation x.lower))
                        (list (string-leaf ".."))))))
     :range-to-expr
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (range-expression-tree
       (rule-node "range-to-expr"
                  (list (list (string-leaf ".."))
                        (list (expression-derivation x.upper))))))
     :range-full-expr
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (range-expression-tree
       (rule-node "range-full-expr" (single (string-leaf "..")))))
     :range-inclusive-expr
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (range-expression-tree
       (binary-tree "range-inclusive-expr"
                    (expression-derivation x.lower)
                    "..="
                    (expression-derivation x.upper))))
     :range-to-inclusive-expr
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (range-expression-tree
       (rule-node "range-to-inclusive-expr"
                  (list (list (string-leaf "..="))
                        (list (expression-derivation x.upper))))))
     :return-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "return-expression"
                 (list (list (string-leaf "return"))
                       (list (option-node
                              (and x.expression t)
                              (single (expression-option-derivation
                                       x.expression)))))))
     :underscore-expression
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (rule-node "underscore-expression" (single (string-leaf "_"))))
     :macro-invocation
     (expression-without-block-tree
      (attribute-list-derivations x.attrs)
      (macro-invocation-derivation x.invocation t))
     :otherwise (no-tree))
    :measure (two-nats-measure (expression-count x) 0))

  (define expression-list-derivations ((x expression-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of expressions."
    (if (endp x)
        nil
      (cons (expression-derivation (car x))
            (expression-list-derivations (cdr x))))
    :measure (two-nats-measure (expression-list-count x) 0))

  (define array-elements-derivation ((x array-elementsp))
    :returns (tree abnf::treep)
    :short "Derivation of the elements of an array expression,
            from @('array-elements')."
    (array-elements-case
     x
     :list (array-elements-list-tree (expression-list-derivations x.elements)
                                     x.final-comma)
     :repeat (rule-node "array-elements"
                        (list (list (expression-derivation x.repeat-operand))
                              (list (string-leaf ";"))
                              (list (expression-derivation
                                     x.length-operand)))))
    :measure (two-nats-measure (array-elements-count x) 0))

  (define array-elements-option-derivation ((x array-elements-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the optional elements of an array expression,
            if there are some, from @('array-elements')."
    (array-elements-option-case x
                                :some (array-elements-derivation x.val)
                                :none (no-tree))
    :measure (two-nats-measure (array-elements-option-count x) 0))

  (define struct-expr-field-derivation ((x struct-expr-fieldp))
    :returns (tree abnf::treep)
    :short "Derivation of a field of a struct expression,
            from @('struct-expr-field')."
    (struct-expr-field-case
     x
     :shorthand
     (rule-node "struct-expr-field"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (group-node
                             (single (identifier-derivation x.name))))))
     :identifier
     (rule-node "struct-expr-field"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (group-node
                             (list (list (group-node
                                          (single (identifier-derivation
                                                   x.name))))
                                   (list (string-leaf ":"))
                                   (list (expression-derivation
                                          x.expression)))))))
     :tuple-index
     (rule-node "struct-expr-field"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (group-node
                             (list (list (group-node
                                          (single (tuple-index-derivation
                                                   x.index))))
                                   (list (string-leaf ":"))
                                   (list (expression-derivation
                                          x.expression))))))))
    :measure (two-nats-measure (struct-expr-field-count x) 0))

  (define struct-expr-field-list-derivations ((x struct-expr-field-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of fields of a struct expression."
    (if (endp x)
        nil
      (cons (struct-expr-field-derivation (car x))
            (struct-expr-field-list-derivations (cdr x))))
    :measure (two-nats-measure (struct-expr-field-list-count x) 0))

  (define closure-param-derivation ((x closure-paramp))
    :returns (tree abnf::treep)
    :short "Derivation of a parameter of a closure, from @('closure-param')."
    (b* (((closure-param x) x))
      (rule-node "closure-param"
                 (list (attributes-trees (attribute-list-derivations x.attrs))
                       (list (pattern-no-top-alt-derivation x.pattern))
                       (list (option-node
                              (and x.type t)
                              (list (list (string-leaf ":"))
                                    (list (type-option-derivation
                                           x.type))))))))
    :measure (two-nats-measure (closure-param-count x) 0))

  (define closure-param-list-derivations ((x closure-param-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of parameters of a closure."
    (if (endp x)
        nil
      (cons (closure-param-derivation (car x))
            (closure-param-list-derivations (cdr x))))
    :measure (two-nats-measure (closure-param-list-count x) 0))

  (define expression-option-derivation ((x expression-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of an optional expression, if there is one,
            from @('expression')."
    (expression-option-case x
                            :some (expression-derivation x.val)
                            :none (no-tree))
    :measure (two-nats-measure (expression-option-count x) 0))

  (define generic-args-const-derivation ((x expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of the expression of a const generic argument,
            from @('generic-args-const')."
    (expression-case
     x
     :block-expression (rule-node "generic-args-const"
                                  (single (block-expression-derivation
                                           x.block)))
     :literal-expression (rule-node "generic-args-const"
                                    (single (literal-expression-derivation
                                             x.literal)))
     :negation-expression
     (b* ((inner x.expression))
       (expression-case
        inner
        :literal-expression (rule-node
                             "generic-args-const"
                             (list (list (string-leaf "-"))
                                   (list (literal-expression-derivation
                                          inner.literal))))
        :otherwise (no-tree)))
     :otherwise (no-tree))
    :measure (two-nats-measure (expression-count x) 0))

  (define const-param-default-derivation ((x expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of the default of a const parameter:
            the group @('( block-expression / path-ident-segment
            / [ \"-\" ] literal-expression )') of @('const-param')."
    (expression-case
     x
     :block-expression (group-node (single (block-expression-derivation
                                            x.block)))
     :literal-expression (group-node
                          (list (list (option-node nil nil))
                                (list (literal-expression-derivation
                                       x.literal))))
     :negation-expression
     (b* ((inner x.expression))
       (expression-case
        inner
        :literal-expression (group-node
                             (list (list (optional-sep t "-"))
                                   (list (literal-expression-derivation
                                          inner.literal))))
        :otherwise (no-tree)))
     :path-expression
     (b* ((path x.path))
       (path-expression-case
        path
        :path-in-expression
        (b* ((segments (path-in-expression->segments path.path)))
          (if (consp segments)
              (group-node (single (path-ident-segment-derivation
                                   (path-expr-segment->ident
                                    (car segments)))))
            (no-tree)))
        :otherwise (no-tree)))
     :otherwise (no-tree))
    :measure (two-nats-measure (expression-count x) 0))

  (define const-param-default-option-derivation ((x expression-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the optional default of a const parameter:
            the option @('[ \"=\" ( ... ) ]') of @('const-param')."
    (expression-option-case
     x
     :some (option-node t (list (list (string-leaf "="))
                                (list (const-param-default-derivation
                                       x.val))))
     :none (option-node nil nil))
    :measure (two-nats-measure (expression-option-count x) 0))

  (define match-arm-derivation ((x match-armp))
    :returns (tree abnf::treep)
    :short "Derivation of the pattern and the guard of a match arm,
            from @('match-arm')."
    (b* (((match-arm x) x))
      (rule-node "match-arm"
                 (list (attributes-trees (attribute-list-derivations x.attrs))
                       (list (pattern-derivation x.pattern))
                       (list (option-node
                              (and x.guard t)
                              (single
                               (rule-node
                                "match-arm-guard"
                                (list (list (string-leaf "if"))
                                      (list (conditions-option-case
                                             x.guard
                                             :some (conditions-derivation
                                                    x.guard.val)
                                             :none (no-tree)))))))))))
    :measure (two-nats-measure (match-arm-count x) 0))

  (define conditions-derivation ((x conditionsp))
    :returns (tree abnf::treep)
    :short "Derivation of conditions, from @('conditions')."
    (conditions-case
     x
     :expression (rule-node "conditions"
                            (single (expression-derivation x.expression)))
     :let-chain (b* ((trees (let-chain-condition-derivations x.conditions)))
                  (rule-node "conditions"
                             (single
                              (rule-node "let-chain"
                                         (list (list (first-tree trees))
                                               (sep-groups "&&"
                                                           (rest-trees
                                                            trees))))))))
    :measure (two-nats-measure (conditions-count x) 0))

  (define let-chain-condition-derivation ((x let-chain-conditionp))
    :returns (tree abnf::treep)
    :short "Derivation of a condition of a let chain,
            from @('let-chain-condition')."
    (let-chain-condition-case
     x
     :expression (rule-node "let-chain-condition"
                            (single (expression-derivation x.expression)))
     :let (rule-node "let-chain-condition"
                     (list (attributes-trees
                            (attribute-list-derivations x.attrs))
                           (list (string-leaf "let"))
                           (list (pattern-derivation x.pattern))
                           (list (string-leaf "="))
                           (list (rule-node "scrutinee"
                                            (single (expression-derivation
                                                     x.scrutinee)))))))
    :measure (two-nats-measure (let-chain-condition-count x) 0))

  (define let-chain-condition-derivations ((x let-chain-condition-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of the conditions of a let chain."
    (if (endp x)
        nil
      (cons (let-chain-condition-derivation (car x))
            (let-chain-condition-derivations (cdr x))))
    :measure (two-nats-measure (let-chain-condition-list-count x) 0))

  (define match-arm-group-derivation ((x match-armp))
    :returns (tree abnf::treep)
    :short "Derivation of a match arm other than the last one:
            the group in the repetition of @('match-arms')."
    :long
    (xdoc::topstring
     (xdoc::p
      "An expression without a block is followed by a comma,
       and one with a block by an optional comma."))
    (b* (((match-arm x) x))
      (group-node
       (list (list (match-arm-derivation x))
             (list (string-leaf "=>"))
             (list (group-node
                    (if (with-block-p x.body)
                        (list (list (expression-with-block-derivation x.body))
                              (list (optional-sep x.comma ",")))
                      (list (list (expression-without-block-derivation x.body))
                            (list (string-leaf ",")))))))))
    :measure (two-nats-measure (match-arm-count x) 1))

  (define match-arm-group-derivations ((x match-arm-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of the match arms other than the last one."
    (if (or (endp x) (endp (cdr x)))
        nil
      (cons (match-arm-group-derivation (car x))
            (match-arm-group-derivations (cdr x))))
    :measure (two-nats-measure (match-arm-list-count x) 0))

  (define match-arm-last-branches ((x match-arm-listp))
    :returns (branches abnf::tree-list-listp)
    :short "The branches of @('match-arms') for the last match arm:
            the arm, @('=>'), the expression, and the optional comma."
    (cond ((endp x) nil)
          ((endp (cdr x))
           (b* (((match-arm arm) (car x)))
             (list (list (match-arm-derivation (car x)))
                   (list (string-leaf "=>"))
                   (list (expression-derivation arm.body))
                   (list (optional-sep arm.comma ",")))))
          (t (match-arm-last-branches (cdr x))))
    :measure (two-nats-measure (match-arm-list-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Blocks and statements.

  (define block-expression-derivation ((x block-expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of a block expression, from @('block-expression')."
    (b* (((block-expression x) x)
         (final (expression-option-case
                 x.final-operand
                 :some (single (expression-without-block-derivation
                                x.final-operand.val))
                 :none nil)))
      (rule-node
       "block-expression"
       (list (list (string-leaf "{"))
             (attributes-trees (attribute-list-derivations x.inner-attrs))
             (list (option-node
                    (or (consp x.statements)
                        (and x.final-operand t))
                    (single (rule-node
                             "statements"
                             (if (consp x.statements)
                                 (cons (statement-list-derivations
                                        x.statements)
                                       final)
                               final)))))
             (list (string-leaf "}")))))
    :measure (two-nats-measure (block-expression-count x) 0))

  (define block-expression-option-derivation ((x block-expression-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of an optional block expression, if there is one,
            from @('block-expression')."
    (block-expression-option-case x
                                  :some (block-expression-derivation x.val)
                                  :none (no-tree))
    :measure (two-nats-measure (block-expression-option-count x) 0))

  (define statement-derivation ((x statementp))
    :returns (tree abnf::treep)
    :short "Derivation of a statement, from @('statement')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A macro invocation item is derived
       from @('macro-invocation-statement'),
       and another item from @('item').
       The expression of an expression statement without a block
       is followed by a semicolon,
       and one with a block by an optional semicolon."))
    (statement-case
     x
     :empty (rule-node "statement" (single (string-leaf ";")))
     :item (rule-node "statement"
                      (single (if (item-case x.item :macro-invocation-semi)
                                  (macro-invocation-statement-derivation x.item)
                                (item-derivation x.item :item))))
     :let-statement
     (rule-node
      "statement"
      (single
       (rule-node
        "let-statement"
        (list (attributes-trees (attribute-list-derivations x.attrs))
              (list (string-leaf "let"))
              (list (pattern-no-top-alt-derivation x.pattern))
              (list (option-node (and x.type t)
                                 (list (list (string-leaf ":"))
                                       (list (type-option-derivation x.type)))))
              (list (option-node
                     (and x.expression t)
                     (list (list (string-leaf "="))
                           (list (expression-option-derivation x.expression))
                           (list (option-node
                                  (and x.else t)
                                  (list (list (string-leaf "else"))
                                        (list (block-expression-option-derivation
                                               x.else))))))))
              (list (string-leaf ";"))))))
     :expression-statement
     (rule-node
      "statement"
      (single
       (rule-node
        "expression-statement"
        (if (with-block-p x.expression)
            (list (list (expression-with-block-derivation x.expression))
                  (list (optional-sep x.semicolon ";")))
          (list (list (expression-without-block-derivation x.expression))
                (list (string-leaf ";"))))))))
    :measure (two-nats-measure (statement-count x) 0))

  (define statement-list-derivations ((x statement-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of statements."
    (if (endp x)
        nil
      (cons (statement-derivation (car x))
            (statement-list-derivations (cdr x))))
    :measure (two-nats-measure (statement-list-count x) 0))

  (define macro-invocation-statement-derivation ((x itemp))
    :returns (tree abnf::treep)
    :short "Derivation of a macro invocation item in a block,
            from @('macro-invocation-statement')."
    (item-case
     x
     :macro-invocation-semi
     (rule-node "macro-invocation-statement"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (type-path-expression-derivation
                             (macro-invocation->path x.invocation)))
                      (list (string-leaf "!"))
                      (list (group-node
                             (macro-body-branches
                              (macro-invocation->tree x.invocation))))))
     :otherwise (no-tree))
    :measure (two-nats-measure (item-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Items.

  (define item-derivation ((x itemp) (place symbolp))
    :returns (tree abnf::treep)
    :short "Derivation of an item:
            from @('associated-item') if @('place') is @(':associated'),
            from @('external-item') if it is @(':external'),
            and from @('item') otherwise."
    :long
    (xdoc::topstring
     (xdoc::p
      "The tree of the kind of item is under
       the trees of the item, of @('vis-item') or @('macro-item'),
       and of the group that chooses
       (see @(tsee item-tree))."))
    (item-case
     x
     :module
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node "module"
                 (if x.semicolon
                     (list (list (optional-sep x.unsafe "unsafe"))
                           (list (string-leaf "mod"))
                           (list (identifier-derivation x.name))
                           (list (string-leaf ";")))
                   (list (list (optional-sep x.unsafe "unsafe"))
                         (list (string-leaf "mod"))
                         (list (identifier-derivation x.name))
                         (list (string-leaf "{"))
                         (attributes-trees
                          (attribute-list-derivations x.inner-attrs))
                         (item-list-derivations x.items :item)
                         (list (string-leaf "}"))))))
     :extern-crate
     (item-tree place
                (attribute-list-derivations x.attrs)
                (visibility-option-tree x.vis)
                nil
                (rule-node "extern-crate"
                           (list (list (string-leaf "extern"))
                                 (list (string-leaf "crate"))
                                 (list (crate-ref-derivation x.crate-ref))
                                 (list (option-node
                                        (and x.as-clause t)
                                        (single
                                         (rule-node
                                          "as-clause"
                                          (rename-option-branches
                                           x.as-clause)))))
                                 (list (string-leaf ";")))))
     :use-declaration
     (item-tree place
                (attribute-list-derivations x.attrs)
                (visibility-option-tree x.vis)
                nil
                (rule-node "use-declaration"
                           (list (list (string-leaf "use"))
                                 (list (use-tree-derivation x.tree))
                                 (list (string-leaf ";")))))
     :function
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "function"
       (list (list (function-qualifiers-derivation x.qualifiers))
             (list (string-leaf "fn"))
             (list (identifier-derivation x.name))
             (list (generic-params-option-tree x.generic-params))
             (list (string-leaf "("))
             (list (optional-function-parameters
                    "function-parameters-with-names"
                    (self-param-option-derivation x.self-param)
                    (and x.self-param t)
                    (function-param-list-derivations x.parameters t)
                    x.final-comma))
             (list (string-leaf ")"))
             (list (option-node
                    (and x.return-type t)
                    (single (rule-node
                             "function-return-type"
                             (list (list (string-leaf "->"))
                                   (list (type-option-derivation
                                          x.return-type)))))))
             (list (where-clause-option-tree x.where-clause))
             (list (group-node
                    (single (block-expression-option-case
                             x.body
                             :some (block-expression-derivation x.body.val)
                             :none (string-leaf ";"))))))))
     :type-alias
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "type-alias"
       (list (list (string-leaf "type"))
             (list (identifier-derivation x.name))
             (list (generic-params-option-tree x.generic-params))
             (list (option-node
                    (and x.bounds t)
                    (list (list (string-leaf ":"))
                          (list (type-param-bounds-option-derivation
                                 x.bounds)))))
             (list (where-clause-option-tree x.where-clause))
             (list (option-node (and x.type t)
                                (list (list (string-leaf "="))
                                      (list (type-option-derivation x.type)))))
             (list (where-clause-option-tree x.where-clause-after-type))
             (list (string-leaf ";")))))
     :struct-struct
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "struct"
       (single
        (rule-node
         "struct-struct"
         (list (list (string-leaf "struct"))
               (list (identifier-derivation x.name))
               (list (generic-params-option-tree x.generic-params))
               (list (where-clause-option-tree x.where-clause))
               (list (group-node
                      (if x.semicolon
                          (single (string-leaf ";"))
                        (list (list (string-leaf "{"))
                              (list (sep-list-option-tree
                                     "struct-fields"
                                     (struct-field-list-derivations x.fields)
                                     x.final-comma))
                              (list (string-leaf "}")))))))))))
     :tuple-struct
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "struct"
       (single
        (rule-node
         "tuple-struct"
         (list (list (string-leaf "struct"))
               (list (identifier-derivation x.name))
               (list (generic-params-option-tree x.generic-params))
               (list (string-leaf "("))
               (list (sep-list-option-tree
                      "tuple-fields"
                      (tuple-field-list-derivations x.fields)
                      x.final-comma))
               (list (string-leaf ")"))
               (list (where-clause-option-tree x.where-clause))
               (list (string-leaf ";")))))))
     :enumeration
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "enumeration"
       (list (list (string-leaf "enum"))
             (list (identifier-derivation x.name))
             (list (generic-params-option-tree x.generic-params))
             (list (where-clause-option-tree x.where-clause))
             (list (string-leaf "{"))
             (list (sep-list-option-tree "enum-items"
                                         (enum-item-list-derivations x.items)
                                         x.final-comma))
             (list (string-leaf "}")))))
     :union
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "union"
       (list (list (string-leaf "union"))
             (list (identifier-derivation x.name))
             (list (generic-params-option-tree x.generic-params))
             (list (where-clause-option-tree x.where-clause))
             (list (string-leaf "{"))
             (list (sep-list-option-tree "struct-fields"
                                         (struct-field-list-derivations
                                          x.fields)
                                         x.final-comma))
             (list (string-leaf "}")))))
     :constant-item
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "constant-item"
       (list (list (string-leaf "const"))
             (list (group-node (single (identifier-or-underscore-alternative
                                        x.name))))
             (list (string-leaf ":"))
             (list (type-derivation x.type t))
             (list (option-node
                    (and x.expression t)
                    (list (list (string-leaf "="))
                          (list (expression-option-derivation x.expression)))))
             (list (string-leaf ";")))))
     :static-item
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "static-item"
       (list (list (option-node
                    (and x.safety t)
                    (single (item-safety-option-case
                             x.safety
                             :some (item-safety-derivation x.safety.val)
                             :none (no-tree)))))
             (list (string-leaf "static"))
             (list (optional-sep x.mut "mut"))
             (list (identifier-derivation x.name))
             (list (string-leaf ":"))
             (list (type-derivation x.type t))
             (list (option-node
                    (and x.expression t)
                    (list (list (string-leaf "="))
                          (list (expression-option-derivation x.expression)))))
             (list (string-leaf ";")))))
     :trait
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "trait"
       (list (list (optional-sep x.unsafe "unsafe"))
             (list (string-leaf "trait"))
             (list (identifier-derivation x.name))
             (list (generic-params-option-tree x.generic-params))
             (list (option-node
                    (and x.bounds t)
                    (list (list (string-leaf ":"))
                          (list (type-param-bounds-option-derivation
                                 x.bounds)))))
             (list (where-clause-option-tree x.where-clause))
             (list (string-leaf "{"))
             (attributes-trees (attribute-list-derivations x.inner-attrs))
             (item-list-derivations x.items :associated)
             (list (string-leaf "}")))))
     :inherent-impl
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "implementation"
       (single
        (rule-node
         "inherent-impl"
         (list (list (optional-sep x.unsafe "unsafe"))
               (list (string-leaf "impl"))
               (list (generic-params-option-tree x.generic-params))
               (list (optional-sep x.negative "!"))
               (list (type-derivation x.type t))
               (list (where-clause-option-tree x.where-clause))
               (list (string-leaf "{"))
               (attributes-trees (attribute-list-derivations x.inner-attrs))
               (item-list-derivations x.items :associated)
               (list (string-leaf "}")))))))
     :trait-impl
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "implementation"
       (single
        (rule-node
         "trait-impl"
         (list (list (optional-sep x.unsafe "unsafe"))
               (list (string-leaf "impl"))
               (list (generic-params-option-tree x.generic-params))
               (list (optional-sep x.negative "!"))
               (list (type-path-derivation x.trait))
               (list (string-leaf "for"))
               (list (group-node
                      (single (type-option-case
                               x.type
                               :some (type-derivation x.type.val t)
                               :none (string-leaf "..")))))
               (list (where-clause-option-tree x.where-clause))
               (list (string-leaf "{"))
               (attributes-trees (attribute-list-derivations x.inner-attrs))
               (item-list-derivations x.items :associated)
               (list (string-leaf "}")))))))
     :extern-block
     (item-tree
      place
      (attribute-list-derivations x.attrs)
      (visibility-option-tree x.vis)
      nil
      (rule-node
       "extern-block"
       (list (list (optional-sep x.unsafe "unsafe"))
             (list (string-leaf "extern"))
             (list (option-node (and x.abi t)
                                (single (abi-option-case
                                         x.abi
                                         :some (abi-derivation x.abi.val)
                                         :none (no-tree)))))
             (list (string-leaf "{"))
             (attributes-trees (attribute-list-derivations x.inner-attrs))
             (item-list-derivations x.items :external)
             (list (string-leaf "}")))))
     :macro-invocation-semi
     (item-tree place
                (attribute-list-derivations x.attrs)
                (option-node nil nil)
                t
                (rule-node "macro-invocation-semi"
                           (cons (list (type-path-simple-path-derivation
                                        (macro-invocation->path
                                         x.invocation)))
                                 (cons (list (string-leaf "!"))
                                       (macro-body-branches
                                        (macro-invocation->tree
                                         x.invocation))))))
     :macro-rules-definition
     (item-tree place
                (attribute-list-derivations x.attrs)
                (option-node nil nil)
                t
                (rule-node "macro-rules-definition"
                           (list (list (string-leaf "macro_rules"))
                                 (list (string-leaf "!"))
                                 (list (identifier-derivation x.name))
                                 (list (rule-node "macro-rules-def"
                                                  (macro-body-branches
                                                   x.tree)))))))
    :measure (two-nats-measure (item-count x) 0))

  (define item-list-derivations ((x item-listp) (place symbolp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of items in a place
            (see @(tsee item-derivation))."
    (if (endp x)
        nil
      (cons (item-derivation (car x) place)
            (item-list-derivations (cdr x) place)))
    :measure (two-nats-measure (item-list-count x) 0))

  (define struct-field-derivation ((x struct-fieldp))
    :returns (tree abnf::treep)
    :short "Derivation of a field of a struct, from @('struct-field')."
    (b* (((struct-field x) x))
      (rule-node "struct-field"
                 (list (attributes-trees (attribute-list-derivations x.attrs))
                       (list (visibility-option-tree x.vis))
                       (list (identifier-derivation x.name))
                       (list (string-leaf ":"))
                       (list (type-derivation x.type t)))))
    :measure (two-nats-measure (struct-field-count x) 0))

  (define struct-field-list-derivations ((x struct-field-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of fields of a struct."
    (if (endp x)
        nil
      (cons (struct-field-derivation (car x))
            (struct-field-list-derivations (cdr x))))
    :measure (two-nats-measure (struct-field-list-count x) 0))

  (define tuple-field-derivation ((x tuple-fieldp))
    :returns (tree abnf::treep)
    :short "Derivation of a field of a tuple struct, from @('tuple-field')."
    (b* (((tuple-field x) x))
      (rule-node "tuple-field"
                 (list (attributes-trees (attribute-list-derivations x.attrs))
                       (list (visibility-option-tree x.vis))
                       (list (type-derivation x.type t)))))
    :measure (two-nats-measure (tuple-field-count x) 0))

  (define tuple-field-list-derivations ((x tuple-field-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of fields of a tuple struct."
    (if (endp x)
        nil
      (cons (tuple-field-derivation (car x))
            (tuple-field-list-derivations (cdr x))))
    :measure (two-nats-measure (tuple-field-list-count x) 0))

  (define enum-item-derivation ((x enum-itemp))
    :returns (tree abnf::treep)
    :short "Derivation of an item of an enumeration, from @('enum-item')."
    (b* (((enum-item x) x))
      (rule-node
       "enum-item"
       (list (attributes-trees (attribute-list-derivations x.attrs))
             (list (visibility-option-tree x.vis))
             (list (identifier-derivation x.name))
             (list (option-node (and x.fields t)
                                (single (enum-item-fields-option-derivation
                                         x.fields))))
             (list (option-node
                    (and x.discriminant t)
                    (single (rule-node
                             "enum-item-discriminant"
                             (list (list (string-leaf "="))
                                   (list (expression-option-derivation
                                          x.discriminant))))))))))
    :measure (two-nats-measure (enum-item-count x) 0))

  (define enum-item-list-derivations ((x enum-item-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of items of an enumeration."
    (if (endp x)
        nil
      (cons (enum-item-derivation (car x))
            (enum-item-list-derivations (cdr x))))
    :measure (two-nats-measure (enum-item-list-count x) 0))

  (define enum-item-fields-derivation ((x enum-item-fieldsp))
    :returns (tree abnf::treep)
    :short "Derivation of the fields of an item of an enumeration,
            from @('enum-item-tuple') or @('enum-item-struct')."
    (enum-item-fields-case
     x
     :enum-item-tuple
     (rule-node "enum-item-tuple"
                (list (list (string-leaf "("))
                      (list (sep-list-option-tree
                             "tuple-fields"
                             (tuple-field-list-derivations x.fields)
                             x.final-comma))
                      (list (string-leaf ")"))))
     :enum-item-struct
     (rule-node "enum-item-struct"
                (list (list (string-leaf "{"))
                      (list (sep-list-option-tree
                             "struct-fields"
                             (struct-field-list-derivations x.fields)
                             x.final-comma))
                      (list (string-leaf "}")))))
    :measure (two-nats-measure (enum-item-fields-count x) 0))

  (define enum-item-fields-option-derivation ((x enum-item-fields-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the optional fields of an item of an enumeration,
            if there are any."
    (enum-item-fields-option-case x
                                  :some (enum-item-fields-derivation x.val)
                                  :none (no-tree))
    :measure (two-nats-measure (enum-item-fields-option-count x) 0))

  (define generic-params-option-tree ((x generic-params-optionp))
    :returns (tree abnf::treep)
    :short "The tree of @('[ generic-params ]')."
    (generic-params-option-case
     x
     :some (option-node t (single (generic-params-derivation x.val)))
     :none (option-node nil nil))
    :measure (two-nats-measure (generic-params-option-count x) 0))

  (define where-clause-option-tree ((x where-clause-optionp))
    :returns (tree abnf::treep)
    :short "The tree of @('[ where-clause ]')."
    (where-clause-option-case
     x
     :some (option-node t (single (where-clause-derivation x.val)))
     :none (option-node nil nil))
    :measure (two-nats-measure (where-clause-option-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Parameters.

  (define function-param-derivation ((x function-paramp) (named booleanp))
    :returns (tree abnf::treep)
    :short "Derivation of a function parameter,
            from @('function-param-with-name') if @('named') holds,
            as in a function,
            and from @('function-param') otherwise,
            as in a function pointer type."
    (b* ((rule (if named "function-param-with-name" "function-param")))
      (function-param-case
       x
       :function-param-pattern
       (rule-node
        rule
        (list (attributes-trees (attribute-list-derivations x.attrs))
              (list (group-node
                     (single
                      (rule-node
                       "function-param-pattern"
                       (list (list (pattern-no-top-alt-derivation x.pattern))
                             (list (string-leaf ":"))
                             (list (group-node
                                    (single (param-type-derivation
                                             x.type)))))))))))
       :variadic
       (rule-node rule
                  (list (attributes-trees (attribute-list-derivations x.attrs))
                        (list (group-node (single (string-leaf "..."))))))
       :type
       (if named
           (no-tree)
         (rule-node "function-param"
                    (list (attributes-trees (attribute-list-derivations x.attrs))
                          (list (group-node
                                 (single (type-derivation x.type t)))))))))
    :measure (two-nats-measure (function-param-count x) 0))

  (define param-type-derivation ((x type-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the part after the colon of a parameter
            with a pattern: a type, or @('...')."
    (type-option-case x
                      :some (type-derivation x.val t)
                      :none (string-leaf "..."))
    :measure (two-nats-measure (type-option-count x) 0))

  (define function-param-list-derivations ((x function-param-listp)
                                           (named booleanp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of function parameters,
            with names if @('named') holds
            (see @(tsee function-param-derivation))."
    (if (endp x)
        nil
      (cons (function-param-derivation (car x) named)
            (function-param-list-derivations (cdr x) named)))
    :measure (two-nats-measure (function-param-list-count x) 0))

  (define self-param-derivation ((x self-paramp))
    :returns (tree abnf::treep)
    :short "Derivation of a self parameter, from @('self-param')."
    (self-param-case
     x
     :shorthand-self
     (rule-node
      "self-param"
      (list (attributes-trees (attribute-list-derivations x.attrs))
            (list (group-node
                   (single
                    (rule-node
                     "shorthand-self"
                     (list (list (option-node
                                  x.reference
                                  (cons (list (string-leaf "&"))
                                        (lifetime-option-case
                                         x.lifetime
                                         :some (list (list
                                                      (lifetime-derivation
                                                       x.lifetime.val)))
                                         :none nil))))
                           (list (optional-sep x.mut "mut"))
                           (list (string-leaf "self")))))))))
     :typed-self
     (rule-node
      "self-param"
      (list (attributes-trees (attribute-list-derivations x.attrs))
            (list (group-node
                   (single
                    (rule-node "typed-self"
                               (list (list (optional-sep x.mut "mut"))
                                     (list (string-leaf "self"))
                                     (list (string-leaf ":"))
                                     (list (type-derivation x.type t))))))))))
    :measure (two-nats-measure (self-param-count x) 0))

  (define self-param-option-derivation ((x self-param-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of an optional self parameter, if there is one."
    (self-param-option-case x
                            :some (self-param-derivation x.val)
                            :none (no-tree))
    :measure (two-nats-measure (self-param-option-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic parameters, where clauses, and trait bounds.

  (define generic-params-derivation ((x generic-paramsp))
    :returns (tree abnf::treep)
    :short "Derivation of generic parameters, from @('generic-params')."
    (b* (((generic-params x) x))
      (rule-node "generic-params"
                 (angle-list-branches (generic-param-list-derivations x.params)
                                      x.final-comma)))
    :measure (two-nats-measure (generic-params-count x) 0))

  (define for-lifetimes-derivation ((x generic-params-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the optional @('ForLifetimes'):
            the option @('[ for-lifetimes ]')."
    (generic-params-option-case
     x
     :some (option-node t (single (rule-node
                                   "for-lifetimes"
                                   (list (list (string-leaf "for"))
                                         (list (generic-params-derivation
                                                x.val))))))
     :none (option-node nil nil))
    :measure (two-nats-measure (generic-params-option-count x) 0))

  (define generic-param-derivation ((x generic-paramp))
    :returns (tree abnf::treep)
    :short "Derivation of a generic parameter, from @('generic-param')."
    (generic-param-case
     x
     :lifetime-param
     (rule-node
      "generic-param"
      (list (attributes-trees (attribute-list-derivations x.attrs))
            (list (group-node
                   (single
                    (rule-node
                     "lifetime-param"
                     (list (list (lifetime-derivation x.lifetime))
                           (list (option-node
                                  (and x.bounds t)
                                  (list (list (string-leaf ":"))
                                        (list (lifetime-bounds-option-case
                                               x.bounds
                                               :some (lifetime-bounds-derivation
                                                      x.bounds.val)
                                               :none (no-tree)))))))))))))
     :type-param
     (rule-node
      "generic-param"
      (list (attributes-trees (attribute-list-derivations x.attrs))
            (list (group-node
                   (single
                    (rule-node
                     "type-param"
                     (list (list (identifier-derivation x.name))
                           (list (option-node
                                  (and x.bounds t)
                                  (list (list (string-leaf ":"))
                                        (list (type-param-bounds-option-derivation
                                               x.bounds)))))
                           (list (option-node
                                  (and x.default t)
                                  (list (list (string-leaf "="))
                                        (list (type-option-derivation
                                               x.default))))))))))))
     :const-param
     (rule-node
      "generic-param"
      (list (attributes-trees (attribute-list-derivations x.attrs))
            (list (group-node
                   (single
                    (rule-node
                     "const-param"
                     (list (list (string-leaf "const"))
                           (list (identifier-derivation x.name))
                           (list (string-leaf ":"))
                           (list (type-derivation x.type t))
                           (list (const-param-default-option-derivation
                                  x.default))))))))))
    :measure (two-nats-measure (generic-param-count x) 0))

  (define generic-param-list-derivations ((x generic-param-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of generic parameters."
    (if (endp x)
        nil
      (cons (generic-param-derivation (car x))
            (generic-param-list-derivations (cdr x))))
    :measure (two-nats-measure (generic-param-list-count x) 0))

  (define where-clause-derivation ((x where-clausep))
    :returns (tree abnf::treep)
    :short "Derivation of a where clause, from @('where-clause')."
    (b* (((where-clause x) x))
      (where-clause-tree (where-clause-item-list-derivations x.items)
                         x.final-comma))
    :measure (two-nats-measure (where-clause-count x) 0))

  (define where-clause-item-derivation ((x where-clause-itemp))
    :returns (tree abnf::treep)
    :short "Derivation of an item of a where clause,
            from @('where-clause-item')."
    (rule-node
     "where-clause-item"
     (single
      (where-clause-item-case
       x
       :lifetime-where-clause-item
       (rule-node "lifetime-where-clause-item"
                  (list (list (lifetime-derivation x.lifetime))
                        (list (string-leaf ":"))
                        (list (lifetime-bounds-derivation x.bounds))))
       :type-bound-where-clause-item
       (rule-node "type-bound-where-clause-item"
                  (list (list (for-lifetimes-derivation x.for-lifetimes))
                        (list (type-derivation x.type t))
                        (list (string-leaf ":"))
                        (list (optional-bounds
                               (type-param-bound-list-derivations
                                (type-param-bounds->bounds x.bounds))
                               (type-param-bounds->final-plus x.bounds)))))
       :type-equality-where-clause-item
       (rule-node "type-equality-where-clause-item"
                  (list (list (for-lifetimes-derivation x.for-lifetimes))
                        (list (type-derivation x.left t))
                        (list (group-node
                               (single (string-leaf
                                        (if x.eq-eq "==" "=")))))
                        (list (type-derivation x.right t)))))))
    :measure (two-nats-measure (where-clause-item-count x) 0))

  (define where-clause-item-list-derivations ((x where-clause-item-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of items of a where clause."
    (if (endp x)
        nil
      (cons (where-clause-item-derivation (car x))
            (where-clause-item-list-derivations (cdr x))))
    :measure (two-nats-measure (where-clause-item-list-count x) 0))

  (define type-param-bounds-option-derivation
    ((x type-param-bounds-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the optional bounds of a type parameter:
            the option @('[ type-param-bounds ]')."
    (type-param-bounds-option-case
     x
     :some (optional-bounds (type-param-bound-list-derivations
                             (type-param-bounds->bounds x.val))
                            (type-param-bounds->final-plus x.val))
     :none (option-node nil nil))
    :measure (two-nats-measure (type-param-bounds-option-count x) 0))

  (define type-param-bound-derivation ((x type-param-boundp))
    :returns (tree abnf::treep)
    :short "Derivation of a type parameter bound,
            from @('type-param-bound')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A use bound in parentheses has the tree of the use bound
       under the tree of the bound;
       its parentheses are in the tree of the trait object type
       of which it is the first bound
       (see @(tsee trait-object-type-tree))."))
    (rule-node
     "type-param-bound"
     (single
      (type-param-bound-case
       x
       :lifetime (lifetime-derivation x.lifetime)
       :trait-bound
       (b* ((qualifier
             (cond (x.maybe (option-node t (single (string-leaf "?"))))
                   (x.for-lifetimes (for-lifetimes-derivation
                                     x.for-lifetimes))
                   (t (option-node nil nil))))
            (path (type-path-derivation x.path)))
         (if x.paren
             (rule-node "trait-bound"
                        (list (list (string-leaf "("))
                              (list qualifier)
                              (list path)
                              (list (string-leaf ")"))))
           (rule-node "trait-bound"
                      (list (list qualifier)
                            (list path)))))
       :use-bound
       (rule-node "use-bound"
                  (list (list (string-leaf "use"))
                        (list (rule-node
                               "use-bound-generic-args"
                               (angle-list-branches
                                (use-bound-generic-arg-list-derivations
                                 x.args)
                                x.final-comma))))))))
    :measure (two-nats-measure (type-param-bound-count x) 0))

  (define type-param-bound-list-derivations ((x type-param-bound-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of type parameter bounds."
    (if (endp x)
        nil
      (cons (type-param-bound-derivation (car x))
            (type-param-bound-list-derivations (cdr x))))
    :measure (two-nats-measure (type-param-bound-list-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Patterns.

  (define pattern-derivation ((x patternp))
    :returns (tree abnf::treep)
    :short "Derivation of a pattern, from @('pattern')."
    (b* (((pattern x) x)
         (alternatives (pattern-no-top-alt-list-derivations x.alternatives)))
      (rule-node "pattern"
                 (list (list (optional-sep x.leading-bar "|"))
                       (list (first-tree alternatives))
                       (sep-groups "|" (rest-trees alternatives)))))
    :measure (two-nats-measure (pattern-count x) 0))

  (define pattern-list-derivations ((x pattern-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of patterns."
    (if (endp x)
        nil
      (cons (pattern-derivation (car x))
            (pattern-list-derivations (cdr x))))
    :measure (two-nats-measure (pattern-list-count x) 0))

  (define pattern-no-top-alt-derivation ((x pattern-no-top-altp))
    :returns (tree abnf::treep)
    :short "Derivation of a pattern without alternatives at the top,
            from @('pattern-no-top-alt')."
    (pattern-no-top-alt-tree (pattern-constructor-derivation x)
                             (range-pattern-p x))
    :measure (two-nats-measure (pattern-no-top-alt-count x) 1))

  (define pattern-constructor-derivation ((x pattern-no-top-altp))
    :returns (tree abnf::treep)
    :short "Derivation of a pattern without alternatives at the top,
            from the rule of its constructor."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is an alternative of @('pattern-without-range')
       or of @('range-pattern'):
       @('literal-pattern'), @('identifier-pattern'), and so on,
       and, for a macro invocation, @('macro-invocation')."))
    (pattern-no-top-alt-case
     x
     :literal-pattern (literal-pattern-derivation x.negative x.literal)
     :identifier-pattern
     (rule-node "identifier-pattern"
                (list (list (optional-sep x.ref "ref"))
                      (list (optional-sep x.mut "mut"))
                      (list (identifier-derivation x.name))
                      (list (option-node
                             (and x.subpattern t)
                             (list (list (string-leaf "@"))
                                   (list (pattern-no-top-alt-option-derivation
                                          x.subpattern)))))))
     :wildcard-pattern (rule-node "wildcard-pattern"
                                  (single (string-leaf "_")))
     :rest-pattern (rest-pattern-tree)
     :reference-pattern
     (rule-node "reference-pattern"
                (list (list (group-node
                             (single (string-leaf
                                      (if x.and-and "&&" "&")))))
                      (list (optional-sep x.mut "mut"))
                      (list (reference-operand-tree
                             (pattern-constructor-derivation x.pattern)
                             (pattern-no-top-alt-case
                              x.pattern
                              :obsolete-range-pattern)))))
     :struct-pattern
     (struct-pattern-tree (path-in-expression-derivation x.path)
                          (struct-pattern-field-list-derivations x.fields)
                          x.final-comma
                          x.et-cetera)
     :tuple-struct-pattern
     (tuple-struct-pattern-tree (path-in-expression-derivation x.path)
                                (pattern-list-derivations x.items)
                                x.final-comma)
     :tuple-pattern (tuple-pattern-tree (pattern-list-derivations x.items)
                                        x.final-comma)
     :grouped-pattern (rule-node "grouped-pattern"
                                 (list (list (string-leaf "("))
                                       (list (pattern-derivation x.pattern))
                                       (list (string-leaf ")"))))
     :slice-pattern (slice-pattern-tree (pattern-list-derivations x.items)
                                        x.final-comma)
     :path-pattern (rule-node "path-pattern"
                              (single (path-expression-derivation x.path)))
     :macro-invocation (macro-invocation-derivation x.invocation t)
     :range-exclusive-pattern
     (range-pattern-tree "range-exclusive-pattern"
                         (range-pattern-bound-derivation x.lower)
                         ".."
                         (range-pattern-bound-derivation x.upper))
     :range-inclusive-pattern
     (range-pattern-tree "range-inclusive-pattern"
                         (range-pattern-bound-derivation x.lower)
                         "..="
                         (range-pattern-bound-derivation x.upper))
     :range-from-pattern
     (rule-node "range-from-pattern"
                (list (list (range-pattern-bound-derivation x.lower))
                      (list (string-leaf ".."))))
     :range-to-exclusive-pattern
     (rule-node "range-to-exclusive-pattern"
                (list (list (string-leaf ".."))
                      (list (range-pattern-bound-derivation x.upper))))
     :range-to-inclusive-pattern
     (rule-node "range-to-inclusive-pattern"
                (list (list (string-leaf "..="))
                      (list (range-pattern-bound-derivation x.upper))))
     :obsolete-range-pattern
     (range-pattern-tree "obsolete-range-pattern"
                         (range-pattern-bound-derivation x.lower)
                         "..."
                         (range-pattern-bound-derivation x.upper)))
    :measure (two-nats-measure (pattern-no-top-alt-count x) 0))

  (define pattern-no-top-alt-list-derivations ((x pattern-no-top-alt-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of patterns without alternatives at the top."
    (if (endp x)
        nil
      (cons (pattern-no-top-alt-derivation (car x))
            (pattern-no-top-alt-list-derivations (cdr x))))
    :measure (two-nats-measure (pattern-no-top-alt-list-count x) 0))

  (define pattern-no-top-alt-option-derivation
    ((x pattern-no-top-alt-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of an optional pattern, if there is one."
    (pattern-no-top-alt-option-case
     x
     :some (pattern-no-top-alt-derivation x.val)
     :none (no-tree))
    :measure (two-nats-measure (pattern-no-top-alt-option-count x) 0))

  (define range-pattern-bound-derivation ((x range-pattern-boundp))
    :returns (tree abnf::treep)
    :short "Derivation of a bound of a range pattern,
            from @('range-pattern-bound')."
    (range-pattern-bound-case
     x
     :literal (rule-node "range-pattern-bound"
                         (list (list (optional-sep x.negative "-"))
                               (list (literal-expression-derivation
                                      x.literal))))
     :path-expression (rule-node "range-pattern-bound"
                                 (single (path-expression-derivation x.path))))
    :measure (two-nats-measure (range-pattern-bound-count x) 0))

  (define struct-pattern-field-derivation ((x struct-pattern-fieldp))
    :returns (tree abnf::treep)
    :short "Derivation of a field of a struct pattern,
            from @('struct-pattern-field')."
    (struct-pattern-field-case
     x
     :tuple-index
     (rule-node "struct-pattern-field"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (group-node
                             (list (list (tuple-index-derivation x.index))
                                   (list (string-leaf ":"))
                                   (list (pattern-derivation x.pattern)))))))
     :identifier
     (rule-node "struct-pattern-field"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (group-node
                             (list (list (identifier-derivation x.name))
                                   (list (string-leaf ":"))
                                   (list (pattern-derivation x.pattern)))))))
     :shorthand
     (rule-node "struct-pattern-field"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (group-node
                             (list (list (optional-sep x.ref "ref"))
                                   (list (optional-sep x.mut "mut"))
                                   (list (identifier-derivation x.name)))))))
     :tuple-index-shorthand
     (rule-node "struct-pattern-field"
                (list (attributes-trees (attribute-list-derivations x.attrs))
                      (list (group-node
                             (list (list (optional-sep x.ref "ref"))
                                   (list (optional-sep x.mut "mut"))
                                   (list (tuple-index-derivation
                                          x.index))))))))
    :measure (two-nats-measure (struct-pattern-field-count x) 0))

  (define struct-pattern-field-list-derivations
    ((x struct-pattern-field-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of fields of struct patterns."
    (if (endp x)
        nil
      (cons (struct-pattern-field-derivation (car x))
            (struct-pattern-field-list-derivations (cdr x))))
    :measure (two-nats-measure (struct-pattern-field-list-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Types.

  (define type-derivation ((x typep) (allow-plus booleanp))
    :returns (tree abnf::treep)
    :short "Derivation of a type,
            from @('type') where it may have bounds,
            and from @('type-no-bounds') where it may not."
    (type-case
     x
     :parenthesized-type
     (type-place (rule-node "parenthesized-type"
                            (list (list (string-leaf "("))
                                  (list (type-derivation x.type t))
                                  (list (string-leaf ")"))))
                 allow-plus)
     :impl-trait-type
     (b* (((type-param-bounds b) x.bounds)
          (bounds (type-param-bound-list-derivations b.bounds)))
       (if allow-plus
           (rule-node "type"
                      (single (rule-node
                               "impl-trait-type"
                               (list (list (string-leaf "impl"))
                                     (list (optional-bounds bounds
                                                            b.final-plus))))))
         (type-place (one-bound-tree "impl" t "impl-trait-type-one-bound"
                                     bounds)
                     nil)))
     :trait-object-type
     (b* (((type-param-bounds b) x.bounds)
          (bounds (type-param-bound-list-derivations b.bounds)))
       (if allow-plus
           (rule-node "type"
                      (single (trait-object-type-tree
                               x.dyn
                               (first-bound-paren-use-p b.bounds)
                               bounds
                               b.final-plus)))
         (type-place (one-bound-tree "dyn" x.dyn
                                     "trait-object-type-one-bound"
                                     bounds)
                     nil)))
     :type-path (type-place (type-path-derivation x.path) allow-plus)
     :tuple-type (type-place (tuple-type-tree (type-list-derivations
                                               x.elements)
                                              x.final-comma)
                             allow-plus)
     :never-type (type-place (rule-node "never-type"
                                        (single (string-leaf "!")))
                             allow-plus)
     :raw-pointer-type
     (type-place (rule-node "raw-pointer-type"
                            (list (list (string-leaf "*"))
                                  (list (group-node
                                         (single (string-leaf
                                                  (if x.mut "mut" "const")))))
                                  (list (type-derivation x.type nil))))
                 allow-plus)
     :reference-type
     (type-place (rule-node "reference-type"
                            (list (list (group-node
                                         (single (string-leaf
                                                  (if x.and-and "&&" "&")))))
                                  (list (option-node
                                         (and x.lifetime t)
                                         (single (lifetime-option-case
                                                  x.lifetime
                                                  :some (lifetime-derivation
                                                         x.lifetime.val)
                                                  :none (no-tree)))))
                                  (list (optional-sep x.mut "mut"))
                                  (list (type-derivation x.type nil))))
                 allow-plus)
     :array-type
     (type-place (rule-node "array-type"
                            (list (list (string-leaf "["))
                                  (list (type-derivation x.type t))
                                  (list (string-leaf ";"))
                                  (list (expression-derivation x.length))
                                  (list (string-leaf "]"))))
                 allow-plus)
     :slice-type
     (type-place (rule-node "slice-type"
                            (list (list (string-leaf "["))
                                  (list (type-derivation x.type t))
                                  (list (string-leaf "]"))))
                 allow-plus)
     :inferred-type (type-place (rule-node "inferred-type"
                                           (single (string-leaf "_")))
                                allow-plus)
     :qualified-path-in-type
     (b* ((segments (type-path-segment-list-derivations x.segments)))
       (type-place (rule-node "qualified-path-in-type"
                              (list (list (qualified-path-type-derivation
                                           x.qualified-path-type))
                                    (sep-groups "::" segments)))
                   allow-plus))
     :bare-function-type
     (type-place
      (rule-node
       "bare-function-type"
       (list (list (for-lifetimes-derivation x.for-lifetimes))
             (list (function-type-qualifiers-derivation x.qualifiers))
             (list (string-leaf "fn"))
             (list (string-leaf "("))
             (list (optional-function-parameters
                    "function-parameters"
                    (self-param-option-derivation x.self-param)
                    (and x.self-param t)
                    (function-param-list-derivations x.parameters nil)
                    x.final-comma))
             (list (string-leaf ")"))
             (list (option-node
                    (and x.return-type t)
                    (single (rule-node
                             "bare-function-return-type"
                             (list (list (string-leaf "->"))
                                   (list (type-option-derivation-no-bounds
                                          x.return-type)))))))))
      allow-plus)
     :macro-invocation (type-place (macro-invocation-derivation x.invocation
                                                                nil)
                                   allow-plus)
     :typeof-type
     (type-place (rule-node "typeof-type"
                            (list (list (string-leaf "typeof"))
                                  (list (string-leaf "("))
                                  (list (expression-derivation x.expression))
                                  (list (string-leaf ")"))))
                 allow-plus))
    :measure (two-nats-measure (type-count x) 0))

  (define type-list-derivations ((x type-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of types, each from @('type')."
    (if (endp x)
        nil
      (cons (type-derivation (car x) t)
            (type-list-derivations (cdr x))))
    :measure (two-nats-measure (type-list-count x) 0))

  (define type-option-derivation ((x type-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of an optional type, if there is one,
            from @('type')."
    (type-option-case x
                      :some (type-derivation x.val t)
                      :none (no-tree))
    :measure (two-nats-measure (type-option-count x) 0))

  (define type-option-derivation-no-bounds ((x type-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of an optional type, if there is one,
            from @('type-no-bounds')."
    (type-option-case x
                      :some (type-derivation x.val nil)
                      :none (no-tree))
    :measure (two-nats-measure (type-option-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Paths.

  (define path-in-expression-derivation ((x path-in-expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of a path in an expression,
            from @('path-in-expression')."
    (b* (((path-in-expression x) x)
         (segments (path-expr-segment-list-derivations x.segments)))
      (rule-node "path-in-expression"
                 (list (list (optional-sep x.leading-colons "::"))
                       (list (first-tree segments))
                       (sep-groups "::" (rest-trees segments)))))
    :measure (two-nats-measure (path-in-expression-count x) 0))

  (define path-expr-segment-derivation ((x path-expr-segmentp))
    :returns (tree abnf::treep)
    :short "Derivation of a segment of a path in an expression,
            from @('path-expr-segment')."
    (b* (((path-expr-segment x) x))
      (rule-node
       "path-expr-segment"
       (list (list (path-ident-segment-derivation x.ident))
             (list (option-node
                    (or (and x.generic-args t) (and x.type-path-fn t))
                    (list (list (string-leaf "::"))
                          (list (group-node
                                 (single
                                  (generic-args-option-case
                                   x.generic-args
                                   :some (generic-args-derivation
                                          x.generic-args.val)
                                   :none (type-path-fn-option-derivation
                                          x.type-path-fn)))))))))))
    :measure (two-nats-measure (path-expr-segment-count x) 0))

  (define path-expr-segment-list-derivations ((x path-expr-segment-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of segments of a path in an expression."
    (if (endp x)
        nil
      (cons (path-expr-segment-derivation (car x))
            (path-expr-segment-list-derivations (cdr x))))
    :measure (two-nats-measure (path-expr-segment-list-count x) 0))

  (define path-expression-derivation ((x path-expressionp))
    :returns (tree abnf::treep)
    :short "Derivation of a path expression, from @('path-expression')."
    (rule-node
     "path-expression"
     (single
      (path-expression-case
       x
       :path-in-expression (path-in-expression-derivation x.path)
       :qualified-path-in-expression
       (rule-node "qualified-path-in-expression"
                  (list (list (qualified-path-type-derivation
                               x.qualified-path-type))
                        (sep-groups "::" (path-expr-segment-list-derivations
                                          x.segments)))))))
    :measure (two-nats-measure (path-expression-count x) 0))

  (define qualified-path-type-derivation ((x qualified-path-typep))
    :returns (tree abnf::treep)
    :short "Derivation of a qualified path type,
            from @('qualified-path-type')."
    (b* (((qualified-path-type x) x))
      (rule-node "qualified-path-type"
                 (list (list (string-leaf "<"))
                       (list (type-derivation x.type t))
                       (list (option-node
                              (and x.trait t)
                              (list (list (string-leaf "as"))
                                    (list (type-path-option-derivation
                                           x.trait)))))
                       (list (string-leaf ">")))))
    :measure (two-nats-measure (qualified-path-type-count x) 0))

  (define type-path-derivation ((x type-pathp))
    :returns (tree abnf::treep)
    :short "Derivation of a type path, from @('type-path')."
    (b* (((type-path x) x)
         (segments (type-path-segment-list-derivations x.segments)))
      (rule-node "type-path"
                 (list (list (optional-sep x.leading-colons "::"))
                       (list (first-tree segments))
                       (sep-groups "::" (rest-trees segments)))))
    :measure (two-nats-measure (type-path-count x) 0))

  (define type-path-option-derivation ((x type-path-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of an optional type path, if there is one."
    (type-path-option-case x
                           :some (type-path-derivation x.val)
                           :none (no-tree))
    :measure (two-nats-measure (type-path-option-count x) 0))

  (define type-path-segment-derivation ((x type-path-segmentp))
    :returns (tree abnf::treep)
    :short "Derivation of a segment of a type path,
            from @('type-path-segment')."
    (b* (((type-path-segment x) x))
      (rule-node
       "type-path-segment"
       (list (list (path-ident-segment-derivation x.ident))
             (list (option-node
                    (or (and x.generic-args t) (and x.type-path-fn t))
                    (list (list (optional-sep x.colons "::"))
                          (list (group-node
                                 (single
                                  (generic-args-option-case
                                   x.generic-args
                                   :some (generic-args-derivation
                                          x.generic-args.val)
                                   :none (type-path-fn-option-derivation
                                          x.type-path-fn)))))))))))
    :measure (two-nats-measure (type-path-segment-count x) 0))

  (define type-path-segment-list-derivations ((x type-path-segment-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of segments of a type path."
    (if (endp x)
        nil
      (cons (type-path-segment-derivation (car x))
            (type-path-segment-list-derivations (cdr x))))
    :measure (two-nats-measure (type-path-segment-list-count x) 0))

  (define type-path-fn-derivation ((x type-path-fnp))
    :returns (tree abnf::treep)
    :short "Derivation of the function arguments of a segment of a path,
            from @('type-path-fn')."
    (b* (((type-path-fn x) x)
         (inputs (type-list-derivations x.inputs)))
      (rule-node
       "type-path-fn"
       (list (list (string-leaf "("))
             (list (option-node
                    (consp x.inputs)
                    (single (rule-node "type-path-fn-inputs"
                                       (sep-list-branches inputs
                                                          x.final-comma
                                                          ",")))))
             (list (string-leaf ")"))
             (list (option-node
                    (and x.output t)
                    (list (list (string-leaf "->"))
                          (list (type-option-derivation-no-bounds
                                 x.output))))))))
    :measure (two-nats-measure (type-path-fn-count x) 0))

  (define type-path-fn-option-derivation ((x type-path-fn-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of optional function arguments, if there are some."
    (type-path-fn-option-case x
                              :some (type-path-fn-derivation x.val)
                              :none (no-tree))
    :measure (two-nats-measure (type-path-fn-option-count x) 0))

  (define macro-invocation-derivation ((x macro-invocationp)
                                       (expression-style booleanp))
    :returns (tree abnf::treep)
    :short "Derivation of a macro invocation,
            from @('macro-invocation') if @('expression-style') holds,
            and from @('type-macro-invocation') otherwise."
    :long
    (xdoc::topstring
     (xdoc::p
      "In an expression or a pattern,
       the path is derived from @('path-in-expression');
       in a type, from @('type-path')."))
    (b* (((macro-invocation x) x))
      (rule-node (if expression-style
                     "macro-invocation"
                   "type-macro-invocation")
                 (list (list (if expression-style
                                 (type-path-expression-derivation x.path)
                               (type-path-derivation x.path)))
                       (list (string-leaf "!"))
                       (list (delim-token-tree-derivation x.tree)))))
    :measure (two-nats-measure (macro-invocation-count x) 0))

  (define type-path-expression-derivation ((x type-pathp))
    :returns (tree abnf::treep)
    :short "Derivation of a type path that has the form of a path
            in an expression (see @(tsee type-path-expression-style-p)),
            from @('path-in-expression')."
    (b* (((type-path x) x)
         (segments (type-path-segment-list-expression-derivations
                    x.segments)))
      (rule-node "path-in-expression"
                 (list (list (optional-sep x.leading-colons "::"))
                       (list (first-tree segments))
                       (sep-groups "::" (rest-trees segments)))))
    :measure (two-nats-measure (type-path-count x) 0))

  (define type-path-segment-expression-derivation ((x type-path-segmentp))
    :returns (tree abnf::treep)
    :short "Derivation of a segment of a type path
            that has the form of a segment of a path in an expression,
            from @('path-expr-segment')."
    (b* (((type-path-segment x) x))
      (rule-node
       "path-expr-segment"
       (list (list (path-ident-segment-derivation x.ident))
             (list (option-node
                    (or (and x.generic-args t) (and x.type-path-fn t))
                    (list (list (string-leaf "::"))
                          (list (group-node
                                 (single
                                  (generic-args-option-case
                                   x.generic-args
                                   :some (generic-args-derivation
                                          x.generic-args.val)
                                   :none (type-path-fn-option-derivation
                                          x.type-path-fn)))))))))))
    :measure (two-nats-measure (type-path-segment-count x) 0))

  (define type-path-segment-list-expression-derivations
    ((x type-path-segment-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of segments of a type path
            that have the form of segments of a path in an expression."
    (if (endp x)
        nil
      (cons (type-path-segment-expression-derivation (car x))
            (type-path-segment-list-expression-derivations (cdr x))))
    :measure (two-nats-measure (type-path-segment-list-count x) 0))

  (define generic-args-derivation ((x generic-argsp))
    :returns (tree abnf::treep)
    :short "Derivation of generic arguments, from @('generic-args')."
    (b* (((generic-args x) x))
      (rule-node "generic-args"
                 (angle-list-branches (generic-arg-list-derivations x.args)
                                      x.final-comma)))
    :measure (two-nats-measure (generic-args-count x) 0))

  (define generic-arg-derivation ((x generic-argp))
    :returns (tree abnf::treep)
    :short "Derivation of a generic argument, from @('generic-arg')."
    (rule-node
     "generic-arg"
     (single
      (generic-arg-case
       x
       :lifetime (lifetime-derivation x.lifetime)
       :type (type-derivation x.type t)
       :generic-args-const (generic-args-const-derivation x.expression)
       :generic-args-binding
       (rule-node "generic-args-binding"
                  (list (list (type-path-segment-derivation x.segment))
                        (list (string-leaf "="))
                        (list (type-derivation x.type t))))
       :generic-args-bounds
       (rule-node "generic-args-bounds"
                  (list (list (type-path-segment-derivation x.segment))
                        (list (string-leaf ":"))
                        (list (optional-bounds
                               (type-param-bound-list-derivations
                                (type-param-bounds->bounds x.bounds))
                               (type-param-bounds->final-plus
                                x.bounds))))))))
    :measure (two-nats-measure (generic-arg-count x) 0))

  (define generic-arg-list-derivations ((x generic-arg-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of generic arguments."
    (if (endp x)
        nil
      (cons (generic-arg-derivation (car x))
            (generic-arg-list-derivations (cdr x))))
    :measure (two-nats-measure (generic-arg-list-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Attributes.

  (define attribute-derivation ((x attributep))
    :returns (tree abnf::treep)
    :short "Derivation of an attribute,
            from @('inner-attribute') or @('outer-attribute')."
    (attribute-case
     x
     :inner-attribute (rule-node "inner-attribute"
                                 (list (list (string-leaf "#"))
                                       (list (string-leaf "!"))
                                       (list (string-leaf "["))
                                       (list (attr-derivation x.attr))
                                       (list (string-leaf "]"))))
     :outer-attribute (rule-node "outer-attribute"
                                 (list (list (string-leaf "#"))
                                       (list (string-leaf "["))
                                       (list (attr-derivation x.attr))
                                       (list (string-leaf "]"))))
     :doc-comment (rule-node (doc-style-case x.style
                                             :inner "inner-attribute"
                                             :outer "outer-attribute")
                             (single (token-lexical-tree
                                      (token-doc-comment x.style
                                                         x.block
                                                         x.content)))))
    :measure (two-nats-measure (attribute-count x) 0))

  (define attribute-list-derivations ((x attribute-listp))
    :returns (trees abnf::tree-listp)
    :short "Derivations of attributes."
    (if (endp x)
        nil
      (cons (attribute-derivation (car x))
            (attribute-list-derivations (cdr x))))
    :measure (two-nats-measure (attribute-list-count x) 0))

  (define attr-derivation ((x attrp))
    :returns (tree abnf::treep)
    :short "Derivation of the contents of an attribute, from @('attr')."
    (b* (((attr x) x)
         (path (simple-path-derivation x.path))
         (input (option-node (and x.input t)
                             (single (attr-input-option-derivation
                                      x.input)))))
      (if x.unsafe
          (rule-node "attr"
                     (list (list (string-leaf "unsafe"))
                           (list (string-leaf "("))
                           (list path)
                           (list input)
                           (list (string-leaf ")"))))
        (rule-node "attr"
                   (list (list path)
                         (list input)))))
    :measure (two-nats-measure (attr-count x) 0))

  (define attr-input-derivation ((x attr-inputp))
    :returns (tree abnf::treep)
    :short "Derivation of the input of an attribute, from @('attr-input')."
    (attr-input-case
     x
     :delim-token-tree (rule-node "attr-input"
                                  (single (delim-token-tree-derivation
                                           x.tree)))
     :expression (rule-node "attr-input"
                            (list (list (string-leaf "="))
                                  (list (expression-derivation
                                         x.expression)))))
    :measure (two-nats-measure (attr-input-count x) 0))

  (define attr-input-option-derivation ((x attr-input-optionp))
    :returns (tree abnf::treep)
    :short "Derivation of the optional input of an attribute,
            if there is one."
    (attr-input-option-case x
                            :some (attr-input-derivation x.val)
                            :none (no-tree))
    :measure (two-nats-measure (attr-input-option-count x) 0))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual abstract-syntax-derivation-functions))

(set-case-split-limitations '(500 100))

(define crate-derivation ((x cratep))
  :returns (tree abnf::treep)
  :short "Derivation of a crate, from @('crate')."
  (b* (((crate x) x))
    (rule-node "crate"
               (list (attributes-trees (attribute-list-derivations x.attrs))
                     (item-list-derivations x.items :item)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define derivation-matches-p ((tree abnf::treep) (rule stringp))
  :returns (yes/no booleanp)
  :short "Check if a derivation matches a rule of the grammar of Rust."
  (abnf::tree-match-element-p tree
                              (abnf::element-rulename (abnf::rulename rule))
                              *grammar*))
