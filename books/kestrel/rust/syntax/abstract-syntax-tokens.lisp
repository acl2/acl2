; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "abstract-syntax-trees")

(include-book "std/strings/cat" :dir :system)
(include-book "std/strings/strprefixp" :dir :system)

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ abstract-syntax-tokens
  :parents (syntax-for-tools)
  :short "The tokens of the abstract syntax of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define the function from an abstract syntax tree to its token trees
     (see @(see abstract-syntax-trees) and @(see token-trees)).
     It has one clause for each constructor,
     which lists the right-hand side of the rule that the constructor
     stands for, in order:
     the tokens that the rule writes, and the tokens of the parts.
     Where a constructor has the parts that a rule that chooses
     writes before its alternatives
     (outer attributes, a visibility, a label),
     their tokens come first.
     Delimited groups are token trees with their delimiters,
     as the token-tree builder makes them.")
   (xdoc::p
    "Together with the predicates of grammaticality,
     this function is the specification of parsing.
     A parser is sound when the token trees of the abstract syntax tree
     that it returns,
     glued as the lexer would glue them
     (see @(tsee token-tree-list-glues-p)),
     are the token trees that it was given,
     modulo spans;
     it is complete when, given the token trees of a grammatical tree,
     it returns that tree, modulo node information.")
   (xdoc::p
    "The tokens that this function makes have the span @(tsee irr-span):
     the abstract syntax records the span of each node,
     not of each token,
     and token trees are compared after their spans are erased.
     The token trees that a node holds
     (the argument of a macro invocation, for example)
     are given back as they are.")
   (xdoc::p
    "The weak keywords @('macro_rules'), @('raw'), @('safe'), and @('union')
     are identifier tokens, as the lexer makes them;
     the other keywords that the rules write are keyword tokens."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The notation of the clauses.

(define token-trees-of-token ((token tokenp))
  :returns (trees token-tree-listp)
  :short "The token trees of one token, which is a leaf."
  (list (token-tree-leaf (make-token+span :token token :span (irr-span)))))

(define kw ((name stringp))
  :returns (trees token-tree-listp)
  :short "The token trees of a keyword."
  (token-trees-of-token (token-keyword name)))

(define weak-kw ((name stringp))
  :returns (trees token-tree-listp)
  :short "The token trees of a weak keyword, which is an identifier token."
  (token-trees-of-token (token-ident name nil name)))

(define punct ((value stringp))
  :returns (trees token-tree-listp)
  :short "The token trees of a punctuation token."
  (token-trees-of-token (token-punct value)))

(define delimited ((delim delimp) (trees token-tree-listp))
  :returns (trees1 token-tree-listp)
  :short "The token trees of a delimited group."
  (list (make-token-tree-delimited :delim delim
                                   :open-span (irr-span)
                                   :trees trees
                                   :close-span (irr-span))))

(define parens ((trees token-tree-listp))
  :returns (trees1 token-tree-listp)
  :short "The token trees of trees in parentheses."
  (delimited (delim-paren) trees))

(define brackets ((trees token-tree-listp))
  :returns (trees1 token-tree-listp)
  :short "The token trees of trees in square brackets."
  (delimited (delim-bracket) trees))

(define braces ((trees token-tree-listp))
  :returns (trees1 token-tree-listp)
  :short "The token trees of trees in curly braces."
  (delimited (delim-brace) trees))

(define final-comma ((flag booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees of an optional comma after the last element."
  (if flag (punct ",") nil))

(define comma-if ((flag booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees of a comma that is written when a condition holds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is used for a comma between two parts of a rule
     that is there when the first part has elements,
     as before the @('..') of a struct pattern.
     The condition is the argument of a function, not the test of an @('if')
     in the body of a function on the abstract syntax,
     where it would rule the recursive calls."))
  (if flag (punct ",") nil))

(define comma-between ((before token-tree-listp) (after token-tree-listp))
  :returns (trees token-tree-listp)
  :short "The token trees of a comma between two parts of a rule,
          which is written when both parts have tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the comma between the self parameter
     and the other parameters of a function.
     As for @(tsee comma-if), the condition is in this function
     so that it does not rule the recursive calls
     of the functions on the abstract syntax."))
  (if (and (consp before) (consp after)) (punct ",") nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes outside the clique.

(define identifier-token-trees ((x identifierp))
  :returns (trees token-tree-listp)
  :short "Token trees of an identifier."
  (b* (((identifier x) x))
    (token-trees-of-token (token-ident x.name x.raw x.spelling))))

(define identifier-or-underscore-token-trees ((x identifier-or-underscorep))
  :returns (trees token-tree-listp)
  :short "Token trees of an identifier or an underscore."
  (identifier-or-underscore-case
   x
   :identifier (identifier-token-trees x.identifier)
   :underscore (punct "_")))

(define identifier-or-underscore-option-token-trees
  ((x identifier-or-underscore-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of an optional identifier or underscore."
  (identifier-or-underscore-option-case
   x
   :some (identifier-or-underscore-token-trees x.val)
   :none nil))

(define lifetime-token-trees ((x lifetimep))
  :returns (trees token-tree-listp)
  :short "Token trees of a lifetime or a label."
  (b* (((lifetime x) x))
    (token-trees-of-token (token-lifetime x.name x.raw))))

(define lifetime-option-token-trees ((x lifetime-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of an optional lifetime."
  (lifetime-option-case x
                        :some (lifetime-token-trees x.val)
                        :none nil))

(define lifetime-list-token-trees ((x lifetime-listp))
  :returns (trees token-tree-listp)
  :short "Token trees of lifetimes separated by @('+')."
  (cond ((endp x) nil)
        ((endp (cdr x)) (lifetime-token-trees (car x)))
        (t (append (lifetime-token-trees (car x))
                   (punct "+")
                   (lifetime-list-token-trees (cdr x))))))

(define loop-label-token-trees ((x lifetime-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of the optional @('LoopLabel') of a loop."
  (lifetime-option-case x
                        :some (append (lifetime-token-trees x.val)
                                      (punct ":"))
                        :none nil))

(define tuple-index-token-trees ((x tuple-indexp))
  :returns (trees token-tree-listp)
  :short "Token trees of a tuple index."
  (token-trees-of-token (token-lit (tuple-index->literal x))))

(define literal-token-trees ((x literalp))
  :returns (trees token-tree-listp)
  :short "Token trees of a literal, or of @('true') or @('false')."
  (literal-case x
                :lit (token-trees-of-token (token-lit x.lit))
                :bool (kw (if x.value "true" "false"))))

(define abi-token-trees ((x abip))
  :returns (trees token-tree-listp)
  :short "Token trees of an ABI."
  (token-trees-of-token (token-lit (lit-str (abi->literal x)))))

(define abi-option-token-trees ((x abi-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of an optional ABI."
  (abi-option-case x
                   :some (abi-token-trees x.val)
                   :none nil))

(define item-safety-option-token-trees ((x item-safety-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of an optional item safety qualifier."
  (item-safety-option-case
   x
   :some (item-safety-case x.val
                           :safe (weak-kw "safe")
                           :unsafe (kw "unsafe"))
   :none nil))

(define path-ident-segment-token-trees ((x path-ident-segmentp))
  :returns (trees token-tree-listp)
  :short "Token trees of a path identifier segment."
  (path-ident-segment-case x
                           :identifier (identifier-token-trees x.identifier)
                           :super (kw "super")
                           :self-lower (kw "self")
                           :self-upper (kw "Self")
                           :crate (kw "crate")
                           :dollar-crate (append (punct "$") (kw "crate"))))

(define path-ident-segment-list-token-trees ((x path-ident-segment-listp))
  :returns (trees token-tree-listp)
  :short "Token trees of path identifier segments separated by @('::')."
  (cond ((endp x) nil)
        ((endp (cdr x)) (path-ident-segment-token-trees (car x)))
        (t (append (path-ident-segment-token-trees (car x))
                   (punct "::")
                   (path-ident-segment-list-token-trees (cdr x))))))

(define simple-path-token-trees ((x simple-pathp))
  :returns (trees token-tree-listp)
  :short "Token trees of a simple path."
  (b* (((simple-path x) x))
    (append (if x.leading-colons (punct "::") nil)
            (path-ident-segment-list-token-trees x.segments))))

(define simple-path-option-token-trees ((x simple-path-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of an optional simple path."
  (simple-path-option-case x
                           :some (simple-path-token-trees x.val)
                           :none nil))

(define visibility-token-trees ((x visibilityp))
  :returns (trees token-tree-listp)
  :short "Token trees of a visibility."
  (visibility-case x
                   :pub (kw "pub")
                   :pub-crate (append (kw "pub") (parens (kw "crate")))
                   :pub-self (append (kw "pub") (parens (kw "self")))
                   :pub-super (append (kw "pub") (parens (kw "super")))
                   :pub-in (append (kw "pub")
                                   (parens (append (kw "in")
                                                   (simple-path-token-trees
                                                    x.path))))))

(define visibility-option-token-trees ((x visibility-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of an optional visibility."
  (visibility-option-case x
                          :some (visibility-token-trees x.val)
                          :none nil))

(define macro-tree-semicolon-p ((tree token-treep))
  :returns (yes/no booleanp)
  :short "Whether a semicolon follows the token tree
          of a macro invocation item or of a @('macro_rules!') definition."
  :long
  (xdoc::topstring
   (xdoc::p
    "It does after parentheses and brackets, and not after braces
     (@('MacroInvocationSemi') and @('MacroRulesDef'))."))
  (token-tree-case tree
                   :leaf nil
                   :delimited (delim-case tree.delim
                                          :paren t
                                          :bracket t
                                          :brace nil)))

(defines use-trees-token-trees
  :short "Token trees of use trees."

  (define use-tree-token-trees ((x use-treep))
    :returns (trees token-tree-listp)
    :short "Token trees of a use tree."
    (use-tree-case
     x
     :glob (append (simple-path-option-token-trees x.prefix)
                   (if x.colons (punct "::") nil)
                   (punct "*"))
     :nested (append (simple-path-option-token-trees x.prefix)
                     (if x.colons (punct "::") nil)
                     (braces (append (use-tree-list-token-trees x.trees)
                                     (final-comma x.final-comma))))
     :simple (append (simple-path-token-trees x.path)
                     (identifier-or-underscore-option-case
                      x.rename
                      :some (append (kw "as")
                                    (identifier-or-underscore-token-trees
                                     x.rename.val))
                      :none nil)))
    :measure (use-tree-count x))

  (define use-tree-list-token-trees ((x use-tree-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of use trees separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (use-tree-token-trees (car x)))
          (t (append (use-tree-token-trees (car x))
                     (punct ",")
                     (use-tree-list-token-trees (cdr x)))))
    :measure (use-tree-list-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual use-trees-token-trees))

(define lifetime-bounds-token-trees ((x lifetime-boundsp))
  :returns (trees token-tree-listp)
  :short "Token trees of lifetime bounds."
  (b* (((lifetime-bounds x) x))
    (append (lifetime-list-token-trees x.lifetimes)
            (if x.final-plus (punct "+") nil))))

(define lifetime-bounds-option-token-trees ((x lifetime-bounds-optionp))
  :returns (trees token-tree-listp)
  :short "Token trees of optional lifetime bounds."
  (lifetime-bounds-option-case x
                               :some (lifetime-bounds-token-trees x.val)
                               :none nil))

(define use-bound-generic-arg-token-trees ((x use-bound-generic-argp))
  :returns (trees token-tree-listp)
  :short "Token trees of an argument of a use bound."
  (use-bound-generic-arg-case x
                              :lifetime (lifetime-token-trees x.lifetime)
                              :identifier (identifier-token-trees x.identifier)
                              :self-upper (kw "Self")))

(define use-bound-generic-arg-list-token-trees
  ((x use-bound-generic-arg-listp))
  :returns (trees token-tree-listp)
  :short "Token trees of arguments of a use bound separated by commas."
  (cond ((endp x) nil)
        ((endp (cdr x)) (use-bound-generic-arg-token-trees (car x)))
        (t (append (use-bound-generic-arg-token-trees (car x))
                   (punct ",")
                   (use-bound-generic-arg-list-token-trees (cdr x))))))

(define function-qualifiers-token-trees ((x function-qualifiersp))
  :returns (trees token-tree-listp)
  :short "Token trees of function qualifiers."
  (b* (((function-qualifiers x) x))
    (append (if x.const (kw "const") nil)
            (if x.async (kw "async") nil)
            (item-safety-option-token-trees x.safety)
            (if x.extern
                (append (kw "extern") (abi-option-token-trees x.abi))
              nil))))

(define function-type-qualifiers-token-trees ((x function-type-qualifiersp))
  :returns (trees token-tree-listp)
  :short "Token trees of the qualifiers of a function pointer type."
  (b* (((function-type-qualifiers x) x))
    (append (item-safety-option-token-trees x.safety)
            (if x.extern
                (append (kw "extern") (abi-option-token-trees x.abi))
              nil))))

(define arithmetic-or-logical-operator-token-trees
  ((x arithmetic-or-logical-operatorp))
  :returns (trees token-tree-listp)
  :short "Token trees of an arithmetic or logical operator."
  (punct (arithmetic-or-logical-operator-case x
                                              :add "+"
                                              :sub "-"
                                              :mul "*"
                                              :div "/"
                                              :rem "%"
                                              :bit-and "&"
                                              :bit-or "|"
                                              :bit-xor "^"
                                              :shl "<<"
                                              :shr ">>")))

(define compound-assignment-operator-token-trees
  ((x arithmetic-or-logical-operatorp))
  :returns (trees token-tree-listp)
  :short "Token trees of the operator of a compound assignment."
  (punct (arithmetic-or-logical-operator-case x
                                              :add "+="
                                              :sub "-="
                                              :mul "*="
                                              :div "/="
                                              :rem "%="
                                              :bit-and "&="
                                              :bit-or "|="
                                              :bit-xor "^="
                                              :shl "<<="
                                              :shr ">>=")))

(define comparison-operator-token-trees ((x comparison-operatorp))
  :returns (trees token-tree-listp)
  :short "Token trees of a comparison operator."
  (punct (comparison-operator-case x
                                   :eq "=="
                                   :ne "!="
                                   :gt ">"
                                   :lt "<"
                                   :ge ">="
                                   :le "<=")))

(define lazy-boolean-operator-token-trees ((x lazy-boolean-operatorp))
  :returns (trees token-tree-listp)
  :short "Token trees of a lazy boolean operator."
  (punct (lazy-boolean-operator-case x
                                     :or "||"
                                     :and "&&")))

(define negation-operator-token-trees ((x negation-operatorp))
  :returns (trees token-tree-listp)
  :short "Token trees of a negation operator."
  (punct (negation-operator-case x
                                 :neg "-"
                                 :not "!")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines abstract-syntax-token-trees
  :short "Token trees of the fixtypes of the clique."

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Expressions.

  (define expression-token-trees ((x expressionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an expression."
    (expression-case
     x
     :literal-expression
     (append (attribute-list-token-trees x.attrs)
             (literal-token-trees x.literal))
     :path-expression
     (append (attribute-list-token-trees x.attrs)
             (path-expression-token-trees x.path))
     :borrow-expression
     (append (attribute-list-token-trees x.attrs)
             (punct (if x.and-and "&&" "&"))
             (if x.raw
                 (append (weak-kw "raw") (kw (if x.mut "mut" "const")))
               (if x.mut (kw "mut") nil))
             (expression-token-trees x.expression))
     :dereference-expression
     (append (attribute-list-token-trees x.attrs)
             (punct "*")
             (expression-token-trees x.expression))
     :error-propagation-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.expression)
             (punct "?"))
     :negation-expression
     (append (attribute-list-token-trees x.attrs)
             (negation-operator-token-trees x.operator)
             (expression-token-trees x.expression))
     :arithmetic-or-logical-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.left)
             (arithmetic-or-logical-operator-token-trees x.operator)
             (expression-token-trees x.right))
     :comparison-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.left)
             (comparison-operator-token-trees x.operator)
             (expression-token-trees x.right))
     :lazy-boolean-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.left)
             (lazy-boolean-operator-token-trees x.operator)
             (expression-token-trees x.right))
     :type-cast-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.expression)
             (kw "as")
             (type-token-trees x.type))
     :assignment-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.left)
             (punct "=")
             (expression-token-trees x.right))
     :compound-assignment-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.left)
             (compound-assignment-operator-token-trees x.operator)
             (expression-token-trees x.right))
     :grouped-expression
     (append (attribute-list-token-trees x.attrs)
             (parens (expression-token-trees x.expression)))
     :array-expression
     (append (attribute-list-token-trees x.attrs)
             (brackets (array-elements-option-token-trees x.elements)))
     :await-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.expression)
             (punct ".")
             (kw "await"))
     :index-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.expression)
             (brackets (expression-token-trees x.index)))
     :tuple-expression
     (append (attribute-list-token-trees x.attrs)
             (parens (append (expression-list-token-trees x.elements)
                             (final-comma x.final-comma))))
     :tuple-indexing-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.expression)
             (punct ".")
             (tuple-index-token-trees x.index))
     :struct-expr-struct
     (append (attribute-list-token-trees x.attrs)
             (path-in-expression-token-trees x.path)
             (braces
              (append (struct-expr-field-list-token-trees x.fields)
                      (cond (x.base
                             (append (comma-if (consp x.fields))
                                     (punct "..")
                                     (expression-option-token-trees x.base)))
                            (x.et-cetera
                             (append (comma-if (consp x.fields))
                                     (punct "..")))
                            (t (final-comma x.final-comma))))))
     :call-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.function)
             (parens (append (expression-list-token-trees x.arguments)
                             (final-comma x.final-comma))))
     :method-call-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.receiver)
             (punct ".")
             (path-expr-segment-token-trees x.segment)
             (parens (append (expression-list-token-trees x.arguments)
                             (final-comma x.final-comma))))
     :field-expression
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.expression)
             (punct ".")
             (path-ident-segment-token-trees x.name))
     :closure-expression
     (append (attribute-list-token-trees x.attrs)
             (if x.async (kw "async") nil)
             (if x.move (kw "move") nil)
             (if x.or-or
                 (punct "||")
               (append (punct "|")
                       (closure-param-list-token-trees x.parameters)
                       (final-comma x.final-comma)
                       (punct "|")))
             (if x.return-type
                 (append (punct "->") (type-option-token-trees x.return-type))
               nil)
             (expression-token-trees x.body))
     :async-block-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "async")
             (if x.move (kw "move") nil)
             (block-expression-token-trees x.block))
     :continue-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "continue")
             (lifetime-option-token-trees x.label))
     :break-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "break")
             (lifetime-option-token-trees x.label)
             (expression-option-token-trees x.expression))
     :range-expr
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.lower)
             (punct "..")
             (expression-token-trees x.upper))
     :range-from-expr
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.lower)
             (punct ".."))
     :range-to-expr
     (append (attribute-list-token-trees x.attrs)
             (punct "..")
             (expression-token-trees x.upper))
     :range-full-expr
     (append (attribute-list-token-trees x.attrs)
             (punct ".."))
     :range-inclusive-expr
     (append (attribute-list-token-trees x.attrs)
             (expression-token-trees x.lower)
             (punct "..=")
             (expression-token-trees x.upper))
     :range-to-inclusive-expr
     (append (attribute-list-token-trees x.attrs)
             (punct "..=")
             (expression-token-trees x.upper))
     :return-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "return")
             (expression-option-token-trees x.expression))
     :underscore-expression
     (append (attribute-list-token-trees x.attrs)
             (punct "_"))
     :macro-invocation
     (append (attribute-list-token-trees x.attrs)
             (macro-invocation-token-trees x.invocation))
     :block-expression
     (append (attribute-list-token-trees x.attrs)
             (block-expression-token-trees x.block))
     :const-block-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "const")
             (block-expression-token-trees x.block))
     :unsafe-block-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "unsafe")
             (block-expression-token-trees x.block))
     :infinite-loop-expression
     (append (attribute-list-token-trees x.attrs)
             (loop-label-token-trees x.label)
             (kw "loop")
             (block-expression-token-trees x.block))
     :predicate-loop-expression
     (append (attribute-list-token-trees x.attrs)
             (loop-label-token-trees x.label)
             (kw "while")
             (expression-token-trees x.condition)
             (block-expression-token-trees x.block))
     :predicate-pattern-loop-expression
     (append (attribute-list-token-trees x.attrs)
             (loop-label-token-trees x.label)
             (kw "while")
             (attribute-list-token-trees x.let-attrs)
             (kw "let")
             (pattern-token-trees x.pattern)
             (punct "=")
             (expression-token-trees x.scrutinee)
             (block-expression-token-trees x.block))
     :iterator-loop-expression
     (append (attribute-list-token-trees x.attrs)
             (loop-label-token-trees x.label)
             (kw "for")
             (pattern-token-trees x.pattern)
             (kw "in")
             (expression-token-trees x.iterator)
             (block-expression-token-trees x.block))
     :label-block-expression
     (append (attribute-list-token-trees x.attrs)
             (lifetime-token-trees x.label)
             (punct ":")
             (block-expression-token-trees x.block))
     :if-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "if")
             (expression-token-trees x.condition)
             (block-expression-token-trees x.block)
             (if x.else
                 (append (kw "else") (expression-option-token-trees x.else))
               nil))
     :if-let-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "if")
             (attribute-list-token-trees x.let-attrs)
             (kw "let")
             (pattern-token-trees x.pattern)
             (punct "=")
             (expression-token-trees x.scrutinee)
             (block-expression-token-trees x.block)
             (if x.else
                 (append (kw "else") (expression-option-token-trees x.else))
               nil))
     :match-expression
     (append (attribute-list-token-trees x.attrs)
             (kw "match")
             (expression-token-trees x.scrutinee)
             (braces (append (attribute-list-token-trees x.inner-attrs)
                             (match-arm-list-token-trees x.arms)))))
    :measure (expression-count x))

  (define expression-list-token-trees ((x expression-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of expressions separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (expression-token-trees (car x)))
          (t (append (expression-token-trees (car x))
                     (punct ",")
                     (expression-list-token-trees (cdr x)))))
    :measure (expression-list-count x))

  (define expression-option-token-trees ((x expression-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an optional expression."
    (expression-option-case x
                            :some (expression-token-trees x.val)
                            :none nil)
    :measure (expression-option-count x))

  (define array-elements-token-trees ((x array-elementsp))
    :returns (trees token-tree-listp)
    :short "Token trees of the elements of an array expression."
    (array-elements-case
     x
     :list (append (expression-list-token-trees x.elements)
                   (final-comma x.final-comma))
     :repeat (append (expression-token-trees x.repeat-operand)
                     (punct ";")
                     (expression-token-trees x.length-operand)))
    :measure (array-elements-count x))

  (define array-elements-option-token-trees ((x array-elements-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of the optional elements of an array expression."
    (array-elements-option-case x
                                :some (array-elements-token-trees x.val)
                                :none nil)
    :measure (array-elements-option-count x))

  (define struct-expr-field-token-trees ((x struct-expr-fieldp))
    :returns (trees token-tree-listp)
    :short "Token trees of a field of a struct expression."
    (struct-expr-field-case
     x
     :shorthand (append (attribute-list-token-trees x.attrs)
                        (identifier-token-trees x.name))
     :identifier (append (attribute-list-token-trees x.attrs)
                         (identifier-token-trees x.name)
                         (punct ":")
                         (expression-token-trees x.expression))
     :tuple-index (append (attribute-list-token-trees x.attrs)
                          (tuple-index-token-trees x.index)
                          (punct ":")
                          (expression-token-trees x.expression)))
    :measure (struct-expr-field-count x))

  (define struct-expr-field-list-token-trees ((x struct-expr-field-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of fields of a struct expression
            separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (struct-expr-field-token-trees (car x)))
          (t (append (struct-expr-field-token-trees (car x))
                     (punct ",")
                     (struct-expr-field-list-token-trees (cdr x)))))
    :measure (struct-expr-field-list-count x))

  (define closure-param-token-trees ((x closure-paramp))
    :returns (trees token-tree-listp)
    :short "Token trees of a parameter of a closure."
    (b* (((closure-param x) x))
      (append (attribute-list-token-trees x.attrs)
              (pattern-no-top-alt-token-trees x.pattern)
              (if x.type
                  (append (punct ":") (type-option-token-trees x.type))
                nil)))
    :measure (closure-param-count x))

  (define closure-param-list-token-trees ((x closure-param-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of parameters of a closure separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (closure-param-token-trees (car x)))
          (t (append (closure-param-token-trees (car x))
                     (punct ",")
                     (closure-param-list-token-trees (cdr x)))))
    :measure (closure-param-list-count x))

  (define match-arm-token-trees ((x match-armp))
    :returns (trees token-tree-listp)
    :short "Token trees of a match arm,
            with its expression and its comma."
    (b* (((match-arm x) x))
      (append (attribute-list-token-trees x.attrs)
              (pattern-token-trees x.pattern)
              (if x.guard
                  (append (kw "if") (expression-option-token-trees x.guard))
                nil)
              (punct "=>")
              (expression-token-trees x.body)
              (if x.comma (punct ",") nil)))
    :measure (match-arm-count x))

  (define match-arm-list-token-trees ((x match-arm-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of match arms."
    (if (endp x)
        nil
      (append (match-arm-token-trees (car x))
              (match-arm-list-token-trees (cdr x))))
    :measure (match-arm-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Blocks and statements.

  (define block-expression-token-trees ((x block-expressionp))
    :returns (trees token-tree-listp)
    :short "Token trees of a block expression."
    (b* (((block-expression x) x))
      (braces (append (attribute-list-token-trees x.inner-attrs)
                      (statement-list-token-trees x.statements)
                      (expression-option-token-trees x.final-operand))))
    :measure (block-expression-count x))

  (define block-expression-option-token-trees ((x block-expression-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an optional block expression."
    (block-expression-option-case x
                                  :some (block-expression-token-trees x.val)
                                  :none nil)
    :measure (block-expression-option-count x))

  (define statement-token-trees ((x statementp))
    :returns (trees token-tree-listp)
    :short "Token trees of a statement."
    (statement-case
     x
     :empty (punct ";")
     :item (item-token-trees x.item)
     :let-statement
     (append (attribute-list-token-trees x.attrs)
             (kw "let")
             (pattern-no-top-alt-token-trees x.pattern)
             (if x.type
                 (append (punct ":") (type-option-token-trees x.type))
               nil)
             (if x.expression
                 (append (punct "=")
                         (expression-option-token-trees x.expression)
                         (if x.else
                             (append (kw "else")
                                     (block-expression-option-token-trees
                                      x.else))
                           nil))
               nil)
             (punct ";"))
     :expression-statement
     (append (expression-token-trees x.expression)
             (if x.semicolon (punct ";") nil)))
    :measure (statement-count x))

  (define statement-list-token-trees ((x statement-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of statements."
    (if (endp x)
        nil
      (append (statement-token-trees (car x))
              (statement-list-token-trees (cdr x))))
    :measure (statement-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Items.

  (define item-token-trees ((x itemp))
    :returns (trees token-tree-listp)
    :short "Token trees of an item."
    (item-case
     x
     :module
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (if x.unsafe (kw "unsafe") nil)
             (kw "mod")
             (identifier-token-trees x.name)
             (if x.semicolon
                 (punct ";")
               (braces (append (attribute-list-token-trees x.inner-attrs)
                               (item-list-token-trees x.items)))))
     :extern-crate
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (kw "extern")
             (kw "crate")
             (path-ident-segment-token-trees x.crate-ref)
             (if x.as-clause
                 (append (kw "as")
                         (identifier-or-underscore-option-token-trees
                          x.as-clause))
               nil)
             (punct ";"))
     :use-declaration
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (kw "use")
             (use-tree-token-trees x.tree)
             (punct ";"))
     :function
     (b* ((self (self-param-option-token-trees x.self-param))
          (params (function-param-list-token-trees x.parameters)))
       (append (attribute-list-token-trees x.attrs)
               (visibility-option-token-trees x.vis)
               (function-qualifiers-token-trees x.qualifiers)
               (kw "fn")
               (identifier-token-trees x.name)
               (generic-params-option-token-trees x.generic-params)
               (parens (append self
                               (comma-between self params)
                               params
                               (final-comma x.final-comma)))
               (if x.return-type
                   (append (punct "->")
                           (type-option-token-trees x.return-type))
                 nil)
               (where-clause-option-token-trees x.where-clause)
               (if x.body
                   (block-expression-option-token-trees x.body)
                 (punct ";"))))
     :type-alias
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (kw "type")
             (identifier-token-trees x.name)
             (generic-params-option-token-trees x.generic-params)
             (if x.bounds
                 (append (punct ":")
                         (type-param-bounds-option-token-trees x.bounds))
               nil)
             (where-clause-option-token-trees x.where-clause)
             (if x.type
                 (append (punct "=")
                         (type-option-token-trees x.type))
               nil)
             (where-clause-option-token-trees x.where-clause-after-type)
             (punct ";"))
     :struct-struct
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (kw "struct")
             (identifier-token-trees x.name)
             (generic-params-option-token-trees x.generic-params)
             (where-clause-option-token-trees x.where-clause)
             (if x.semicolon
                 (punct ";")
               (braces (append (struct-field-list-token-trees x.fields)
                               (final-comma x.final-comma)))))
     :tuple-struct
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (kw "struct")
             (identifier-token-trees x.name)
             (generic-params-option-token-trees x.generic-params)
             (parens (append (tuple-field-list-token-trees x.fields)
                             (final-comma x.final-comma)))
             (where-clause-option-token-trees x.where-clause)
             (punct ";"))
     :enumeration
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (kw "enum")
             (identifier-token-trees x.name)
             (generic-params-option-token-trees x.generic-params)
             (where-clause-option-token-trees x.where-clause)
             (braces (append (enum-item-list-token-trees x.items)
                             (final-comma x.final-comma))))
     :union
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (weak-kw "union")
             (identifier-token-trees x.name)
             (generic-params-option-token-trees x.generic-params)
             (where-clause-option-token-trees x.where-clause)
             (braces (append (struct-field-list-token-trees x.fields)
                             (final-comma x.final-comma))))
     :constant-item
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (kw "const")
             (identifier-or-underscore-token-trees x.name)
             (punct ":")
             (type-token-trees x.type)
             (if x.expression
                 (append (punct "=")
                         (expression-option-token-trees x.expression))
               nil)
             (punct ";"))
     :static-item
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (item-safety-option-token-trees x.safety)
             (kw "static")
             (if x.mut (kw "mut") nil)
             (identifier-token-trees x.name)
             (punct ":")
             (type-token-trees x.type)
             (if x.expression
                 (append (punct "=")
                         (expression-option-token-trees x.expression))
               nil)
             (punct ";"))
     :trait
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (if x.unsafe (kw "unsafe") nil)
             (kw "trait")
             (identifier-token-trees x.name)
             (generic-params-option-token-trees x.generic-params)
             (if x.bounds
                 (append (punct ":")
                         (type-param-bounds-option-token-trees x.bounds))
               nil)
             (where-clause-option-token-trees x.where-clause)
             (braces (append (attribute-list-token-trees x.inner-attrs)
                             (item-list-token-trees x.items))))
     :inherent-impl
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (if x.unsafe (kw "unsafe") nil)
             (kw "impl")
             (generic-params-option-token-trees x.generic-params)
             (if x.negative (punct "!") nil)
             (type-token-trees x.type)
             (where-clause-option-token-trees x.where-clause)
             (braces (append (attribute-list-token-trees x.inner-attrs)
                             (item-list-token-trees x.items))))
     :trait-impl
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (if x.unsafe (kw "unsafe") nil)
             (kw "impl")
             (generic-params-option-token-trees x.generic-params)
             (if x.negative (punct "!") nil)
             (type-path-token-trees x.trait)
             (kw "for")
             (if x.type
                 (type-option-token-trees x.type)
               (punct ".."))
             (where-clause-option-token-trees x.where-clause)
             (braces (append (attribute-list-token-trees x.inner-attrs)
                             (item-list-token-trees x.items))))
     :extern-block
     (append (attribute-list-token-trees x.attrs)
             (visibility-option-token-trees x.vis)
             (if x.unsafe (kw "unsafe") nil)
             (kw "extern")
             (abi-option-token-trees x.abi)
             (braces (append (attribute-list-token-trees x.inner-attrs)
                             (item-list-token-trees x.items))))
     :macro-invocation-semi
     (append (attribute-list-token-trees x.attrs)
             (macro-invocation-token-trees x.invocation)
             (if (macro-tree-semicolon-p
                  (macro-invocation->tree x.invocation))
                 (punct ";")
               nil))
     :macro-rules-definition
     (append (attribute-list-token-trees x.attrs)
             (weak-kw "macro_rules")
             (punct "!")
             (identifier-token-trees x.name)
             (list x.tree)
             (if (macro-tree-semicolon-p x.tree) (punct ";") nil)))
    :measure (item-count x))

  (define item-list-token-trees ((x item-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of items."
    (if (endp x)
        nil
      (append (item-token-trees (car x))
              (item-list-token-trees (cdr x))))
    :measure (item-list-count x))

  (define function-param-token-trees ((x function-paramp))
    :returns (trees token-tree-listp)
    :short "Token trees of a function parameter."
    (function-param-case
     x
     :function-param-pattern (append (attribute-list-token-trees x.attrs)
                                     (pattern-no-top-alt-token-trees x.pattern)
                                     (punct ":")
                                     (if x.type
                                         (type-option-token-trees x.type)
                                       (punct "...")))
     :variadic (append (attribute-list-token-trees x.attrs)
                       (punct "..."))
     :type (append (attribute-list-token-trees x.attrs)
                   (type-token-trees x.type)))
    :measure (function-param-count x))

  (define function-param-list-token-trees ((x function-param-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of function parameters separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (function-param-token-trees (car x)))
          (t (append (function-param-token-trees (car x))
                     (punct ",")
                     (function-param-list-token-trees (cdr x)))))
    :measure (function-param-list-count x))

  (define self-param-token-trees ((x self-paramp))
    :returns (trees token-tree-listp)
    :short "Token trees of a self parameter."
    (self-param-case
     x
     :shorthand-self (append (attribute-list-token-trees x.attrs)
                             (if x.reference
                                 (append (punct "&")
                                         (lifetime-option-token-trees
                                          x.lifetime))
                               nil)
                             (if x.mut (kw "mut") nil)
                             (kw "self"))
     :typed-self (append (attribute-list-token-trees x.attrs)
                         (if x.mut (kw "mut") nil)
                         (kw "self")
                         (punct ":")
                         (type-token-trees x.type)))
    :measure (self-param-count x))

  (define self-param-option-token-trees ((x self-param-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an optional self parameter."
    (self-param-option-case x
                            :some (self-param-token-trees x.val)
                            :none nil)
    :measure (self-param-option-count x))

  (define struct-field-token-trees ((x struct-fieldp))
    :returns (trees token-tree-listp)
    :short "Token trees of a field of a struct."
    (b* (((struct-field x) x))
      (append (attribute-list-token-trees x.attrs)
              (visibility-option-token-trees x.vis)
              (identifier-token-trees x.name)
              (punct ":")
              (type-token-trees x.type)))
    :measure (struct-field-count x))

  (define struct-field-list-token-trees ((x struct-field-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of fields of a struct separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (struct-field-token-trees (car x)))
          (t (append (struct-field-token-trees (car x))
                     (punct ",")
                     (struct-field-list-token-trees (cdr x)))))
    :measure (struct-field-list-count x))

  (define tuple-field-token-trees ((x tuple-fieldp))
    :returns (trees token-tree-listp)
    :short "Token trees of a field of a tuple struct."
    (b* (((tuple-field x) x))
      (append (attribute-list-token-trees x.attrs)
              (visibility-option-token-trees x.vis)
              (type-token-trees x.type)))
    :measure (tuple-field-count x))

  (define tuple-field-list-token-trees ((x tuple-field-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of fields of a tuple struct separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (tuple-field-token-trees (car x)))
          (t (append (tuple-field-token-trees (car x))
                     (punct ",")
                     (tuple-field-list-token-trees (cdr x)))))
    :measure (tuple-field-list-count x))

  (define enum-item-token-trees ((x enum-itemp))
    :returns (trees token-tree-listp)
    :short "Token trees of an item of an enumeration."
    (b* (((enum-item x) x))
      (append (attribute-list-token-trees x.attrs)
              (visibility-option-token-trees x.vis)
              (identifier-token-trees x.name)
              (enum-item-fields-option-token-trees x.fields)
              (if x.discriminant
                  (append (punct "=")
                          (expression-option-token-trees x.discriminant))
                nil)))
    :measure (enum-item-count x))

  (define enum-item-list-token-trees ((x enum-item-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of items of an enumeration separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (enum-item-token-trees (car x)))
          (t (append (enum-item-token-trees (car x))
                     (punct ",")
                     (enum-item-list-token-trees (cdr x)))))
    :measure (enum-item-list-count x))

  (define enum-item-fields-token-trees ((x enum-item-fieldsp))
    :returns (trees token-tree-listp)
    :short "Token trees of the fields of an item of an enumeration."
    (enum-item-fields-case
     x
     :enum-item-tuple (parens (append (tuple-field-list-token-trees x.fields)
                                      (final-comma x.final-comma)))
     :enum-item-struct (braces (append (struct-field-list-token-trees x.fields)
                                       (final-comma x.final-comma))))
    :measure (enum-item-fields-count x))

  (define enum-item-fields-option-token-trees ((x enum-item-fields-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of the optional fields of an item of an enumeration."
    (enum-item-fields-option-case x
                                  :some (enum-item-fields-token-trees x.val)
                                  :none nil)
    :measure (enum-item-fields-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic parameters, where clauses, and trait bounds.

  (define generic-params-token-trees ((x generic-paramsp))
    :returns (trees token-tree-listp)
    :short "Token trees of generic parameters."
    (b* (((generic-params x) x))
      (append (punct "<")
              (generic-param-list-token-trees x.params)
              (final-comma x.final-comma)
              (punct ">")))
    :measure (generic-params-count x))

  (define generic-params-option-token-trees ((x generic-params-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of optional generic parameters."
    (generic-params-option-case x
                                :some (generic-params-token-trees x.val)
                                :none nil)
    :measure (generic-params-option-count x))

  (define generic-param-token-trees ((x generic-paramp))
    :returns (trees token-tree-listp)
    :short "Token trees of a generic parameter."
    (generic-param-case
     x
     :lifetime-param
     (append (attribute-list-token-trees x.attrs)
             (lifetime-token-trees x.lifetime)
             (if x.bounds
                 (append (punct ":")
                         (lifetime-bounds-option-token-trees x.bounds))
               nil))
     :type-param
     (append (attribute-list-token-trees x.attrs)
             (identifier-token-trees x.name)
             (if x.bounds
                 (append (punct ":")
                         (type-param-bounds-option-token-trees x.bounds))
               nil)
             (if x.default
                 (append (punct "=") (type-option-token-trees x.default))
               nil))
     :const-param
     (append (attribute-list-token-trees x.attrs)
             (kw "const")
             (identifier-token-trees x.name)
             (punct ":")
             (type-token-trees x.type)
             (if x.default
                 (append (punct "=") (expression-option-token-trees x.default))
               nil)))
    :measure (generic-param-count x))

  (define generic-param-list-token-trees ((x generic-param-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of generic parameters separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (generic-param-token-trees (car x)))
          (t (append (generic-param-token-trees (car x))
                     (punct ",")
                     (generic-param-list-token-trees (cdr x)))))
    :measure (generic-param-list-count x))

  (define where-clause-token-trees ((x where-clausep))
    :returns (trees token-tree-listp)
    :short "Token trees of a where clause."
    (b* (((where-clause x) x))
      (append (kw "where")
              (where-clause-item-list-token-trees x.items)
              (final-comma x.final-comma)))
    :measure (where-clause-count x))

  (define where-clause-option-token-trees ((x where-clause-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an optional where clause."
    (where-clause-option-case x
                              :some (where-clause-token-trees x.val)
                              :none nil)
    :measure (where-clause-option-count x))

  (define where-clause-item-token-trees ((x where-clause-itemp))
    :returns (trees token-tree-listp)
    :short "Token trees of an item of a where clause."
    (where-clause-item-case
     x
     :lifetime-where-clause-item
     (append (lifetime-token-trees x.lifetime)
             (punct ":")
             (lifetime-bounds-token-trees x.bounds))
     :type-bound-where-clause-item
     (append (if x.for-lifetimes
                 (append (kw "for")
                         (generic-params-option-token-trees x.for-lifetimes))
               nil)
             (type-token-trees x.type)
             (punct ":")
             (type-param-bounds-token-trees x.bounds))
     :type-equality-where-clause-item
     (append (if x.for-lifetimes
                 (append (kw "for")
                         (generic-params-option-token-trees x.for-lifetimes))
               nil)
             (type-token-trees x.left)
             (punct (if x.eq-eq "==" "="))
             (type-token-trees x.right)))
    :measure (where-clause-item-count x))

  (define where-clause-item-list-token-trees ((x where-clause-item-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of items of a where clause separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (where-clause-item-token-trees (car x)))
          (t (append (where-clause-item-token-trees (car x))
                     (punct ",")
                     (where-clause-item-list-token-trees (cdr x)))))
    :measure (where-clause-item-list-count x))

  (define type-param-bounds-token-trees ((x type-param-boundsp))
    :returns (trees token-tree-listp)
    :short "Token trees of type parameter bounds."
    (b* (((type-param-bounds x) x))
      (append (type-param-bound-list-token-trees x.bounds)
              (if x.final-plus (punct "+") nil)))
    :measure (type-param-bounds-count x))

  (define type-param-bounds-option-token-trees
    ((x type-param-bounds-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of optional type parameter bounds."
    (type-param-bounds-option-case x
                                   :some (type-param-bounds-token-trees x.val)
                                   :none nil)
    :measure (type-param-bounds-option-count x))

  (define type-param-bound-token-trees ((x type-param-boundp))
    :returns (trees token-tree-listp)
    :short "Token trees of a type parameter bound."
    (type-param-bound-case
     x
     :lifetime (lifetime-token-trees x.lifetime)
     :trait-bound
     (b* ((inner (append (if x.maybe (punct "?") nil)
                         (if x.for-lifetimes
                             (append (kw "for")
                                     (generic-params-option-token-trees
                                      x.for-lifetimes))
                           nil)
                         (type-path-token-trees x.path))))
       (if x.paren (parens inner) inner))
     :use-bound
     (b* ((inner (append (kw "use")
                         (punct "<")
                         (use-bound-generic-arg-list-token-trees x.args)
                         (final-comma x.final-comma)
                         (punct ">"))))
       (if x.paren (parens inner) inner)))
    :measure (type-param-bound-count x))

  (define type-param-bound-list-token-trees ((x type-param-bound-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of type parameter bounds separated by @('+')."
    (cond ((endp x) nil)
          ((endp (cdr x)) (type-param-bound-token-trees (car x)))
          (t (append (type-param-bound-token-trees (car x))
                     (punct "+")
                     (type-param-bound-list-token-trees (cdr x)))))
    :measure (type-param-bound-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Patterns.

  (define pattern-token-trees ((x patternp))
    :returns (trees token-tree-listp)
    :short "Token trees of a pattern."
    (b* (((pattern x) x))
      (append (if x.leading-bar (punct "|") nil)
              (pattern-no-top-alt-list-token-trees x.alternatives)))
    :measure (pattern-count x))

  (define pattern-list-token-trees ((x pattern-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of patterns separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (pattern-token-trees (car x)))
          (t (append (pattern-token-trees (car x))
                     (punct ",")
                     (pattern-list-token-trees (cdr x)))))
    :measure (pattern-list-count x))

  (define pattern-no-top-alt-token-trees ((x pattern-no-top-altp))
    :returns (trees token-tree-listp)
    :short "Token trees of a pattern without alternatives at the top."
    (pattern-no-top-alt-case
     x
     :literal-pattern
     (append (if x.negative (punct "-") nil)
             (literal-token-trees x.literal))
     :identifier-pattern
     (append (if x.ref (kw "ref") nil)
             (if x.mut (kw "mut") nil)
             (identifier-token-trees x.name)
             (if x.subpattern
                 (append (punct "@")
                         (pattern-no-top-alt-option-token-trees x.subpattern))
               nil))
     :wildcard-pattern (punct "_")
     :rest-pattern (punct "..")
     :reference-pattern
     (append (punct (if x.and-and "&&" "&"))
             (if x.mut (kw "mut") nil)
             (pattern-no-top-alt-token-trees x.pattern))
     :struct-pattern
     (append (path-in-expression-token-trees x.path)
             (braces
              (append (struct-pattern-field-list-token-trees x.fields)
                      (if x.et-cetera
                          (append (comma-if (consp x.fields))
                                  (punct ".."))
                        (final-comma x.final-comma)))))
     :tuple-struct-pattern
     (append (path-in-expression-token-trees x.path)
             (parens (append (pattern-list-token-trees x.items)
                             (final-comma x.final-comma))))
     :tuple-pattern
     (parens (append (pattern-list-token-trees x.items)
                     (final-comma x.final-comma)))
     :grouped-pattern
     (parens (pattern-token-trees x.pattern))
     :slice-pattern
     (brackets (append (pattern-list-token-trees x.items)
                       (final-comma x.final-comma)))
     :path-pattern (path-expression-token-trees x.path)
     :macro-invocation (macro-invocation-token-trees x.invocation)
     :range-exclusive-pattern
     (append (range-pattern-bound-token-trees x.lower)
             (punct "..")
             (range-pattern-bound-token-trees x.upper))
     :range-inclusive-pattern
     (append (range-pattern-bound-token-trees x.lower)
             (punct "..=")
             (range-pattern-bound-token-trees x.upper))
     :range-from-pattern
     (append (range-pattern-bound-token-trees x.lower)
             (punct ".."))
     :range-to-exclusive-pattern
     (append (punct "..")
             (range-pattern-bound-token-trees x.upper))
     :range-to-inclusive-pattern
     (append (punct "..=")
             (range-pattern-bound-token-trees x.upper))
     :obsolete-range-pattern
     (append (range-pattern-bound-token-trees x.lower)
             (punct "...")
             (range-pattern-bound-token-trees x.upper)))
    :measure (pattern-no-top-alt-count x))

  (define pattern-no-top-alt-list-token-trees ((x pattern-no-top-alt-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of patterns without alternatives at the top
            separated by @('|')."
    (cond ((endp x) nil)
          ((endp (cdr x)) (pattern-no-top-alt-token-trees (car x)))
          (t (append (pattern-no-top-alt-token-trees (car x))
                     (punct "|")
                     (pattern-no-top-alt-list-token-trees (cdr x)))))
    :measure (pattern-no-top-alt-list-count x))

  (define pattern-no-top-alt-option-token-trees
    ((x pattern-no-top-alt-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an optional pattern
            without alternatives at the top."
    (pattern-no-top-alt-option-case x
                                    :some (pattern-no-top-alt-token-trees
                                           x.val)
                                    :none nil)
    :measure (pattern-no-top-alt-option-count x))

  (define range-pattern-bound-token-trees ((x range-pattern-boundp))
    :returns (trees token-tree-listp)
    :short "Token trees of a bound of a range pattern."
    (range-pattern-bound-case
     x
     :literal (append (if x.negative (punct "-") nil)
                      (literal-token-trees x.literal))
     :path-expression (path-expression-token-trees x.path))
    :measure (range-pattern-bound-count x))

  (define struct-pattern-field-token-trees ((x struct-pattern-fieldp))
    :returns (trees token-tree-listp)
    :short "Token trees of a field of a struct pattern."
    (struct-pattern-field-case
     x
     :tuple-index (append (attribute-list-token-trees x.attrs)
                          (tuple-index-token-trees x.index)
                          (punct ":")
                          (pattern-token-trees x.pattern))
     :identifier (append (attribute-list-token-trees x.attrs)
                         (identifier-token-trees x.name)
                         (punct ":")
                         (pattern-token-trees x.pattern))
     :shorthand (append (attribute-list-token-trees x.attrs)
                        (if x.ref (kw "ref") nil)
                        (if x.mut (kw "mut") nil)
                        (identifier-token-trees x.name))
     :tuple-index-shorthand (append (attribute-list-token-trees x.attrs)
                                    (if x.ref (kw "ref") nil)
                                    (if x.mut (kw "mut") nil)
                                    (tuple-index-token-trees x.index)))
    :measure (struct-pattern-field-count x))

  (define struct-pattern-field-list-token-trees
    ((x struct-pattern-field-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of fields of a struct pattern separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (struct-pattern-field-token-trees (car x)))
          (t (append (struct-pattern-field-token-trees (car x))
                     (punct ",")
                     (struct-pattern-field-list-token-trees (cdr x)))))
    :measure (struct-pattern-field-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Types.

  (define type-token-trees ((x typep))
    :returns (trees token-tree-listp)
    :short "Token trees of a type."
    (type-case
     x
     :parenthesized-type (parens (type-token-trees x.type))
     :impl-trait-type (append (kw "impl")
                              (type-param-bounds-token-trees x.bounds))
     :trait-object-type (append (if x.dyn (kw "dyn") nil)
                                (type-param-bounds-token-trees x.bounds))
     :type-path (type-path-token-trees x.path)
     :tuple-type (parens (append (type-list-token-trees x.elements)
                                 (final-comma x.final-comma)))
     :never-type (punct "!")
     :raw-pointer-type (append (punct "*")
                               (kw (if x.mut "mut" "const"))
                               (type-token-trees x.type))
     :reference-type (append (punct (if x.and-and "&&" "&"))
                             (lifetime-option-token-trees x.lifetime)
                             (if x.mut (kw "mut") nil)
                             (type-token-trees x.type))
     :array-type (brackets (append (type-token-trees x.type)
                                   (punct ";")
                                   (expression-token-trees x.length)))
     :slice-type (brackets (type-token-trees x.type))
     :inferred-type (punct "_")
     :qualified-path-in-type
     (append (qualified-path-type-token-trees x.qualified-path-type)
             (punct "::")
             (type-path-segment-list-token-trees x.segments))
     :bare-function-type
     (b* ((self (self-param-option-token-trees x.self-param))
          (params (function-param-list-token-trees x.parameters)))
       (append (if x.for-lifetimes
                   (append (kw "for")
                           (generic-params-option-token-trees x.for-lifetimes))
                 nil)
               (function-type-qualifiers-token-trees x.qualifiers)
               (kw "fn")
               (parens (append self
                               (comma-between self params)
                               params
                               (final-comma x.final-comma)))
               (if x.return-type
                   (append (punct "->") (type-option-token-trees x.return-type))
                 nil)))
     :macro-invocation (macro-invocation-token-trees x.invocation)
     :typeof-type (append (kw "typeof")
                          (parens (expression-token-trees x.expression))))
    :measure (type-count x))

  (define type-list-token-trees ((x type-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of types separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (type-token-trees (car x)))
          (t (append (type-token-trees (car x))
                     (punct ",")
                     (type-list-token-trees (cdr x)))))
    :measure (type-list-count x))

  (define type-option-token-trees ((x type-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an optional type."
    (type-option-case x
                      :some (type-token-trees x.val)
                      :none nil)
    :measure (type-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Paths.

  (define path-in-expression-token-trees ((x path-in-expressionp))
    :returns (trees token-tree-listp)
    :short "Token trees of a path in an expression."
    (b* (((path-in-expression x) x))
      (append (if x.leading-colons (punct "::") nil)
              (path-expr-segment-list-token-trees x.segments)))
    :measure (path-in-expression-count x))

  (define path-expr-segment-token-trees ((x path-expr-segmentp))
    :returns (trees token-tree-listp)
    :short "Token trees of a segment of a path in an expression."
    (b* (((path-expr-segment x) x))
      (append (path-ident-segment-token-trees x.ident)
              (if x.generic-args
                  (append (punct "::")
                          (generic-args-option-token-trees x.generic-args))
                nil)
              (if x.type-path-fn
                  (append (punct "::")
                          (type-path-fn-option-token-trees x.type-path-fn))
                nil)))
    :measure (path-expr-segment-count x))

  (define path-expr-segment-list-token-trees ((x path-expr-segment-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of segments of a path in an expression
            separated by @('::')."
    (cond ((endp x) nil)
          ((endp (cdr x)) (path-expr-segment-token-trees (car x)))
          (t (append (path-expr-segment-token-trees (car x))
                     (punct "::")
                     (path-expr-segment-list-token-trees (cdr x)))))
    :measure (path-expr-segment-list-count x))

  (define path-expression-token-trees ((x path-expressionp))
    :returns (trees token-tree-listp)
    :short "Token trees of a path expression."
    (path-expression-case
     x
     :path-in-expression (path-in-expression-token-trees x.path)
     :qualified-path-in-expression
     (append (qualified-path-type-token-trees x.qualified-path-type)
             (punct "::")
             (path-expr-segment-list-token-trees x.segments)))
    :measure (path-expression-count x))

  (define qualified-path-type-token-trees ((x qualified-path-typep))
    :returns (trees token-tree-listp)
    :short "Token trees of a qualified path type."
    (b* (((qualified-path-type x) x))
      (append (punct "<")
              (type-token-trees x.type)
              (if x.trait
                  (append (kw "as") (type-path-option-token-trees x.trait))
                nil)
              (punct ">")))
    :measure (qualified-path-type-count x))

  (define type-path-token-trees ((x type-pathp))
    :returns (trees token-tree-listp)
    :short "Token trees of a type path."
    (b* (((type-path x) x))
      (append (if x.leading-colons (punct "::") nil)
              (type-path-segment-list-token-trees x.segments)))
    :measure (type-path-count x))

  (define type-path-option-token-trees ((x type-path-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of an optional type path."
    (type-path-option-case x
                           :some (type-path-token-trees x.val)
                           :none nil)
    :measure (type-path-option-count x))

  (define type-path-segment-token-trees ((x type-path-segmentp))
    :returns (trees token-tree-listp)
    :short "Token trees of a segment of a type path."
    (b* (((type-path-segment x) x))
      (append (path-ident-segment-token-trees x.ident)
              (if x.colons (punct "::") nil)
              (generic-args-option-token-trees x.generic-args)
              (type-path-fn-option-token-trees x.type-path-fn)))
    :measure (type-path-segment-count x))

  (define type-path-segment-list-token-trees ((x type-path-segment-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of segments of a type path separated by @('::')."
    (cond ((endp x) nil)
          ((endp (cdr x)) (type-path-segment-token-trees (car x)))
          (t (append (type-path-segment-token-trees (car x))
                     (punct "::")
                     (type-path-segment-list-token-trees (cdr x)))))
    :measure (type-path-segment-list-count x))

  (define type-path-fn-token-trees ((x type-path-fnp))
    :returns (trees token-tree-listp)
    :short "Token trees of the function arguments of a type path segment."
    (b* (((type-path-fn x) x))
      (append (parens (append (type-list-token-trees x.inputs)
                              (final-comma x.final-comma)))
              (if x.output
                  (append (punct "->") (type-option-token-trees x.output))
                nil)))
    :measure (type-path-fn-count x))

  (define type-path-fn-option-token-trees ((x type-path-fn-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of optional function arguments
            of a type path segment."
    (type-path-fn-option-case x
                              :some (type-path-fn-token-trees x.val)
                              :none nil)
    :measure (type-path-fn-option-count x))

  (define macro-invocation-token-trees ((x macro-invocationp))
    :returns (trees token-tree-listp)
    :short "Token trees of a macro invocation."
    (b* (((macro-invocation x) x))
      (append (type-path-token-trees x.path)
              (punct "!")
              (list x.tree)))
    :measure (macro-invocation-count x))

  (define generic-args-token-trees ((x generic-argsp))
    :returns (trees token-tree-listp)
    :short "Token trees of generic arguments."
    (b* (((generic-args x) x))
      (append (punct "<")
              (generic-arg-list-token-trees x.args)
              (final-comma x.final-comma)
              (punct ">")))
    :measure (generic-args-count x))

  (define generic-args-option-token-trees ((x generic-args-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of optional generic arguments."
    (generic-args-option-case x
                              :some (generic-args-token-trees x.val)
                              :none nil)
    :measure (generic-args-option-count x))

  (define generic-arg-token-trees ((x generic-argp))
    :returns (trees token-tree-listp)
    :short "Token trees of a generic argument."
    (generic-arg-case
     x
     :lifetime (lifetime-token-trees x.lifetime)
     :type (type-token-trees x.type)
     :generic-args-const (expression-token-trees x.expression)
     :generic-args-binding
     (append (type-path-segment-token-trees x.segment)
             (punct "=")
             (type-token-trees x.type))
     :generic-args-bounds
     (append (type-path-segment-token-trees x.segment)
             (punct ":")
             (type-param-bounds-token-trees x.bounds)))
    :measure (generic-arg-count x))

  (define generic-arg-list-token-trees ((x generic-arg-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of generic arguments separated by commas."
    (cond ((endp x) nil)
          ((endp (cdr x)) (generic-arg-token-trees (car x)))
          (t (append (generic-arg-token-trees (car x))
                     (punct ",")
                     (generic-arg-list-token-trees (cdr x)))))
    :measure (generic-arg-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Attributes.

  (define attribute-token-trees ((x attributep))
    :returns (trees token-tree-listp)
    :short "Token trees of an attribute."
    (attribute-case
     x
     :inner-attribute (append (punct "#")
                              (punct "!")
                              (brackets (attr-token-trees x.attr)))
     :outer-attribute (append (punct "#")
                              (brackets (attr-token-trees x.attr)))
     :doc-comment (token-trees-of-token
                   (token-doc-comment x.style x.block x.content)))
    :measure (attribute-count x))

  (define attribute-list-token-trees ((x attribute-listp))
    :returns (trees token-tree-listp)
    :short "Token trees of attributes."
    (if (endp x)
        nil
      (append (attribute-token-trees (car x))
              (attribute-list-token-trees (cdr x))))
    :measure (attribute-list-count x))

  (define attr-token-trees ((x attrp))
    :returns (trees token-tree-listp)
    :short "Token trees of the contents of an attribute."
    (b* (((attr x) x)
         (inner (append (simple-path-token-trees x.path)
                        (attr-input-option-token-trees x.input))))
      (if x.unsafe
          (append (kw "unsafe") (parens inner))
        inner))
    :measure (attr-count x))

  (define attr-input-token-trees ((x attr-inputp))
    :returns (trees token-tree-listp)
    :short "Token trees of the input of an attribute."
    (attr-input-case
     x
     :delim-token-tree (list x.tree)
     :expression (append (punct "=")
                         (expression-token-trees x.expression)))
    :measure (attr-input-count x))

  (define attr-input-option-token-trees ((x attr-input-optionp))
    :returns (trees token-tree-listp)
    :short "Token trees of the optional input of an attribute."
    (attr-input-option-case x
                            :some (attr-input-token-trees x.val)
                            :none nil)
    :measure (attr-input-option-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual abstract-syntax-token-trees))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-token-trees ((x cratep))
  :returns (trees token-tree-listp)
  :short "Token trees of a crate."
  (b* (((crate x) x))
    (append (attribute-list-token-trees x.attrs)
            (item-list-token-trees x.items))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection token-gluing
  :short "Gluing the tokens of an abstract syntax tree
          into the tokens that the lexer makes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The parser takes some tokens apart:
     a @('>>') that closes two lists of generic arguments is two @('>'),
     the @('||') of @('|x|| y| y') is the @('|') that ends
     the parameters of a closure and the one that starts the next,
     and the float literal @('0.1') of @('t.0.1') is two tuple indices.
     The abstract syntax tree has the parts,
     so its tokens are those of the input split, not those of the input.
     So the statement of the soundness of the parser
     relates the two by gluing:
     the input is obtained from the tokens of the tree
     by gluing adjacent tokens as the lexer would glue them.
     Two kinds of gluing are the inverse of the splits that the parser makes:
     punctuation tokens whose texts make the text of a punctuation token
     glue into it,
     and an integer literal, @('.'), and an integer or float literal,
     or an integer literal and @('.'),
     whose texts make the text of a float literal
     glue into it.")
   (xdoc::p
    "Gluing does not cross the delimiters of a group:
     a group glues into a group with the same delimiters
     whose trees glue.
     Spans are not looked at.")))

; For the guard of str::cat with more than two strings.
(local (in-theory (enable string-listp)))

(define glue-punct-leaves ((split token-tree-listp)
                           (target stringp)
                           (acc stringp))
  :returns (mv (okp booleanp)
               (rest token-tree-listp))
  :parents (token-gluing)
  :short "Glue leading punctuation tokens of @('split')
          into the punctuation token whose text is @('target'),
          given the text @('acc') already glued."
  (b* (((when (endp split)) (mv nil nil))
       (tree (car split))
       ((unless (token-tree-case tree :leaf)) (mv nil nil))
       (token (token+span->token (token-tree-leaf->token tree)))
       ((unless (token-case token :punct)) (mv nil nil))
       (acc (str::cat acc (token-punct->value token)))
       ((when (equal acc (str-fix target)))
        (mv t (token-tree-list-fix (cdr split))))
       ((unless (str::strprefixp acc target)) (mv nil nil)))
    (glue-punct-leaves (cdr split) target acc))
  :measure (len split)
  :hooks nil)

(define glue-float-leaves ((split token-tree-listp) (target float-litp))
  :returns (mv (okp booleanp)
               (rest token-tree-listp))
  :parents (token-gluing)
  :short "Glue an integer literal, @('.'), and what follows them
          at the start of @('split')
          into the float literal @('target')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first literal is decimal and has no suffix.
     Either the float literal is its digits and @('.'),
     which follows it, as in @('t.1.') (the tuple index @('1') and @('.'));
     or the float literal has the digits of the first literal,
     @('.'), and the text of a third token,
     a decimal integer literal or a float literal,
     whose suffix is the float literal's,
     as in @('t.0.1') and @('t.1.2e3') (two tuple indices)."))
  (b* (((unless (and (consp split)
                     (consp (cdr split))))
        (mv nil nil))
       (tree1 (first split))
       (tree2 (second split))
       ((unless (and (token-tree-case tree1 :leaf)
                     (token-tree-case tree2 :leaf)))
        (mv nil nil))
       (token1 (token+span->token (token-tree-leaf->token tree1)))
       (token2 (token+span->token (token-tree-leaf->token tree2)))
       ((unless (and (token-case token1 :lit)
                     (lit-case (token-lit->lit token1) :int)
                     (equal token2 (token-punct "."))))
        (mv nil nil))
       (int1 (lit-int->int (token-lit->lit token1)))
       ((float-lit target) target)
       ((unless (and (radix-case (int-lit->radix int1) :dec)
                     (equal (int-lit->suffix int1) "")))
        (mv nil nil))
       (prefix (str::cat (int-lit->digits int1) "."))
       ((when (and (equal target.text prefix)
                   (equal target.suffix "")))
        (mv t (token-tree-list-fix (cddr split))))
       ((unless (and (consp (cddr split))
                     (token-tree-case (third split) :leaf)))
        (mv nil nil))
       (token3 (token+span->token (token-tree-leaf->token (third split))))
       ((unless (token-case token3 :lit)) (mv nil nil))
       (lit3 (token-lit->lit token3))
       ((mv okp3 text3 suffix3)
        (lit-case lit3
                  :int (mv (radix-case (int-lit->radix lit3.int) :dec)
                           (int-lit->digits lit3.int)
                           (int-lit->suffix lit3.int))
                  :float (mv t
                             (float-lit->text lit3.float)
                             (float-lit->suffix lit3.float))
                  :otherwise (mv nil "" "")))
       ((unless (and okp3
                     (equal (str::cat prefix text3) target.text)
                     (equal suffix3 target.suffix)))
        (mv nil nil)))
    (mv t (token-tree-list-fix (cdddr split))))
  :hooks nil)

(define glue-leaves ((split token-tree-listp) (token tokenp))
  :returns (mv (okp booleanp)
               (rest token-tree-listp))
  :parents (token-gluing)
  :short "Glue leading tokens of @('split') into @('token'),
          by one of the two kinds of gluing."
  (token-case token
              :punct (glue-punct-leaves split token.value "")
              :lit (lit-case token.lit
                             :float (glue-float-leaves split token.lit.float)
                             :otherwise (mv nil nil))
              :otherwise (mv nil nil))
  :hooks nil)

(define token-tree-list-glues-p ((split token-tree-listp)
                                 (joined token-tree-listp))
  :returns (yes/no booleanp)
  :parents (token-gluing)
  :short "Check if gluing adjacent tokens of @('split')
          gives @('joined')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each token of @('joined') is the next token of @('split'),
     or is glued from the next tokens of @('split');
     each group of @('joined') is a group of @('split')
     with the same delimiters, whose trees glue to its trees."))
  (b* (((when (endp joined)) (endp split))
       ((when (endp split)) nil)
       (j (car joined))
       (s (car split)))
    (token-tree-case
     j
     :delimited
     (and (token-tree-case s :delimited)
          (equal (token-tree-delimited->delim s) j.delim)
          (token-tree-list-glues-p (token-tree-delimited->trees s) j.trees)
          (token-tree-list-glues-p (cdr split) (cdr joined)))
     :leaf
     (b* ((token (token+span->token j.token))
          ((when (and (token-tree-case s :leaf)
                      (equal (token+span->token (token-tree-leaf->token s))
                             token)))
           (token-tree-list-glues-p (cdr split) (cdr joined)))
          ((mv okp rest) (glue-leaves split token)))
       (and okp
            (token-tree-list-glues-p rest (cdr joined))))))
  :measure (token-tree-list-count joined)
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Basic checks.

; The token trees of the type Vec<Vec<u8>>:
; its two closing > are one token >> for the lexer, which they glue to.

(assert-event
 (b* ((i (irr-node-info))
      (u8 (type-type-path
           (make-type-path
            :info i
            :leading-colons nil
            :segments (list (make-type-path-segment
                             :info i
                             :ident (path-ident-segment-identifier
                                     (make-identifier :info i
                                                      :name "u8"
                                                      :raw nil
                                                      :spelling "u8"))
                             :colons nil
                             :generic-args nil
                             :type-path-fn nil)))))
      (vec-u8 (type-type-path
               (make-type-path
                :info i
                :leading-colons nil
                :segments (list (make-type-path-segment
                                 :info i
                                 :ident (path-ident-segment-identifier
                                         (make-identifier :info i
                                                          :name "Vec"
                                                          :raw nil
                                                          :spelling "Vec"))
                                 :colons nil
                                 :generic-args (make-generic-args
                                                :info i
                                                :args (list (generic-arg-type
                                                             u8))
                                                :final-comma nil)
                                 :type-path-fn nil)))))
      (vec-vec-u8 (type-type-path
                   (make-type-path
                    :info i
                    :leading-colons nil
                    :segments (list (make-type-path-segment
                                     :info i
                                     :ident (path-ident-segment-identifier
                                             (make-identifier :info i
                                                              :name "Vec"
                                                              :raw nil
                                                              :spelling "Vec"))
                                     :colons nil
                                     :generic-args (make-generic-args
                                                    :info i
                                                    :args (list
                                                           (generic-arg-type
                                                            vec-u8))
                                                    :final-comma nil)
                                     :type-path-fn nil)))))
      (vec (token-trees-of-token (token-ident "Vec" nil "Vec")))
      (u8-tok (token-trees-of-token (token-ident "u8" nil "u8")))
      (split (append vec (punct "<") vec (punct "<") u8-tok
                     (punct ">") (punct ">")))
      (joined (append vec (punct "<") vec (punct "<") u8-tok
                      (punct ">>")))
      (short (append vec (punct "<") vec (punct "<") u8-tok
                     (punct ">"))))
   (and (equal (type-token-trees vec-vec-u8) split)
        (token-tree-list-glues-p split joined)
        (token-tree-list-glues-p split split)
        (not (token-tree-list-glues-p split short))
        (not (token-tree-list-glues-p joined split)))))

; The token trees of t.0.1:
; the two tuple indices are one float literal 0.1 for the lexer.

(assert-event
 (b* ((i (irr-node-info))
      (zero (make-int-lit :radix (radix-dec) :digits "0" :suffix ""))
      (one (make-int-lit :radix (radix-dec) :digits "1" :suffix ""))
      (tee (make-identifier :info i :name "t" :raw nil :spelling "t"))
      (path-t (make-path-expression-path-in-expression
               :path (make-path-in-expression
                      :info i
                      :leading-colons nil
                      :segments (list (make-path-expr-segment
                                       :info i
                                       :ident (path-ident-segment-identifier
                                               tee)
                                       :generic-args nil)))))
      (t-0 (make-tuple-indexing-expression
            :info i
            :attrs nil
            :expression (make-expression-path-expression :info i
                                                         :attrs nil
                                                         :path path-t)
            :index (make-tuple-index :info i :literal (lit-int zero))))
      (t-0-1 (make-tuple-indexing-expression
              :info i
              :attrs nil
              :expression t-0
              :index (make-tuple-index :info i :literal (lit-int one))))
      (t-tok (token-trees-of-token (token-ident "t" nil "t")))
      (split (append t-tok
                     (punct ".")
                     (token-trees-of-token (token-lit (lit-int zero)))
                     (punct ".")
                     (token-trees-of-token (token-lit (lit-int one)))))
      (joined (append t-tok
                      (punct ".")
                      (token-trees-of-token
                       (token-lit (lit-float (make-float-lit :text "0.1"
                                                             :suffix "")))))))
   (and (equal (expression-token-trees t-0-1) split)
        (token-tree-list-glues-p split joined)
        (not (token-tree-list-glues-p joined split)))))
