; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "node-information")
(include-book "token-trees")

(include-book "std/basic/two-nats-measure" :dir :system)

(local (include-book "kestrel/arithmetic-light/fix" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "kestrel/utilities/acl2-count" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ abstract-syntax-trees
  :parents (syntax-for-tools)
  :short "Abstract syntax trees (ASTs) of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define fixtypes for the abstract syntax of Rust.
     They follow the syntax rules of the Rust Reference at version 1.87.0
     ["
    (xdoc::ahref "https://doc.rust-lang.org/1.87.0/reference/"
                 "Reference; rustc 1.87.0")
    "],
     so that each fixtype and each constructor can be read
     against the rule that it stands for, and has its name,
     written in lower case with hyphens:
     the rule @('ArithmeticOrLogicalExpression')
     is the constructor @('arithmetic-or-logical-expression').
     The rules stand in the abstract syntax as follows.")
   (xdoc::ul
    (xdoc::li
     "A rule that chooses among other rules,
      such as @('Expression') or @('Type'),
      is a sum, named after it
      (@(tsee expression), @(tsee type)),
      whose constructors are named after the rules among which it chooses.
      Where the Reference chooses in more than one step,
      as @('Expression') does among
      @('ExpressionWithoutBlock') and @('ExpressionWithBlock'),
      and these among other rules,
      the sum has the rules of the last step as its constructors,
      and which of them a rule of an earlier step admits
      is said by a predicate on the sum.")
    (xdoc::li
     "What a rule that chooses writes before its alternatives
      is a component of each of its constructors:
      the outer attributes of an expression
      (in @('ExpressionWithoutBlock') and @('ExpressionWithBlock')),
      of an item (in @('Item')),
      and of a parameter (in @('GenericParam'), @('FunctionParam'),
      and @('SelfParam'));
      the visibility of an item (in @('VisItem'));
      and the label of a loop (in @('LoopExpression')).")
    (xdoc::li
     "A rule that builds a construct from parts,
      and that only one sum chooses,
      is a constructor of that sum.
      A rule that is used in more than one place
      is a fixtype of its own, a product or a sum
      (@(tsee block-expression), @(tsee type-path), @(tsee path-expression)),
      and a sum that chooses it has a constructor that holds it,
      named after the sum and the rule
      (@('expression-block-expression'), @('type-type-path')).
      A rule that only groups the parts of another,
      such as @('MatchArm') or @('StructField'),
      is a product.")
    (xdoc::li
     "A repetition is a list.
      Where a rule allows a separator after the last element of a list,
      a boolean component says whether there is one.
      The other tokens that the rules leave optional
      are recorded in the same way:
      a @('|') before the first alternative of a pattern,
      the comma after a match arm,
      the semicolon of an expression statement,
      @('&&') written as one token
      in borrow expressions, reference patterns, and reference types,
      and @('||') written as one token for the empty parameters of a closure.
      So the tokens of a parsed AST are the tokens it was parsed from.")
    (xdoc::li
     "Every node has a component @('info'),
      with its node information (see @(see node-information)),
      except in three cases:
      a constructor that only holds another node, which has its own;
      a fixtype whose values are only a choice of keyword or punctuation,
      such as the operators and @(tsee item-safety);
      and a product that can have no tokens,
      such as @(tsee function-qualifiers) and @(tsee type-param-bounds),
      whose tokens belong to the node that holds it."))
   (xdoc::p
    "The conditions of @('if') and @('while') and of guards
     follow the Reference at version 1.100.0 ["
    (xdoc::ahref "https://doc.rust-lang.org/1.100.0/reference/"
                 "Reference; rustc 1.100.0")
    "]:
     there, a let chain, which can have one @('let'),
     replaces the if let and while let expressions of 1.87.0,
     and a guard has conditions too,
     so that the abstract syntax covers both versions
     (see @(tsee conditions)).")
   (xdoc::p
    "Some rules have no constructor,
     because every text that they derive
     is derived by another rule as well,
     and rustc reads it as that other rule.
     @('StructExprTuple') and @('StructExprUnit')
     derive call expressions and path expressions
     (the Reference has since removed them).
     The @('SimplePathSegment') alternative of @('GenericArgsConst')
     derives type arguments, which are type paths of one segment.
     The @('MacroInvocationSemi') alternative of @('Statement')
     derives items, which are statements too
     (@('Item') chooses @('MacroItem'), which chooses @('MacroInvocationSemi')),
     and which, unlike that alternative, have outer attributes,
     as the statements that rustc reads as macro invocations do.")
   (xdoc::p
    "Some rules are restrictions of a fixtype:
     predicates that admit some of its values.
     The items of a trait, of an implementation, and of an external block
     are values of @(tsee item),
     and @('AssociatedItem') and @('ExternalItem')
     admit the items that the Reference allows there.
     @('SimplePathSegment') and @('CrateRef')
     admit some values of @(tsee path-ident-segment).
     @('ImplTraitTypeOneBound') and @('TraitObjectTypeOneBound')
     admit the impl trait types and trait object types with one trait bound.
     These predicates, the predicates of the rules that choose,
     and the side conditions of the grammar
     are defined separately from the fixtypes.")
   (xdoc::p
    "Literals hold the literals of their tokens (see @(tsee lit)).
     Identifiers and lifetimes hold what their tokens hold.
     The arguments of macro invocations and of attributes,
     and the bodies of @('macro_rules!') definitions,
     are token trees (see @(see token-trees)).
     Four groups of rules describe token trees
     that are read after parsing:
     the input of an attribute as a meta item,
     the predicates of conditional compilation,
     the body of a @('macro_rules!') definition,
     and the arguments of inline assembly.
     They have fixtypes of their own, separate from these.")
   (xdoc::p
    "The package @('\"RUST$\"') does not import
     @('function'), @('type'), and @('union')
     from Common Lisp and the standard library,
     so that the fixtype for the rule @('Type'),
     and the constructors for the rules @('Function') and @('Union'),
     have the names of the rules."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers, lifetimes, literals, and other leaves.

(fty::defprod identifier
  :short "Fixtype of identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('IDENTIFIER') in the Reference's syntax rules:
     an identifier token, which is not a strict or reserved keyword,
     or a raw identifier.
     It holds what the token holds (see @(tsee token)):
     the name, in Normalization Form C;
     whether it is raw;
     and the spelling, as written."))
  ((info node-info)
   (name string)
   (raw bool)
   (spelling string))
  :pred identifierp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum identifier-or-underscore
  :short "Fixtype of identifiers or underscores."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('IDENTIFIER | _'),
     which the Reference writes in
     @('ConstantItem'), @('AsClause'), @('UseTree'),
     and @('MaybeNamedParam')."))
  (:identifier ((identifier identifier)))
  (:underscore ((info node-info)))
  :pred identifier-or-underscorep)

(fty::defoption identifier-or-underscore-option
  identifier-or-underscore
  :short "Fixtype of optional identifiers or underscores."
  :pred identifier-or-underscore-optionp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod lifetime
  :short "Fixtype of lifetimes and labels."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('Lifetime'),
     which is @('LIFETIME_OR_LABEL'), @(''static'), or @(''_'),
     and @('LIFETIME_OR_LABEL') where a label is written,
     in @('LoopLabel'), @('BreakExpression'), and @('ContinueExpression').
     It holds what a lifetime token holds (see @(tsee token)):
     the name, without the quote and without @('r#'),
     which is normalized in some versions of Rust;
     whether it is raw;
     and the spelling, as written."))
  ((info node-info)
   (name string)
   (raw bool)
   (spelling string))
  :pred lifetimep)

(fty::defoption lifetime-option
  lifetime
  :short "Fixtype of optional lifetimes."
  :pred lifetime-optionp)

(fty::deflist lifetime-list
  :short "Fixtype of lists of lifetimes."
  :elt-type lifetime
  :true-listp t
  :elementp-of-nil nil
  :pred lifetime-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod tuple-index
  :short "Fixtype of tuple indices."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('TUPLE_INDEX'), an integer literal token.
     As in rustc's parser, it can have any radix and leading zeros;
     its suffix is checked separately (see @(see grammaticality)).")
   (xdoc::p
    "After the @('.') of an expression, rustc's parser also reads
     a float literal token as tuple indices,
     and we follow it, so the literal is a @(tsee lit):
     a float literal without @('.') is one index, as in @('t.1e2');
     a float literal with @('.') is split at the @('.'),
     into two indices, as in @('t.0.1') and @('t.1.2e3'),
     whose literals have the text of each half
     (the first is an integer literal,
     the second an integer literal or a float literal with an exponent,
     with the suffix of the token),
     or, if nothing follows the @('.'), as in @('t.1.'),
     into an index and a @('.')."))
  ((info node-info)
   (literal lit))
  :pred tuple-indexp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum literal
  :short "Fixtype of the literals of literal expressions and patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a literal token, or @('true') or @('false'),
     which are keywords.
     @('LiteralExpression') and @('LiteralPattern') choose among these."))
  (:lit ((lit lit)))
  (:bool ((value bool)))
  :pred literalp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod abi
  :short "Fixtype of ABIs."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('Abi'): a string literal, raw or not."))
  ((info node-info)
   (literal str-lit))
  :pred abip)

(fty::defoption abi-option
  abi
  :short "Fixtype of optional ABIs."
  :pred abi-optionp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum item-safety
  :short "Fixtype of item safety qualifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('ItemSafety'): @('safe') or @('unsafe')."))
  (:safe ())
  (:unsafe ())
  :pred item-safetyp)

(fty::defoption item-safety-option
  item-safety
  :short "Fixtype of optional item safety qualifiers."
  :pred item-safety-optionp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum path-ident-segment
  :short "Fixtype of path identifier segments."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('PathIdentSegment'):
     an identifier, @('super'), @('self'), @('Self'), @('crate'),
     or @('$crate').
     The constructors for @('self') and @('Self')
     are @('self-lower') and @('self-upper'), as in rustc.
     @('$crate') is two tokens, @('$') and @('crate');
     it is in paths that macro expansion produces,
     not in the source text that rustc's parser reads.")
   (xdoc::p
    "@('SimplePathSegment') and @('CrateRef') are restrictions of this fixtype.
     @('CrateRef') admits identifiers and @('self').
     The Reference's @('SimplePathSegment') leaves out @('Self'),
     which rustc's parser accepts in a simple path,
     and which name resolution rejects there;
     the restriction follows rustc's parser."))
  (:identifier ((identifier identifier)))
  (:super ((info node-info)))
  (:self-lower ((info node-info)))
  (:self-upper ((info node-info)))
  (:crate ((info node-info)))
  (:dollar-crate ((info node-info)))
  :pred path-ident-segmentp)

(fty::deflist path-ident-segment-list
  :short "Fixtype of lists of path identifier segments."
  :elt-type path-ident-segment
  :true-listp t
  :elementp-of-nil nil
  :pred path-ident-segment-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod simple-path
  :short "Fixtype of simple paths."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('SimplePath'):
     whether it starts with @('::'), and its segments,
     each a @('SimplePathSegment')."))
  ((info node-info)
   (leading-colons bool)
   (segments path-ident-segment-list))
  :pred simple-pathp)

(fty::defoption simple-path-option
  simple-path
  :short "Fixtype of optional simple paths."
  :pred simple-path-optionp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum visibility
  :short "Fixtype of visibilities."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('Visibility'), with a constructor for each of its five forms:
     @('pub'), @('pub(crate)'), @('pub(self)'), @('pub(super)'),
     and @('pub(in SimplePath)')."))
  (:pub ((info node-info)))
  (:pub-crate ((info node-info)))
  (:pub-self ((info node-info)))
  (:pub-super ((info node-info)))
  (:pub-in ((info node-info)
            (path simple-path)))
  :pred visibilityp)

(fty::defoption visibility-option
  visibility
  :short "Fixtype of optional visibilities."
  :pred visibility-optionp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftypes use-trees
  :short "Fixtypes of use trees and lists of them."

  (fty::deftagsum use-tree
    :short "Fixtype of use trees."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('UseTree'), with a constructor for each of its three forms:
       a glob, @('(SimplePath? ::)? *');
       nested trees, @('(SimplePath? ::)? { ... }');
       and a simple path with an optional rename,
       @('SimplePath (as (IDENTIFIER | _))?').")
     (xdoc::p
      "In the first two forms,
       @('prefix') is the optional path before @('::'),
       and @('colons') says whether @('::') is written;
       it is when there is a prefix."))
    (:glob ((info node-info)
            (prefix simple-path-option)
            (colons bool)))
    (:nested ((info node-info)
              (prefix simple-path-option)
              (colons bool)
              (trees use-tree-list)
              (final-comma bool)))
    (:simple ((info node-info)
              (path simple-path)
              (rename identifier-or-underscore-option)))
    :pred use-treep)

  (fty::deflist use-tree-list
    :short "Fixtype of lists of use trees."
    :elt-type use-tree
    :true-listp t
    :elementp-of-nil nil
    :pred use-tree-listp))

;;;;;;;;;;;;;;;;;;;;

(fty::defprod lifetime-bounds
  :short "Fixtype of lifetime bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('LifetimeBounds'): lifetimes separated by @('+'),
     and whether a @('+') follows the last one.
     It can have no tokens,
     so it has no node information of its own."))
  ((lifetimes lifetime-list)
   (final-plus bool))
  :pred lifetime-boundsp)

(fty::defoption lifetime-bounds-option
  lifetime-bounds
  :short "Fixtype of optional lifetime bounds."
  :pred lifetime-bounds-optionp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum use-bound-generic-arg
  :short "Fixtype of the arguments of use bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('UseBoundGenericArg'): a lifetime, an identifier, or @('Self')."))
  (:lifetime ((lifetime lifetime)))
  (:identifier ((identifier identifier)))
  (:self-upper ((info node-info)))
  :pred use-bound-generic-argp)

(fty::deflist use-bound-generic-arg-list
  :short "Fixtype of lists of the arguments of use bounds."
  :elt-type use-bound-generic-arg
  :true-listp t
  :elementp-of-nil nil
  :pred use-bound-generic-arg-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod function-qualifiers
  :short "Fixtype of function qualifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('FunctionQualifiers'):
     @('const') or not, @('async') or not,
     an optional @('ItemSafety'),
     and @('extern') with an optional ABI, or not.
     The ABI is there only with @('extern').
     It can have no tokens,
     so it has no node information of its own."))
  ((const bool)
   (async bool)
   (safety item-safety-option)
   (extern bool)
   (abi abi-option))
  :pred function-qualifiersp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod function-type-qualifiers
  :short "Fixtype of the qualifiers of function pointer types."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('FunctionTypeQualifiers'):
     an optional @('ItemSafety'),
     and @('extern') with an optional ABI, or not.
     The Reference has @('unsafe') where we have @('ItemSafety'):
     rustc's parser also accepts @('safe') there,
     which a later check rejects.
     The ABI is there only with @('extern').
     It can have no tokens,
     so it has no node information of its own."))
  ((safety item-safety-option)
   (extern bool)
   (abi abi-option))
  :pred function-type-qualifiersp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum arithmetic-or-logical-operator
  :short "Fixtype of arithmetic and logical operators."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the operators of @('ArithmeticOrLogicalExpression'):
     @('+'), @('-'), @('*'), @('/'), @('%'),
     @('&'), @('|'), @('^'), @('<<'), and @('>>'),
     named as in rustc.
     The operators of @('CompoundAssignmentExpression')
     are these followed by @('='), so they are these too."))
  (:add ())
  (:sub ())
  (:mul ())
  (:div ())
  (:rem ())
  (:bit-and ())
  (:bit-or ())
  (:bit-xor ())
  (:shl ())
  (:shr ())
  :pred arithmetic-or-logical-operatorp)

(fty::deftagsum comparison-operator
  :short "Fixtype of comparison operators."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the operators of @('ComparisonExpression'):
     @('=='), @('!='), @('>'), @('<'), @('>='), and @('<='),
     named as in rustc."))
  (:eq ())
  (:ne ())
  (:gt ())
  (:lt ())
  (:ge ())
  (:le ())
  :pred comparison-operatorp)

(fty::deftagsum lazy-boolean-operator
  :short "Fixtype of lazy boolean operators."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the operators of @('LazyBooleanExpression'):
     @('||') and @('&&'), named as in rustc."))
  (:or ())
  (:and ())
  :pred lazy-boolean-operatorp)

(fty::deftagsum negation-operator
  :short "Fixtype of negation operators."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the operators of @('NegationExpression'):
     @('-') and @('!'), named as in rustc."))
  (:neg ())
  (:not ())
  :pred negation-operatorp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftypes abstract-syntax-fixtypes
  :short "The mutually recursive fixtypes of the abstract syntax."
  :long
  (xdoc::topstring
   (xdoc::p
    "Expressions, statements, items, patterns, types, paths,
     generic parameters and arguments, trait bounds, and attributes
     refer to one another,
     so their fixtypes are defined together.")
   (xdoc::p
    "Each fixtype has a measure whose second component
     orders the fixtypes where the size of a value does not:
     the fixing function of an option calls the one of its base type
     on the same value,
     and the fixing function of a product,
     or of the base case of a sum,
     calls those of its components on @('nil') when given an atom.
     So an option has a larger second component than its base type,
     and a product, or a sum with such a base case,
     a larger one than the fixtypes of its components in the clique.
     The sums whose every constructor has a component in the clique
     (the outer attributes, for most of them)
     have a base case given by @(':base-case-override')."))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Expressions.

  (fty::deftagsum expression
    :short "Fixtype of expressions."
    :long
    (xdoc::topstring
     (xdoc::p
      "This stands for the rules that choose expressions:
       @('Expression'), @('ExpressionWithoutBlock'),
       @('ExpressionWithBlock'), @('OperatorExpression'),
       @('StructExpression'), @('RangeExpression'),
       and @('LoopExpression').
       Its constructors are the rules among which they choose,
       with their names, with these exceptions.")
     (xdoc::ul
      (xdoc::li
       "@('PathExpression'), which patterns use too,
        is the fixtype @(tsee path-expression),
        and the constructor @('expression-path-expression') holds one.
        @('BlockExpression'), which many rules use,
        is the fixtype @(tsee block-expression),
        held by the constructor @('expression-block-expression').
        @('MacroInvocation'), which is also a pattern and a type,
        is the fixtype @(tsee macro-invocation),
        held by the constructor @('expression-macro-invocation').")
      (xdoc::li
       "@('StructExprTuple') and @('StructExprUnit') have no constructor:
        what they derive is a call expression or a path expression.")
      (xdoc::li
       "The constructors of the four alternatives of @('LoopExpression')
        each have the label of the loop, which @('LoopLabel') gives.
        A @('LabelBlockExpression') has a label,
        since a block without one is a @('BlockExpression').")
      (xdoc::li
       "@('ArrayElements') is the fixtype @(tsee array-elements),
        held by an array expression; an empty array has none."))
     (xdoc::p
      "Every constructor has the outer attributes before the expression,
       which @('ExpressionWithoutBlock') and @('ExpressionWithBlock')
       write before the rules they choose.
       Where rustc's parser allows an attribute,
       and on which expression it puts it,
       is said by side conditions.")
     (xdoc::p
      "Some components record how the expression is written:
       in a borrow expression,
       @('and-and') says that the operator is @('&&'),
       which borrows twice,
       and @('raw') and @('mut') say which of the four forms it has
       (@('&'), @('&mut'), @('&raw const'), @('&raw mut'));
       in a closure expression,
       @('or-or') says that the empty parameters are written @('||'),
       as one token.
       In a struct expression, @('base') is the expression after @('..'),
       if there is one;
       @('et-cetera') says that @('..') is written without an expression,
       which rustc's parser accepts (it is the form of the assignee
       of a destructuring assignment, as in @('S { a, .. } = s'));
       and @('final-comma') says whether a comma
       follows the last field when there is no @('..').
       In a field expression, the name is a path identifier segment:
       rustc's parser reads the name after @('.') as the segment of a path,
       so it can be @('self'), @('super'), @('crate'), or @('Self'),
       as in @('x.self'), which a later check rejects.
       In a compound assignment expression,
       the operator is the one before @('=').
       An if expression and a predicate loop expression
       have conditions (see @(tsee conditions))."))
    (:literal-expression ((info node-info)
                          (attrs attribute-list)
                          (literal literal))
     :base-name literal-expression)
    (:path-expression ((info node-info)
                       (attrs attribute-list)
                       (path path-expression)))
    (:borrow-expression ((info node-info)
                         (attrs attribute-list)
                         (and-and bool)
                         (raw bool)
                         (mut bool)
                         (expression expression))
     :base-name borrow-expression)
    (:dereference-expression ((info node-info)
                              (attrs attribute-list)
                              (expression expression))
     :base-name dereference-expression)
    (:error-propagation-expression ((info node-info)
                                    (attrs attribute-list)
                                    (expression expression))
     :base-name error-propagation-expression)
    (:negation-expression ((info node-info)
                           (attrs attribute-list)
                           (operator negation-operator)
                           (expression expression))
     :base-name negation-expression)
    (:arithmetic-or-logical-expression ((info node-info)
                                        (attrs attribute-list)
                                        (operator
                                         arithmetic-or-logical-operator)
                                        (left expression)
                                        (right expression))
     :base-name arithmetic-or-logical-expression)
    (:comparison-expression ((info node-info)
                             (attrs attribute-list)
                             (operator comparison-operator)
                             (left expression)
                             (right expression))
     :base-name comparison-expression)
    (:lazy-boolean-expression ((info node-info)
                               (attrs attribute-list)
                               (operator lazy-boolean-operator)
                               (left expression)
                               (right expression))
     :base-name lazy-boolean-expression)
    (:type-cast-expression ((info node-info)
                            (attrs attribute-list)
                            (expression expression)
                            (type type))
     :base-name type-cast-expression)
    (:assignment-expression ((info node-info)
                             (attrs attribute-list)
                             (left expression)
                             (right expression))
     :base-name assignment-expression)
    (:compound-assignment-expression ((info node-info)
                                      (attrs attribute-list)
                                      (operator
                                       arithmetic-or-logical-operator)
                                      (left expression)
                                      (right expression))
     :base-name compound-assignment-expression)
    (:grouped-expression ((info node-info)
                          (attrs attribute-list)
                          (expression expression))
     :base-name grouped-expression)
    (:array-expression ((info node-info)
                        (attrs attribute-list)
                        (elements array-elements-option))
     :base-name array-expression)
    (:await-expression ((info node-info)
                        (attrs attribute-list)
                        (expression expression))
     :base-name await-expression)
    (:index-expression ((info node-info)
                        (attrs attribute-list)
                        (expression expression)
                        (index expression))
     :base-name index-expression)
    (:tuple-expression ((info node-info)
                        (attrs attribute-list)
                        (elements expression-list)
                        (final-comma bool))
     :base-name tuple-expression)
    (:tuple-indexing-expression ((info node-info)
                                 (attrs attribute-list)
                                 (expression expression)
                                 (index tuple-index))
     :base-name tuple-indexing-expression)
    (:struct-expr-struct ((info node-info)
                          (attrs attribute-list)
                          (path path-in-expression)
                          (fields struct-expr-field-list)
                          (base expression-option)
                          (et-cetera bool)
                          (final-comma bool))
     :base-name struct-expr-struct)
    (:call-expression ((info node-info)
                       (attrs attribute-list)
                       (function expression)
                       (arguments expression-list)
                       (final-comma bool))
     :base-name call-expression)
    (:method-call-expression ((info node-info)
                              (attrs attribute-list)
                              (receiver expression)
                              (segment path-expr-segment)
                              (arguments expression-list)
                              (final-comma bool))
     :base-name method-call-expression)
    (:field-expression ((info node-info)
                        (attrs attribute-list)
                        (expression expression)
                        (name path-ident-segment))
     :base-name field-expression)
    (:closure-expression ((info node-info)
                          (attrs attribute-list)
                          (async bool)
                          (move bool)
                          (or-or bool)
                          (parameters closure-param-list)
                          (final-comma bool)
                          (return-type type-option)
                          (body expression))
     :base-name closure-expression)
    (:async-block-expression ((info node-info)
                              (attrs attribute-list)
                              (move bool)
                              (block block-expression))
     :base-name async-block-expression)
    (:continue-expression ((info node-info)
                           (attrs attribute-list)
                           (label lifetime-option))
     :base-name continue-expression)
    (:break-expression ((info node-info)
                        (attrs attribute-list)
                        (label lifetime-option)
                        (expression expression-option))
     :base-name break-expression)
    (:range-expr ((info node-info)
                  (attrs attribute-list)
                  (lower expression)
                  (upper expression))
     :base-name range-expr)
    (:range-from-expr ((info node-info)
                       (attrs attribute-list)
                       (lower expression))
     :base-name range-from-expr)
    (:range-to-expr ((info node-info)
                     (attrs attribute-list)
                     (upper expression))
     :base-name range-to-expr)
    (:range-full-expr ((info node-info)
                       (attrs attribute-list))
     :base-name range-full-expr)
    (:range-inclusive-expr ((info node-info)
                            (attrs attribute-list)
                            (lower expression)
                            (upper expression))
     :base-name range-inclusive-expr)
    (:range-to-inclusive-expr ((info node-info)
                               (attrs attribute-list)
                               (upper expression))
     :base-name range-to-inclusive-expr)
    (:return-expression ((info node-info)
                         (attrs attribute-list)
                         (expression expression-option))
     :base-name return-expression)
    (:underscore-expression ((info node-info)
                             (attrs attribute-list))
     :base-name underscore-expression)
    (:macro-invocation ((info node-info)
                        (attrs attribute-list)
                        (invocation macro-invocation)))
    (:block-expression ((info node-info)
                        (attrs attribute-list)
                        (block block-expression)))
    (:const-block-expression ((info node-info)
                              (attrs attribute-list)
                              (block block-expression))
     :base-name const-block-expression)
    (:unsafe-block-expression ((info node-info)
                               (attrs attribute-list)
                               (block block-expression))
     :base-name unsafe-block-expression)
    (:infinite-loop-expression ((info node-info)
                                (attrs attribute-list)
                                (label lifetime-option)
                                (block block-expression))
     :base-name infinite-loop-expression)
    (:predicate-loop-expression ((info node-info)
                                 (attrs attribute-list)
                                 (label lifetime-option)
                                 (conditions conditions)
                                 (block block-expression))
     :base-name predicate-loop-expression)
    (:iterator-loop-expression ((info node-info)
                                (attrs attribute-list)
                                (label lifetime-option)
                                (pattern pattern)
                                (iterator expression)
                                (block block-expression))
     :base-name iterator-loop-expression)
    (:label-block-expression ((info node-info)
                              (attrs attribute-list)
                              (label lifetime)
                              (block block-expression))
     :base-name label-block-expression)
    (:if-expression ((info node-info)
                     (attrs attribute-list)
                     (conditions conditions)
                     (block block-expression)
                     (else expression-option))
     :base-name if-expression)
    (:match-expression ((info node-info)
                        (attrs attribute-list)
                        (scrutinee expression)
                        (inner-attrs attribute-list)
                        (arms match-arm-list))
     :base-name match-expression)
    :pred expressionp
    :base-case-override :literal-expression
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist expression-list
    :short "Fixtype of lists of expressions."
    :elt-type expression
    :true-listp t
    :elementp-of-nil nil
    :pred expression-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::defoption expression-option
    expression
    :short "Fixtype of optional expressions."
    :pred expression-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum array-elements
    :short "Fixtype of the elements of array expressions."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('ArrayElements'), with a constructor for each of its forms:
       expressions separated by commas,
       with a comma after the last one or not;
       and a repeat operand and a length operand,
       separated by @(';')."))
    (:list ((info node-info)
            (elements expression-list)
            (final-comma bool)))
    (:repeat ((info node-info)
              (repeat-operand expression)
              (length-operand expression)))
    :pred array-elementsp
    :base-case-override :list
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption array-elements-option
    array-elements
    :short "Fixtype of optional elements of array expressions."
    :pred array-elements-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum struct-expr-field
    :short "Fixtype of the fields of struct expressions."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('StructExprField'),
       with a constructor for each of its three forms:
       an identifier alone (the shorthand),
       an identifier and an expression,
       and a tuple index and an expression.
       Each has the outer attributes of the field."))
    (:shorthand ((info node-info)
                 (attrs attribute-list)
                 (name identifier)))
    (:identifier ((info node-info)
                  (attrs attribute-list)
                  (name identifier)
                  (expression expression)))
    (:tuple-index ((info node-info)
                   (attrs attribute-list)
                   (index tuple-index)
                   (expression expression)))
    :pred struct-expr-fieldp
    :base-case-override :shorthand
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist struct-expr-field-list
    :short "Fixtype of lists of fields of struct expressions."
    :elt-type struct-expr-field
    :true-listp t
    :elementp-of-nil nil
    :pred struct-expr-field-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod closure-param
    :short "Fixtype of the parameters of closures."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('ClosureParam'):
       outer attributes, a pattern, and an optional type."))
    ((info node-info)
     (attrs attribute-list)
     (pattern pattern-no-top-alt)
     (type type-option))
    :pred closure-paramp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deflist closure-param-list
    :short "Fixtype of lists of parameters of closures."
    :elt-type closure-param
    :true-listp t
    :elementp-of-nil nil
    :pred closure-param-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod match-arm
    :short "Fixtype of match arms."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('MatchArm'):
       outer attributes, a pattern, and an optional guard,
       the conditions of @('MatchArmGuard');
       with the parts of @('MatchArms') that go with each arm:
       the expression after @('=>'),
       and whether a comma follows it."))
    ((info node-info)
     (attrs attribute-list)
     (pattern pattern)
     (guard conditions-option)
     (body expression)
     (comma bool))
    :pred match-armp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::deflist match-arm-list
    :short "Fixtype of lists of match arms."
    :elt-type match-arm
    :true-listp t
    :elementp-of-nil nil
    :pred match-arm-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum conditions
    :short "Fixtype of the conditions of if expressions,
            of predicate loop expressions, and of the guards of match arms."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('Conditions'), and @('MatchConditions') of a guard:
       an expression, or a let chain
       (@('LetChain'), and @('MatchGuardChain') in a guard),
       conditions separated by @('&&')
       (see @(tsee let-chain-condition)).")
     (xdoc::p
      "A let chain has a @('let') among its conditions:
       conditions separated by @('&&') without one
       are an expression whose operator is @('&&'),
       so that a text has one abstract syntax tree.
       The tokens of a let chain are those of its conditions
       and the @('&&') between them,
       so it has no node information of its own."))
    (:expression ((expression expression)))
    (:let-chain ((conditions let-chain-condition-list)))
    :pred conditionsp
    :base-case-override :expression
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defoption conditions-option
    conditions
    :short "Fixtype of optional conditions."
    :pred conditions-optionp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum let-chain-condition
    :short "Fixtype of the conditions of let chains."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('LetChainCondition'),
       and @('MatchGuardCondition') in a guard:
       an expression,
       or @('let') with its outer attributes,
       a pattern, @('='), and a scrutinee.
       A @('let') has node information,
       whose span starts at @('let'), after the attributes;
       an expression has its own."))
    (:expression ((expression expression)))
    (:let ((info node-info)
           (attrs attribute-list)
           (pattern pattern)
           (scrutinee expression)))
    :pred let-chain-conditionp
    :base-case-override :expression
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deflist let-chain-condition-list
    :short "Fixtype of lists of conditions of let chains."
    :elt-type let-chain-condition
    :true-listp t
    :elementp-of-nil nil
    :pred let-chain-condition-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Blocks and statements.

  (fty::defprod block-expression
    :short "Fixtype of block expressions."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('BlockExpression'), with @('Statements'):
       inner attributes, statements,
       and an optional final operand,
       the expression without block that ends @('Statements')."))
    ((info node-info)
     (inner-attrs attribute-list)
     (statements statement-list)
     (final-operand expression-option))
    :pred block-expressionp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defoption block-expression-option
    block-expression
    :short "Fixtype of optional block expressions."
    :pred block-expression-optionp
    :measure (two-nats-measure (acl2-count x) 4))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum statement
    :short "Fixtype of statements."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('Statement'): an empty statement, @(';');
       an item;
       a @('LetStatement');
       or an @('ExpressionStatement'),
       whose @('semicolon') says whether a semicolon ends it.
       The alternative @('MacroInvocationSemi') has no constructor:
       a macro invocation that is a statement is an item
       (see @(see abstract-syntax-trees)).")
     (xdoc::p
      "In a let statement,
       @('expression') is the expression after @('='),
       and @('else') the block after @('else'),
       which is there only with an expression."))
    (:empty ((info node-info)))
    (:item ((item item)))
    (:let-statement ((info node-info)
                     (attrs attribute-list)
                     (pattern pattern-no-top-alt)
                     (type type-option)
                     (expression expression-option)
                     (else block-expression-option))
     :base-name let-statement)
    (:expression-statement ((info node-info)
                            (expression expression)
                            (semicolon bool))
     :base-name expression-statement)
    :pred statementp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist statement-list
    :short "Fixtype of lists of statements."
    :elt-type statement
    :true-listp t
    :elementp-of-nil nil
    :pred statement-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Items.

  (fty::deftagsum item
    :short "Fixtype of items."
    :long
    (xdoc::topstring
     (xdoc::p
      "This stands for the rules that choose items:
       @('Item'), @('VisItem'), @('MacroItem'),
       @('Struct'), and @('Implementation').
       Its constructors are the rules among which they choose,
       with their names.
       Every constructor has the outer attributes of the item,
       which @('Item') writes before the rules it chooses,
       and those of the rules of @('VisItem')
       have the optional visibility that @('VisItem') writes before them.")
     (xdoc::p
      "The items of a trait or of an implementation,
       which are @('AssociatedItem'),
       and the items of an external block, which are @('ExternalItem'),
       are values of this fixtype too.
       Those rules write outer attributes, an optional visibility,
       and then rules that @('Item') chooses as well:
       @('MacroInvocationSemi'), @('TypeAlias'), @('ConstantItem'),
       and @('Function') for associated items;
       @('MacroInvocationSemi'), @('StaticItem'),
       and @('Function') for external items.
       They are predicates on this fixtype,
       as the rules that choose are.")
     (xdoc::p
      "Some components record how the item is written.
       In a module and in a struct struct,
       @('semicolon') says whether @(';') is written
       in place of the braces;
       the items and the fields are empty when it is.
       A type alias has two optional where clauses,
       one before @('=') and one after the type.
       In an implementation, @('negative') says whether @('!') is written.
       The token tree of a @('macro-invocation-semi')
       and of a @('macro-rules-definition')
       holds the delimiters,
       which say whether a semicolon follows:
       it does after parentheses and brackets.")
     (xdoc::p
      "Three components follow rustc's parser
       where it accepts more than the Reference,
       and a later check rejects what it accepts.
       An inherent implementation has @('unsafe') and @('negative'),
       as in @('unsafe impl S {}') and @('impl !S {}').
       The type of a trait implementation is optional:
       an absent type stands for @('..'),
       the obsolete form @('impl Tr for .. {}').
       The where clause after the type of a type alias
       can be there without the type,
       after a where clause without items,
       as in @('type T where where U: Tr;').")
     (xdoc::p
      "A @('macro-invocation-semi') holds a @(tsee macro-invocation):
       rustc's parser reads the path of a macro invocation statement
       as a path in an expression,
       so that a segment can have generic arguments,
       as in @('a::<u8>!();') in a block,
       which name resolution rejects;
       it reads the path of a macro invocation item
       as a simple path."))
    (:module ((info node-info)
              (attrs attribute-list)
              (vis visibility-option)
              (unsafe bool)
              (name identifier)
              (semicolon bool)
              (inner-attrs attribute-list)
              (items item-list))
     :base-name module)
    (:extern-crate ((info node-info)
                    (attrs attribute-list)
                    (vis visibility-option)
                    (crate-ref path-ident-segment)
                    (as-clause identifier-or-underscore-option))
     :base-name extern-crate)
    (:use-declaration ((info node-info)
                       (attrs attribute-list)
                       (vis visibility-option)
                       (tree use-tree))
     :base-name use-declaration)
    (:function ((info node-info)
                (attrs attribute-list)
                (vis visibility-option)
                (qualifiers function-qualifiers)
                (name identifier)
                (generic-params generic-params-option)
                (self-param self-param-option)
                (parameters function-param-list)
                (final-comma bool)
                (return-type type-option)
                (where-clause where-clause-option)
                (body block-expression-option))
     :base-name function)
    (:type-alias ((info node-info)
                  (attrs attribute-list)
                  (vis visibility-option)
                  (name identifier)
                  (generic-params generic-params-option)
                  (bounds type-param-bounds-option)
                  (where-clause where-clause-option)
                  (type type-option)
                  (where-clause-after-type where-clause-option))
     :base-name type-alias)
    (:struct-struct ((info node-info)
                     (attrs attribute-list)
                     (vis visibility-option)
                     (name identifier)
                     (generic-params generic-params-option)
                     (where-clause where-clause-option)
                     (semicolon bool)
                     (fields struct-field-list)
                     (final-comma bool))
     :base-name struct-struct)
    (:tuple-struct ((info node-info)
                    (attrs attribute-list)
                    (vis visibility-option)
                    (name identifier)
                    (generic-params generic-params-option)
                    (fields tuple-field-list)
                    (final-comma bool)
                    (where-clause where-clause-option))
     :base-name tuple-struct)
    (:enumeration ((info node-info)
                   (attrs attribute-list)
                   (vis visibility-option)
                   (name identifier)
                   (generic-params generic-params-option)
                   (where-clause where-clause-option)
                   (items enum-item-list)
                   (final-comma bool))
     :base-name enumeration)
    (:union ((info node-info)
             (attrs attribute-list)
             (vis visibility-option)
             (name identifier)
             (generic-params generic-params-option)
             (where-clause where-clause-option)
             (fields struct-field-list)
             (final-comma bool))
     :base-name union)
    (:constant-item ((info node-info)
                     (attrs attribute-list)
                     (vis visibility-option)
                     (name identifier-or-underscore)
                     (type type)
                     (expression expression-option))
     :base-name constant-item)
    (:static-item ((info node-info)
                   (attrs attribute-list)
                   (vis visibility-option)
                   (safety item-safety-option)
                   (mut bool)
                   (name identifier)
                   (type type)
                   (expression expression-option))
     :base-name static-item)
    (:trait ((info node-info)
             (attrs attribute-list)
             (vis visibility-option)
             (unsafe bool)
             (name identifier)
             (generic-params generic-params-option)
             (bounds type-param-bounds-option)
             (where-clause where-clause-option)
             (inner-attrs attribute-list)
             (items item-list))
     :base-name trait)
    (:inherent-impl ((info node-info)
                     (attrs attribute-list)
                     (vis visibility-option)
                     (unsafe bool)
                     (generic-params generic-params-option)
                     (negative bool)
                     (type type)
                     (where-clause where-clause-option)
                     (inner-attrs attribute-list)
                     (items item-list))
     :base-name inherent-impl)
    (:trait-impl ((info node-info)
                  (attrs attribute-list)
                  (vis visibility-option)
                  (unsafe bool)
                  (generic-params generic-params-option)
                  (negative bool)
                  (trait type-path)
                  (type type-option)
                  (where-clause where-clause-option)
                  (inner-attrs attribute-list)
                  (items item-list))
     :base-name trait-impl)
    (:extern-block ((info node-info)
                    (attrs attribute-list)
                    (vis visibility-option)
                    (unsafe bool)
                    (abi abi-option)
                    (inner-attrs attribute-list)
                    (items item-list))
     :base-name extern-block)
    (:macro-invocation-semi ((info node-info)
                             (attrs attribute-list)
                             (invocation macro-invocation))
     :base-name macro-invocation-semi)
    (:macro-rules-definition ((info node-info)
                              (attrs attribute-list)
                              (name identifier)
                              (tree token-tree))
     :base-name macro-rules-definition)
    :pred itemp
    :base-case-override :macro-invocation-semi
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deflist item-list
    :short "Fixtype of lists of items."
    :elt-type item
    :true-listp t
    :elementp-of-nil nil
    :pred item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum function-param
    :short "Fixtype of function parameters."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('FunctionParam'), with a constructor for each of its forms:
       a @('FunctionParamPattern');
       @('...');
       and a type alone.
       Each has the outer attributes of the parameter.
       In a @('FunctionParamPattern'),
       a type that is absent stands for @('...'),
       which the rule allows after the colon."))
    (:function-param-pattern ((info node-info)
                              (attrs attribute-list)
                              (pattern pattern-no-top-alt)
                              (type type-option))
     :base-name function-param-pattern)
    (:variadic ((info node-info)
                (attrs attribute-list)))
    (:type ((info node-info)
            (attrs attribute-list)
            (type type)))
    :pred function-paramp
    :base-case-override :variadic
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist function-param-list
    :short "Fixtype of lists of function parameters."
    :elt-type function-param
    :true-listp t
    :elementp-of-nil nil
    :pred function-param-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum self-param
    :short "Fixtype of self parameters."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('SelfParam'), with a constructor for each of its forms,
       @('ShorthandSelf') and @('TypedSelf'),
       each with the outer attributes of the parameter.
       In a @('ShorthandSelf'),
       @('reference') says whether @('&') is written,
       and the lifetime is there only with @('&')."))
    (:shorthand-self ((info node-info)
                      (attrs attribute-list)
                      (reference bool)
                      (lifetime lifetime-option)
                      (mut bool))
     :base-name shorthand-self)
    (:typed-self ((info node-info)
                  (attrs attribute-list)
                  (mut bool)
                  (type type))
     :base-name typed-self)
    :pred self-paramp
    :base-case-override :shorthand-self
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption self-param-option
    self-param
    :short "Fixtype of optional self parameters."
    :pred self-param-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod struct-field
    :short "Fixtype of the fields of structs."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('StructField'):
       outer attributes, an optional visibility, a name, and a type."))
    ((info node-info)
     (attrs attribute-list)
     (vis visibility-option)
     (name identifier)
     (type type))
    :pred struct-fieldp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist struct-field-list
    :short "Fixtype of lists of fields of structs."
    :elt-type struct-field
    :true-listp t
    :elementp-of-nil nil
    :pred struct-field-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod tuple-field
    :short "Fixtype of the fields of tuple structs."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('TupleField'):
       outer attributes, an optional visibility, and a type."))
    ((info node-info)
     (attrs attribute-list)
     (vis visibility-option)
     (type type))
    :pred tuple-fieldp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist tuple-field-list
    :short "Fixtype of lists of fields of tuple structs."
    :elt-type tuple-field
    :true-listp t
    :elementp-of-nil nil
    :pred tuple-field-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod enum-item
    :short "Fixtype of the items of enumerations."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('EnumItem'):
       outer attributes, an optional visibility, a name,
       optional fields, which @(tsee enum-item-fields) gives,
       and the optional expression of @('EnumItemDiscriminant')."))
    ((info node-info)
     (attrs attribute-list)
     (vis visibility-option)
     (name identifier)
     (fields enum-item-fields-option)
     (discriminant expression-option))
    :pred enum-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deflist enum-item-list
    :short "Fixtype of lists of items of enumerations."
    :elt-type enum-item
    :true-listp t
    :elementp-of-nil nil
    :pred enum-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum enum-item-fields
    :short "Fixtype of the fields of the items of enumerations."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('EnumItemTuple | EnumItemStruct'),
       which @('EnumItem') writes after the name,
       with a constructor for each rule."))
    (:enum-item-tuple ((info node-info)
                       (fields tuple-field-list)
                       (final-comma bool))
     :base-name enum-item-tuple)
    (:enum-item-struct ((info node-info)
                        (fields struct-field-list)
                        (final-comma bool))
     :base-name enum-item-struct)
    :pred enum-item-fieldsp
    :base-case-override :enum-item-tuple
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption enum-item-fields-option
    enum-item-fields
    :short "Fixtype of optional fields of the items of enumerations."
    :pred enum-item-fields-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic parameters, where clauses, and trait bounds.

  (fty::defprod generic-params
    :short "Fixtype of generic parameters."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('GenericParams'): the parameters between @('<') and @('>'),
       and whether a comma follows the last one.
       It is also @('ForLifetimes'), @('for GenericParams'),
       where a component is said to hold the parameters after @('for')."))
    ((info node-info)
     (params generic-param-list)
     (final-comma bool))
    :pred generic-paramsp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption generic-params-option
    generic-params
    :short "Fixtype of optional generic parameters."
    :pred generic-params-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum generic-param
    :short "Fixtype of generic parameters."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('GenericParam'), with a constructor for each rule
       among which it chooses,
       @('LifetimeParam'), @('TypeParam'), and @('ConstParam'),
       each with the outer attributes of the parameter.")
     (xdoc::p
      "In a type parameter,
       bounds that are present, and have no element,
       stand for a colon with no bounds after it.
       The default of a const parameter is an expression:
       a block, a path of one identifier, a literal, or a negated literal,
       which a predicate says."))
    (:lifetime-param ((info node-info)
                      (attrs attribute-list)
                      (lifetime lifetime)
                      (bounds lifetime-bounds-option))
     :base-name lifetime-param)
    (:type-param ((info node-info)
                  (attrs attribute-list)
                  (name identifier)
                  (bounds type-param-bounds-option)
                  (default type-option))
     :base-name type-param)
    (:const-param ((info node-info)
                   (attrs attribute-list)
                   (name identifier)
                   (type type)
                   (default expression-option))
     :base-name const-param)
    :pred generic-paramp
    :base-case-override :lifetime-param
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist generic-param-list
    :short "Fixtype of lists of generic parameters."
    :elt-type generic-param
    :true-listp t
    :elementp-of-nil nil
    :pred generic-param-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod where-clause
    :short "Fixtype of where clauses."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('WhereClause'): its items,
       and whether a comma follows the last one."))
    ((info node-info)
     (items where-clause-item-list)
     (final-comma bool))
    :pred where-clausep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption where-clause-option
    where-clause
    :short "Fixtype of optional where clauses."
    :pred where-clause-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum where-clause-item
    :short "Fixtype of the items of where clauses."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('WhereClauseItem'), with a constructor for each rule
       among which it chooses.
       In a @('TypeBoundWhereClauseItem'),
       @('for-lifetimes') holds the parameters of @('ForLifetimes'),
       and the bounds have no element when none is written.")
     (xdoc::p
      "The constructor @('type-equality-where-clause-item')
       is for two types with @('=') or @('==') between them,
       which is not in the Reference:
       rustc's parser accepts it, and a later check rejects it.
       @('eq-eq') says whether @('==') is written."))
    (:lifetime-where-clause-item ((info node-info)
                                  (lifetime lifetime)
                                  (bounds lifetime-bounds))
     :base-name lifetime-where-clause-item)
    (:type-bound-where-clause-item ((info node-info)
                                    (for-lifetimes generic-params-option)
                                    (type type)
                                    (bounds type-param-bounds))
     :base-name type-bound-where-clause-item)
    (:type-equality-where-clause-item ((info node-info)
                                       (for-lifetimes generic-params-option)
                                       (left type)
                                       (eq-eq bool)
                                       (right type))
     :base-name type-equality-where-clause-item)
    :pred where-clause-itemp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist where-clause-item-list
    :short "Fixtype of lists of the items of where clauses."
    :elt-type where-clause-item
    :true-listp t
    :elementp-of-nil nil
    :pred where-clause-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod type-param-bounds
    :short "Fixtype of type parameter bounds."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('TypeParamBounds'): bounds separated by @('+'),
       and whether a @('+') follows the last one.
       Where a rule writes @('TypeParamBounds?'),
       bounds with no element stand for none.
       It can have no tokens,
       so it has no node information of its own."))
    ((bounds type-param-bound-list)
     (final-plus bool))
    :pred type-param-boundsp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption type-param-bounds-option
    type-param-bounds
    :short "Fixtype of optional type parameter bounds."
    :pred type-param-bounds-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum type-param-bound
    :short "Fixtype of type parameter bounds."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('TypeParamBound'),
       with a constructor for each rule among which it chooses:
       @('Lifetime'), @('TraitBound'), and @('UseBound').")
     (xdoc::p
      "In a trait bound,
       @('paren') says whether it is in parentheses,
       @('maybe') whether @('?') is written,
       and @('for-lifetimes') holds the parameters of @('ForLifetimes');
       at most one of the last two is there.
       A use bound has the arguments between @('<') and @('>'),
       and whether a comma follows the last one;
       @('paren') says whether it is in parentheses,
       which the Reference does not allow
       and rustc's parser accepts for the first bound
       of a trait object without @('dyn'), as in @('(use<'a>) + Send'),
       which a later check rejects."))
    (:lifetime ((lifetime lifetime)))
    (:trait-bound ((info node-info)
                   (paren bool)
                   (maybe bool)
                   (for-lifetimes generic-params-option)
                   (path type-path))
     :base-name trait-bound)
    (:use-bound ((info node-info)
                 (paren bool)
                 (args use-bound-generic-arg-list)
                 (final-comma bool))
     :base-name use-bound)
    :pred type-param-boundp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist type-param-bound-list
    :short "Fixtype of lists of type parameter bounds."
    :elt-type type-param-bound
    :true-listp t
    :elementp-of-nil nil
    :pred type-param-bound-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Patterns.

  (fty::defprod pattern
    :short "Fixtype of patterns."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('Pattern'):
       whether a @('|') is written before the first alternative,
       and the alternatives, which are one or more."))
    ((info node-info)
     (leading-bar bool)
     (alternatives pattern-no-top-alt-list))
    :pred patternp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist pattern-list
    :short "Fixtype of lists of patterns."
    :elt-type pattern
    :true-listp t
    :elementp-of-nil nil
    :pred pattern-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum pattern-no-top-alt
    :short "Fixtype of patterns without alternatives at the top."
    :long
    (xdoc::topstring
     (xdoc::p
      "This stands for the rules that choose these patterns:
       @('PatternNoTopAlt'), @('PatternWithoutRange'),
       and @('RangePattern').
       Its constructors are the rules among which they choose,
       with their names, except @('MacroInvocation'),
       which is the fixtype @(tsee macro-invocation)
       held by the constructor @('pattern-no-top-alt-macro-invocation').
       @('PathPattern') holds a @(tsee path-expression).")
     (xdoc::p
      "Some components record how the pattern is written:
       in a literal pattern, @('negative') says whether @('-') is written;
       in a reference pattern,
       @('and-and') says that @('&&') is written, which matches twice.
       In a struct pattern, @('et-cetera') says whether @('..') is written,
       and @('final-comma') whether a comma follows the last field
       when it is not."))
    (:literal-pattern ((info node-info)
                       (negative bool)
                       (literal literal))
     :base-name literal-pattern)
    (:identifier-pattern ((info node-info)
                          (ref bool)
                          (mut bool)
                          (name identifier)
                          (subpattern pattern-no-top-alt-option))
     :base-name identifier-pattern)
    (:wildcard-pattern ((info node-info))
     :base-name wildcard-pattern)
    (:rest-pattern ((info node-info))
     :base-name rest-pattern)
    (:reference-pattern ((info node-info)
                         (and-and bool)
                         (mut bool)
                         (pattern pattern-no-top-alt))
     :base-name reference-pattern)
    (:struct-pattern ((info node-info)
                      (path path-in-expression)
                      (fields struct-pattern-field-list)
                      (final-comma bool)
                      (et-cetera bool))
     :base-name struct-pattern)
    (:tuple-struct-pattern ((info node-info)
                            (path path-in-expression)
                            (items pattern-list)
                            (final-comma bool))
     :base-name tuple-struct-pattern)
    (:tuple-pattern ((info node-info)
                     (items pattern-list)
                     (final-comma bool))
     :base-name tuple-pattern)
    (:grouped-pattern ((info node-info)
                       (pattern pattern))
     :base-name grouped-pattern)
    (:slice-pattern ((info node-info)
                     (items pattern-list)
                     (final-comma bool))
     :base-name slice-pattern)
    (:path-pattern ((path path-expression))
     :base-name path-pattern)
    (:macro-invocation ((invocation macro-invocation)))
    (:range-exclusive-pattern ((info node-info)
                               (lower range-pattern-bound)
                               (upper range-pattern-bound))
     :base-name range-exclusive-pattern)
    (:range-inclusive-pattern ((info node-info)
                               (lower range-pattern-bound)
                               (upper range-pattern-bound))
     :base-name range-inclusive-pattern)
    (:range-from-pattern ((info node-info)
                          (lower range-pattern-bound))
     :base-name range-from-pattern)
    (:range-to-exclusive-pattern ((info node-info)
                                  (upper range-pattern-bound))
     :base-name range-to-exclusive-pattern)
    (:range-to-inclusive-pattern ((info node-info)
                                  (upper range-pattern-bound))
     :base-name range-to-inclusive-pattern)
    (:obsolete-range-pattern ((info node-info)
                              (lower range-pattern-bound)
                              (upper range-pattern-bound))
     :base-name obsolete-range-pattern)
    :pred pattern-no-top-altp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist pattern-no-top-alt-list
    :short "Fixtype of lists of patterns without alternatives at the top."
    :elt-type pattern-no-top-alt
    :true-listp t
    :elementp-of-nil nil
    :pred pattern-no-top-alt-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::defoption pattern-no-top-alt-option
    pattern-no-top-alt
    :short "Fixtype of optional patterns without alternatives at the top."
    :pred pattern-no-top-alt-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum range-pattern-bound
    :short "Fixtype of the bounds of range patterns."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('RangePatternBound'):
       a literal, with @('-') or not, or a path expression.
       The Reference's rule has character, byte, integer, and float literals,
       and @('-') only before the last two.
       rustc's parser reads any literal there, with @('-') or not,
       as in @('true..=false') and @('\"a\"..\"b\"'),
       and a later check rejects the others;
       we follow rustc's parser,
       so the literal can be @('true') or @('false')."))
    (:literal ((info node-info)
               (negative bool)
               (literal literal)))
    (:path-expression ((path path-expression)))
    :pred range-pattern-boundp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum struct-pattern-field
    :short "Fixtype of the fields of struct patterns."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('StructPatternField'),
       with a constructor for each of its three forms:
       a tuple index and a pattern,
       an identifier and a pattern,
       and an identifier alone (the shorthand),
       with @('ref') or not and with @('mut') or not.
       rustc's parser also reads a tuple index alone in the last form,
       as in @('S { 0 }') and @('S { ref 0 }'),
       and a later check rejects it;
       we follow rustc's parser, with a fourth constructor.
       Each has the outer attributes of the field."))
    (:tuple-index ((info node-info)
                   (attrs attribute-list)
                   (index tuple-index)
                   (pattern pattern)))
    (:identifier ((info node-info)
                  (attrs attribute-list)
                  (name identifier)
                  (pattern pattern)))
    (:shorthand ((info node-info)
                 (attrs attribute-list)
                 (ref bool)
                 (mut bool)
                 (name identifier)))
    (:tuple-index-shorthand ((info node-info)
                             (attrs attribute-list)
                             (ref bool)
                             (mut bool)
                             (index tuple-index)))
    :pred struct-pattern-fieldp
    :base-case-override :shorthand
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist struct-pattern-field-list
    :short "Fixtype of lists of fields of struct patterns."
    :elt-type struct-pattern-field
    :true-listp t
    :elementp-of-nil nil
    :pred struct-pattern-field-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Types.

  (fty::deftagsum type
    :short "Fixtype of types."
    :long
    (xdoc::topstring
     (xdoc::p
      "This stands for the rules that choose types:
       @('Type') and @('TypeNoBounds').
       Its constructors are the rules among which they choose,
       with their names, with these exceptions.
       @('TypePath'), which other rules use too,
       is the fixtype @(tsee type-path),
       held by the constructor @('type-type-path').
       @('MacroInvocation') is the fixtype @(tsee macro-invocation),
       held by the constructor @('type-macro-invocation').
       @('ImplTraitTypeOneBound') and @('TraitObjectTypeOneBound')
       are restrictions of @('ImplTraitType') and @('TraitObjectType')
       to one trait bound.
       The constructor @('typeof-type') is for @('typeof') and
       an expression in parentheses,
       which is not in the Reference:
       rustc's parser accepts it, and a later check rejects it,
       since @('typeof') is a reserved keyword.")
     (xdoc::p
      "Some components record how the type is written.
       In a trait object type, @('dyn') says whether @('dyn') is written.
       In a raw pointer type, @('mut') says @('mut') or @('const').
       In a reference type,
       @('and-and') says that @('&&') is written,
       which stands for two references,
       although the Reference's rule has only @('&').
       In a bare function type,
       @('for-lifetimes') holds the parameters of @('ForLifetimes').")
     (xdoc::p
      "The parameters of a bare function type are
       an optional self parameter, function parameters,
       and whether a comma follows the last one,
       as for a function (see @('function') in @(tsee item)).
       This follows rustc's parser,
       which parses them as it parses the parameters of a function,
       without requiring names.
       So it accepts @('...') with a name, or with no parameter before it,
       or with a comma after it, all of which rustc compiles,
       and patterns and self parameters, which a later check rejects.
       The Reference's @('MaybeNamedParam') and
       @('MaybeNamedFunctionParametersVariadic') are restrictions
       of these parameters."))
    (:parenthesized-type ((info node-info)
                          (type type))
     :base-name parenthesized-type)
    (:impl-trait-type ((info node-info)
                       (bounds type-param-bounds))
     :base-name impl-trait-type)
    (:trait-object-type ((info node-info)
                         (dyn bool)
                         (bounds type-param-bounds))
     :base-name trait-object-type)
    (:type-path ((path type-path)))
    (:tuple-type ((info node-info)
                  (elements type-list)
                  (final-comma bool))
     :base-name tuple-type)
    (:never-type ((info node-info))
     :base-name never-type)
    (:raw-pointer-type ((info node-info)
                        (mut bool)
                        (type type))
     :base-name raw-pointer-type)
    (:reference-type ((info node-info)
                      (and-and bool)
                      (lifetime lifetime-option)
                      (mut bool)
                      (type type))
     :base-name reference-type)
    (:array-type ((info node-info)
                  (type type)
                  (length expression))
     :base-name array-type)
    (:slice-type ((info node-info)
                  (type type))
     :base-name slice-type)
    (:inferred-type ((info node-info))
     :base-name inferred-type)
    (:qualified-path-in-type ((info node-info)
                              (qualified-path-type qualified-path-type)
                              (segments type-path-segment-list))
     :base-name qualified-path-in-type)
    (:bare-function-type ((info node-info)
                          (for-lifetimes generic-params-option)
                          (qualifiers function-type-qualifiers)
                          (self-param self-param-option)
                          (parameters function-param-list)
                          (final-comma bool)
                          (return-type type-option))
     :base-name bare-function-type)
    (:macro-invocation ((invocation macro-invocation)))
    (:typeof-type ((info node-info)
                   (expression expression))
     :base-name typeof-type)
    :pred typep
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist type-list
    :short "Fixtype of lists of types."
    :elt-type type
    :true-listp t
    :elementp-of-nil nil
    :pred type-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::defoption type-option
    type
    :short "Fixtype of optional types."
    :pred type-optionp
    :measure (two-nats-measure (acl2-count x) 1))


  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Paths.

  (fty::defprod path-in-expression
    :short "Fixtype of paths in expressions."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('PathInExpression'):
       whether it starts with @('::'), and its segments."))
    ((info node-info)
     (leading-colons bool)
     (segments path-expr-segment-list))
    :pred path-in-expressionp
    :measure (two-nats-measure (acl2-count x) 1))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod path-expr-segment
    :short "Fixtype of the segments of paths in expressions."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('PathExprSegment'):
       a path identifier segment, and optional generic arguments,
       which follow @('::').")
     (xdoc::p
      "The segment can have instead the arguments of a function trait,
       after @('::'), as in @('a::(u8)'),
       which is not in the Reference:
       rustc's parser accepts it, and a later check rejects it.
       At most one of @('generic-args') and @('type-path-fn') is there."))
    ((info node-info)
     (ident path-ident-segment)
     (generic-args generic-args-option)
     (type-path-fn type-path-fn-option))
    :pred path-expr-segmentp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::deflist path-expr-segment-list
    :short "Fixtype of lists of segments of paths in expressions."
    :elt-type path-expr-segment
    :true-listp t
    :elementp-of-nil nil
    :pred path-expr-segment-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum path-expression
    :short "Fixtype of path expressions."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('PathExpression'),
       with a constructor for each rule among which it chooses.
       @('PathInExpression'), which other rules use too,
       is the fixtype @(tsee path-in-expression),
       held by the constructor @('path-expression-path-in-expression').
       A @('QualifiedPathInExpression') has the qualified path type
       and the segments after it."))
    (:path-in-expression ((path path-in-expression)))
    (:qualified-path-in-expression ((info node-info)
                                    (qualified-path-type qualified-path-type)
                                    (segments path-expr-segment-list))
     :base-name qualified-path-in-expression)
    :pred path-expressionp
    :base-case-override :path-in-expression
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod qualified-path-type
    :short "Fixtype of qualified path types."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('QualifiedPathType'):
       a type, and the optional type path after @('as')."))
    ((info node-info)
     (type type)
     (trait type-path-option))
    :pred qualified-path-typep
    :measure (two-nats-measure (acl2-count x) 3))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod type-path
    :short "Fixtype of type paths."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('TypePath'):
       whether it starts with @('::'), and its segments."))
    ((info node-info)
     (leading-colons bool)
     (segments type-path-segment-list))
    :pred type-pathp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption type-path-option
    type-path
    :short "Fixtype of optional type paths."
    :pred type-path-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod type-path-segment
    :short "Fixtype of the segments of type paths."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('TypePathSegment'):
       a path identifier segment,
       and optional generic arguments or @('TypePathFn'),
       at most one of the two,
       with @('colons') saying whether @('::') is written before it."))
    ((info node-info)
     (ident path-ident-segment)
     (colons bool)
     (generic-args generic-args-option)
     (type-path-fn type-path-fn-option))
    :pred type-path-segmentp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::deflist type-path-segment-list
    :short "Fixtype of lists of segments of type paths."
    :elt-type type-path-segment
    :true-listp t
    :elementp-of-nil nil
    :pred type-path-segment-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod type-path-fn
    :short "Fixtype of the function arguments of type path segments."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('TypePathFn'), with @('TypePathFnInputs'):
       the types between the parentheses,
       whether a comma follows the last one,
       and the optional type after @('->')."))
    ((info node-info)
     (inputs type-list)
     (final-comma bool)
     (output type-option))
    :pred type-path-fnp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defoption type-path-fn-option
    type-path-fn
    :short "Fixtype of optional function arguments of type path segments."
    :pred type-path-fn-optionp
    :measure (two-nats-measure (acl2-count x) 3))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod generic-args
    :short "Fixtype of generic arguments."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('GenericArgs'): the arguments between @('<') and @('>'),
       and whether a comma follows the last one."))
    ((info node-info)
     (args generic-arg-list)
     (final-comma bool))
    :pred generic-argsp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defoption generic-args-option
    generic-args
    :short "Fixtype of optional generic arguments."
    :pred generic-args-optionp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum generic-arg
    :short "Fixtype of generic arguments."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('GenericArg'),
       with a constructor for each rule among which it chooses:
       @('Lifetime'), @('Type'), @('GenericArgsConst'),
       @('GenericArgsBinding'), and @('GenericArgsBounds').")
     (xdoc::p
      "A @('GenericArgsConst') holds an expression,
       which is a block, a literal, or a negated literal,
       as a predicate says.
       Its alternative @('SimplePathSegment') has no constructor:
       a segment is a type path of one segment,
       which is a type argument.")
     (xdoc::p
      "A @('GenericArgsBinding') or a @('GenericArgsBounds')
       has a segment of a type path
       where the Reference's rules have an identifier
       and optional generic arguments.
       This follows rustc's parser,
       which reads them as a type path of one segment:
       so @('::') can come before the generic arguments,
       as in @('Tr<A::<u8>: Send>'), which rustc compiles,
       and the segment can be a keyword such as @('Self'),
       or have the arguments of a function trait,
       which a later check rejects.
       The bounds of a @('GenericArgsBounds') can have no element,
       as in @('Iterator<Item:>'), which rustc compiles."))
    (:lifetime ((lifetime lifetime)))
    (:type ((type type)))
    (:generic-args-const ((expression expression))
     :base-name generic-args-const)
    (:generic-args-binding ((info node-info)
                            (segment type-path-segment)
                            (type type))
     :base-name generic-args-binding)
    (:generic-args-bounds ((info node-info)
                           (segment type-path-segment)
                           (bounds type-param-bounds))
     :base-name generic-args-bounds)
    :pred generic-argp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist generic-arg-list
    :short "Fixtype of lists of generic arguments."
    :elt-type generic-arg
    :true-listp t
    :elementp-of-nil nil
    :pred generic-arg-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Attributes.

  (fty::deftagsum attribute
    :short "Fixtype of attributes."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('InnerAttribute') and @('OuterAttribute'),
       each with its @('Attr'),
       and a doc comment, which stands for a @('doc') attribute
       of the same style:
       the Reference's rules for attributes do not include doc comments,
       and its chapter on comments says that they stand for attributes.
       A doc comment keeps what its token holds
       (see @(tsee token)),
       so that the token can be given back.
       Where a rule writes @('InnerAttribute*') or @('OuterAttribute*'),
       a list of these attributes has the attributes of that style."))
    (:inner-attribute ((info node-info)
                       (attr attr))
     :base-name inner-attribute)
    (:outer-attribute ((info node-info)
                       (attr attr))
     :base-name outer-attribute)
    (:doc-comment ((info node-info)
                   (style doc-style)
                   (block bool)
                   (content string)))
    :pred attributep
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist attribute-list
    :short "Fixtype of lists of attributes."
    :elt-type attribute
    :true-listp t
    :elementp-of-nil nil
    :pred attribute-listp
    :measure (two-nats-measure (acl2-count x) 0))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::defprod attr
    :short "Fixtype of the contents of attributes."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('Attr'):
       a simple path and an optional input,
       and whether they are written in @('unsafe( ... )')."))
    ((info node-info)
     (unsafe bool)
     (path simple-path)
     (input attr-input-option))
    :pred attrp
    :measure (two-nats-measure (acl2-count x) 2))

  ;;;;;;;;;;;;;;;;;;;;

  (fty::deftagsum attr-input
    :short "Fixtype of the inputs of attributes."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('AttrInput'): a delimited token tree,
       or @('=') and an expression.
       The token tree is a delimited one (see @(tsee token-tree))."))
    (:delim-token-tree ((tree token-tree)))
    (:expression ((info node-info)
                  (expression expression)))
    :pred attr-inputp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::defoption attr-input-option
    attr-input
    :short "Fixtype of optional inputs of attributes."
    :pred attr-input-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Macro invocations.

  (fty::defprod macro-invocation
    :short "Fixtype of macro invocations."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is @('MacroInvocation'):
       a path, @('!'), and a delimited token tree,
       which holds the delimiters and the argument of the invocation.
       It is an expression, a pattern, or a type,
       each of which has a constructor that holds it.
       The tree is a delimited one (see @(tsee token-tree)).")
     (xdoc::p
      "The path is a type path, where the Reference has a simple path:
       rustc's parser reads the path as it reads the paths of the place
       of the invocation, a type path in a type,
       and a path in an expression in an expression or a pattern,
       so that its segments can have generic arguments
       and the arguments of a function trait,
       which name resolution rejects.
       A type path holds both kinds of path,
       with @('::') written before the arguments of a segment or not.")
     (xdoc::p
      "The expansion of the invocation is not part of this fixtype yet."))
    ((info node-info)
     (path type-path)
     (tree token-tree))
    :pred macro-invocationp
    :measure (two-nats-measure (acl2-count x) 2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod crate
  :short "Fixtype of crates."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('Crate'): inner attributes and items.
     It is the abstract syntax of a source unit."))
  ((info node-info)
   (attrs attribute-list)
   (items item-list))
  :pred cratep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Basic structural check: the AST of "fn main() { let x = 1 + 2; }".
; (The operations on these fixtypes, with their own tests,
; are in abstract-syntax-operations.lisp.)

(assert-event
 (b* ((i (irr-node-info))
      (one (make-literal-expression
            :info i
            :attrs nil
            :literal (literal-lit
                      (lit-int (make-int-lit :radix (radix-dec)
                                             :digits "1"
                                             :suffix "")))))
      (two (make-literal-expression
            :info i
            :attrs nil
            :literal (literal-lit
                      (lit-int (make-int-lit :radix (radix-dec)
                                             :digits "2"
                                             :suffix "")))))
      (sum (make-arithmetic-or-logical-expression
            :info i
            :attrs nil
            :operator (arithmetic-or-logical-operator-add)
            :left one
            :right two))
      (x (make-identifier :info i :name "x" :raw nil :spelling "x"))
      (let-stmt (make-let-statement
                 :info i
                 :attrs nil
                 :pattern (make-identifier-pattern :info i
                                                   :ref nil
                                                   :mut nil
                                                   :name x
                                                   :subpattern nil)
                 :type nil
                 :expression sum
                 :else nil))
      (body (make-block-expression :info i
                                   :inner-attrs nil
                                   :statements (list let-stmt)
                                   :final-operand nil))
      (main (make-identifier :info i :name "main" :raw nil :spelling "main"))
      (fn (make-function :info i
                         :attrs nil
                         :vis nil
                         :qualifiers (make-function-qualifiers :const nil
                                                               :async nil
                                                               :safety nil
                                                               :extern nil
                                                               :abi nil)
                         :name main
                         :generic-params nil
                         :self-param nil
                         :parameters nil
                         :final-comma nil
                         :return-type nil
                         :where-clause nil
                         :body body)))
   (cratep (make-crate :info i :attrs nil :items (list fn)))))
