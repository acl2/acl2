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
(include-book "abstract-syntax-operations")
(include-book "token-tree-operations")

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grammaticality
  :parents (syntax-for-tools)
  :short "Which abstract syntax trees are grammatical."
  :long
  (xdoc::topstring
   (xdoc::p
    "Together with the token trees of abstract syntax trees
     (see @(see abstract-syntax-tokens)),
     the predicates here specify parsing:
     a parser is to return a grammatical tree
     whose token trees, glued as the lexer would glue them,
     are its input,
     and to return every grammatical tree from its token trees.
     The fixtypes of the abstract syntax allow more than the syntax of Rust;
     a tree is grammatical when the syntax allows it,
     with the shape that rustc's parser gives it.
     The grammar that these predicates go with is
     the syntactic grammar in @('grammar/syntactic-grammar.abnf').")
   (xdoc::p
    "A predicate checks conditions of three kinds:")
   (xdoc::ul
    (xdoc::li
     "What the rule of a constructor requires of its parts,
      where the fixtype allows more:
      for instance, a tuple type of one element has a comma after it,
      a trait bound does not have both @('?') and @('for'),
      and a list has a separator after its last element
      only if it has an element.")
    (xdoc::li
     "The rules that choose among the constructors of a fixtype,
      such as @('TypeNoBounds') among types,
      and the restrictions of a fixtype to some of its values,
      such as the expressions that a const generic argument can be.")
    (xdoc::li
     "The side conditions of the syntactic grammar,
      @('[SC17]') onward
      (@('[SC1]') to @('[SC16]') are those of the lexical grammar):
      where the rules are ambiguous,
      they say which reading is the tree, as rustc's parser decides,
      and they record where rustc's parser accepts less than the rules."))
   (xdoc::p
    "Some conditions depend on the place of a construct:
     on whether a type may have bounds there,
     and on the token trees that follow it.
     The predicates take the place as arguments.
     The token trees that follow a construct
     are those after it within the innermost delimited group
     that contains it, or within the whole input:
     the predicate of a construct computes them for its parts,
     from the token trees of the parts that come after
     (see @(see abstract-syntax-tokens))
     and from those that follow the construct.
     So the side condition @('[SC17]'),
     which says that a construct takes all that it can,
     is checked on what follows each construct:
     for instance, where a type may have bounds,
     a type path is not followed by @('+'),
     since the type would then be a trait object type
     whose first bound is the path.")
   (xdoc::p
    "The parser decides on the same tokens,
     so the functions that tell which tokens
     start the constructs of the grammar
     are here, and the parser uses them.")
   (xdoc::p
    "At this time,
     the predicates cover the constructs that the parser parses
     (see @(see parser)):
     paths, generic arguments and parameters, types, trait bounds,
     where clauses, attributes, patterns, expressions, blocks,
     statements, items, and crates."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tokens at the start of token trees.

(define next-token ((trees token-tree-listp))
  :returns (token tokenp)
  :short "The first token tree, if it is a leaf;
          a token that no rule writes otherwise."
  :long
  (xdoc::topstring
   (xdoc::p
    "The token returned when the first tree is not a leaf
     is the punctuation token @('~'),
     which no rule of the syntax writes,
     so that tests on it fail."))
  (if (and (consp trees)
           (token-tree-case (car trees) :leaf))
      (token+span->token (token-tree-leaf->token (car trees)))
    (token-punct "~")))

(define next-keyword-p ((name stringp) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a keyword."
  (equal (next-token trees) (token-keyword name))
  ///
  (defrule leaf-when-next-keyword-p
    (implies (next-keyword-p name trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)))
    :rule-classes :forward-chaining
    :enable next-token))

(define next-punct-p ((value stringp) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a punctuation token."
  (and (equal (next-token trees) (token-punct value))
       (not (equal (str-fix value) "~")))
  ///
  (defrule leaf-when-next-punct-p
    (implies (next-punct-p value trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)))
    :rule-classes :forward-chaining
    :enable next-token))

(define next-ident-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is an identifier."
  (token-case (next-token trees) :ident)
  ///
  (defrule leaf-when-next-ident-p
    (implies (next-ident-p trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)
                  (equal (token-kind (next-token trees)) :ident)))
    :rule-classes :forward-chaining
    :enable next-token))

(define next-ident-named-p ((name stringp) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a non-raw identifier
          with a given name, such as a weak keyword."
  (b* ((token (next-token trees)))
    (and (token-case token :ident)
         (not (token-ident->raw token))
         (equal (token-ident->name token) (str-fix name))))
  ///
  (defrule leaf-when-next-ident-named-p
    (implies (next-ident-named-p name trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)))
    :rule-classes :forward-chaining
    :enable next-token))

(define next-lifetime-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a lifetime."
  (token-case (next-token trees) :lifetime)
  ///
  (defrule leaf-when-next-lifetime-p
    (implies (next-lifetime-p trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)
                  (equal (token-kind (next-token trees)) :lifetime)))
    :rule-classes :forward-chaining
    :enable next-token))

(define next-lit-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a literal."
  (token-case (next-token trees) :lit)
  ///
  (defrule leaf-when-next-lit-p
    (implies (next-lit-p trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)
                  (equal (token-kind (next-token trees)) :lit)))
    :rule-classes :forward-chaining
    :enable next-token))

(define next-doc-comment-p ((style doc-stylep) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a doc comment of a given style."
  (b* ((token (next-token trees)))
    (and (token-case token :doc-comment)
         (equal (token-doc-comment->style token) (doc-style-fix style))))
  ///
  (defrule leaf-when-next-doc-comment-p
    (implies (next-doc-comment-p style trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)
                  (equal (token-kind (next-token trees)) :doc-comment)))
    :rule-classes :forward-chaining
    :enable next-token))

(define next-group-p ((delim delimp) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token tree is a delimited group
          with a given delimiter."
  (and (consp trees)
       (token-tree-case (car trees) :delimited)
       (equal (token-tree-delimited->delim (car trees))
              (delim-fix delim)))
  ///
  (defrule delimited-when-next-group-p
    (implies (next-group-p delim trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :delimited)))
    :rule-classes :forward-chaining))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tokens that start constructs.

(define next-path-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token can start a path
          that is not qualified."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('::'), an identifier, or one of
     @('super'), @('self'), @('Self'), and @('crate')."))
  (or (next-punct-p "::" trees)
      (next-ident-p trees)
      (next-keyword-p "super" trees)
      (next-keyword-p "self" trees)
      (next-keyword-p "Self" trees)
      (next-keyword-p "crate" trees)))

(define next-path-ident-segment-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a path identifier segment."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an identifier, or one of
     @('super'), @('self'), @('Self'), and @('crate').
     The segment @('$crate') is not in source text,
     where rustc's parser rejects it (see @(tsee path-ident-segment))."))
  (or (next-ident-p trees)
      (next-keyword-p "super" trees)
      (next-keyword-p "self" trees)
      (next-keyword-p "Self" trees)
      (next-keyword-p "crate" trees)))

(define outer-attribute-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if an outer attribute starts the token trees:
          @('#') and a bracketed group, or an outer doc comment."
  (or (next-doc-comment-p (doc-style-outer) trees)
      (and (next-punct-p "#" trees)
           (next-group-p (delim-bracket) (cdr trees)))))

(define inner-attribute-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if an inner attribute starts the token trees:
          @('#'), @('!'), and a bracketed group, or an inner doc comment."
  (or (next-doc-comment-p (doc-style-inner) trees)
      (and (next-punct-p "#" trees)
           (next-punct-p "!" (cdr trees))
           (next-group-p (delim-bracket) (cddr trees)))))

(define attribute-start-p ((style doc-stylep) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if an attribute of a given style starts the token trees."
  (doc-style-case style
                  :outer (outer-attribute-start-p trees)
                  :inner (inner-attribute-start-p trees)))

(define next-qpath-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token can start a qualified path:
          @('<') or @('<<')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_qpath_start').
     A type that starts with another token beginning with @('<')
     cannot be parsed, since the rest of the token cannot start a type."))
  (or (next-punct-p "<" trees)
      (next-punct-p "<<" trees)))

(define next-angle-args-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token can start generic arguments
          after a path segment: @('<'), @('<<'), or @('<-')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the tokens that start arguments in rustc's parser,
     besides @('('), which starts the arguments of a function trait.
     A @('<-') gives its @('<') to the arguments
     and leaves @('-'), which starts a negative literal.
     Neither @('<=') nor @('<<=') starts arguments,
     so that @('x as u8 <= y') is a comparison."))
  (or (next-punct-p "<" trees)
      (next-punct-p "<<" trees)
      (next-punct-p "<-" trees)))

(define next-literal-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a literal, @('true'), or @('false')."
  (or (next-lit-p trees)
      (next-keyword-p "true" trees)
      (next-keyword-p "false" trees)))

(define next-range-op-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is @('..'), @('..='), or @('...'),
          which come after the lower bound of a range pattern."
  (or (next-punct-p ".." trees)
      (next-punct-p "..=" trees)
      (next-punct-p "..." trees)))

(define range-end-token-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token starts the upper bound of a range pattern,
          as rustc's parser decides, other than at a group in parentheses."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee range-end-start-p)."))
  (or (next-path-start-p trees)
      (next-qpath-start-p trees)
      (next-literal-start-p trees)
      (next-punct-p "-" trees)
      (next-punct-p "." trees)
      (next-lifetime-p trees)
      (and (next-keyword-p "const" trees)
           (next-group-p (delim-brace) (cdr trees)))))

(define range-end-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token trees start the upper bound
          of a range pattern, as rustc's parser decides."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_pat_range_end_start'),
     on which rustc's parser decides
     whether @('..') is a rest pattern
     or starts a range pattern without a lower bound,
     and whether a range pattern has an upper bound.
     It holds at a token that can start a bound:
     a token that can start a path, a literal,
     @('true'), @('false'), or @('-').
     It also holds at tokens where rustc's parser reads a bound
     in order to report an error [SC23]:
     @('.'), a lifetime,
     @('const') before a block (an unstable feature),
     and a group in parentheses that starts with one of these tokens."))
  (or (range-end-token-start-p trees)
      (and (next-group-p (delim-paren) trees)
           (range-end-token-start-p
            (token-tree-delimited->trees (car trees))))))

(define identifier-pattern-end-p ((follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees that follow an identifier
          at the start of a pattern leave it an identifier pattern,
          as rustc's parser decides."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the test after the identifier in rustc's @('can_be_ident_pat').
     A group in parentheses or in braces,
     @('..'), @('..='), @('...'), @('::'), and @('!')
     make the identifier the start of a path:
     the path of a tuple struct pattern, of a struct pattern,
     the lower bound of a range pattern, a longer path,
     and the path of a macro invocation.
     Other tokens leave it an identifier pattern."))
  (not (or (next-group-p (delim-paren) follow)
           (next-group-p (delim-brace) follow)
           (next-range-op-p follow)
           (next-punct-p "::" follow)
           (next-punct-p "!" follow))))

(define binary-op-precedence ((trees token-tree-listp))
  :returns (prec natp :rule-classes :type-prescription)
  :short "Precedence of the binary operator at the start of the token trees,
          as rustc's parser reads it, or 0 if there is none."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('AssocOp::from_token') with the precedences
     of @(tsee expression-precedence):
     2 for @('=') and the compound assignment operators,
     3 for the range operators, 4 for @('||'), 5 for @('&&'),
     6 for the comparison operators, 7 for @('|'), 8 for @('^'),
     9 for @('&'), 10 for the shift operators, 11 for @('+') and @('-'),
     12 for @('*'), @('/'), and @('%'), and 13 for @('as').
     rustc's parser also reads @('...') as a range operator
     and @('<-') as @('<'), and reports an error at them [SC23]."))
  (b* ((token (next-token trees)))
    (cond ((token-case token :punct)
           (b* ((value (token-punct->value token)))
             (cond ((member-equal value '("=" "+=" "-=" "*=" "/=" "%=" "^="
                                          "&=" "|=" "<<=" ">>="))
                    2)
                   ((member-equal value '(".." "..=" "...")) 3)
                   ((equal value "||") 4)
                   ((equal value "&&") 5)
                   ((member-equal value '("==" "!=" "<" ">" "<=" ">=" "<-")) 6)
                   ((equal value "|") 7)
                   ((equal value "^") 8)
                   ((equal value "&") 9)
                   ((member-equal value '("<<" ">>")) 10)
                   ((member-equal value '("+" "-")) 11)
                   ((member-equal value '("*" "/" "%")) 12)
                   (t 0))))
          ((equal token (token-keyword "as")) 13)
          (t 0))))

(define binary-op-within-p ((bound natp) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees start with a binary operator
          whose precedence is at least @('bound'),
          which a loop of rustc's precedence climbing with that bound takes."
  (b* ((prec (binary-op-precedence trees)))
    (and (posp prec)
         (<= (lnfix bound) prec)))
  ///
  (defrule leaf-when-binary-op-within-p
    (implies (binary-op-within-p bound trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)))
    :rule-classes :forward-chaining
    :enable (binary-op-precedence next-token)))

(define keyword-expression-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is a keyword that can start an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the keywords of rustc's @('ident_can_begin_expr'):
     the keywords of paths,
     and those that start expressions or that rustc's parser reads there."))
  (b* ((token (next-token trees)))
    (and (token-case token :keyword)
         (member-equal (token-keyword->name token)
                       '("self" "super" "crate" "Self"
                         "async" "do" "box" "break" "const" "continue" "false"
                         "for" "gen" "if" "let" "loop" "match" "move" "return"
                         "true" "try" "unsafe" "while" "yield" "static"))
         t)))

(define expression-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token can start an expression,
          as rustc's parser decides."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('can_begin_expr'):
     an identifier, a keyword that can start an expression
     (see @(tsee keyword-expression-start-p)),
     a group, a literal, a lifetime,
     or one of @('!'), @('-'), @('*'), @('|'), @('||'), @('&'), @('&&'),
     @('..'), @('...'), @('..='), @('<'), @('<<'), @('::'), and @('#')."))
  (or (next-ident-p trees)
      (keyword-expression-start-p trees)
      (and (consp trees)
           (token-tree-case (car trees) :delimited))
      (next-lit-p trees)
      (next-lifetime-p trees)
      (and (token-case (next-token trees) :punct)
           (member-equal (token-punct->value (next-token trees))
                         '("!" "-" "*" "|" "||" "&" "&&" ".." "..." "..="
                           "<" "<<" "::" "#"))
           t)))

(define range-rhs-start-p ((trees token-tree-listp) (no-struct booleanp))
  :returns (yes/no booleanp)
  :short "Check if the next token starts the upper bound of a range expression,
          as rustc's parser decides."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_at_start_of_range_notation_rhs'):
     a token that can start an expression
     (see @(tsee expression-start-p)),
     except a group in braces where a struct expression is not allowed,
     as in @('for i in 1.. {}'), where the group is the loop's body."))
  (and (expression-start-p trees)
       (not (and no-struct
                 (next-group-p (delim-brace) trees)))))

(define postfix-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees start a postfix operator,
          as the loop of rustc's @('parse_expr_dot_or_call_with') decides:
          @('?'), @('.'), @('->'), or a group in parentheses or brackets."
  :long
  (xdoc::topstring
   (xdoc::p
    "The loop takes @('->') as a misspelled @('.'),
     and reports an error there [SC23].
     rustc's parser also reads a postfix operator after a cast,
     and reports an error there [SC23], as in @('x as u8.0')."))
  (or (next-punct-p "?" trees)
      (next-punct-p "." trees)
      (next-punct-p "->" trees)
      (next-group-p (delim-paren) trees)
      (next-group-p (delim-bracket) trees)))

(define empty-paren-group-next-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token tree is a group in parentheses
          with nothing in it."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('recover_from_await_method_call') rejects it after @('.await'),
     as in @('x.await()') [SC23]; with something in it,
     it is the arguments of a call of the await expression."))
  (and (next-group-p (delim-paren) trees)
       (endp (token-tree-delimited->trees (car trees)))))

(define complete-postfix-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees start a postfix operator
          that the loop of rustc's @('parse_expr_dot_or_call_with') takes
          after an expression with a block that starts a statement:
          @('?'), @('.'), or @('->')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The loop takes these before it checks
     whether its operand ends the statement
     (rustc's @('expr_is_complete'), see @(tsee expression-complete-p)),
     and a call or an index after,
     so a group in parentheses or brackets after such an expression
     starts the next statement, as in @('{} (1)')."))
  (or (next-punct-p "?" trees)
      (next-punct-p "." trees)
      (next-punct-p "->" trees)))

(define unambiguous-continuation-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees start an operator
          at which rustc's parser reports an error
          after an expression with a block that starts a statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('can_continue_expr_unambiguously'):
     @('='), @('^'), @('/'), @('%'), @('>>'), @('<='), @('>'), @('>='),
     the compound assignment operators, and @('as'),
     as in @('{ 42 } / 2') [SC23].
     At another operator, rustc's parser ends the statement
     after the expression with a block,
     and the operator starts the next one,
     as in @('{ 42 } - 1'), which is @('{ 42 }') followed by @('-1')."))
  (or (and (token-case (next-token trees) :punct)
           (member-equal (token-punct->value (next-token trees))
                         '("=" "^" "/" "%" ">>" "<=" ">" ">="
                           "+=" "-=" "*=" "/=" "%=" "^=" "&=" "|=" "<<=" ">>="))
           t)
      (next-keyword-p "as" trees)))

(define not-negation-follow-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token, after the identifier @('not'),
          makes rustc's parser read @('not') as a misspelled @('!')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the tokens of rustc's @('is_mistaken_not_ident_negation')
     that can start an expression and cannot continue one:
     an identifier,
     a keyword that can start an expression
     (see @(tsee keyword-expression-start-p)),
     a literal, and @('#').
     rustc's parser reports an error at @('not') followed by one [SC23]."))
  (or (next-ident-p trees)
      (keyword-expression-start-p trees)
      (next-lit-p trees)
      (next-punct-p "#" trees)))

(define next-ident-or-keyword-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is an identifier, a keyword, or @('_'),
          which are the identifier tokens of rustc's lexer."
  (or (next-ident-p trees)
      (token-case (next-token trees) :keyword)
      (next-punct-p "_" trees)))

(define struct-certainly-not-block-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees in a group in braces
          start with an identifier token followed by @(',') or @(':'),
          which cannot start a block."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_certainly_not_a_block'),
     where an identifier token is an identifier, a keyword, or @('_')
     (see @(tsee next-ident-or-keyword-p)).
     Where a struct expression is not allowed,
     rustc's parser reads a path followed by such a group
     as a struct expression, and reports an error [SC23]."))
  (and (next-ident-or-keyword-p trees)
       (or (next-punct-p "," (cdr trees))
           (next-punct-p ":" (cdr trees)))))

(define async-block-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees start an async block:
          @('async'), optionally @('move'), and a group in braces."
  (and (next-keyword-p "async" trees)
       (or (next-group-p (delim-brace) (cdr trees))
           (and (next-keyword-p "move" (cdr trees))
                (next-group-p (delim-brace) (cddr trees))))))

(define break-label-recovery-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if the operand of a @('break') is a path of one segment,
          without @('::') before it and without arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser reads such an operand followed by an expression
     as a label without @(''') and an operand,
     and reports an error [SC23]."))
  (and (expression-case x :path-expression)
       (b* ((path (expression-path-expression->path x)))
         (and (path-expression-case path :path-in-expression)
              (b* (((path-in-expression p)
                    (path-expression-path-in-expression->path path)))
                (and (not p.leading-colons)
                     (consp p.segments)
                     (endp (cdr p.segments))
                     (b* (((path-expr-segment seg) (car p.segments)))
                       (and (not seg.generic-args)
                            (not seg.type-path-fn)))))))))

(define label-okp ((label lifetime-optionp))
  :returns (yes/no booleanp)
  :short "Check that a label, if there is one,
          is not @(''static') or @(''_')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A label is written as a lifetime token.
     rustc's parser reports a label that is @(''static') or @(''_'),
     which are lifetimes only [SC23];
     a raw one, as in @(''r#static'), is a label.
     rustc's parser also reports a label, like a lifetime,
     whose name is a keyword of the edition [SC31]:
     that is not checked here, where the edition is not known,
     but on the tree that the parser returns
     (see @(see reserved-lifetimes))."))
  (lifetime-option-case
   label
   :none t
   :some (b* (((lifetime label) label.val))
           (or label.raw
               (not (member-equal label.name '("static" "_")))))))

(define next-plus-like-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is @('+') or @('+=')."
  (or (next-punct-p "+" trees)
      (next-punct-p "+=" trees)))

(define next-bound-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token can start a type parameter bound."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('can_begin_bound') without the tokens
     of unstable features (@('!'), @('~'), @('const'), @('async')):
     a path, a lifetime, @('?'), @('for'), @('('), or @('use')."))
  (or (next-path-start-p trees)
      (next-lifetime-p trees)
      (next-punct-p "?" trees)
      (next-keyword-p "for" trees)
      (next-group-p (delim-paren) trees)
      (next-keyword-p "use" trees)))

(define next-type-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token can start a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('can_begin_type'):
     a path, a qualified path, a parenthesized or bracketed group,
     @('!'), @('*'), @('&'), @('&&'), @('?'), @('_'), a lifetime,
     or one of the keywords
     @('for'), @('impl'), @('fn'), @('unsafe'), @('extern'), @('typeof'),
     and @('dyn')."))
  (or (next-path-start-p trees)
      (next-qpath-start-p trees)
      (next-group-p (delim-paren) trees)
      (next-group-p (delim-bracket) trees)
      (next-punct-p "!" trees)
      (next-punct-p "*" trees)
      (next-punct-p "&" trees)
      (next-punct-p "&&" trees)
      (next-punct-p "?" trees)
      (next-punct-p "_" trees)
      (next-lifetime-p trees)
      (next-keyword-p "for" trees)
      (next-keyword-p "impl" trees)
      (next-keyword-p "fn" trees)
      (next-keyword-p "unsafe" trees)
      (next-keyword-p "extern" trees)
      (next-keyword-p "typeof" trees)
      (next-keyword-p "dyn" trees)))

(define next-bounds-continue-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token makes rustc's parser read a bound,
          where bounds start or after a @('+')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the test of the loop of rustc's
     @('parse_generic_bounds_common'),
     with the recovery that rustc's parser makes outside macro patterns
     [SC23]:
     a token that can start a bound (see @(tsee next-bound-start-p)),
     a token that can start a type (see @(tsee next-type-start-p)),
     or a keyword other than @('where').
     rustc's parser then reads a bound, and fails if there is none,
     so that, for instance, @('impl') is not followed by @('as').
     Of the tokens that start only the bounds of unstable features,
     the keywords @('const') and @('async') are keywords,
     and @('~') is left out, since no rule writes it."))
  (or (next-bound-start-p trees)
      (next-type-start-p trees)
      (and (token-case (next-token trees) :keyword)
           (not (next-keyword-p "where" trees)))))

(define isolated-self-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is @('self'),
          not followed by @('::')."
  (and (next-keyword-p "self" trees)
       (not (next-punct-p "::" (cdr trees))))
  ///
  (defrule leaf-when-isolated-self-p
    (implies (isolated-self-p trees)
             (and (consp trees)
                  (equal (token-tree-kind (car trees)) :leaf)))
    :rule-classes :forward-chaining))

(define self-param-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if a self parameter starts the token trees,
          after its outer attributes."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the forms of rustc's @('parse_self_param'):
     @('self'), @('mut self'),
     and @('&') with an optional lifetime and an optional @('mut')
     before @('self'),
     where @('self') is not followed by @('::').
     rustc's parser also takes @('*self'), @('*mut self'),
     and @('*const self') for self parameters, which are errors,
     so they are here too."))
  (b* ((after-and (if (next-lifetime-p (cdr trees))
                      (cddr trees)
                    (cdr trees))))
    (or (isolated-self-p trees)
        (and (next-keyword-p "mut" trees)
             (isolated-self-p (cdr trees)))
        (and (next-punct-p "&" trees)
             (or (isolated-self-p after-and)
                 (and (next-keyword-p "mut" after-and)
                      (isolated-self-p (cdr after-and)))))
        (and (next-punct-p "*" trees)
             (or (isolated-self-p (cdr trees))
                 (and (or (next-keyword-p "mut" (cdr trees))
                          (next-keyword-p "const" (cdr trees)))
                      (isolated-self-p (cddr trees))))))))

(define next-ident-like-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is an identifier, a keyword, or @('_'),
          which are all identifier tokens in rustc's parser."
  (or (next-ident-p trees)
      (token-case (next-token trees) :keyword)
      (next-punct-p "_" trees)))

(define named-param-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if a parameter of a function pointer type
          starts with a pattern and a colon."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_named_param'):
     an optional @('&'), @('&&'), or @('mut'),
     then an identifier token (see @(tsee next-ident-like-p)),
     then @(':')."))
  (b* ((trees1 (if (or (next-punct-p "&" trees)
                       (next-punct-p "&&" trees)
                       (next-keyword-p "mut" trees))
                   (cdr trees)
                 trees)))
    (and (next-ident-like-p trees1)
         (next-punct-p ":" (cdr trees1)))))

(define generics-over-qpath-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if a @('<') at the start of the token trees
          starts generic parameters, not a qualified path,
          as rustc's parser decides."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('choose_generics_over_qpath'):
     @('<') followed by @('#') or @('>'),
     or by a lifetime, an identifier, a keyword, or @('_')
     that is followed by @('>'), @(','), @(':'), @('='), or @('?'),
     or by @('const').
     After @('where'), generic parameters are an error,
     so @('where <T>::A: Copy') is rejected."))
  (b* (((unless (next-punct-p "<" trees)) nil)
       (trees1 (cdr trees))
       (token1 (next-token trees1))
       (trees2 (cdr trees1)))
    (or (next-punct-p "#" trees1)
        (next-punct-p ">" trees1)
        (next-keyword-p "const" trees1)
        (and (or (next-lifetime-p trees1)
                 (next-ident-p trees1)
                 (token-case token1 :keyword)
                 (next-punct-p "_" trees1))
             (or (next-punct-p ">" trees2)
                 (next-punct-p "," trees2)
                 (next-punct-p ":" trees2)
                 (next-punct-p "=" trees2)
                 (next-punct-p "?" trees2))))))

(define skip-outer-attributes ((trees token-tree-listp))
  :returns (rest token-tree-listp)
  :short "The token trees after the outer attributes at their start."
  (cond ((next-doc-comment-p (doc-style-outer) trees)
         (skip-outer-attributes (cdr trees)))
        ((and (next-punct-p "#" trees)
              (next-group-p (delim-bracket) (cdr trees)))
         (skip-outer-attributes (cddr trees)))
        (t (token-tree-list-fix trees)))
  :measure (len trees))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tokens that start items.

(define fn-qualifier-keyword-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token is @('const'), @('async'), @('unsafe'),
          or @('extern'),
          the qualifiers of functions that are reserved keywords."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('check_fn_front_matter') also has @('gen'),
     a keyword of the edition 2024
     whose functions are an unstable feature,
     and @('safe'), which is not reserved."))
  (or (next-keyword-p "const" trees)
      (next-keyword-p "async" trees)
      (next-keyword-p "unsafe" trees)
      (next-keyword-p "extern" trees)))

(define unsafe-extern-block-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start an extern block with @('unsafe'):
          @('unsafe'), @('extern'), an optional literal,
          and a group in braces."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_unsafe_foreign_mod').
     The literal is the ABI, which is a string literal
     in an extern block that rustc's parser accepts."))
  (and (next-keyword-p "unsafe" trees)
       (next-keyword-p "extern" (cdr trees))
       (next-group-p (delim-brace)
                     (if (next-lit-p (cddr trees))
                         (cdddr trees)
                       (cddr trees)))))

(define fn-front-matter-p ((pub booleanp) (trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start a function, where an item can start,
          after a visibility that is @('pub') if @('pub') holds."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('check_fn_front_matter'):
     @('fn');
     a qualifier (see @(tsee fn-qualifier-keyword-p)) or @('safe'),
     followed by @('fn') or by a qualifier,
     unless the tokens start an extern block with @('unsafe')
     (see @(tsee unsafe-extern-block-start-p));
     or @('extern'), a literal, and @('fn').")
   (xdoc::p
    "Where no item starts,
     after no visibility or a visibility other than @('pub'),
     rustc's parser looks again for keywords written in the wrong case,
     and then reads @('safe') after a qualifier as a qualifier too,
     although it is not reserved.
     So @('async') followed by @('safe') starts a function there,
     as in @('async safe fn f() {}')
     (and @('const') followed by @('safe') starts a constant item,
     which is then an error).
     After @('pub'), rustc's parser reports a missing keyword instead."))
  (b* ((qualifier (or (fn-qualifier-keyword-p trees)
                      (next-ident-named-p "safe" trees))))
    (or (next-keyword-p "fn" trees)
        (and qualifier
             (or (next-keyword-p "fn" (cdr trees))
                 (and (fn-qualifier-keyword-p (cdr trees))
                      (not (unsafe-extern-block-start-p trees)))))
        (and (next-keyword-p "extern" trees)
             (next-lit-p (cdr trees))
             (next-keyword-p "fn" (cddr trees)))
        (and (not pub)
             (next-keyword-p "async" trees)
             (next-ident-named-p "safe" (cdr trees))))))

(define static-item-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start a static item."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_static_global'):
     @('static') not followed by @('move'), @('use'), @('|'), or @('||'),
     which start a closure;
     or @('unsafe') or @('safe') followed by @('static')."))
  (if (next-keyword-p "static" trees)
      (not (or (next-keyword-p "move" (cdr trees))
               (next-keyword-p "use" (cdr trees))
               (next-punct-p "|" (cdr trees))
               (next-punct-p "||" (cdr trees))))
    (and (or (next-keyword-p "unsafe" trees)
             (next-ident-named-p "safe" trees))
         (next-keyword-p "static" (cdr trees)))))

(define constant-item-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start a constant item:
          @('const') not followed by a group in braces,
          which makes a const block,
          nor by @('move'), @('use'), @('static'), @('|'), or @('||'),
          which start a closure."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('parse_constness') where it reads an item,
     with its @('check_const_closure')."))
  (and (next-keyword-p "const" trees)
       (not (or (next-group-p (delim-brace) (cdr trees))
                (next-keyword-p "move" (cdr trees))
                (next-keyword-p "use" (cdr trees))
                (next-keyword-p "static" (cdr trees))
                (next-punct-p "|" (cdr trees))
                (next-punct-p "||" (cdr trees))))))

(define use-declaration-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start a use declaration:
          @('use') not followed by a closure,
          with or without @('move') or @('async') before it
          (rustc's @('is_use_closure'))."
  (and (next-keyword-p "use" trees)
       (b* ((after (if (or (next-keyword-p "move" (cdr trees))
                           (next-keyword-p "async" (cdr trees)))
                       (cddr trees)
                     (cdr trees))))
         (not (or (next-punct-p "|" after)
                  (next-punct-p "||" after))))))

(define union-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start a union:
          @('union') followed by an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('union') is a weak keyword, an identifier token,
     which starts a union when an identifier follows it
     (rustc's @('is_kw_followed_by_ident'))."))
  (and (next-ident-named-p "union" trees)
       (next-ident-p (cdr trees))))

(define macro-rules-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start a @('macro_rules!') definition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_macro_rules_item'):
     @('macro_rules') followed by an identifier token
     (see @(tsee next-ident-like-p)),
     with @('!') between them or not;
     without @('!'), it is an error."))
  (and (next-ident-named-p "macro_rules" trees)
       (or (next-ident-like-p (cdr trees))
           (and (next-punct-p "!" (cdr trees))
                (next-ident-like-p (cddr trees))))))

(define path-start-item-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if tokens that can start a path start an item
          where rustc's parser reads a statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_path_start_item'):
     a union (see @(tsee union-start-p));
     @('reuse') followed by a token that starts a path other than @('::'),
     and @('auto') followed by @('trait'),
     which start items of unstable features;
     and a @('macro_rules!') definition
     (see @(tsee macro-rules-start-p))."))
  (or (union-start-p trees)
      (and (next-ident-named-p "reuse" trees)
           (or (next-path-ident-segment-p (cdr trees))
               (next-qpath-start-p (cdr trees))))
      (and (next-ident-named-p "auto" trees)
           (next-keyword-p "trait" (cdr trees)))
      (macro-rules-start-p trees)))

(define path-statement-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if rustc's parser reads a statement that starts,
          after its outer attributes, with these tokens
          as one that starts with a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "In rustc's @('parse_stmt_without_recovery'),
     a statement that starts with a token that can start a path,
     but not a qualified path,
     and that does not start an item (see @(tsee path-start-item-p)),
     is a macro invocation statement or an expression statement:
     rustc's parser reads it so before it looks for an item.
     So an item in a block does not start so,
     as @('safe fn f() {}') does,
     which is an error in a block and not in a module."))
  (and (next-path-start-p trees)
       (not (path-start-item-p trees))))

(define statement-item-start-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next tokens start an item,
          where rustc's parser reads a statement
          that does not start with a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the starts of the items of rustc's @('parse_item_kind'):
     @('pub'), which starts a visibility;
     a use declaration, a function, @('extern')
     (an extern crate, an extern block, or a function),
     an extern block with @('unsafe'), a static item, a constant item,
     a trait, an implementation, a module, a type alias,
     an enumeration, a struct, a union,
     and a @('macro_rules!') definition.
     rustc's parser also reads items of unstable features there,
     whose starts these are not."))
  (or (next-keyword-p "pub" trees)
      (use-declaration-start-p trees)
      (fn-front-matter-p nil trees)
      (next-keyword-p "extern" trees)
      (unsafe-extern-block-start-p trees)
      (static-item-start-p trees)
      (constant-item-start-p trees)
      (next-keyword-p "trait" trees)
      (and (next-keyword-p "unsafe" trees)
           (or (next-keyword-p "trait" (cdr trees))
               (next-keyword-p "impl" (cdr trees))
               (next-keyword-p "mod" (cdr trees))))
      (next-keyword-p "impl" trees)
      (next-keyword-p "mod" trees)
      (next-keyword-p "type" trees)
      (next-keyword-p "enum" trees)
      (next-keyword-p "struct" trees)
      (union-start-p trees)
      (macro-rules-start-p trees)))

(define visibility-group-p ((trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the next token tree is a group in parentheses
          that rustc's parser reads, after @('pub'),
          as the restriction of a visibility."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a group whose contents start with @('in'),
     or are one of @('crate'), @('self'), and @('super')
     (rustc's @('parse_visibility'))."))
  (and (next-group-p (delim-paren) trees)
       (b* ((contents (token-tree-delimited->trees (car trees))))
         (or (next-keyword-p "in" contents)
             (and (or (next-keyword-p "crate" contents)
                      (next-keyword-p "self" contents)
                      (next-keyword-p "super" contents))
                  (endp (cdr contents)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tokens that continue constructs.

(define path-continues-p ((follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees that follow a path
          continue it with another segment:
          @('::') and the start of a path identifier segment."
  (and (next-punct-p "::" follow)
       (next-path-ident-segment-p (cdr follow))))

(define type-path-args-start-p ((follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees that follow a segment of a type path
          start its generic arguments or its function arguments,
          possibly after @('::')."
  (or (next-angle-args-start-p follow)
      (next-group-p (delim-paren) follow)
      (and (next-punct-p "::" follow)
           (or (next-angle-args-start-p (cdr follow))
               (next-group-p (delim-paren) (cdr follow))))))

(define expr-path-args-start-p ((follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees that follow a segment
          of a path in an expression
          start its generic arguments or its function arguments,
          after @('::')."
  (and (next-punct-p "::" follow)
       (or (next-angle-args-start-p (cdr follow))
           (next-group-p (delim-paren) (cdr follow)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Numbers with suffixes.

(define radix-base ((radix radixp))
  :returns (base posp :rule-classes :type-prescription)
  :short "The base of a radix of integer literals."
  (radix-case radix :dec 10 :bin 2 :oct 8 :hex 16)
  ///
  (defret radix-base-bounds
    (and (<= 2 base) (<= base 36))
    :rule-classes :linear))

(define digits-value (chars (radix radixp) (acc natp))
  :guard (character-listp chars)
  :returns (value natp :rule-classes :type-prescription)
  :short "Value of the digits in a list of characters, in a radix,
          after the value @('acc') of the digits before them,
          ignoring the characters that are not digits."
  :long
  (xdoc::topstring
   (xdoc::p
    "Applied to the digits of an integer literal,
     which can contain @('_'), this yields its value."))
  (b* ((radix (radix-fix radix))
       (acc (lnfix acc))
       ((when (endp chars)) acc)
       (base (radix-base radix))
       (digit (digit-char-p (car chars) base))
       (acc (if digit
                (+ (* base acc) (nfix digit))
              acc)))
    (digits-value (cdr chars) radix acc))
  :guard-hints (("Goal" :in-theory (enable character-listp))))

(define int-lit-value ((lit int-litp))
  :returns (value natp :rule-classes :type-prescription)
  :short "Value of an integer literal."
  (b* (((int-lit lit) lit))
    (digits-value (coerce lit.digits 'list) lit.radix 0)))

(define lit-bad-ident-p ((lit litp))
  :returns (yes/no booleanp)
  :short "Check if a literal is a number with a suffix
          with which it is not a valid literal."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_lit_bad_ident'):
     an integer or float literal with a suffix,
     which rustc's conversion of literal tokens to literals rejects.
     An integer literal is valid with a suffix that names an integer type,
     if its value fits in 128 bits,
     and, if it is decimal, with a suffix that names a float type;
     a float literal is valid with a suffix that names a float type.
     At the start of a pattern,
     rustc's parser reads a number with any other suffix
     as an identifier that starts with digits,
     and rejects it [SC26]."))
  (lit-case
   lit
   :int (b* (((int-lit i) lit.int))
          (and (not (equal i.suffix ""))
               (not (or (and (member-equal i.suffix
                                           '("i8" "i16" "i32" "i64" "i128"
                                             "isize" "u8" "u16" "u32" "u64"
                                             "u128" "usize"))
                             (< (int-lit-value lit.int) (expt 2 128)))
                        (and (radix-case i.radix :dec)
                             (member-equal i.suffix
                                           '("f16" "f32" "f64" "f128")))))))
   :float (b* (((float-lit f) lit.float))
            (and (not (equal f.suffix ""))
                 (not (member-equal f.suffix '("f16" "f32" "f64" "f128")))))
   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The restrictions of the place of an expression.

(fty::defprod expression-restrictions
  :short "Fixtype of the restrictions of the place of an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the restrictions of rustc's parser
     that bear on what it accepts:
     @('no-struct') (rustc's @('NO_STRUCT_LITERAL')),
     no struct expression, as in the condition of an @('if');
     @('statement') (@('STMT_EXPR')),
     the expression starts a statement;
     and @('allow-let') (@('ALLOW_LET')),
     let expressions are allowed, as in a condition."))
  ((no-struct bool)
   (statement bool)
   (allow-let bool))
  :pred expression-restrictionsp)

(define no-restrictions ()
  :returns (res expression-restrictionsp)
  :short "The restrictions of a place that has none."
  (make-expression-restrictions :no-struct nil :statement nil :allow-let nil))

(define group-restrictions ((res expression-restrictionsp))
  :returns (group-res expression-restrictionsp)
  :short "The restrictions of the expressions in parentheses,
          in a place with some restrictions."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_expr_tuple_parens') keeps only @('allow-let')."))
  (make-expression-restrictions
   :no-struct nil
   :statement nil
   :allow-let (expression-restrictions->allow-let res)))

(define statement-restrictions ()
  :returns (res expression-restrictionsp)
  :short "The restrictions of an expression that starts a statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the restrictions of an expression statement,
     of the final operand of a block,
     and of the expression of a match arm,
     which rustc's parser reads with @('STMT_EXPR') alone."))
  (make-expression-restrictions :no-struct nil :statement t :allow-let nil))

(define condition-restrictions ()
  :returns (res expression-restrictionsp)
  :short "The restrictions of the condition of @('if') and @('while')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_expr_cond') reads the condition
     with @('NO_STRUCT_LITERAL') and @('ALLOW_LET')."))
  (make-expression-restrictions :no-struct t :statement nil :allow-let t))

(define no-struct-restrictions ()
  :returns (res expression-restrictionsp)
  :short "The restrictions of a place where a struct expression is not allowed,
          and that has no other restriction."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the restrictions of the scrutinee of @('match'),
     of a @('let') in the conditions of @('if') and @('while'),
     and of the iterator of @('for')."))
  (make-expression-restrictions :no-struct t :statement nil :allow-let nil))

(define guard-restrictions ()
  :returns (res expression-restrictionsp)
  :short "The restrictions of the guard of a match arm."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_match_guard_condition') reads the guard
     with @('ALLOW_LET') (and @('IN_IF_GUARD'),
     which bears only on its error messages),
     so a struct expression is allowed there."))
  (make-expression-restrictions :no-struct nil :statement nil :allow-let t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The token trees that follow the parts of a construct.

; These functions compute, from the token trees of the parts of a construct,
; the token trees that follow one of its parts.
; Their tests are here, and not in the predicates of grammaticality below,
; so that they do not rule the recursive calls of those predicates.

(define follow-in-list ((sep token-tree-listp)
                        (rest token-tree-listp)
                        (follow token-tree-listp))
  :returns (follow1 token-tree-listp)
  :short "The token trees that follow an element of a list:
          the separator and the token trees of the elements after it,
          if there are any, and then what follows the list."
  :long
  (xdoc::topstring
   (xdoc::p
    "The token trees of the elements after it, @('rest'),
     are empty exactly when there are no elements after it,
     since every element of the lists that this is used for
     has tokens."))
  (b* ((rest (token-tree-list-fix rest)))
    (if (consp rest)
        (append (token-tree-list-fix sep)
                rest
                (token-tree-list-fix follow))
      (token-tree-list-fix follow))))

(define final-plus ((flag booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees of an optional @('+') after the last bound."
  (if flag (plain-punct "+") nil))

(define bounds-tail-plain-token-trees ((more type-param-bound-listp)
                                       (flag booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees after the first of some bounds:
          @('+') and the other bounds, if there are any,
          and the final @('+'), if there is one."
  (append (if (consp more)
              (append (plain-punct "+")
                      (type-param-bound-list-plain-token-trees more))
            nil)
          (final-plus flag)))

(define as-trait-plain-token-trees ((trait type-path-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('as') and trait
          of a qualified path type."
  (type-path-option-case trait
                         :some (append (plain-kw "as")
                                       (type-path-plain-token-trees trait.val))
                         :none nil))

(define default-type-plain-token-trees ((default type-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('=') and default type
          of a type parameter."
  (type-option-case default
                    :some (append (plain-punct "=")
                                  (type-plain-token-trees default.val))
                    :none nil))

(define default-expression-plain-token-trees ((default expression-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('=') and default
          of a const parameter."
  (expression-option-case
   default
   :some (append (plain-punct "=")
                 (expression-plain-token-trees default.val))
   :none nil))

(define eq-plain-token-trees ((eq-eq booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees of the @('=') or @('==') of a type equality."
  (plain-punct (if eq-eq "==" "=")))

(define param-type-plain-token-trees ((type type-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees after the colon of a parameter with a pattern:
          its type, or @('...')."
  (type-option-case type
                    :some (type-plain-token-trees type.val)
                    :none (plain-punct "...")))

(define trait-bound-path-follow ((paren booleanp) (follow token-tree-listp))
  :returns (follow1 token-tree-listp)
  :short "The token trees that follow the path of a trait bound."
  :long
  (xdoc::topstring
   (xdoc::p
    "When the bound is in parentheses, the path ends the group;
     otherwise what follows the path is what follows the bound."))
  (if paren nil (token-tree-list-fix follow)))

(define generic-param-after-attrs-plain-token-trees ((x generic-paramp))
  :returns (trees token-tree-listp)
  :short "The token trees of a generic parameter after its outer attributes."
  (generic-param-plain-token-trees
   (generic-param-case x
                       :lifetime-param (change-lifetime-param x :attrs nil)
                       :type-param (change-type-param x :attrs nil)
                       :const-param (change-const-param x :attrs nil))))

(define function-param-after-attrs-plain-token-trees ((x function-paramp))
  :returns (trees token-tree-listp)
  :short "The token trees of a function parameter after its outer attributes."
  (function-param-plain-token-trees
   (function-param-case
    x
    :function-param-pattern (change-function-param-pattern x :attrs nil)
    :variadic (change-function-param-variadic x :attrs nil)
    :type (change-function-param-type x :attrs nil))))

(define self-param-after-attrs-plain-token-trees ((x self-paramp))
  :returns (trees token-tree-listp)
  :short "The token trees of a self parameter after its outer attributes."
  (self-param-plain-token-trees
   (self-param-case x
                    :shorthand-self (change-shorthand-self x :attrs nil)
                    :typed-self (change-typed-self x :attrs nil))))

(define struct-pattern-end-plain-token-trees ((nonempty booleanp)
                                              (final-comma booleanp)
                                              (et-cetera booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees after the fields of a struct pattern,
          within its braces."
  :long
  (xdoc::topstring
   (xdoc::p
    "With @('..'): a comma, if there are fields, and @('..').
     Otherwise: the comma after the last field, or nothing.
     @('nonempty') says that there are fields."))
  (if et-cetera
      (append (plain-comma-if nonempty) (plain-punct ".."))
    (plain-final-comma final-comma)))

(define struct-pattern-field-after-attrs-plain-token-trees
  ((x struct-pattern-fieldp))
  :returns (trees token-tree-listp)
  :short "The token trees of a field of a struct pattern
          after its outer attributes."
  (struct-pattern-field-plain-token-trees
   (struct-pattern-field-case
    x
    :tuple-index (change-struct-pattern-field-tuple-index x :attrs nil)
    :identifier (change-struct-pattern-field-identifier x :attrs nil)
    :shorthand (change-struct-pattern-field-shorthand x :attrs nil)
    :tuple-index-shorthand
    (change-struct-pattern-field-tuple-index-shorthand x :attrs nil))))

(define semicolon-if ((flag booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees of a semicolon that is written when a condition holds,
          as after an expression statement."
  (if flag (plain-punct ";") nil))

(define colon-type-plain-token-trees ((type type-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @(':') and type of a let statement."
  (type-option-case type
                    :some (append (plain-punct ":")
                                  (type-plain-token-trees type.val))
                    :none nil))

(define else-block-plain-token-trees ((else block-expression-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('else') and block
          of a let statement."
  (block-expression-option-case
   else
   :some (append (plain-kw "else")
                 (block-expression-plain-token-trees else.val))
   :none nil))

(define let-init-plain-token-trees ((expression expression-optionp)
                                    (else block-expression-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('=') and expression
          of a let statement, with the @('else') and block after them."
  (expression-option-case
   expression
   :some (append (plain-punct "=")
                 (expression-plain-token-trees expression.val)
                 (else-block-plain-token-trees else))
   :none nil))

(define else-plain-token-trees ((else expression-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('else') and branch
          of an if expression."
  (expression-option-case
   else
   :some (append (plain-kw "else")
                 (expression-plain-token-trees else.val))
   :none nil))

(define guard-plain-token-trees ((guard conditions-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('if') and guard of a match arm."
  (conditions-option-case
   guard
   :some (append (plain-kw "if")
                 (conditions-plain-token-trees guard.val))
   :none nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions that the predicates of grammaticality check
; on the parts of a construct, other than the grammaticality of the parts.
; They are functions of their own, for the same reason as above.

(define sep-after-element-okp ((nonempty booleanp) (flag booleanp))
  :returns (yes/no booleanp)
  :short "Check that a separator after the last element of a list
          is there only if the list has an element."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what the rules of lists with an optional last separator
     require, such as @('GenericArgs ::= < > | < (GenericArg ,)* GenericArg ,? >'),
     where the fixtype has a list and a flag for the separator."))
  (or (and nonempty t) (not flag)))

(define tuple-type-elements-okp ((elements type-listp) (final-comma booleanp))
  :returns (yes/no booleanp)
  :short "Check the comma after the last element of a tuple type."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule @('TupleType ::= ( ) | ( (Type ,)+ Type? )')
     has a comma after the last element only if there is an element,
     and after a single element always:
     a single type in parentheses without a comma
     is a parenthesized type."))
  (b* ((elements (type-list-fix elements)))
    (and (or (consp elements) (not final-comma))
         (or (not (and (consp elements) (endp (cdr elements))))
             (and final-comma t)))))

(define type-path-segment-okp ((colons booleanp)
                               (generic-args generic-args-optionp)
                               (type-path-fn type-path-fn-optionp))
  :returns (yes/no booleanp)
  :short "Check the parts of a segment of a type path."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule
     @('TypePathSegment ::= PathIdentSegment (::? (GenericArgs | TypePathFn))?')
     has at most one of the generic arguments and the function arguments,
     and the @('::') only before one of them."))
  (and (not (and generic-args type-path-fn))
       (or (not colons) (and generic-args t) (and type-path-fn t))))

(define path-expr-segment-okp ((generic-args generic-args-optionp)
                               (type-path-fn type-path-fn-optionp))
  :returns (yes/no booleanp)
  :short "Check the parts of a segment of a path in an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "It has at most one of the generic arguments
     and the function arguments."))
  (not (and generic-args type-path-fn)))

(define trait-bound-okp ((maybe booleanp)
                         (for-lifetimes generic-params-optionp))
  :returns (yes/no booleanp)
  :short "Check that a trait bound does not have both @('?') and @('for')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule @('TraitBound ::= (? | ForLifetimes)? TypePath | ...')
     has one of the two at most."))
  (not (and maybe for-lifetimes)))

(define bare-function-parameters-okp ((self-param self-param-optionp)
                                      (parameters function-param-listp)
                                      (final-comma booleanp))
  :returns (yes/no booleanp)
  :short "Check the comma after the last parameter of a bare function type."
  :long
  (xdoc::topstring
   (xdoc::p
    "A comma after the last parameter is there
     only if there is a parameter, a self parameter or another."))
  (or (and self-param t)
      (consp parameters)
      (not final-comma)))

(define function-type-qualifiers-okp ((x function-type-qualifiersp))
  :returns (yes/no booleanp)
  :short "Check the qualifiers of a function pointer type."
  :long
  (xdoc::topstring
   (xdoc::p
    "In @('FunctionTypeQualifiers ::= ItemSafety? (extern Abi?)?')
     (see @(tsee function-type-qualifiers)),
     the ABI comes only after @('extern');
     and the ABI is a string literal, raw or not,
     not a byte string or a C string."))
  (b* (((function-type-qualifiers x) x))
    (abi-option-case
     x.abi
     :some (b* ((kind (str-lit->kind (abi->literal x.abi.val))))
             (and x.extern
                  (str-kind-case kind :plain)))
     :none t)))

(define shorthand-self-okp ((reference booleanp)
                            (lifetime lifetime-optionp)
                            (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check a shorthand self parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "In @('ShorthandSelf ::= (& | & Lifetime)? mut? self'),
     the lifetime comes only after @('&').
     Without @('&'), @('self') is not followed by @(':') [SC17],
     which would make the parameter a typed one."))
  (and (or (and reference t) (not lifetime))
       (or (and reference t) (not (next-punct-p ":" follow)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Side condition [SC17], for the parts of rules that are optional or repeated.

(define absent-or-not-followed-by-p (present
                                     (value stringp)
                                     (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that an optional part that starts with a punctuation token
          is there, or that the token trees that follow
          do not start with that token [SC17]."
  (or (and present t)
      (not (next-punct-p value follow))))

(define segment-args-absent-okp ((generic-args generic-args-optionp)
                                 (type-path-fn type-path-fn-optionp)
                                 (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that a segment of a type path without arguments
          is not followed by the start of arguments [SC17]."
  (or (and generic-args t)
      (and type-path-fn t)
      (not (type-path-args-start-p follow))))

(define expr-segment-args-absent-okp ((generic-args generic-args-optionp)
                                      (type-path-fn type-path-fn-optionp)
                                      (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that a segment of a path in an expression without arguments
          is not followed by the start of arguments [SC17]."
  (or (and generic-args t)
      (and type-path-fn t)
      (not (expr-path-args-start-p follow))))

(define bounds-end-okp ((bounds type-param-bound-listp)
                        (flag booleanp)
                        (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that type parameter bounds end where they cannot continue
          [SC17] [SC23]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Bounds without a final @('+') are not followed by @('+'),
     nor by @('+='), whose @('+') rustc's parser takes;
     bounds that are none, or that have a final @('+'),
     are not followed by a token at which rustc's parser reads a bound
     (see @(tsee next-bounds-continue-p))."))
  (if (or (atom bounds) flag)
      (not (next-bounds-continue-p follow))
    (not (next-plus-like-p follow))))

(define where-clause-end-okp ((items where-clause-item-listp)
                              (final-comma booleanp)
                              (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that the items of a where clause end
          where they cannot continue [SC17]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Items without a final comma are not followed by a comma;
     items that are none, or that have a final comma,
     are not followed by the start of a type,
     which would start an item."))
  (if (or (atom items) final-comma)
      (not (next-type-start-p follow))
    (not (next-punct-p "," follow))))

(define reference-type-lifetime-okp ((lifetime lifetime-optionp)
                                     (mut booleanp)
                                     (type typep))
  :returns (yes/no booleanp)
  :short "Check that the lifetime after the @('&') of a reference type
          is the lifetime of the reference [SC17]."
  :long
  (xdoc::topstring
   (xdoc::p
    "With neither a lifetime nor @('mut'),
     the type after @('&') does not start with a lifetime."))
  (or (and lifetime t)
      (and mut t)
      (not (next-lifetime-p (type-plain-token-trees type)))))

(define reference-pattern-mut-okp ((mut booleanp)
                                   (pattern pattern-no-top-altp))
  :returns (yes/no booleanp)
  :short "Check that the @('mut') after the @('&') of a reference pattern
          is the pattern's [SC17]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without @('mut'), the pattern after @('&') does not start with it."))
  (or (and mut t)
      (not (next-keyword-p "mut"
                           (pattern-no-top-alt-plain-token-trees pattern)))))

(define reference-pattern-operand-okp ((pattern pattern-no-top-altp))
  :returns (yes/no booleanp)
  :short "Check that the pattern after the @('&') of a reference pattern
          is a pattern without range, or an obsolete range pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Reference's @('ReferencePattern') has a @('PatternWithoutRange')
     after @('&') or @('&&').
     rustc's parser also accepts an obsolete range pattern there,
     as in @('&0...5'), and a later check rejects it;
     we follow rustc's parser."))
  (not (member-eq (pattern-no-top-alt-kind pattern)
                  '(:range-exclusive-pattern
                    :range-inclusive-pattern
                    :range-from-pattern
                    :range-to-exclusive-pattern
                    :range-to-inclusive-pattern))))

(define identifier-pattern-follow-okp
  ((ref booleanp)
   (subpattern pattern-no-top-alt-optionp)
   (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check the token trees that follow an identifier pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without a subpattern, it is not followed by @('@') [SC17].
     Without @('ref') and without a subpattern,
     the token trees that follow leave it an identifier pattern,
     as rustc's parser decides [SC17]
     (see @(tsee identifier-pattern-end-p)):
     an identifier followed by a group in parentheses, for instance,
     is the path of a tuple struct pattern.
     It is not followed by a group in parentheses at all:
     rustc's parser reports an error there [SC23],
     as in @('ref x(y)')."))
  (and (or (and subpattern t)
           (not (next-punct-p "@" follow)))
       (or (and ref t)
           (and subpattern t)
           (identifier-pattern-end-p follow))
       (not (next-group-p (delim-paren) follow))))

(define shorthand-field-follow-okp ((ref booleanp)
                                    (mut booleanp)
                                    (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that a shorthand field of a struct pattern
          without @('ref') and @('mut') is not followed by @(':') [SC17]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its name followed by @(':') would be the name of a field
     with a pattern, as rustc's parser decides,
     on the token after the first token of the field."))
  (or (and ref t)
      (and mut t)
      (not (next-punct-p ":" follow))))

(define literal-start-okp ((negative booleanp) (literal literalp))
  :returns (yes/no booleanp)
  :short "Check that a literal at the start of a pattern
          is not a number with an invalid suffix [SC26]."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the literal of a literal pattern,
     or the lower bound of a range pattern, when it is a literal.
     Without @('-'), it is not a number with a suffix
     with which it is not a valid literal
     (see @(tsee lit-bad-ident-p)).
     After @('-'), rustc's parser reads any literal."))
  (or (and negative t)
      (literal-case literal
                    :lit (not (lit-bad-ident-p literal.lit))
                    :bool t)))

(define range-lower-bound-okp ((bound range-pattern-boundp))
  :returns (yes/no booleanp)
  :short "Check that the lower bound of a range pattern, if it is a literal,
          is one with which a pattern can start [SC26]."
  (range-pattern-bound-case bound
                            :literal (literal-start-okp bound.negative
                                                        bound.literal)
                            :path-expression t))

(define tuple-index-suffix-okp ((suffix stringp))
  :returns (yes/no booleanp)
  :short "Check that the suffix of a tuple index is one
          that rustc's parser accepts [SC27]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Reference's @('TUPLE_INDEX') is an integer literal,
     which can have any suffix.
     rustc's parser accepts no suffix,
     or one of @('i32'), @('u32'), @('isize'), and @('usize'),
     with a warning; it rejects the others."))
  (and (member-equal (str-fix suffix) '("" "i32" "u32" "isize" "usize"))
       t))

(define tuple-index-okp ((x tuple-indexp))
  :returns (yes/no booleanp)
  :short "Check that a tuple index that names a field
          is an integer literal with a suffix that rustc's parser accepts."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the tuple index of a field
     of a struct pattern or a struct expression,
     which rustc's parser reads from an integer literal token
     (see @(tsee tuple-index-suffix-okp))."))
  (b* ((lit (tuple-index->literal x)))
    (and (lit-case lit :int)
         (tuple-index-suffix-okp (int-lit->suffix (lit-int->int lit))))))

(define tuple-index-after-dot-okp ((x tuple-indexp))
  :returns (yes/no booleanp)
  :short "Check that the tuple index of a tuple indexing expression
          is one that rustc's parser reads after @('.')."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is an integer literal,
     or a float literal without @('.'), with an exponent,
     which is a float literal token,
     or the second half of one that rustc's parser splits
     (see @(tsee tuple-index));
     its suffix is one that rustc's parser accepts
     (see @(tsee tuple-index-suffix-okp))."))
  (b* ((lit (tuple-index->literal x)))
    (lit-case lit
              :int (tuple-index-suffix-okp (int-lit->suffix lit.int))
              :float (and (not (member-equal #\.
                                             (coerce (float-lit->text lit.float)
                                                     'list)))
                          (tuple-index-suffix-okp
                           (float-lit->suffix lit.float)))
              :otherwise nil)))

(define path-pattern-end-okp ((path path-expressionp)
                              (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that the token trees that follow a path pattern
          do not make its path the start of a longer pattern [SC17]."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('..'), @('..='), or @('...') would make the path
     the lower bound of a range pattern;
     a group in braces or in parentheses,
     the path of a struct pattern or of a tuple struct pattern
     (for a qualified path, rustc's parser also reads one of these,
     and rejects it, qualified paths there being an unstable feature);
     and @('!'), for a path that is not qualified,
     the path of a macro invocation."))
  (and (not (next-range-op-p follow))
       (not (next-group-p (delim-brace) follow))
       (not (next-group-p (delim-paren) follow))
       (or (path-expression-case path :qualified-path-in-expression)
           (not (next-punct-p "!" follow)))))

(define for-lifetimes-okp ((for-lifetimes generic-params-optionp)
                           (type typep))
  :returns (yes/no booleanp)
  :short "Check that the @('for') before the type of an item of a where clause
          is the item's [SC17]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without @('ForLifetimes'), the type does not start with @('for')."))
  (or (and for-lifetimes t)
      (not (next-keyword-p "for" (type-plain-token-trees type)))))

(define type-path-single-segment-p ((x typep))
  :returns (yes/no booleanp)
  :short "Check if a type is a type path of one segment,
          without a leading @('::')."
  (and (type-case x :type-path)
       (b* (((type-path path) (type-type-path->path x)))
         (and (not path.leading-colons)
              (consp path.segments)
              (endp (cdr path.segments))))))

(define type-starts-as-types-do-p ((type typep))
  :returns (yes/no booleanp)
  :short "Check that the first token of a type can start a type [SC24]."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('can_begin_type') on the first token of the type
     (see @(tsee next-type-start-p)),
     which rustc's parser checks before it reads a type
     as a generic argument, after @('=') in an associated item constraint,
     and as the first type of an item of a where clause.
     Only a trait object type without @('dyn')
     whose first bound is a use bound, as in @('use<'a> + Send'),
     starts otherwise."))
  (next-type-start-p (type-plain-token-trees type)))

(define generic-arg-type-okp ((type typep) (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that a type that is a generic argument
          is not the start of an associated item constraint [SC17],
          and that it starts as types do [SC24]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A type path of one segment that is followed by @('=') or @(':')
     is the name of a @('GenericArgsBinding') or a @('GenericArgsBounds').
     rustc's parser reads a type as a generic argument
     only if its first token can start a type
     (see @(tsee type-starts-as-types-do-p))."))
  (and (type-starts-as-types-do-p type)
       (not (and (type-path-single-segment-p type)
                 (or (next-punct-p "=" follow)
                     (next-punct-p ":" follow))))))

(define where-clause-item-type-okp ((for-lifetimes generic-params-optionp)
                                    (type typep))
  :returns (yes/no booleanp)
  :short "Check that the first type of an item of a where clause
          without @('ForLifetimes') starts as types do [SC24]."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser reads an item of a where clause
     that is not a lifetime item
     only if its first token can start a type
     (see @(tsee type-starts-as-types-do-p));
     after @('for') and generic parameters,
     it reads the type without that check."))
  (or (and for-lifetimes t)
      (type-starts-as-types-do-p type)))

(define type-qpath-recovery-end-p ((x typep))
  :returns (yes/no booleanp)
  :short "Check if a type ends with a type
          at the end of which rustc's parser recovers a qualified path
          [SC23]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Right after a type, rustc's parser reports @('::') as an error,
     and suggests a qualified path such as @('<T>::A'),
     except where it reads the type without that recovery:
     the output of the arguments of a function trait in a path.
     A raw pointer type and a reference type end with a type
     that rustc's parser reads with that recovery,
     and so does a bare function type with a return type."))
  (or (type-case x :raw-pointer-type)
      (type-case x :reference-type)
      (and (type-case x :bare-function-type)
           (and (bare-function-type->return-type x) t))))

(define fn-output-okp ((output type-optionp) (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that the output of the arguments of a function trait
          is not followed by @('::')
          where rustc's parser recovers a qualified path [SC23]."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee type-qpath-recovery-end-p).
     The output is the end of the path that holds it."))
  (type-option-case output
                    :some (not (and (type-qpath-recovery-end-p output.val)
                                    (next-punct-p "::" follow)))
                    :none t))

(define impl-lifetime-bound-okp ((bounds type-param-boundsp)
                                 (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that an impl trait type whose only bound is a lifetime
          is not followed by an identifier [SC23]."
  :long
  (xdoc::topstring
   (xdoc::p
    "When @('impl') is followed by a lifetime and an identifier,
     raw or not, rustc's parser reports a missing @('+') between them
     (in @('parse_impl_ty')).
     The token after the lifetime is the next part of the bounds,
     a @('+'), unless the lifetime is the only bound,
     without a final @('+'):
     then it is the first token of what follows the impl trait type.
     This is the check of rustc 1.100.0, for identifiers
     that are not reserved (rustc's @('non_reserved_ident')).
     rustc 1.87.0 also reports a keyword or @('_') there,
     all identifier tokens in rustc
     (see @(tsee next-ident-like-p)),
     as in @('fn f() -> impl 'a where T: Copy {}'):
     that is a check after the parser."))
  (b* (((type-param-bounds bounds) bounds))
    (not (and (consp bounds.bounds)
              (atom (cdr bounds.bounds))
              (not bounds.final-plus)
              (type-param-bound-case (car bounds.bounds) :lifetime)
              (next-ident-p follow)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rule TypeNoBounds, and trait objects without dyn.

(define type-param-bounds-at-most-one-p ((x type-param-boundsp))
  :returns (yes/no booleanp)
  :short "Check if type parameter bounds have at most one bound,
          and no final @('+')."
  (b* (((type-param-bounds x) x))
    (and (atom (cdr x.bounds))
         (not x.final-plus))))

(define type-no-bounds-p ((x typep))
  :returns (yes/no booleanp)
  :short "The rule @('TypeNoBounds'), which chooses among types."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the place of a type where it cannot have bounds
     separated by @('+'),
     and where rustc's parser does not continue a type at @('+').
     The rule admits every constructor of types,
     but for impl trait types and trait object types,
     @('ImplTraitTypeOneBound') and @('TraitObjectTypeOneBound'),
     which have one trait bound.
     rustc's parser accepts there one bound of any kind,
     or none after @('impl') and @('dyn') (see @(tsee type)),
     and a later check rejects some of these;
     we follow rustc's parser.
     Which bounds a trait object type without @('dyn') can have
     is said by @(tsee bare-trait-object-okp)."))
  (type-case x
             :impl-trait-type (type-param-bounds-at-most-one-p x.bounds)
             :trait-object-type (type-param-bounds-at-most-one-p x.bounds)
             :otherwise t))

(define paren-first-bound-type-p ((x typep))
  :returns (yes/no booleanp)
  :short "Check if a type in parentheses can be the first bound
          of a trait object type without @('dyn'),
          as rustc's parser allows."
  :long
  (xdoc::topstring
   (xdoc::p
    "It can be a type path,
     or a trait object type without @('dyn')
     that has one bound, a trait bound or a use bound,
     itself not in parentheses, and no final @('+')."))
  (type-case
   x
   :type-path t
   :trait-object-type
   (b* (((type-param-bounds b) x.bounds))
     (and (not x.dyn)
          (consp b.bounds)
          (atom (cdr b.bounds))
          (not b.final-plus)
          (b* ((bound (car b.bounds)))
            (type-param-bound-case bound
                                   :trait-bound (not bound.paren)
                                   :use-bound (not bound.paren)
                                   :lifetime nil))))
   :otherwise nil))

(define bare-trait-object-okp ((first type-param-boundp)
                               (more type-param-bound-listp)
                               (flag booleanp)
                               (allow-plus booleanp)
                               (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check the bounds of a trait object type without @('dyn'),
          other than the grammaticality of each bound."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bounds are the first one, @('first'), and the others, @('more'),
     and @('flag') says whether a @('+') follows the last one;
     @('allow-plus') says whether the type is in a place
     where it may have bounds separated by @('+') (a @('Type'))
     or not (a @('TypeNoBounds')).
     What rustc's parser makes of the tokens depends on the first bound.")
   (xdoc::ul
    (xdoc::li
     "A trait bound that is only a type path, or that is in parentheses,
      is the first bound of a trait object type only before @('+'),
      where @('+') is allowed:
      without @('+'), its tokens are a type path, or a parenthesized type
      [SC18].
      A use bound in parentheses, which rustc's parser accepts,
      is likewise the first bound only before @('+'),
      where @('+') is allowed,
      as the rule @('trait-object-type') of the grammar says.")
    (xdoc::li
     "A lifetime is followed by @('+') [SC19]:
      where @('+') is allowed, the type has more bounds or a final @('+');
      where it is not, the type has the one bound,
      and the token trees that follow it start with @('+').")
    (xdoc::li
     "A trait bound with @('?') or @('for'), or a use bound,
      may be the only bound;
      where @('+') is allowed, the type is then not followed by @('+')
      [SC17], which would continue its bounds.
      Where @('+') is not allowed, it is the only bound."))
   (xdoc::p
    "When there are bounds after the first,
     or a final @('+'),
     they end where they cannot continue [SC17]
     (see @(tsee bounds-end-okp))."))
  (b* ((first (type-param-bound-fix first))
       (single (and (atom more) (not flag))))
    (and (or single (bounds-end-okp more flag follow))
         (type-param-bound-case
          first
          :lifetime (if single
                        (and (not allow-plus)
                             (next-plus-like-p follow))
                      (and allow-plus t))
          :trait-bound (cond (first.paren (and allow-plus (not single)))
                             ((or first.maybe first.for-lifetimes)
                              (if single
                                  (not (and allow-plus
                                            (next-plus-like-p follow)))
                                (and allow-plus t)))
                             (t (and allow-plus (not single))))
          :use-bound (cond (first.paren (and allow-plus (not single)))
                           (single (not (and allow-plus
                                             (next-plus-like-p follow))))
                           (t (and allow-plus t)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Restrictions of expressions and patterns.

(define literal-expression-without-attributes-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is a literal expression
          without outer attributes."
  (and (expression-case x :literal-expression)
       (endp (literal-expression->attrs x))))

(define generic-args-const-expression-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "The restriction of expressions to those
          that a @('GenericArgsConst') holds."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are a block, a literal, and a negated literal.
     The rule's last alternative, @('SimplePathSegment'),
     has no constructor:
     a segment is a type path of one segment, which is a type argument."))
  (and (member-eq (expression-kind x)
                  '(:block-expression :literal-expression :negation-expression))
       t))

(define const-param-default-okp ((default expression-optionp))
  :returns (yes/no booleanp)
  :short "The restriction of expressions to those
          that can be the default of a const parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule @('ConstParam') allows
     a block, an identifier, and an optionally negated literal.
     rustc's parser accepts there a path of one segment
     without arguments and without a leading @('::'),
     which can be @('self'), @('Self'), @('crate'), or @('super')
     besides an identifier (its @('expr_is_valid_const_arg')),
     and a later check rejects these;
     we follow rustc's parser."))
  (expression-option-case
   default
   :some (b* ((x default.val))
           (or (generic-args-const-expression-p x)
               (and (expression-case x :path-expression)
                    (b* ((path (expression-path-expression->path x)))
                      (and (path-expression-case path :path-in-expression)
                           (b* (((path-in-expression p)
                                 (path-expression-path-in-expression->path
                                  path)))
                             (and (not p.leading-colons)
                                  (consp p.segments)
                                  (endp (cdr p.segments))
                                  (b* (((path-expr-segment seg)
                                        (car p.segments)))
                                    (and (not seg.generic-args)
                                         (not seg.type-path-fn))))))))))
   :none t))

(define single-identifier-path-expression-p ((path path-expressionp))
  :returns (yes/no booleanp)
  :short "Check if a path expression is one identifier,
          without @('::') before it and without arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "As a pattern, such a path is an identifier pattern [SC25]
     (see @(tsee identifier-pattern-end-p)):
     a path pattern is not one."))
  (and (path-expression-case path :path-in-expression)
       (b* (((path-in-expression p)
             (path-expression-path-in-expression->path path)))
         (and (not p.leading-colons)
              (consp p.segments)
              (endp (cdr p.segments))
              (b* (((path-expr-segment seg) (car p.segments)))
                (and (path-ident-segment-case seg.ident :identifier)
                     (not seg.generic-args)
                     (not seg.type-path-fn)))))))

(define rest-pattern-alone-p ((x patternp))
  :returns (yes/no booleanp)
  :short "Check if a pattern is a rest pattern alone:
          one alternative, @('..'), without @('|') before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "In parentheses, such a pattern is a tuple pattern,
     not a grouped pattern [SC25], as rustc's parser reads it."))
  (b* (((pattern x) x))
    (and (not x.leading-bar)
         (consp x.alternatives)
         (endp (cdr x.alternatives))
         (pattern-no-top-alt-case (car x.alternatives) :rest-pattern))))

(define tuple-pattern-items-okp ((items pattern-listp) (final-comma booleanp))
  :returns (yes/no booleanp)
  :short "Check the comma after the last item of a tuple pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule @('TuplePatternItems ::= Pattern , | RestPattern
     | Pattern (, Pattern)+ ,?')
     has a comma after the last item only if there is an item,
     and after a single item always,
     unless the item is a rest pattern alone:
     another single pattern in parentheses without a comma
     is a grouped pattern."))
  (b* ((items (pattern-list-fix items)))
    (and (or (consp items) (not final-comma))
         (or (not (and (consp items) (endp (cdr items))))
             (and final-comma t)
             (rest-pattern-alone-p (car items))))))

(define struct-pattern-elements-okp ((fields struct-pattern-field-listp)
                                     (final-comma booleanp)
                                     (et-cetera booleanp))
  :returns (yes/no booleanp)
  :short "Check the comma after the last field of a struct pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "A comma comes after the last field only if there is a field
     and no @('..') follows it;
     the comma before @('..') goes with @('..')
     (see @(tsee struct-pattern-end-plain-token-trees))."))
  (and (not (and et-cetera final-comma))
       (or (consp fields) (not final-comma))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes outside the clique.

(define path-ident-segment-grammaticalp ((x path-ident-segmentp))
  :returns (yes/no booleanp)
  :short "Check if a path identifier segment is grammatical."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is not @('$crate'),
     which is in the paths that macro expansion produces,
     not in source text."))
  (not (path-ident-segment-case x :dollar-crate)))

(define path-ident-segment-list-grammaticalp ((x path-ident-segment-listp)
                                              (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a simple path are grammatical,
          where they are followed by @('follow')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each is a @('SimplePathSegment'),
     which we let be @('Self') as rustc's parser does
     (see @(tsee path-ident-segment));
     and the path is not followed by @('::') and another segment
     [SC17]."))
  (if (endp x)
      (not (path-continues-p follow))
    (and (path-ident-segment-grammaticalp (car x))
         (path-ident-segment-list-grammaticalp (cdr x) follow)))
  :hooks nil
  ///
  (fty::deffixequiv path-ident-segment-list-grammaticalp
    :hints (("Goal"
             :induct (path-ident-segment-list-grammaticalp x follow)
             :in-theory (enable path-ident-segment-list-grammaticalp)))))

(define simple-path-grammaticalp ((x simple-pathp) (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if a simple path is grammatical,
          where it is followed by @('follow')."
  (b* (((simple-path x) x))
    (and (consp x.segments)
         (path-ident-segment-list-grammaticalp x.segments follow))))

(define lifetime-bounds-grammaticalp ((x lifetime-boundsp)
                                      (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if lifetime bounds are grammatical,
          where they are followed by @('follow')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A final @('+') is there only after a lifetime.
     The lifetimes end where they cannot continue [SC17]:
     without a final @('+'), they are not followed by @('+');
     when they are none, or have a final @('+'),
     they are not followed by a lifetime."))
  (b* (((lifetime-bounds x) x))
    (and (sep-after-element-okp (consp x.lifetimes) x.final-plus)
         (if (or (atom x.lifetimes) x.final-plus)
             (not (next-lifetime-p follow))
           (not (next-punct-p "+" follow))))))

(define lifetime-bounds-option-grammaticalp ((x lifetime-bounds-optionp)
                                             (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the optional bounds of a lifetime parameter
          are grammatical, where they are followed by @('follow')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Bounds that are there come after @(':');
     when they are not, @(':') does not follow [SC17]."))
  (lifetime-bounds-option-case
   x
   :some (lifetime-bounds-grammaticalp x.val follow)
   :none (not (next-punct-p ":" follow))))

(define type-path-segments-expression-style-p ((segs type-path-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if every segment of a type path that has arguments
          has @('::') before them."
  (or (endp segs)
      (b* (((type-path-segment seg) (car segs)))
        (and (or seg.colons
                 (and (not seg.generic-args)
                      (not seg.type-path-fn)))
             (type-path-segments-expression-style-p (cdr segs)))))
  :hooks nil
  ///
  (fty::deffixequiv type-path-segments-expression-style-p
    :hints (("Goal"
             :induct (type-path-segments-expression-style-p segs)
             :in-theory (enable type-path-segments-expression-style-p)))))

(define type-path-expression-style-p ((path type-pathp))
  :returns (yes/no booleanp)
  :short "Check if a type path has the form of a path in an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every segment that has generic arguments
     or the arguments of a function trait has @('::') before them,
     as the segments of a path in an expression have.
     The path of a macro invocation in an expression or a pattern
     has this form (see @(tsee macro-invocation))."))
  (type-path-segments-expression-style-p (type-path->segments path)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The positions of expressions.

(fty::deftagsum expression-position
  :short "Fixtype of the positions in which rustc's parser reads expressions."
  :long
  (xdoc::topstring
   (xdoc::p
    "A position is a place of an expression
     in the functions of rustc's parser that read expressions,
     which says what expressions can be there.")
   (xdoc::ul
    (xdoc::li
     "@(':operand') is what @('parse_expr_assoc_with') reads,
      with a bound, the least precedence of the operators
      that its loop of precedence climbing takes
      (see @(tsee binary-op-precedence)), or 0 for none:
      a range without a lower bound, or the result of the loop.")
    (xdoc::li
     "@(':left') is the left operand of an operator that the loop takes,
      which the loop has made before it takes the operator,
      with the bound of the loop.")
    (xdoc::li
     "@(':unary-operand') is the operand of a unary operator,
      which @('parse_expr_prefix_common') reads:
      a range without a lower bound,
      or an expression in a prefix position.")
    (xdoc::li
     "@(':postfix-operand') is the operand of a postfix operator.")
    (xdoc::li
     "@(':const-arg') is a const generic argument,
      or the default of a const parameter,
      which are restricted
      (see @(tsee generic-args-const-expression-p)
      and @(tsee const-param-default-okp))."))
   (xdoc::p
    "An expression in a prefix position,
     which @('parse_expr_prefix') reads, is
     an expression of a unary operator,
     or an expression in a postfix position,
     which @('parse_expr_dot_or_call') reads:
     an expression of the bottom, which @('parse_expr_bottom') reads,
     or an expression of a postfix operator."))
  (:operand ((bound nat)))
  (:left ((bound nat)))
  (:unary-operand ())
  (:postfix-operand ())
  (:const-arg ())
  :pred expression-positionp
  :prepwork ((local (in-theory (enable nfix)))))

(define top-position ()
  :returns (pos expression-positionp)
  :short "The position of an expression that rustc's @('parse_expr') reads:
          an operand position without a bound."
  (expression-position-operand 0))

(define prefix-range-expression-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is a range without a lower bound."
  (and (member-eq (expression-kind x)
                  '(:range-to-expr :range-full-expr :range-to-inclusive-expr))
       t))

(define lower-range-expression-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is a range with a lower bound."
  (and (member-eq (expression-kind x)
                  '(:range-expr :range-from-expr :range-inclusive-expr))
       t))

(define operator-expression-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is one that the loop of precedence climbing
          makes from a binary operator or @('as'), other than a range."
  (and (member-eq (expression-kind x)
                  '(:arithmetic-or-logical-expression
                    :comparison-expression
                    :lazy-boolean-expression
                    :type-cast-expression
                    :assignment-expression
                    :compound-assignment-expression))
       t))

(define unary-expression-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is one of a unary operator."
  (and (member-eq (expression-kind x)
                  '(:borrow-expression
                    :dereference-expression
                    :negation-expression))
       t))

(define not-path-expression-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is the path @('not'),
          an identifier, raw or not, without @('::') and arguments."
  :guard-hints (("Goal" :in-theory (enable single-identifier-path-expression-p)))
  (and (expression-case x :path-expression)
       (b* ((path (expression-path-expression->path x)))
         (and (single-identifier-path-expression-p path)
              (b* ((seg (car (path-in-expression->segments
                              (path-expression-path-in-expression->path
                               path))))
                   (ident (path-expr-segment->ident seg)))
                (and (path-ident-segment-case ident :identifier)
                     (equal (identifier->name
                             (path-ident-segment-identifier->identifier ident))
                            "not")))))))

(define expression-complete-p ((x expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is one with a block."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the expressions of @('ExpressionWithBlock'):
     block expressions, const blocks, unsafe blocks,
     loops and labeled blocks, if expressions,
     and match expressions,
     which rustc's @('classify::expr_is_complete') lists.
     Where such an expression starts a statement,
     or is the expression of a match arm,
     rustc's parser does not continue it with an operator,
     a call, or an index
     (see @(tsee expression-position-okp)),
     and a match arm with such an expression needs no comma after it."))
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

(define let-chain-condition-list-has-let-p ((x let-chain-condition-listp))
  :returns (yes/no booleanp)
  :short "Check if one of the conditions of a let chain is a @('let')."
  (and (consp x)
       (or (let-chain-condition-case (car x) :let)
           (let-chain-condition-list-has-let-p (cdr x))))
  :hooks nil
  ///
  (fty::deffixequiv let-chain-condition-list-has-let-p
    :hints (("Goal"
             :induct (let-chain-condition-list-has-let-p x)
             :in-theory (enable let-chain-condition-list-has-let-p)))))

(define macro-invocation-braced-p ((x macro-invocationp))
  :returns (yes/no booleanp)
  :short "Check if the token tree of a macro invocation is a group in braces."
  (b* ((tree (macro-invocation->tree x)))
    (and (token-tree-case tree :delimited)
         (equal (token-tree-delimited->delim tree) (delim-brace)))))

(define expression-leftmost ((x expressionp))
  :returns (leftmost expressionp)
  :short "The expression at the start of an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the expression reached through
     the left operands of the operators that the loop of
     precedence climbing takes, of ranges with a lower bound,
     and the operands of postfix operators:
     the expression of the bottom whose tokens start those of the expression,
     after the outer attributes."))
  (expression-case x
                   :error-propagation-expression
                   (expression-leftmost x.expression)
                   :arithmetic-or-logical-expression (expression-leftmost x.left)
                   :comparison-expression (expression-leftmost x.left)
                   :lazy-boolean-expression (expression-leftmost x.left)
                   :type-cast-expression (expression-leftmost x.expression)
                   :assignment-expression (expression-leftmost x.left)
                   :compound-assignment-expression (expression-leftmost x.left)
                   :await-expression (expression-leftmost x.expression)
                   :index-expression (expression-leftmost x.expression)
                   :tuple-indexing-expression (expression-leftmost x.expression)
                   :call-expression (expression-leftmost x.function)
                   :method-call-expression (expression-leftmost x.receiver)
                   :field-expression (expression-leftmost x.expression)
                   :range-expr (expression-leftmost x.lower)
                   :range-from-expr (expression-leftmost x.lower)
                   :range-inclusive-expr (expression-leftmost x.lower)
                   :otherwise (expression-fix x))
  :measure (expression-count x))

(define expression-leftmost-follow ((x expressionp) (follow token-tree-listp))
  :returns (leftmost-follow token-tree-listp)
  :short "The token trees that follow the expression at the start of
          an expression (see @(tsee expression-leftmost))
          where the expression is followed by @('follow')."
  (b* ((follow (token-tree-list-fix follow)))
    (expression-case
     x
     :error-propagation-expression
     (expression-leftmost-follow x.expression
                                 (append (plain-punct "?") follow))
     :arithmetic-or-logical-expression
     (expression-leftmost-follow
      x.left
      (append (arithmetic-or-logical-operator-plain-token-trees x.operator)
              (expression-plain-token-trees x.right)
              follow))
     :comparison-expression
     (expression-leftmost-follow
      x.left
      (append (comparison-operator-plain-token-trees x.operator)
              (expression-plain-token-trees x.right)
              follow))
     :lazy-boolean-expression
     (expression-leftmost-follow
      x.left
      (append (lazy-boolean-operator-plain-token-trees x.operator)
              (expression-plain-token-trees x.right)
              follow))
     :type-cast-expression
     (expression-leftmost-follow
      x.expression
      (append (plain-kw "as") (type-plain-token-trees x.type) follow))
     :assignment-expression
     (expression-leftmost-follow
      x.left
      (append (plain-punct "=") (expression-plain-token-trees x.right) follow))
     :compound-assignment-expression
     (expression-leftmost-follow
      x.left
      (append (compound-assignment-operator-plain-token-trees x.operator)
              (expression-plain-token-trees x.right)
              follow))
     :await-expression
     (expression-leftmost-follow
      x.expression
      (append (plain-punct ".") (plain-kw "await") follow))
     :index-expression
     (expression-leftmost-follow
      x.expression
      (append (plain-brackets (expression-plain-token-trees x.index)) follow))
     :tuple-indexing-expression
     (expression-leftmost-follow
      x.expression
      (append (plain-punct ".")
              (tuple-index-plain-token-trees x.index)
              follow))
     :call-expression
     (expression-leftmost-follow
      x.function
      (append (plain-parens
               (append (expression-list-plain-token-trees x.arguments)
                       (plain-final-comma x.final-comma)))
              follow))
     :method-call-expression
     (expression-leftmost-follow
      x.receiver
      (append (plain-punct ".")
              (path-expr-segment-plain-token-trees x.segment)
              (plain-parens
               (append (expression-list-plain-token-trees x.arguments)
                       (plain-final-comma x.final-comma)))
              follow))
     :field-expression
     (expression-leftmost-follow
      x.expression
      (append (plain-punct ".")
              (path-ident-segment-plain-token-trees x.name)
              follow))
     :range-expr
     (expression-leftmost-follow
      x.lower
      (append (plain-punct "..")
              (expression-plain-token-trees x.upper)
              follow))
     :range-from-expr
     (expression-leftmost-follow x.lower (append (plain-punct "..") follow))
     :range-inclusive-expr
     (expression-leftmost-follow
      x.lower
      (append (plain-punct "..=")
              (expression-plain-token-trees x.upper)
              follow))
     :otherwise follow))
  :measure (expression-count x))

(define statement-macro-p ((x expressionp) (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if rustc's parser reads an expression that starts a statement,
          followed by @('follow'), as a macro invocation statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "A statement that starts with a path, other than a qualified one,
     followed by @('!') and a delimited group
     is a macro invocation statement in rustc's @('parse_stmt_mac'),
     and not an expression statement,
     when the group is in braces and not followed by @('.') or @('?'),
     as in @('m! {} - 1'),
     or when it is in parentheses or brackets and followed by @(';'),
     as in @('m!(x);').
     The path of a macro invocation in a grammatical expression
     is not a qualified one."))
  (b* ((leftmost (expression-leftmost x))
       ((unless (expression-case leftmost :macro-invocation)) nil)
       (next (expression-leftmost-follow x follow)))
    (if (macro-invocation-braced-p
         (expression-macro-invocation->invocation leftmost))
        (not (or (next-punct-p "." next)
                 (next-punct-p "?" next)))
      (next-punct-p ";" next))))

(defines type-trailing-braced-macro
  :short "Check if a type ends with a macro invocation in braces,
          as rustc's @('classify::type_trailing_braced_mac_call') decides."
  :long
  (xdoc::topstring
   (xdoc::p
    "This goes through the type of a raw pointer or a reference,
     the return type of a bare function type,
     the output of the arguments of a function trait
     in the last segment of a path,
     and the last bound of a trait object or impl trait type,
     when it is a trait bound.
     A parenthesized type ends there,
     and so does a trait bound in parentheses,
     unless @('through-parens') holds.
     rustc's walk goes through the parentheses of a bound,
     which its abstract syntax tree records since 1.100.0 only;
     but rustc 1.100.0 walks only when the token before @('else')
     is @('}'), which is not the case after such parentheses.
     So the walk through them is that of rustc 1.87.0,
     and the walk that stops there is that of rustc 1.100.0."))

  (define type-trailing-braced-macro-p ((x typep)
                                        (through-parens booleanp))
    :returns (yes/no booleanp)
    (type-case
     x
     :macro-invocation (macro-invocation-braced-p x.invocation)
     :raw-pointer-type (type-trailing-braced-macro-p x.type through-parens)
     :reference-type (type-trailing-braced-macro-p x.type through-parens)
     :bare-function-type (type-option-trailing-braced-macro-p x.return-type
                                                              through-parens)
     :type-path (type-path-segment-list-trailing-braced-macro-p
                 (type-path->segments x.path)
                 through-parens)
     :qualified-path-in-type (type-path-segment-list-trailing-braced-macro-p
                              x.segments
                              through-parens)
     :trait-object-type (type-param-bound-list-trailing-braced-macro-p
                         (type-param-bounds->bounds x.bounds)
                         through-parens)
     :impl-trait-type (type-param-bound-list-trailing-braced-macro-p
                       (type-param-bounds->bounds x.bounds)
                       through-parens)
     :otherwise nil)
    :measure (type-count x))

  (define type-option-trailing-braced-macro-p ((x type-optionp)
                                               (through-parens booleanp))
    :returns (yes/no booleanp)
    (type-option-case x
                      :some (type-trailing-braced-macro-p x.val through-parens)
                      :none nil)
    :measure (type-option-count x))

  (define type-path-segment-list-trailing-braced-macro-p
    ((x type-path-segment-listp)
     (through-parens booleanp))
    :returns (yes/no booleanp)
    (cond ((endp x) nil)
          ((endp (cdr x)) (type-path-fn-option-trailing-braced-macro-p
                           (type-path-segment->type-path-fn (car x))
                           through-parens))
          (t (type-path-segment-list-trailing-braced-macro-p (cdr x)
                                                             through-parens)))
    :measure (type-path-segment-list-count x))

  (define type-path-fn-option-trailing-braced-macro-p
    ((x type-path-fn-optionp)
     (through-parens booleanp))
    :returns (yes/no booleanp)
    (type-path-fn-option-case
     x
     :some (type-option-trailing-braced-macro-p (type-path-fn->output x.val)
                                                through-parens)
     :none nil)
    :measure (type-path-fn-option-count x))

  (define type-param-bound-list-trailing-braced-macro-p
    ((x type-param-bound-listp)
     (through-parens booleanp))
    :returns (yes/no booleanp)
    (cond ((endp x) nil)
          ((endp (cdr x)) (type-param-bound-trailing-braced-macro-p
                           (car x)
                           through-parens))
          (t (type-param-bound-list-trailing-braced-macro-p (cdr x)
                                                            through-parens)))
    :measure (type-param-bound-list-count x))

  (define type-param-bound-trailing-braced-macro-p ((x type-param-boundp)
                                                    (through-parens booleanp))
    :returns (yes/no booleanp)
    (type-param-bound-case
     x
     :trait-bound (and (or through-parens (not x.paren))
                       (type-path-segment-list-trailing-braced-macro-p
                        (type-path->segments x.path)
                        through-parens))
     :otherwise nil)
    :measure (type-param-bound-count x)))

(define expression-trailing-brace-p ((x expressionp)
                                     (through-parens booleanp))
  :returns (yes/no booleanp)
  :short "Check if an expression ends with a right brace,
          as rustc's @('classify::expr_trailing_brace') decides."
  :long
  (xdoc::topstring
   (xdoc::p
    "This goes through the operand of a unary operator,
     the right operand of a binary operator or an assignment,
     the operand of @('break') and @('return'),
     the upper bound of a range, and the body of a closure,
     to an expression with a block, an async block, a struct expression,
     or a macro invocation in braces,
     or to a cast to a type that ends with a macro invocation in braces
     (see @(tsee type-trailing-braced-macro-p),
     which says what @('through-parens') is for).
     A grouped expression ends there."))
  (expression-case
   x
   :borrow-expression (expression-trailing-brace-p x.expression through-parens)
   :dereference-expression (expression-trailing-brace-p x.expression
                                                        through-parens)
   :negation-expression (expression-trailing-brace-p x.expression
                                                     through-parens)
   :arithmetic-or-logical-expression (expression-trailing-brace-p
                                      x.right
                                      through-parens)
   :comparison-expression (expression-trailing-brace-p x.right through-parens)
   :lazy-boolean-expression (expression-trailing-brace-p x.right
                                                         through-parens)
   :assignment-expression (expression-trailing-brace-p x.right through-parens)
   :compound-assignment-expression (expression-trailing-brace-p
                                    x.right
                                    through-parens)
   :break-expression (expression-option-case
                      x.expression
                      :some (expression-trailing-brace-p x.expression.val
                                                         through-parens)
                      :none nil)
   :return-expression (expression-option-case
                       x.expression
                       :some (expression-trailing-brace-p x.expression.val
                                                          through-parens)
                       :none nil)
   :range-expr (expression-trailing-brace-p x.upper through-parens)
   :range-to-expr (expression-trailing-brace-p x.upper through-parens)
   :range-inclusive-expr (expression-trailing-brace-p x.upper through-parens)
   :range-to-inclusive-expr (expression-trailing-brace-p x.upper
                                                         through-parens)
   :closure-expression (expression-trailing-brace-p x.body through-parens)
   :type-cast-expression (type-trailing-braced-macro-p x.type through-parens)
   :macro-invocation (macro-invocation-braced-p x.invocation)
   :async-block-expression t
   :struct-expr-struct t
   :otherwise (expression-complete-p x))
  :measure (expression-count x)
  :hooks nil
  ///
  (fty::deffixequiv expression-trailing-brace-p :args (x)))

(define let-else-okp ((expression expression-optionp)
                      (else block-expression-optionp))
  :returns (yes/no booleanp)
  :short "Check the expression and the block after @('else')
          of a let statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "The block after @('else') is there only with an expression,
     which is not a lazy boolean expression
     and does not end with a right brace
     (see @(tsee expression-trailing-brace-p),
     as rustc 1.100.0 decides it),
     which rustc's parser rejects there [SC23]
     (the Reference says the same [Reference: 8.1, LetStatement]);
     and the block has no inner attributes,
     which rustc's parser rejects there [SC23]."))
  (block-expression-option-case
   else
   :none t
   :some (expression-option-case
          expression
          :some (and (not (expression-case expression.val
                                            :lazy-boolean-expression))
                     (not (expression-trailing-brace-p expression.val nil))
                     (endp (block-expression->inner-attrs else.val)))
          :none nil)))

(define expression-attrs ((x expressionp))
  :returns (attrs attribute-listp)
  :short "The outer attributes of an expression."
  (expression-case x
                   :literal-expression x.attrs
                   :path-expression x.attrs
                   :borrow-expression x.attrs
                   :dereference-expression x.attrs
                   :error-propagation-expression x.attrs
                   :negation-expression x.attrs
                   :arithmetic-or-logical-expression x.attrs
                   :comparison-expression x.attrs
                   :lazy-boolean-expression x.attrs
                   :type-cast-expression x.attrs
                   :assignment-expression x.attrs
                   :compound-assignment-expression x.attrs
                   :grouped-expression x.attrs
                   :array-expression x.attrs
                   :await-expression x.attrs
                   :index-expression x.attrs
                   :tuple-expression x.attrs
                   :tuple-indexing-expression x.attrs
                   :struct-expr-struct x.attrs
                   :call-expression x.attrs
                   :method-call-expression x.attrs
                   :field-expression x.attrs
                   :closure-expression x.attrs
                   :async-block-expression x.attrs
                   :continue-expression x.attrs
                   :break-expression x.attrs
                   :range-expr x.attrs
                   :range-from-expr x.attrs
                   :range-to-expr x.attrs
                   :range-full-expr x.attrs
                   :range-inclusive-expr x.attrs
                   :range-to-inclusive-expr x.attrs
                   :return-expression x.attrs
                   :underscore-expression x.attrs
                   :macro-invocation x.attrs
                   :block-expression x.attrs
                   :const-block-expression x.attrs
                   :unsafe-block-expression x.attrs
                   :infinite-loop-expression x.attrs
                   :predicate-loop-expression x.attrs
                   :iterator-loop-expression x.attrs
                   :label-block-expression x.attrs
                   :if-expression x.attrs
                   :match-expression x.attrs)
  ///
  (defrule attribute-list-count-of-expression-attrs
    (< (attribute-list-count (expression-attrs x))
       (expression-count x))
    :rule-classes :linear))

(defrulel token-tree-listp-of-nthcdr
  (implies (token-tree-listp x)
           (token-tree-listp (nthcdr n x)))
  :induct (nthcdr n x)
  :enable nthcdr)

(define expression-after-attrs-plain-token-trees ((x expressionp))
  :returns (trees token-tree-listp)
  :short "Token trees of an expression after its outer attributes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The token trees of every expression
     start with those of its outer attributes
     (see @(tsee expression-plain-token-trees))."))
  (nthcdr (len (attribute-list-plain-token-trees (expression-attrs x)))
          (expression-plain-token-trees x)))

(define prefix-end-okp ((x expressionp)
                        (stmt booleanp)
                        (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check what follows an expression in a prefix position,
          where @('stmt') says whether the place starts a statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "An expression in a postfix position,
     which the loop of rustc's @('parse_expr_dot_or_call_with') makes,
     is not followed by a postfix operator,
     which the loop would take [SC17] (see @(tsee postfix-start-p)).
     Where the place starts a statement,
     the loop takes only @('?'), @('.'), and @('->')
     after an expression with a block
     (see @(tsee complete-postfix-start-p)) [SC29].
     The path @('not') is not followed by a token
     that makes rustc's parser read it as a misspelled @('!') [SC23]
     (see @(tsee not-negation-follow-p)).
     An expression of a unary operator ends with its operand,
     whose position says what follows it."))
  (or (unary-expression-p x)
      (and (if (and stmt (expression-complete-p x))
               (not (complete-postfix-start-p follow))
             (not (postfix-start-p follow)))
           (not (and (not-path-expression-p x)
                     (not-negation-follow-p follow))))))

(define expression-position-okp ((x expressionp)
                                 (pos expression-positionp)
                                 (stmt booleanp)
                                 (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if an expression can be in a position,
          where it is followed by @('follow'),
          and @('stmt') says whether the place starts a statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "A range without a lower bound is in an operand position
     or is the operand of a unary operator,
     without outer attributes, which rustc's parser rejects there [SC23].
     It ends the operand position: the loop does not start.")
   (xdoc::p
    "A range with a lower bound, or an expression of another operator
     that the loop of precedence climbing takes,
     is made by the loop of an operand position,
     whose bound the precedence of the operator is not below
     (see @(tsee expression-precedence)),
     and has no outer attributes:
     they go on its leftmost operand.
     Such an expression other than a range is also
     the left operand of an operator that the loop takes later.
     The loop ends after a range;
     otherwise, the result of the loop is not followed by an operator
     whose precedence is at least the bound,
     which the loop would take [SC17].
     A cast is not followed by a postfix operator [SC23].")
   (xdoc::p
    "An expression in a prefix position
     (see @(tsee expression-position))
     is in an operand position, followed by no operator
     whose precedence is at least the bound [SC17],
     a left operand, or the operand of a unary operator;
     see @(tsee prefix-end-okp) for what does not follow it.
     An expression of a postfix operator or of the bottom
     is the operand of a postfix operator, without outer attributes:
     they go on the result of the loop.")
   (xdoc::p
    "Where the place starts a statement,
     rustc's parser does not continue an expression with a block
     (see @(tsee expression-complete-p)) with an operator [SC29]:
     such an expression is not a left operand,
     and in an operand position it may be followed by an operator
     of any precedence, which starts the next statement or match arm,
     but for those at which rustc's parser reports an error
     (see @(tsee unambiguous-continuation-p)) [SC23].")
   (xdoc::p
    "A const generic argument or the default of a const parameter
     has no outer attributes,
     and a negated one is a literal without outer attributes."))
  (b* ((follow (token-tree-list-fix follow))
       (attrs (expression-attrs x)))
    (cond
     ((prefix-range-expression-p x)
      (and (or (expression-position-case pos :operand)
               (expression-position-case pos :unary-operand))
           (endp attrs)))
     ((lower-range-expression-p x)
      (and (expression-position-case pos :operand)
           (<= (expression-position-operand->bound pos) 3)
           (endp attrs)))
     ((operator-expression-p x)
      (b* ((prec (expression-precedence x)))
        (and (expression-position-case
              pos
              :operand (and (<= pos.bound prec)
                            (not (binary-op-within-p pos.bound follow)))
              :left (<= pos.bound prec)
              :otherwise nil)
             (endp attrs)
             (or (not (expression-case x :type-cast-expression))
                 (not (postfix-start-p follow))))))
     (t (b* ((complete (and stmt (expression-complete-p x))))
          (expression-position-case
           pos
           :operand (and (prefix-end-okp x stmt follow)
                         (if complete
                             (not (unambiguous-continuation-p follow))
                           (not (binary-op-within-p pos.bound follow))))
           :left (and (prefix-end-okp x stmt follow)
                      (not complete))
           :unary-operand (prefix-end-okp x stmt follow)
           :postfix-operand (and (not (unary-expression-p x))
                                 (endp attrs))
           :const-arg (and (endp attrs)
                           (or (not (expression-case x :negation-expression))
                               (and (negation-operator-case
                                     (negation-expression->operator x)
                                     :neg)
                                    (literal-expression-without-attributes-p
                                     (negation-expression->expression
                                      x)))))))))))

(define tuple-expression-elements-okp ((elements expression-listp)
                                       (final-comma booleanp))
  :returns (yes/no booleanp)
  :short "Check the comma after the elements of a tuple expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without elements, there is no comma.
     With one, there is a comma,
     without which the expression is a grouped expression.
     With more, there may be a comma or not."))
  (cond ((endp elements) (not final-comma))
        ((endp (cdr elements)) (and final-comma t))
        (t t)))

(define struct-expr-struct-rest-okp ((fields struct-expr-field-listp)
                                     (base expression-optionp)
                                     (et-cetera booleanp)
                                     (final-comma booleanp))
  :returns (yes/no booleanp)
  :short "Check what follows the fields of a struct expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is not both a base and @('..') without one.
     A final comma is there only after a field, without @('..')."))
  (and (not (and base et-cetera))
       (or (not final-comma)
           (and (consp fields)
                (not base)
                (not et-cetera)))))

(define closure-params-okp ((or-or booleanp)
                            (params closure-param-listp)
                            (final-comma booleanp))
  :returns (yes/no booleanp)
  :short "Check the form of the parameters of a closure."
  :long
  (xdoc::topstring
   (xdoc::p
    "With @('||'), there are no parameters and no comma.
     Otherwise a final comma is there only after a parameter."))
  (if or-or
      (and (endp params) (not final-comma))
    (sep-after-element-okp (consp params) final-comma)))

(define path-expression-follow-okp ((no-struct booleanp)
                                    (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check what follows a path expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is not followed by @('!'),
     which would make its path that of a macro invocation [SC17]
     (rustc's parser rejects a qualified path there [SC23]).
     Where a struct expression is allowed,
     it is not followed by a group in braces,
     which would make its path that of a struct expression [SC17]
     (rustc's parser rejects a qualified path there [SC23]);
     where one is not allowed,
     it is not followed by a group in braces
     that starts with an identifier token followed by @(',') or @(':')
     (see @(tsee struct-certainly-not-block-p)),
     which rustc's parser rejects [SC23]."))
  (and (not (next-punct-p "!" follow))
       (not (and (next-group-p (delim-brace) follow)
                 (or (not no-struct)
                     (struct-certainly-not-block-p
                      (token-tree-delimited->trees (car follow))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items.

(fty::deftagsum item-place
  :short "Fixtype of the places of items."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item is in a module or a crate;
     in a block, as a statement;
     in a trait or an implementation, as an associated item;
     or in an extern block, as an external item."))
  (:module ())
  (:statement ())
  (:associated ())
  (:external ())
  :pred item-placep)

(define item-attrs ((x itemp))
  :returns (attrs attribute-listp)
  :short "The outer attributes of an item."
  (item-case x
             :module x.attrs
             :extern-crate x.attrs
             :use-declaration x.attrs
             :function x.attrs
             :type-alias x.attrs
             :struct-struct x.attrs
             :tuple-struct x.attrs
             :enumeration x.attrs
             :union x.attrs
             :constant-item x.attrs
             :static-item x.attrs
             :trait x.attrs
             :inherent-impl x.attrs
             :trait-impl x.attrs
             :extern-block x.attrs
             :macro-invocation-semi x.attrs
             :macro-rules-definition x.attrs)
  ///
  (defrule attribute-list-count-of-item-attrs
    (< (attribute-list-count (item-attrs x))
       (item-count x))
    :rule-classes :linear))

(define item-vis ((x itemp))
  :returns (vis visibility-optionp)
  :short "The visibility of an item, if any."
  :long
  (xdoc::topstring
   (xdoc::p
    "A macro invocation item and a @('macro_rules!') definition have none."))
  (item-case x
             :module x.vis
             :extern-crate x.vis
             :use-declaration x.vis
             :function x.vis
             :type-alias x.vis
             :struct-struct x.vis
             :tuple-struct x.vis
             :enumeration x.vis
             :union x.vis
             :constant-item x.vis
             :static-item x.vis
             :trait x.vis
             :inherent-impl x.vis
             :trait-impl x.vis
             :extern-block x.vis
             :macro-invocation-semi nil
             :macro-rules-definition nil))

(define item-after-attrs-plain-token-trees ((x itemp))
  :returns (trees token-tree-listp)
  :short "Token trees of an item after its outer attributes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The token trees of every item
     start with those of its outer attributes
     (see @(tsee item-plain-token-trees))."))
  (nthcdr (len (attribute-list-plain-token-trees (item-attrs x)))
          (item-plain-token-trees x)))

(define item-kind-place-okp (kind (place item-placep))
  :returns (yes/no booleanp)
  :short "Check if an item of a kind, given by the keyword of its constructor,
          can be in a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every item can be in a module, a crate, or a block.
     An associated item, @('AssociatedItem'),
     is a constant item, a function, a type alias,
     or a macro invocation item;
     an external item, @('ExternalItem'),
     is a static item, a function, or a macro invocation item.
     rustc's parser reads every item in those places,
     and then rejects the others (and type aliases in extern blocks
     are an unstable feature)."))
  (item-place-case
   place
   :module t
   :statement t
   :associated (and (member-eq kind
                               '(:constant-item
                                 :function
                                 :type-alias
                                 :macro-invocation-semi))
                    t)
   :external (and (member-eq kind
                             '(:static-item
                               :function
                               :macro-invocation-semi))
                  t)))

(define item-place-okp ((x itemp) (place item-placep))
  :returns (yes/no booleanp)
  :short "Check if an item can be in a place
          (see @(tsee item-kind-place-okp))."
  (item-kind-place-okp (item-kind x) place))

(define visibility-grammaticalp ((x visibilityp))
  :returns (yes/no booleanp)
  :short "Check if a visibility is grammatical."
  :long
  (xdoc::topstring
   (xdoc::p
    "The path of @('pub(in ...)') is a simple path,
     which ends the group."))
  (visibility-case x
                   :pub-in (simple-path-grammaticalp x.path nil)
                   :otherwise t))

(define visibility-option-grammaticalp ((x visibility-optionp))
  :returns (yes/no booleanp)
  :short "Check if an optional visibility is grammatical."
  (visibility-option-case x
                          :some (visibility-grammaticalp x.val)
                          :none t))

(define visibility-pub-p ((x visibility-optionp))
  :returns (yes/no booleanp)
  :short "Check if an optional visibility is @('pub'), without a restriction."
  (visibility-option-case x
                          :some (visibility-case x.val :pub)
                          :none nil))

(define pub-before-type-okp ((vis visibility-optionp)
                             (type-trees token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that @('pub') before a type
          is not followed by a group that rustc's parser reads
          as the restriction of the visibility [SC17]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Before the type of a field of a tuple struct,
     @('pub') can be followed by a type in parentheses,
     as in @('struct S(pub (u8));'),
     unless the group is one of a restricted visibility
     (see @(tsee visibility-group-p)),
     as in @('pub (crate)')."))
  (not (and (visibility-pub-p vis)
            (visibility-group-p type-trees))))

(define function-qualifiers-okp ((x function-qualifiersp) (pub booleanp))
  :returns (yes/no booleanp)
  :short "Check the qualifiers of a function,
          after a visibility that is @('pub') if @('pub') holds."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ABI comes only after @('extern'),
     and is a string literal, raw or not.
     @('safe') is not right after @('const'),
     where rustc's parser reads a constant item named @('safe');
     nor right after @('async') at the start of a function after @('pub'),
     where rustc's parser reports a missing keyword
     (see @(tsee fn-front-matter-p)) [SC23]."))
  (b* (((function-qualifiers x) x)
       (safe (item-safety-option-case x.safety
                                      :some (item-safety-case x.safety.val
                                                              :safe)
                                      :none nil)))
    (and (abi-option-case x.abi
                          :some (and x.extern
                                     (str-kind-case
                                      (str-lit->kind (abi->literal x.abi.val))
                                      :plain))
                          :none t)
         (not (and safe x.const (not x.async)))
         (not (and safe x.async (not x.const) pub)))))

(define abi-option-plain-p ((x abi-optionp))
  :returns (yes/no booleanp)
  :short "Check that an optional ABI is a string literal, raw or not,
          not a byte string or a C string."
  (abi-option-case x
                   :some (str-kind-case (str-lit->kind (abi->literal x.val))
                                        :plain)
                   :none t))

(define crate-ref-okp ((x path-ident-segmentp))
  :returns (yes/no booleanp)
  :short "Check that a path identifier segment is a @('CrateRef'):
          an identifier or @('self')."
  (path-ident-segment-case x
                           :identifier t
                           :self-lower t
                           :otherwise nil))

(define type-path-segments-simple-p ((segs type-path-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a type path have no arguments."
  (or (endp segs)
      (b* (((type-path-segment seg) (car segs)))
        (and (not seg.colons)
             (not seg.generic-args)
             (not seg.type-path-fn)
             (type-path-segments-simple-p (cdr segs)))))
  :hooks nil
  ///
  (fty::deffixequiv type-path-segments-simple-p
    :hints (("Goal"
             :induct (type-path-segments-simple-p segs)
             :in-theory (enable type-path-segments-simple-p)))))

(define type-path-simple-p ((path type-pathp))
  :returns (yes/no booleanp)
  :short "Check if a type path has the form of a simple path:
          no segment has arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "The path of a macro invocation item
     outside a block has this form:
     rustc's parser reads it as a simple path."))
  (type-path-segments-simple-p (type-path->segments path)))

(define macro-invocation-item-okp ((x macro-invocationp)
                                   (place item-placep)
                                   (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check the path of a macro invocation item, and what follows it,
          in a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "In a block, the item is a macro invocation statement,
     whose path rustc's parser reads as a path in an expression
     (see @(tsee type-path-expression-style-p));
     its group in braces is not followed by @('.') or @('?') [SC29],
     which would make it the start of an expression statement.
     Elsewhere, its path is a simple path
     (see @(tsee type-path-simple-p))."))
  (if (item-place-case place :statement)
      (and (type-path-expression-style-p (macro-invocation->path x))
           (or (not (macro-invocation-braced-p x))
               (not (or (next-punct-p "." follow)
                        (next-punct-p "?" follow)))))
    (type-path-simple-p (macro-invocation->path x))))

(define item-statement-start-okp ((x itemp) (after-attrs token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that rustc's parser reads an item in a block as an item."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item other than a macro invocation item
     does not start, after its outer attributes,
     as a statement that rustc's parser reads as one that starts with a path
     (see @(tsee path-statement-start-p)).
     A macro invocation item starts with its path,
     and rustc's parser reads it as a macro invocation statement."))
  (or (item-case x :macro-invocation-semi)
      (not (path-statement-start-p after-attrs))))

(define module-body-okp ((semicolon booleanp)
                         (inner-attrs attribute-listp)
                         (items item-listp))
  :returns (yes/no booleanp)
  :short "Check that a module written with @(';')
          has no inner attributes and no items."
  (or (not semicolon)
      (and (endp inner-attrs)
           (endp items))))

(define struct-struct-body-okp ((semicolon booleanp)
                                (fields struct-field-listp)
                                (final-comma booleanp))
  :returns (yes/no booleanp)
  :short "Check the body of a struct struct."
  :long
  (xdoc::topstring
   (xdoc::p
    "Written with @(';'), it has no fields and no final comma;
     otherwise a comma follows the last field only if there is one."))
  (if semicolon
      (and (endp fields) (not final-comma))
    (sep-after-element-okp (consp fields) final-comma)))

(define type-alias-where-okp ((where where-clause-optionp)
                              (type type-optionp)
                              (where-after where-clause-optionp))
  :returns (yes/no booleanp)
  :short "Check the two where clauses of a type alias."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without a type,
     the where clause after the type is there
     only after a where clause without items,
     as in @('type T where where U: Tr;'):
     rustc's parser reads the first where clause first,
     and rejects @('where') after the items of a where clause [SC23]."))
  (or (and type t)
      (not where-after)
      (where-clause-option-case where
                                :some (endp (where-clause->items where.val))
                                :none nil)))

(define impl-generics-okp ((generic-params generic-params-optionp)
                           (after token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check that the tokens after @('impl'), without generic parameters,
          do not start as generic parameters do."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser reads generic parameters after @('impl')
     where the tokens start as generic parameters do
     (see @(tsee generics-over-qpath-p)) [SC17],
     as in @('impl <T>::A {}'),
     whose generic parameters are @('<T>')."))
  (or (and generic-params t)
      (not (generics-over-qpath-p after))))

(define function-body-plain-token-trees ((body block-expression-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the body of a function: a block, or @(';')."
  (block-expression-option-case
   body
   :some (block-expression-plain-token-trees body.val)
   :none (plain-punct ";")))

(define negative-plain-token-trees ((negative booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees of an optional @('!')."
  (if negative (plain-punct "!") nil))

(define for-type-plain-token-trees ((type type-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the type after @('for') in a trait implementation:
          a type, or @('..')."
  (type-option-case type
                    :some (type-plain-token-trees type.val)
                    :none (plain-punct "..")))

(define item-list-body-plain-token-trees ((inner-attrs attribute-listp)
                                          (items item-listp))
  :returns (trees token-tree-listp)
  :short "The token trees of inner attributes and items in braces."
  (plain-braces (append (attribute-list-plain-token-trees inner-attrs)
                        (item-list-plain-token-trees items))))

(define struct-struct-body-plain-token-trees ((semicolon booleanp)
                                              (fields struct-field-listp)
                                              (final-comma booleanp))
  :returns (trees token-tree-listp)
  :short "The token trees of the body of a struct struct:
          @(';'), or its fields in braces."
  (if semicolon
      (plain-punct ";")
    (plain-braces (append (struct-field-list-plain-token-trees fields)
                          (plain-final-comma final-comma)))))

(define simple-path-option-grammaticalp ((x simple-path-optionp)
                                         (follow token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if an optional simple path is grammatical,
          where it is followed by @('follow')."
  (simple-path-option-case x
                           :some (simple-path-grammaticalp x.val follow)
                           :none t))

(define use-rename-plain-token-trees
  ((rename identifier-or-underscore-optionp))
  :returns (trees token-tree-listp)
  :short "The token trees of the optional @('as') and name
          of a simple use tree."
  (identifier-or-underscore-option-case
   rename
   :some (append (plain-kw "as")
                 (identifier-or-underscore-plain-token-trees rename.val))
   :none nil))

(defines use-tree-grammaticality
  :short "Grammaticality of use trees."

  (define use-tree-grammaticalp ((x use-treep))
    :returns (yes/no booleanp)
    :short "Check if a use tree is grammatical."
    :long
    (xdoc::topstring
     (xdoc::p
      "In a glob and in nested trees,
       a prefix is followed by @('::'),
       and nested trees have a comma after the last one
       only if they have one.
       The paths are simple paths."))
    (use-tree-case
     x
     :glob (and (simple-path-option-grammaticalp x.prefix
                                                 (append (plain-punct "::")
                                                         (plain-punct "*")))
                (or (not x.prefix) x.colons))
     :nested (and (use-tree-list-grammaticalp x.trees)
                  (simple-path-option-grammaticalp x.prefix
                                                   (append (plain-punct "::")
                                                           (plain-braces nil)))
                  (or (not x.prefix) x.colons)
                  (sep-after-element-okp (consp x.trees) x.final-comma))
     :simple (simple-path-grammaticalp
              x.path
              (use-rename-plain-token-trees x.rename)))
    :measure (use-tree-count x))

  (define use-tree-list-grammaticalp ((x use-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if use trees are grammatical."
    (or (endp x)
        (and (use-tree-grammaticalp (car x))
             (use-tree-list-grammaticalp (cdr x))))
    :measure (use-tree-list-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual use-tree-grammaticality))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines abstract-syntax-grammaticality
  :short "Grammaticality of the fixtypes of the clique."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where a predicate takes @('follow'),
     it is the list of token trees that follow the construct
     (see @(see grammaticality)).
     Where a predicate on types takes @('allow-plus'),
     it says whether the type is in a place where it may have bounds
     separated by @('+'), a @('Type'), or not, a @('TypeNoBounds').")
   (xdoc::p
    "Each predicate checks the grammaticality of the parts first,
     so that its other tests do not rule the recursive calls."))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Expressions.

  (define expression-grammaticalp ((x expressionp)
                                   (pos expression-positionp)
                                   (res expression-restrictionsp)
                                   (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an expression is grammatical,
            where rustc's parser reads it in a position,
            in a place with some restrictions,
            and it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The expression can be in the position
       (see @(tsee expression-position-okp)),
       its outer attributes are grammatical,
       and so are its parts, in their positions,
       with the following conditions.")
     (xdoc::p
      "The left operand of an operator is in the position
       of a left operand, with the bound of the position of the expression.
       Its right operand is in an operand position
       whose bound is the precedence of the operator
       if it associates to the right (an assignment),
       and one more otherwise.
       A comparison does not have a comparison as its left operand [SC23].
       The upper bound of a range is in an operand position
       whose bound is 4, one more than the precedence of ranges,
       and its first token is one that rustc's parser takes
       as the start of the upper bound
       (see @(tsee range-rhs-start-p)) [SC17];
       without an upper bound,
       @('..') is not followed by such a token [SC17].")
     (xdoc::p
      "The operand of a postfix operator is in the position
       of the operand of a postfix operator.
       A call does not have a field expression as its function,
       which would make a method call [SC17].
       A field expression is not followed by @('::')
       and the start of arguments [SC17]
       (see @(tsee expr-segment-args-absent-okp)).
       A tuple index after @('.') is one that rustc's parser reads there
       (see @(tsee tuple-index-after-dot-okp)).
       An await expression is not followed by an empty group in parentheses
       (see @(tsee empty-paren-group-next-p)) [SC23].")
     (xdoc::p
      "A struct expression is not where one is not allowed [SC23].
       The return type of a closure is followed by
       a block expression without outer attributes.
       The operand of @('return') starts as an expression does
       (see @(tsee expression-start-p)) [SC17],
       and without one, @('return') is not followed by such a token [SC17].
       The operand of @('break') is the same,
       but for a group in braces where a struct expression is not allowed;
       without a label, the operand does not start with a lifetime,
       which would be its label [SC17];
       a label without an operand is not followed by @(':') [SC23];
       and an operand that is a path of one segment
       is not followed by the start of an expression [SC23]
       (see @(tsee break-label-recovery-p)).
       Without a label, @('continue') is not followed
       by an identifier token [SC23]
       (see @(tsee next-ident-or-keyword-p)).
       The label of @('break'), of @('continue'),
       of a loop, and of a block
       is not @(''static') or @(''_') [SC23]
       (see @(tsee label-okp)).")
     (xdoc::p
      "The expressions in parentheses, brackets, and braces,
       and the operands of @('return') and @('break'),
       are in an operand position without a bound,
       without restrictions,
       but for @('allow-let') in parentheses
       (see @(tsee group-restrictions)).
       The right operand of an assignment has
       only the restriction against struct expressions, if any;
       the right operand of another operator,
       and the body of a closure,
       have the restrictions of the place
       but for the start of a statement
       (and for @('allow-let'), in the body of a closure).
       Where the place starts a statement,
       an expression with a block (see @(tsee expression-complete-p))
       is not the function of a call or the operand of an index,
       which rustc's parser does not read after it [SC29].")
     (xdoc::p
      "The conditions of @('if') and of @('while') are grammatical
       with the restrictions of a condition
       (see @(tsee conditions-grammaticalp)
       and @(tsee condition-restrictions)).
       The scrutinee of @('match') and the iterator of @('for')
       are in an operand position without a bound,
       where a struct expression is not allowed.
       The pattern of a @('for') without a label
       does not start as generic parameters do
       (see @(tsee generics-over-qpath-p)), as in @('for <T>::C in x {}'):
       rustc's parser reads a closure with a binder there,
       which is an unstable feature;
       after a label, it reads a @('for') loop.
       The block of @('if') has no inner attributes,
       which rustc's parser rejects there [SC23],
       and so has the block after @('else')
       (see @(tsee else-grammaticalp))."))
    (b* ((follow (token-tree-list-fix follow))
         (res (expression-restrictions-fix res))
         (no-struct (expression-restrictions->no-struct res))
         (stmt (expression-restrictions->statement res))
         (none (no-restrictions))
         (left-pos (expression-position-left
                    (expression-position-case pos
                                              :operand pos.bound
                                              :left pos.bound
                                              :otherwise 0)))
         (upper-pos (expression-position-operand 4))
         (rhs-res (change-expression-restrictions res :statement nil))
         (assign-res (make-expression-restrictions :no-struct no-struct
                                                   :statement nil
                                                   :allow-let nil))
         (attrs (expression-attrs x)))
      (and
       (expression-position-okp x pos stmt follow)
       (or (endp attrs)
           (attribute-list-grammaticalp
            attrs
            (doc-style-outer)
            (append (expression-after-attrs-plain-token-trees x) follow)))
       (expression-case
        x
        :literal-expression t
        :path-expression (and (path-expression-grammaticalp x.path follow)
                              (path-expression-follow-okp no-struct follow))
        :borrow-expression (expression-grammaticalp
                            x.expression
                            (expression-position-unary-operand)
                            res
                            follow)
        :dereference-expression (expression-grammaticalp
                                 x.expression
                                 (expression-position-unary-operand)
                                 res
                                 follow)
        :error-propagation-expression (expression-grammaticalp
                                       x.expression
                                       (expression-position-postfix-operand)
                                       res
                                       (append (plain-punct "?") follow))
        :negation-expression (expression-grammaticalp
                              x.expression
                              (expression-position-unary-operand)
                              res
                              follow)
        :arithmetic-or-logical-expression
        (and (expression-grammaticalp
              x.left
              left-pos
              res
              (append (arithmetic-or-logical-operator-plain-token-trees
                       x.operator)
                      (expression-plain-token-trees x.right)
                      follow))
             (expression-grammaticalp
              x.right
              (expression-position-operand (1+ (expression-precedence x)))
              rhs-res
              follow))
        :comparison-expression
        (and (expression-grammaticalp
              x.left
              left-pos
              res
              (append (comparison-operator-plain-token-trees x.operator)
                      (expression-plain-token-trees x.right)
                      follow))
             (expression-grammaticalp x.right
                                      (expression-position-operand 7)
                                      rhs-res
                                      follow)
             (not (expression-case x.left :comparison-expression)))
        :lazy-boolean-expression
        (and (expression-grammaticalp
              x.left
              left-pos
              res
              (append (lazy-boolean-operator-plain-token-trees x.operator)
                      (expression-plain-token-trees x.right)
                      follow))
             (expression-grammaticalp
              x.right
              (expression-position-operand (1+ (expression-precedence x)))
              rhs-res
              follow))
        :type-cast-expression
        (and (expression-grammaticalp x.expression
                                      left-pos
                                      res
                                      (append (plain-kw "as")
                                              (type-plain-token-trees x.type)
                                              follow))
             (type-grammaticalp x.type nil follow))
        :assignment-expression
        (and (expression-grammaticalp
              x.left
              left-pos
              res
              (append (plain-punct "=")
                      (expression-plain-token-trees x.right)
                      follow))
             (expression-grammaticalp x.right
                                      (expression-position-operand 2)
                                      assign-res
                                      follow))
        :compound-assignment-expression
        (and (expression-grammaticalp
              x.left
              left-pos
              res
              (append (compound-assignment-operator-plain-token-trees
                       x.operator)
                      (expression-plain-token-trees x.right)
                      follow))
             (expression-grammaticalp x.right
                                      (expression-position-operand 2)
                                      assign-res
                                      follow))
        :grouped-expression (expression-grammaticalp x.expression
                                                     (top-position)
                                                     (group-restrictions res)
                                                     nil)
        :array-expression (array-elements-option-grammaticalp x.elements)
        :await-expression (and (expression-grammaticalp
                                x.expression
                                (expression-position-postfix-operand)
                                res
                                (append (plain-punct ".")
                                        (plain-kw "await")
                                        follow))
                               (not (empty-paren-group-next-p follow)))
        :index-expression
        (and (expression-grammaticalp
              x.expression
              (expression-position-postfix-operand)
              res
              (append (plain-brackets (expression-plain-token-trees x.index))
                      follow))
             (expression-grammaticalp x.index (top-position) none nil)
             (not (and stmt (expression-complete-p x.expression))))
        :tuple-expression
        (and (expression-list-grammaticalp x.elements
                                           (group-restrictions res)
                                           (plain-final-comma x.final-comma))
             (tuple-expression-elements-okp x.elements x.final-comma))
        :tuple-indexing-expression
        (and (expression-grammaticalp
              x.expression
              (expression-position-postfix-operand)
              res
              (append (plain-punct ".")
                      (tuple-index-plain-token-trees x.index)
                      follow))
             (tuple-index-after-dot-okp x.index))
        :struct-expr-struct
        (b* ((rest (cond (x.base
                          (append
                           (plain-comma-if (consp x.fields))
                           (plain-punct "..")
                           (expression-option-plain-token-trees x.base)))
                         (x.et-cetera
                          (append (plain-comma-if (consp x.fields))
                                  (plain-punct "..")))
                         (t (plain-final-comma x.final-comma)))))
          (and (path-in-expression-grammaticalp
                x.path
                (append (plain-braces
                         (append (struct-expr-field-list-plain-token-trees
                                  x.fields)
                                 rest))
                        follow))
               (struct-expr-field-list-grammaticalp x.fields rest)
               (expression-option-grammaticalp x.base (top-position) none nil)
               (struct-expr-struct-rest-okp x.fields
                                            x.base
                                            x.et-cetera
                                            x.final-comma)
               (not no-struct)))
        :call-expression
        (b* ((end (plain-final-comma x.final-comma)))
          (and (expression-grammaticalp
                x.function
                (expression-position-postfix-operand)
                res
                (append (plain-parens
                         (append (expression-list-plain-token-trees
                                  x.arguments)
                                 end))
                        follow))
               (expression-list-grammaticalp x.arguments none end)
               (sep-after-element-okp (consp x.arguments) x.final-comma)
               (not (expression-case x.function :field-expression))
               (not (and stmt (expression-complete-p x.function)))))
        :method-call-expression
        (b* ((end (plain-final-comma x.final-comma))
             (args (plain-parens
                    (append (expression-list-plain-token-trees x.arguments)
                            end))))
          (and (expression-grammaticalp
                x.receiver
                (expression-position-postfix-operand)
                res
                (append (plain-punct ".")
                        (path-expr-segment-plain-token-trees x.segment)
                        args
                        follow))
               (path-expr-segment-grammaticalp x.segment (append args follow))
               (expression-list-grammaticalp x.arguments none end)
               (sep-after-element-okp (consp x.arguments) x.final-comma)))
        :field-expression
        (and (expression-grammaticalp
              x.expression
              (expression-position-postfix-operand)
              res
              (append (plain-punct ".")
                      (path-ident-segment-plain-token-trees x.name)
                      follow))
             (path-ident-segment-grammaticalp x.name)
             (expr-segment-args-absent-okp nil nil follow))
        :closure-expression
        (b* ((body (expression-plain-token-trees x.body))
             (after-params
              (append (if x.return-type
                          (append
                           (plain-punct "->")
                           (type-option-plain-token-trees x.return-type))
                        nil)
                      body
                      follow)))
          (and (closure-param-list-grammaticalp
                x.parameters
                (append (plain-final-comma x.final-comma)
                        (plain-punct "|")
                        after-params))
               (closure-params-okp x.or-or x.parameters x.final-comma)
               (if x.return-type
                   (and (type-option-grammaticalp x.return-type
                                                  t
                                                  (append body follow))
                        (expression-case x.body :block-expression)
                        (endp (expression-attrs x.body))
                        (block-expression-grammaticalp
                         (expression-block-expression->block x.body)))
                 (expression-grammaticalp
                  x.body
                  (top-position)
                  (change-expression-restrictions res
                                                  :statement nil
                                                  :allow-let nil)
                  follow))))
        :async-block-expression (block-expression-grammaticalp x.block)
        :continue-expression (and (label-okp x.label)
                                  (or (and x.label t)
                                      (not (next-ident-or-keyword-p follow))))
        :break-expression
        (expression-option-case
         x.expression
         :none (and (label-okp x.label)
                    (or (not (expression-start-p follow))
                        (and no-struct
                             (next-group-p (delim-brace) follow)))
                    (or (not x.label)
                        (not (next-punct-p ":" follow))))
         :some (b* ((tokens (expression-plain-token-trees x.expression.val)))
                 (and (label-okp x.label)
                      (expression-grammaticalp x.expression.val
                                               (top-position)
                                               none
                                               follow)
                      (expression-start-p tokens)
                      (not (and no-struct
                                (next-group-p (delim-brace) tokens)))
                      (or (and x.label t)
                          (not (next-lifetime-p tokens)))
                      (not (and (break-label-recovery-p x.expression.val)
                                (expression-start-p follow))))))
        :range-expr
        (and (expression-grammaticalp
              x.lower
              left-pos
              res
              (append (plain-punct "..")
                      (expression-plain-token-trees x.upper)
                      follow))
             (expression-grammaticalp x.upper upper-pos res follow)
             (range-rhs-start-p (expression-plain-token-trees x.upper)
                                no-struct))
        :range-from-expr
        (and (expression-grammaticalp x.lower
                                      left-pos
                                      res
                                      (append (plain-punct "..") follow))
             (not (range-rhs-start-p follow no-struct)))
        :range-to-expr
        (and (expression-grammaticalp x.upper upper-pos res follow)
             (range-rhs-start-p (expression-plain-token-trees x.upper)
                                no-struct))
        :range-full-expr (not (range-rhs-start-p follow no-struct))
        :range-inclusive-expr
        (and (expression-grammaticalp
              x.lower
              left-pos
              res
              (append (plain-punct "..=")
                      (expression-plain-token-trees x.upper)
                      follow))
             (expression-grammaticalp x.upper upper-pos res follow)
             (range-rhs-start-p (expression-plain-token-trees x.upper)
                                no-struct))
        :range-to-inclusive-expr
        (and (expression-grammaticalp x.upper upper-pos res follow)
             (range-rhs-start-p (expression-plain-token-trees x.upper)
                                no-struct))
        :return-expression
        (expression-option-case
         x.expression
         :none (not (expression-start-p follow))
         :some (and (expression-grammaticalp x.expression.val
                                             (top-position)
                                             none
                                             follow)
                    (expression-start-p
                     (expression-plain-token-trees x.expression.val))))
        :underscore-expression t
        :macro-invocation (macro-invocation-grammaticalp x.invocation t)
        :block-expression (block-expression-grammaticalp x.block)
        :const-block-expression (block-expression-grammaticalp x.block)
        :unsafe-block-expression (block-expression-grammaticalp x.block)
        :infinite-loop-expression (and (label-okp x.label)
                                       (block-expression-grammaticalp x.block))
        :predicate-loop-expression
        (and (label-okp x.label)
             (conditions-grammaticalp
              x.conditions
              (condition-restrictions)
              (append (block-expression-plain-token-trees x.block)
                      follow))
             (block-expression-grammaticalp x.block))
        :iterator-loop-expression
        (b* ((block (append (block-expression-plain-token-trees x.block)
                            follow)))
          (and (label-okp x.label)
               (pattern-grammaticalp
                x.pattern
                (append (plain-kw "in")
                        (expression-plain-token-trees x.iterator)
                        block))
               (expression-grammaticalp x.iterator
                                        (top-position)
                                        (no-struct-restrictions)
                                        block)
               (block-expression-grammaticalp x.block)
               (or (and x.label t)
                   (not (generics-over-qpath-p
                         (pattern-plain-token-trees x.pattern))))))
        :label-block-expression (and (label-okp x.label)
                                     (block-expression-grammaticalp x.block))
        :if-expression
        (and (conditions-grammaticalp
              x.conditions
              (condition-restrictions)
              (append (block-expression-plain-token-trees x.block)
                      (else-plain-token-trees x.else)
                      follow))
             (block-expression-grammaticalp x.block)
             (else-grammaticalp x.else follow)
             (endp (block-expression->inner-attrs x.block)))
        :match-expression
        (b* ((arms (match-arm-list-plain-token-trees x.arms)))
          (and (expression-grammaticalp
                x.scrutinee
                (top-position)
                (no-struct-restrictions)
                (append (plain-braces
                         (append (attribute-list-plain-token-trees
                                  x.inner-attrs)
                                 arms))
                        follow))
               (attribute-list-grammaticalp x.inner-attrs
                                            (doc-style-inner)
                                            arms)
               (match-arm-list-grammaticalp x.arms))))))
    :measure (expression-count x))

  (define expression-list-grammaticalp ((x expression-listp)
                                        (res expression-restrictionsp)
                                        (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if expressions separated by commas are grammatical,
            each in an operand position without a bound,
            in a place with some restrictions,
            where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (expression-grammaticalp
                (car x)
                (top-position)
                res
                (follow-in-list (plain-punct ",")
                                (expression-list-plain-token-trees (cdr x))
                                follow))
               (expression-list-grammaticalp (cdr x) res follow))))
    :measure (expression-list-count x))

  (define expression-option-grammaticalp ((x expression-optionp)
                                          (pos expression-positionp)
                                          (res expression-restrictionsp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an optional expression is grammatical,
            where rustc's parser reads it in a position,
            in a place with some restrictions,
            and it is followed by @('follow')."
    (expression-option-case x
                            :some (expression-grammaticalp x.val pos res follow)
                            :none t)
    :measure (expression-option-count x))

  (define else-grammaticalp ((x expression-optionp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if the optional branch after @('else')
            of an if expression is grammatical,
            where the expression is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The branch has no outer attributes,
       which rustc's parser rejects there [SC23].
       It is a block expression without inner attributes,
       which rustc's parser rejects there [SC23],
       or an if expression,
       which rustc's @('parse_expr_else') reads by itself,
       without the loops of a position:
       it is checked in the position of the operand of a postfix operator,
       which puts no condition on what follows it."))
    (expression-option-case
     x
     :some (and (expression-case
                 x.val
                 :block-expression
                 (and (block-expression-grammaticalp
                       (expression-block-expression->block x.val))
                      (endp (block-expression->inner-attrs
                             (expression-block-expression->block x.val))))
                 :if-expression (expression-grammaticalp
                                 x.val
                                 (expression-position-postfix-operand)
                                 (no-restrictions)
                                 follow)
                 :otherwise nil)
                (endp (expression-attrs x.val)))
     :none t)
    :measure (expression-option-count x))

  (define array-elements-grammaticalp ((x array-elementsp))
    :returns (yes/no booleanp)
    :short "Check if the elements of an array expression are grammatical."
    :long
    (xdoc::topstring
     (xdoc::p
      "Each expression is in an operand position without a bound,
       without restrictions.
       There is an element, and a final comma only after one;
       without elements, an array expression has none."))
    (array-elements-case
     x
     :list (and (expression-list-grammaticalp
                 x.elements
                 (no-restrictions)
                 (plain-final-comma x.final-comma))
                (consp x.elements)
                (sep-after-element-okp (consp x.elements) x.final-comma))
     :repeat (and (expression-grammaticalp
                   x.repeat-operand
                   (top-position)
                   (no-restrictions)
                   (append (plain-punct ";")
                           (expression-plain-token-trees x.length-operand)))
                  (expression-grammaticalp x.length-operand
                                           (top-position)
                                           (no-restrictions)
                                           nil)))
    :measure (array-elements-count x))

  (define array-elements-option-grammaticalp ((x array-elements-optionp))
    :returns (yes/no booleanp)
    :short "Check if the optional elements of an array expression
            are grammatical."
    (array-elements-option-case x
                                :some (array-elements-grammaticalp x.val)
                                :none t)
    :measure (array-elements-option-count x))

  (define struct-expr-field-grammaticalp ((x struct-expr-fieldp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a field of a struct expression is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed
       by the start of another one [SC17].
       Its expression is in an operand position without a bound,
       without restrictions.
       A tuple index is an integer literal
       with a suffix that rustc's parser accepts
       (see @(tsee tuple-index-okp))."))
    (b* ((follow (token-tree-list-fix follow)))
      (struct-expr-field-case
       x
       :shorthand (attribute-list-grammaticalp
                   x.attrs
                   (doc-style-outer)
                   (append (identifier-plain-token-trees x.name) follow))
       :identifier (and (attribute-list-grammaticalp
                         x.attrs
                         (doc-style-outer)
                         (append (identifier-plain-token-trees x.name)
                                 (plain-punct ":")
                                 (expression-plain-token-trees x.expression)
                                 follow))
                        (expression-grammaticalp x.expression
                                                 (top-position)
                                                 (no-restrictions)
                                                 follow))
       :tuple-index (and (attribute-list-grammaticalp
                          x.attrs
                          (doc-style-outer)
                          (append (tuple-index-plain-token-trees x.index)
                                  (plain-punct ":")
                                  (expression-plain-token-trees x.expression)
                                  follow))
                         (expression-grammaticalp x.expression
                                                  (top-position)
                                                  (no-restrictions)
                                                  follow)
                         (tuple-index-okp x.index))))
    :measure (struct-expr-field-count x))

  (define struct-expr-field-list-grammaticalp ((x struct-expr-field-listp)
                                               (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if fields of a struct expression separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (struct-expr-field-grammaticalp
                (car x)
                (follow-in-list
                 (plain-punct ",")
                 (struct-expr-field-list-plain-token-trees (cdr x))
                 follow))
               (struct-expr-field-list-grammaticalp (cdr x) follow))))
    :measure (struct-expr-field-list-count x))

  (define closure-param-grammaticalp ((x closure-paramp)
                                      (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a parameter of a closure is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed
       by the start of another one [SC17].
       Its type may have bounds."))
    (b* ((follow (token-tree-list-fix follow))
         ((closure-param x) x)
         (after-pattern
          (append (if x.type
                      (append (plain-punct ":")
                              (type-option-plain-token-trees x.type))
                    nil)
                  follow)))
      (and (attribute-list-grammaticalp
            x.attrs
            (doc-style-outer)
            (append (pattern-no-top-alt-plain-token-trees x.pattern)
                    after-pattern))
           (pattern-no-top-alt-grammaticalp x.pattern after-pattern)
           (type-option-grammaticalp x.type t follow)))
    :measure (closure-param-count x))

  (define closure-param-list-grammaticalp ((x closure-param-listp)
                                           (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if parameters of a closure separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (closure-param-grammaticalp
                (car x)
                (follow-in-list (plain-punct ",")
                                (closure-param-list-plain-token-trees (cdr x))
                                follow))
               (closure-param-list-grammaticalp (cdr x) follow))))
    :measure (closure-param-list-count x))

  (define match-arm-grammaticalp ((x match-armp)
                                  (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a match arm is grammatical,
            where it is followed by @('follow'),
            the token trees of the arms after it."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed
       by the start of another one [SC17].
       Its guard is grammatical with the restrictions of a guard
       (see @(tsee conditions-grammaticalp)
       and @(tsee guard-restrictions)).
       Its expression is in an operand position without a bound,
       with the restrictions of the start of a statement
       (see @(tsee statement-restrictions)).
       A comma follows the expression
       unless the arm is the last one, which nothing follows,
       or the expression has a block
       (see @(tsee expression-complete-p)),
       as rustc's @('parse_arm') requires."))
    (b* ((follow (token-tree-list-fix follow))
         ((match-arm x) x)
         (after-body (append (plain-comma-if x.comma) follow))
         (after-guard (append (plain-punct "=>")
                              (expression-plain-token-trees x.body)
                              after-body))
         (after-pattern (append (guard-plain-token-trees x.guard)
                                after-guard)))
      (and (attribute-list-grammaticalp
            x.attrs
            (doc-style-outer)
            (append (pattern-plain-token-trees x.pattern) after-pattern))
           (pattern-grammaticalp x.pattern after-pattern)
           (conditions-option-case
            x.guard
            :some (conditions-grammaticalp x.guard.val
                                           (guard-restrictions)
                                           after-guard)
            :none t)
           (expression-grammaticalp x.body
                                    (top-position)
                                    (statement-restrictions)
                                    after-body)
           (or x.comma
               (endp follow)
               (expression-complete-p x.body))))
    :measure (match-arm-count x))

  (define match-arm-list-grammaticalp ((x match-arm-listp))
    :returns (yes/no booleanp)
    :short "Check if the arms of a match expression are grammatical."
    (or (endp x)
        (and (match-arm-grammaticalp
              (car x)
              (match-arm-list-plain-token-trees (cdr x)))
             (match-arm-list-grammaticalp (cdr x))))
    :measure (match-arm-list-count x))

  (define conditions-grammaticalp ((x conditionsp)
                                   (res expression-restrictionsp)
                                   (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if conditions are grammatical,
            in a place with some restrictions,
            where they are followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The place is the condition of @('if') or @('while'),
       whose restrictions are those of @(tsee condition-restrictions),
       or the guard of a match arm,
       whose restrictions are those of @(tsee guard-restrictions).
       An expression is in an operand position without a bound,
       with the restrictions of the place.
       A let chain has a @('let') among its conditions [SC32]:
       conditions without one are an expression of @('&&').
       Which versions of Rust, and which editions,
       allow a let chain of more than one condition,
       and a @('let') in a guard,
       is a check after the parser."))
    (b* ((res (expression-restrictions-fix res))
         (follow (token-tree-list-fix follow)))
      (conditions-case
       x
       :expression (expression-grammaticalp x.expression
                                            (top-position)
                                            res
                                            follow)
       :let-chain (and (let-chain-condition-list-has-let-p x.conditions)
                       (let-chain-condition-list-grammaticalp x.conditions
                                                              res
                                                              follow))))
    :measure (conditions-count x))

  (define let-chain-condition-grammaticalp ((x let-chain-conditionp)
                                            (res expression-restrictionsp)
                                            (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a condition of a let chain is grammatical,
            in a place with some restrictions,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "An expression is in an operand position whose bound is 6,
       one more than the precedence of @('&&'),
       with the restrictions of the place.
       A @('let') has outer attributes that are not followed
       by the start of another one [SC17],
       and its scrutinee is in an operand position whose bound is 6,
       as rustc's @('parse_expr_let') reads it,
       where a struct expression is allowed
       only if the place allows one."))
    (b* ((res (expression-restrictions-fix res))
         (follow (token-tree-list-fix follow)))
      (let-chain-condition-case
       x
       :expression (expression-grammaticalp x.expression
                                            (expression-position-operand 6)
                                            res
                                            follow)
       :let (b* ((scrutinee (expression-plain-token-trees x.scrutinee)))
              (and (attribute-list-grammaticalp
                    x.attrs
                    (doc-style-outer)
                    (append (plain-kw "let")
                            (pattern-plain-token-trees x.pattern)
                            (plain-punct "=")
                            scrutinee
                            follow))
                   (pattern-grammaticalp
                    x.pattern
                    (append (plain-punct "=") scrutinee follow))
                   (expression-grammaticalp
                    x.scrutinee
                    (expression-position-operand 6)
                    (make-expression-restrictions
                     :no-struct (expression-restrictions->no-struct res)
                     :statement nil
                     :allow-let nil)
                    follow)))))
    :measure (let-chain-condition-count x))

  (define let-chain-condition-list-grammaticalp
    ((x let-chain-condition-listp)
     (res expression-restrictionsp)
     (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if the conditions of a let chain are grammatical,
            in a place with some restrictions,
            where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (let-chain-condition-grammaticalp
                (car x)
                res
                (follow-in-list
                 (plain-punct "&&")
                 (let-chain-condition-list-plain-token-trees (cdr x))
                 follow))
               (let-chain-condition-list-grammaticalp (cdr x) res follow))))
    :measure (let-chain-condition-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Blocks and statements.

  (define block-expression-grammaticalp ((x block-expressionp))
    :returns (yes/no booleanp)
    :short "Check if a block expression is grammatical."
    :long
    (xdoc::topstring
     (xdoc::p
      "The inner attributes are not followed
       by the start of another inner attribute [SC17].
       The statements are grammatical.
       The final operand is in an operand position without a bound,
       with the restrictions of the start of a statement
       (see @(tsee statement-restrictions)):
       it is an expression without a block
       (see @(tsee expression-complete-p)),
       since an expression with a block there
       is an expression statement without a semicolon,
       and rustc's parser does not read it
       as a macro invocation statement
       (see @(tsee statement-macro-p)),
       nor, after its outer attributes, as an item
       (see @(tsee path-start-item-p))."))
    (b* (((block-expression x) x)
         (final (expression-option-plain-token-trees x.final-operand)))
      (and (attribute-list-grammaticalp
            x.inner-attrs
            (doc-style-inner)
            (append (statement-list-plain-token-trees x.statements) final))
           (statement-list-grammaticalp x.statements final)
           (expression-option-grammaticalp x.final-operand
                                           (top-position)
                                           (statement-restrictions)
                                           nil)
           (expression-option-case
            x.final-operand
            :some (and (not (expression-complete-p x.final-operand.val))
                       (not (statement-macro-p x.final-operand.val nil)))
            :none t)
           (not (path-start-item-p (skip-outer-attributes final)))))
    :measure (block-expression-count x))

  (define block-expression-option-grammaticalp
    ((x block-expression-optionp))
    :returns (yes/no booleanp)
    :short "Check if an optional block expression is grammatical."
    (block-expression-option-case
     x
     :some (block-expression-grammaticalp x.val)
     :none t)
    :measure (block-expression-option-count x))

  (define statement-grammaticalp ((x statementp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a statement is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "An empty statement is grammatical.
       An item is grammatical in a block
       (see @(tsee item-grammaticalp)):
       a macro invocation item there is a macro invocation statement.")
     (xdoc::p
      "The outer attributes of a let statement are not followed
       by the start of another one [SC17].
       Its type may have bounds.
       Its expression is in an operand position without a bound,
       without restrictions.
       The block after @('else') is grammatical,
       and the expression and that block are as @(tsee let-else-okp) says.")
     (xdoc::p
      "The expression of an expression statement
       is in an operand position without a bound,
       with the restrictions of the start of a statement
       (see @(tsee statement-restrictions)).
       An expression without a block (see @(tsee expression-complete-p))
       is followed by a semicolon.
       An expression with a block that has no semicolon after it
       is not followed by one,
       which rustc's parser would take as its semicolon [SC17].
       rustc's parser does not read the statement
       as a macro invocation statement
       (see @(tsee statement-macro-p)),
       nor, after the outer attributes, as an item
       (see @(tsee path-start-item-p)),
       as in @('reuse < x;'),
       where it reads an item of an unstable feature."))
    (b* ((follow (token-tree-list-fix follow)))
      (statement-case
       x
       :empty t
       :item (item-grammaticalp x.item (item-place-statement) follow)
       :let-statement
       (b* ((type (colon-type-plain-token-trees x.type))
            (else (else-block-plain-token-trees x.else))
            (init (let-init-plain-token-trees x.expression x.else))
            (end (plain-punct ";")))
         (and (attribute-list-grammaticalp
               x.attrs
               (doc-style-outer)
               (append (plain-kw "let")
                       (pattern-no-top-alt-plain-token-trees x.pattern)
                       type
                       init
                       end))
              (pattern-no-top-alt-grammaticalp x.pattern
                                               (append type init end))
              (type-option-grammaticalp x.type t (append init end))
              (expression-option-grammaticalp x.expression
                                              (top-position)
                                              (no-restrictions)
                                              (append else end))
              (block-expression-option-grammaticalp x.else)
              (let-else-okp x.expression x.else)))
       :expression-statement
       (b* ((after (append (semicolon-if x.semicolon) follow)))
         (and (expression-grammaticalp x.expression
                                       (top-position)
                                       (statement-restrictions)
                                       after)
              (if (expression-complete-p x.expression)
                  (or x.semicolon
                      (not (next-punct-p ";" follow)))
                x.semicolon)
              (not (statement-macro-p x.expression after))
              (not (path-start-item-p
                    (skip-outer-attributes
                     (expression-plain-token-trees x.expression))))))))
    :measure (statement-count x))

  (define statement-list-grammaticalp ((x statement-listp)
                                       (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if statements are grammatical,
            where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (statement-grammaticalp
                (car x)
                (append (statement-list-plain-token-trees (cdr x)) follow))
               (statement-list-grammaticalp (cdr x) follow))))
    :measure (statement-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Items.

  (define item-grammaticalp ((x itemp)
                             (place item-placep)
                             (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an item is grammatical,
            where it is in a place and followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed by the start of another one
       [SC17];
       its visibility is grammatical;
       it can be in the place (see @(tsee item-place-okp));
       and in a block, rustc's parser reads it as an item
       (see @(tsee item-statement-start-okp)).")
     (xdoc::p
      "A module has inner attributes and items in braces,
       or, with @(';'), neither (see @(tsee module-body-okp)).
       The crate of an extern crate is an identifier or @('self').
       A function has qualifiers that rustc's parser reads as written
       (see @(tsee function-qualifiers-okp));
       a comma after its last parameter only if it has a parameter;
       parameters with patterns, or @('...');
       and a return type that may have bounds.
       The types of a type alias, of a constant item, of a static item,
       and of an implementation may have bounds;
       the two where clauses of a type alias are as
       @(tsee type-alias-where-okp) says.
       A struct, an enumeration, and a union have a comma
       after their last field or item only if they have one.
       The items of a trait and of an implementation are associated items,
       and those of an extern block are external items;
       the ABI of an extern block is a string literal, raw or not.
       Without generic parameters,
       the tokens after @('impl') do not start as generic parameters do
       (see @(tsee impl-generics-okp)).
       The trait of a trait implementation is followed by @('for').
       The path of a macro invocation item is a path in an expression
       in a block, and a simple path elsewhere
       (see @(tsee macro-invocation-item-okp)).
       The token tree of a @('macro_rules!') definition is a delimited group,
       and is well-formed."))
    (b* ((follow (token-tree-list-fix follow))
         (after-attrs (item-after-attrs-plain-token-trees x)))
      (and (attribute-list-grammaticalp (item-attrs x)
                                        (doc-style-outer)
                                        after-attrs)
           (item-case
            x
            :module
            (and (attribute-list-grammaticalp
                  x.inner-attrs
                  (doc-style-inner)
                  (item-list-plain-token-trees x.items))
                 (item-list-grammaticalp x.items (item-place-module) nil)
                 (module-body-okp x.semicolon x.inner-attrs x.items))
            :extern-crate (crate-ref-okp x.crate-ref)
            :use-declaration (use-tree-grammaticalp x.tree)
            :function
            (b* ((self (self-param-option-plain-token-trees x.self-param))
                 (params (function-param-list-plain-token-trees x.parameters))
                 (end (plain-final-comma x.final-comma))
                 (body (function-body-plain-token-trees x.body))
                 (after-return (append (where-clause-option-plain-token-trees
                                        x.where-clause)
                                       body)))
              (and (generic-params-option-grammaticalp x.generic-params)
                   (self-param-option-grammaticalp
                    x.self-param
                    (append (plain-comma-between self params) params end))
                   (function-param-list-grammaticalp x.parameters nil end)
                   (type-option-grammaticalp x.return-type t after-return)
                   (where-clause-option-grammaticalp x.where-clause body)
                   (block-expression-option-grammaticalp x.body)
                   (function-qualifiers-okp x.qualifiers
                                            (visibility-pub-p x.vis))
                   (bare-function-parameters-okp x.self-param
                                                 x.parameters
                                                 x.final-comma)))
            :type-alias
            (b* ((where-after (append (where-clause-option-plain-token-trees
                                       x.where-clause-after-type)
                                      (plain-punct ";")))
                 (after-where (append (default-type-plain-token-trees x.type)
                                      where-after)))
              (and (generic-params-option-grammaticalp x.generic-params)
                   (type-param-bounds-option-grammaticalp
                    x.bounds
                    (append (where-clause-option-plain-token-trees
                             x.where-clause)
                            after-where))
                   (where-clause-option-grammaticalp x.where-clause after-where)
                   (type-option-grammaticalp x.type t where-after)
                   (where-clause-option-grammaticalp x.where-clause-after-type
                                                     (plain-punct ";"))
                   (type-alias-where-okp x.where-clause
                                         x.type
                                         x.where-clause-after-type)))
            :struct-struct
            (and (generic-params-option-grammaticalp x.generic-params)
                 (where-clause-option-grammaticalp
                  x.where-clause
                  (struct-struct-body-plain-token-trees x.semicolon
                                                        x.fields
                                                        x.final-comma))
                 (struct-field-list-grammaticalp
                  x.fields
                  (plain-final-comma x.final-comma))
                 (struct-struct-body-okp x.semicolon x.fields x.final-comma))
            :tuple-struct
            (and (generic-params-option-grammaticalp x.generic-params)
                 (tuple-field-list-grammaticalp
                  x.fields
                  (plain-final-comma x.final-comma))
                 (where-clause-option-grammaticalp x.where-clause
                                                   (plain-punct ";"))
                 (sep-after-element-okp (consp x.fields) x.final-comma))
            :enumeration
            (and (generic-params-option-grammaticalp x.generic-params)
                 (where-clause-option-grammaticalp
                  x.where-clause
                  (plain-braces
                   (append (enum-item-list-plain-token-trees x.items)
                           (plain-final-comma x.final-comma))))
                 (enum-item-list-grammaticalp
                  x.items
                  (plain-final-comma x.final-comma))
                 (sep-after-element-okp (consp x.items) x.final-comma))
            :union
            (and (generic-params-option-grammaticalp x.generic-params)
                 (where-clause-option-grammaticalp
                  x.where-clause
                  (plain-braces
                   (append (struct-field-list-plain-token-trees x.fields)
                           (plain-final-comma x.final-comma))))
                 (struct-field-list-grammaticalp
                  x.fields
                  (plain-final-comma x.final-comma))
                 (sep-after-element-okp (consp x.fields) x.final-comma))
            :constant-item
            (and (type-grammaticalp
                  x.type
                  t
                  (append (default-expression-plain-token-trees x.expression)
                          (plain-punct ";")))
                 (expression-option-grammaticalp x.expression
                                                 (top-position)
                                                 (no-restrictions)
                                                 (plain-punct ";")))
            :static-item
            (and (type-grammaticalp
                  x.type
                  t
                  (append (default-expression-plain-token-trees x.expression)
                          (plain-punct ";")))
                 (expression-option-grammaticalp x.expression
                                                 (top-position)
                                                 (no-restrictions)
                                                 (plain-punct ";")))
            :trait
            (b* ((body (item-list-body-plain-token-trees x.inner-attrs
                                                         x.items)))
              (and (generic-params-option-grammaticalp x.generic-params)
                   (type-param-bounds-option-grammaticalp
                    x.bounds
                    (append (where-clause-option-plain-token-trees
                             x.where-clause)
                            body))
                   (where-clause-option-grammaticalp x.where-clause body)
                   (attribute-list-grammaticalp x.inner-attrs
                                                (doc-style-inner)
                                                (item-list-plain-token-trees
                                                 x.items))
                   (item-list-grammaticalp x.items
                                           (item-place-associated)
                                           nil)))
            :inherent-impl
            (b* ((body (item-list-body-plain-token-trees x.inner-attrs
                                                         x.items)))
              (and (generic-params-option-grammaticalp x.generic-params)
                   (type-grammaticalp
                    x.type
                    t
                    (append (where-clause-option-plain-token-trees
                             x.where-clause)
                            body))
                   (where-clause-option-grammaticalp x.where-clause body)
                   (attribute-list-grammaticalp x.inner-attrs
                                                (doc-style-inner)
                                                (item-list-plain-token-trees
                                                 x.items))
                   (item-list-grammaticalp x.items
                                           (item-place-associated)
                                           nil)
                   (impl-generics-okp
                    x.generic-params
                    (append (negative-plain-token-trees x.negative)
                            (type-plain-token-trees x.type)))))
            :trait-impl
            (b* ((body (item-list-body-plain-token-trees x.inner-attrs
                                                         x.items))
                 (after-type (append (where-clause-option-plain-token-trees
                                      x.where-clause)
                                     body)))
              (and (generic-params-option-grammaticalp x.generic-params)
                   (type-path-grammaticalp
                    x.trait
                    (append (plain-kw "for")
                            (for-type-plain-token-trees x.type)
                            after-type))
                   (type-option-grammaticalp x.type t after-type)
                   (where-clause-option-grammaticalp x.where-clause body)
                   (attribute-list-grammaticalp x.inner-attrs
                                                (doc-style-inner)
                                                (item-list-plain-token-trees
                                                 x.items))
                   (item-list-grammaticalp x.items
                                           (item-place-associated)
                                           nil)
                   (impl-generics-okp
                    x.generic-params
                    (append (negative-plain-token-trees x.negative)
                            (type-path-plain-token-trees x.trait)))))
            :extern-block
            (and (attribute-list-grammaticalp
                  x.inner-attrs
                  (doc-style-inner)
                  (item-list-plain-token-trees x.items))
                 (item-list-grammaticalp x.items (item-place-external) nil)
                 (abi-option-plain-p x.abi))
            :macro-invocation-semi
            (and (macro-invocation-grammaticalp x.invocation
                                                (item-place-case place
                                                                 :statement))
                 (macro-invocation-item-okp x.invocation place follow))
            :macro-rules-definition
            (and (token-tree-case x.tree :delimited)
                 (token-tree-wfp x.tree)))
           (visibility-option-grammaticalp (item-vis x))
           (item-place-okp x place)
           (or (not (item-place-case place :statement))
               (item-statement-start-okp x after-attrs))))
    :measure (item-count x))

  (define item-list-grammaticalp ((x item-listp)
                                  (place item-placep)
                                  (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if items are grammatical,
            where they are in a place and followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (item-grammaticalp (car x)
                                  place
                                  (append (item-list-plain-token-trees (cdr x))
                                          follow))
               (item-list-grammaticalp (cdr x) place follow))))
    :measure (item-list-count x))

  (define struct-field-grammaticalp ((x struct-fieldp)
                                     (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a field of a struct is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed by the start of another one
       [SC17], its visibility is grammatical,
       and its type may have bounds."))
    (b* (((struct-field x) x)
         (follow (token-tree-list-fix follow)))
      (and (attribute-list-grammaticalp x.attrs
                                        (doc-style-outer)
                                        (struct-field-plain-token-trees
                                         (change-struct-field x :attrs nil)))
           (type-grammaticalp x.type t follow)
           (visibility-option-grammaticalp x.vis)))
    :measure (struct-field-count x))

  (define struct-field-list-grammaticalp ((x struct-field-listp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if fields of a struct separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (struct-field-grammaticalp
                (car x)
                (follow-in-list (plain-punct ",")
                                (struct-field-list-plain-token-trees (cdr x))
                                follow))
               (struct-field-list-grammaticalp (cdr x) follow))))
    :measure (struct-field-list-count x))

  (define tuple-field-grammaticalp ((x tuple-fieldp)
                                    (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a field of a tuple struct is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed by the start of another one
       [SC17], its visibility is grammatical,
       its type may have bounds,
       and @('pub') before the type is not followed by
       the group of a restricted visibility
       (see @(tsee pub-before-type-okp))."))
    (b* (((tuple-field x) x)
         (follow (token-tree-list-fix follow)))
      (and (attribute-list-grammaticalp x.attrs
                                        (doc-style-outer)
                                        (tuple-field-plain-token-trees
                                         (change-tuple-field x :attrs nil)))
           (type-grammaticalp x.type t follow)
           (visibility-option-grammaticalp x.vis)
           (pub-before-type-okp x.vis (type-plain-token-trees x.type))))
    :measure (tuple-field-count x))

  (define tuple-field-list-grammaticalp ((x tuple-field-listp)
                                         (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if fields of a tuple struct separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (tuple-field-grammaticalp
                (car x)
                (follow-in-list (plain-punct ",")
                                (tuple-field-list-plain-token-trees (cdr x))
                                follow))
               (tuple-field-list-grammaticalp (cdr x) follow))))
    :measure (tuple-field-list-count x))

  (define enum-item-grammaticalp ((x enum-itemp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an item of an enumeration is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed by the start of another one
       [SC17], its visibility is grammatical,
       and its discriminant is an expression without restrictions."))
    (b* (((enum-item x) x)
         (follow (token-tree-list-fix follow)))
      (and (attribute-list-grammaticalp x.attrs
                                        (doc-style-outer)
                                        (enum-item-plain-token-trees
                                         (change-enum-item x :attrs nil)))
           (enum-item-fields-option-grammaticalp x.fields)
           (expression-option-grammaticalp x.discriminant
                                           (top-position)
                                           (no-restrictions)
                                           follow)
           (visibility-option-grammaticalp x.vis)))
    :measure (enum-item-count x))

  (define enum-item-list-grammaticalp ((x enum-item-listp)
                                       (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if items of an enumeration separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (enum-item-grammaticalp
                (car x)
                (follow-in-list (plain-punct ",")
                                (enum-item-list-plain-token-trees (cdr x))
                                follow))
               (enum-item-list-grammaticalp (cdr x) follow))))
    :measure (enum-item-list-count x))

  (define enum-item-fields-grammaticalp ((x enum-item-fieldsp))
    :returns (yes/no booleanp)
    :short "Check if the fields of an item of an enumeration are grammatical."
    :long
    (xdoc::topstring
     (xdoc::p
      "A comma follows the last field only if there is one."))
    (enum-item-fields-case
     x
     :enum-item-tuple (and (tuple-field-list-grammaticalp
                            x.fields
                            (plain-final-comma x.final-comma))
                           (sep-after-element-okp (consp x.fields)
                                                  x.final-comma))
     :enum-item-struct (and (struct-field-list-grammaticalp
                             x.fields
                             (plain-final-comma x.final-comma))
                            (sep-after-element-okp (consp x.fields)
                                                   x.final-comma)))
    :measure (enum-item-fields-count x))

  (define enum-item-fields-option-grammaticalp
    ((x enum-item-fields-optionp))
    :returns (yes/no booleanp)
    :short "Check if the optional fields of an item of an enumeration
            are grammatical."
    (enum-item-fields-option-case x
                                  :some (enum-item-fields-grammaticalp x.val)
                                  :none t)
    :measure (enum-item-fields-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Parameters.

  (define function-param-grammaticalp ((x function-paramp)
                                       (fn-pointer booleanp)
                                       (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a function parameter is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "@('fn-pointer') says whether it is a parameter
       of a function pointer type or of a function.
       rustc's parser reads the parameters of a function pointer type
       as those of a function, without requiring names:
       there a parameter has a pattern exactly when its tokens,
       after its outer attributes,
       start with an optional @('&'), @('&&'), or @('mut'),
       an identifier, a keyword, or @('_'), and @(':') [SC21]
       (see @(tsee named-param-start-p)).
       A parameter of a function has a pattern, or is @('...'):
       rustc's parser requires names
       in the editions 2021 and 2024.")
     (xdoc::p
      "Its tokens after its outer attributes
       do not start as a self parameter does [SC22]
       (see @(tsee self-param-start-p)).
       Its outer attributes are not followed
       by the start of another one [SC17]."))
    (b* ((follow (token-tree-list-fix follow))
         (after-attrs (append (function-param-after-attrs-plain-token-trees x)
                              follow)))
      (and (function-param-case
            x
            :function-param-pattern
            (and (attribute-list-grammaticalp x.attrs
                                              (doc-style-outer)
                                              after-attrs)
                 (pattern-no-top-alt-grammaticalp
                  x.pattern
                  (append (plain-punct ":")
                          (param-type-plain-token-trees x.type)
                          follow))
                 (type-option-grammaticalp x.type t follow)
                 (or (not fn-pointer)
                     (named-param-start-p after-attrs)))
            :variadic (attribute-list-grammaticalp x.attrs
                                                   (doc-style-outer)
                                                   after-attrs)
            :type (and (attribute-list-grammaticalp x.attrs
                                                    (doc-style-outer)
                                                    after-attrs)
                       (type-grammaticalp x.type t follow)
                       (and fn-pointer t)
                       (not (named-param-start-p after-attrs))))
           (not (self-param-start-p after-attrs))))
    :measure (function-param-count x))

  (define function-param-list-grammaticalp ((x function-param-listp)
                                            (fn-pointer booleanp)
                                            (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if function parameters separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (function-param-grammaticalp
                (car x)
                fn-pointer
                (follow-in-list (plain-punct ",")
                                (function-param-list-plain-token-trees (cdr x))
                                follow))
               (function-param-list-grammaticalp (cdr x) fn-pointer follow))))
    :measure (function-param-list-count x))

  (define self-param-grammaticalp ((x self-paramp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a self parameter is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "See @(tsee shorthand-self-okp).
       Its outer attributes are not followed
       by the start of another one [SC17]."))
    (b* ((follow (token-tree-list-fix follow))
         (after-attrs (append (self-param-after-attrs-plain-token-trees x)
                              follow)))
      (self-param-case
       x
       :shorthand-self (and (attribute-list-grammaticalp x.attrs
                                                         (doc-style-outer)
                                                         after-attrs)
                            (shorthand-self-okp x.reference x.lifetime follow))
       :typed-self (and (attribute-list-grammaticalp x.attrs
                                                     (doc-style-outer)
                                                     after-attrs)
                        (type-grammaticalp x.type t follow))))
    :measure (self-param-count x))

  (define self-param-option-grammaticalp ((x self-param-optionp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an optional self parameter is grammatical,
            where it is followed by @('follow')."
    (self-param-option-case x
                            :some (self-param-grammaticalp x.val follow)
                            :none t)
    :measure (self-param-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic parameters, where clauses, and trait bounds.

  (define generic-params-grammaticalp ((x generic-paramsp))
    :returns (yes/no booleanp)
    :short "Check if generic parameters are grammatical."
    (b* (((generic-params x) x))
      (and (generic-param-list-grammaticalp
            x.params
            (append (plain-final-comma x.final-comma) (plain-punct ">")))
           (sep-after-element-okp (consp x.params) x.final-comma)))
    :measure (generic-params-count x))

  (define generic-params-option-grammaticalp ((x generic-params-optionp))
    :returns (yes/no booleanp)
    :short "Check if optional generic parameters are grammatical."
    (generic-params-option-case x
                                :some (generic-params-grammaticalp x.val)
                                :none t)
    :measure (generic-params-option-count x))

  (define generic-param-grammaticalp ((x generic-paramp)
                                      (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a generic parameter is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its outer attributes are not followed
       by the start of another one [SC17].
       A part that is absent is not the start of what follows [SC17]:
       without bounds, a parameter is not followed by @(':'),
       and without a default, by @('=').
       The default of a const parameter is restricted
       (see @(tsee const-param-default-okp))."))
    (b* ((follow (token-tree-list-fix follow))
         (after-attrs (append (generic-param-after-attrs-plain-token-trees x)
                              follow)))
      (generic-param-case
       x
       :lifetime-param
       (and (attribute-list-grammaticalp x.attrs (doc-style-outer) after-attrs)
            (lifetime-bounds-option-grammaticalp x.bounds follow))
       :type-param
       (b* ((after-bounds (append (default-type-plain-token-trees x.default)
                                  follow)))
         (and (attribute-list-grammaticalp x.attrs
                                           (doc-style-outer)
                                           after-attrs)
              (type-param-bounds-option-grammaticalp x.bounds after-bounds)
              (type-option-grammaticalp x.default t follow)
              (absent-or-not-followed-by-p x.bounds ":" after-bounds)
              (absent-or-not-followed-by-p x.default "=" follow)))
       :const-param
       (b* ((after-type
             (append (default-expression-plain-token-trees x.default)
                     follow)))
         (and (attribute-list-grammaticalp x.attrs
                                           (doc-style-outer)
                                           after-attrs)
              (type-grammaticalp x.type t after-type)
              (expression-option-grammaticalp x.default
                                              (expression-position-const-arg)
                                              (no-restrictions)
                                              follow)
              (const-param-default-okp x.default)
              (absent-or-not-followed-by-p x.default "=" follow)))))
    :measure (generic-param-count x))

  (define generic-param-list-grammaticalp ((x generic-param-listp)
                                           (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if generic parameters separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (generic-param-grammaticalp
                (car x)
                (follow-in-list (plain-punct ",")
                                (generic-param-list-plain-token-trees (cdr x))
                                follow))
               (generic-param-list-grammaticalp (cdr x) follow))))
    :measure (generic-param-list-count x))

  (define where-clause-grammaticalp ((x where-clausep)
                                     (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a where clause is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The token trees after @('where') do not start
       as generic parameters do [SC20]
       (see @(tsee generics-over-qpath-p)).
       The items end where they cannot continue [SC17]
       (see @(tsee where-clause-end-okp))."))
    (b* ((follow (token-tree-list-fix follow))
         ((where-clause x) x)
         (after-items (append (plain-final-comma x.final-comma) follow)))
      (and (where-clause-item-list-grammaticalp x.items after-items)
           (sep-after-element-okp (consp x.items) x.final-comma)
           (not (generics-over-qpath-p
                 (append (where-clause-item-list-plain-token-trees x.items)
                         after-items)))
           (where-clause-end-okp x.items x.final-comma follow)))
    :measure (where-clause-count x))

  (define where-clause-option-grammaticalp ((x where-clause-optionp)
                                            (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an optional where clause is grammatical,
            where it is followed by @('follow')."
    (where-clause-option-case x
                              :some (where-clause-grammaticalp x.val follow)
                              :none t)
    :measure (where-clause-option-count x))

  (define where-clause-item-grammaticalp ((x where-clause-itemp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an item of a where clause is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Without @('ForLifetimes'), the type does not start with @('for')
       [SC17] (see @(tsee for-lifetimes-okp)),
       and it starts as types do [SC24]
       (see @(tsee where-clause-item-type-okp))."))
    (b* ((follow (token-tree-list-fix follow)))
      (where-clause-item-case
       x
       :lifetime-where-clause-item (lifetime-bounds-grammaticalp x.bounds
                                                                 follow)
       :type-bound-where-clause-item
       (and (generic-params-option-grammaticalp x.for-lifetimes)
            (type-grammaticalp
             x.type
             t
             (append (plain-punct ":")
                     (type-param-bounds-plain-token-trees x.bounds)
                     follow))
            (type-param-bounds-grammaticalp x.bounds follow)
            (for-lifetimes-okp x.for-lifetimes x.type)
            (where-clause-item-type-okp x.for-lifetimes x.type))
       :type-equality-where-clause-item
       (and (generic-params-option-grammaticalp x.for-lifetimes)
            (type-grammaticalp x.left
                               t
                               (append (eq-plain-token-trees x.eq-eq)
                                       (type-plain-token-trees x.right)
                                       follow))
            (type-grammaticalp x.right t follow)
            (for-lifetimes-okp x.for-lifetimes x.left)
            (where-clause-item-type-okp x.for-lifetimes x.left))))
    :measure (where-clause-item-count x))

  (define where-clause-item-list-grammaticalp ((x where-clause-item-listp)
                                               (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if items of a where clause separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (where-clause-item-grammaticalp
                (car x)
                (follow-in-list
                 (plain-punct ",")
                 (where-clause-item-list-plain-token-trees (cdr x))
                 follow))
               (where-clause-item-list-grammaticalp (cdr x) follow))))
    :measure (where-clause-item-list-count x))

  (define type-param-bounds-grammaticalp ((x type-param-boundsp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if type parameter bounds are grammatical,
            where they are followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A final @('+') is there only after a bound.
       The bounds end where they cannot continue [SC17]
       (see @(tsee bounds-end-okp))."))
    (b* ((follow (token-tree-list-fix follow))
         ((type-param-bounds x) x))
      (and (type-param-bound-list-grammaticalp
            x.bounds
            (append (final-plus x.final-plus) follow))
           (sep-after-element-okp (consp x.bounds) x.final-plus)
           (bounds-end-okp x.bounds x.final-plus follow)))
    :measure (type-param-bounds-count x))

  (define type-param-bounds-option-grammaticalp
    ((x type-param-bounds-optionp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if optional type parameter bounds are grammatical,
            where they are followed by @('follow')."
    (type-param-bounds-option-case
     x
     :some (type-param-bounds-grammaticalp x.val follow)
     :none t)
    :measure (type-param-bounds-option-count x))

  (define type-param-bound-grammaticalp ((x type-param-boundp)
                                         (paren-use-ok booleanp)
                                         (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a type parameter bound is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A trait bound does not have both @('?') and @('for')
       (see @(tsee trait-bound-okp)).
       A use bound has a final comma only after an argument.
       A use bound in parentheses,
       which the rules of the Reference do not have,
       is accepted by rustc's parser
       only as the first bound of a trait object type without @('dyn')
       (see @(tsee bare-trait-object-okp));
       @('paren-use-ok') says that the bound is in that place."))
    (b* ((follow (token-tree-list-fix follow)))
      (type-param-bound-case
       x
       :lifetime t
       :trait-bound (and (generic-params-option-grammaticalp x.for-lifetimes)
                         (type-path-grammaticalp
                          x.path
                          (trait-bound-path-follow x.paren follow))
                         (trait-bound-okp x.maybe x.for-lifetimes))
       :use-bound (and (sep-after-element-okp (consp x.args) x.final-comma)
                       (or (and paren-use-ok t)
                           (not x.paren)))))
    :measure (type-param-bound-count x))

  (define type-param-bound-list-grammaticalp ((x type-param-bound-listp)
                                              (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if type parameter bounds separated by @('+')
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (type-param-bound-grammaticalp
                (car x)
                nil
                (follow-in-list
                 (plain-punct "+")
                 (type-param-bound-list-plain-token-trees (cdr x))
                 follow))
               (type-param-bound-list-grammaticalp (cdr x) follow))))
    :measure (type-param-bound-list-count x))

  (define bare-trait-object-grammaticalp ((x type-param-boundsp)
                                          (allow-plus booleanp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if the bounds of a trait object type without @('dyn')
            are grammatical, where the type is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "There is a bound.
       Besides the grammaticality of the bounds,
       see @(tsee bare-trait-object-okp)."))
    (b* ((follow (token-tree-list-fix follow))
         ((type-param-bounds x) x)
         ((unless (consp x.bounds)) nil)
         (first (car x.bounds))
         (more (cdr x.bounds)))
      (and (type-param-bound-grammaticalp
            first
            t
            (append (bounds-tail-plain-token-trees more x.final-plus) follow))
           (type-param-bound-list-grammaticalp
            more
            (append (final-plus x.final-plus) follow))
           (bare-trait-object-okp first more x.final-plus allow-plus follow)))
    :measure (type-param-bounds-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Patterns.

  (define pattern-grammaticalp ((x patternp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a pattern is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "It has one alternative or more, separated by @('|').
       It is not followed by @('|') [SC17],
       which would start another alternative."))
    (b* ((follow (token-tree-list-fix follow))
         ((pattern x) x))
      (and (pattern-no-top-alt-list-grammaticalp x.alternatives follow)
           (consp x.alternatives)
           (not (next-punct-p "|" follow))))
    :measure (pattern-count x))

  (define pattern-list-grammaticalp ((x pattern-listp)
                                     (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if patterns separated by commas are grammatical,
            where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (pattern-grammaticalp
                (car x)
                (follow-in-list (plain-punct ",")
                                (pattern-list-plain-token-trees (cdr x))
                                follow))
               (pattern-list-grammaticalp (cdr x) follow))))
    :measure (pattern-list-count x))

  (define pattern-no-top-alt-grammaticalp ((x pattern-no-top-altp)
                                           (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a pattern without alternatives at the top
            is grammatical, where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The side conditions are these.
       Patterns end where they cannot continue [SC17].
       A literal pattern and a path pattern
       are not followed by @('..'), @('..='), or @('...'),
       nor, for a path pattern, by what would make its path
       the path of a longer pattern
       (see @(tsee path-pattern-end-okp)).
       A range pattern without an upper bound
       is not followed by the start of one,
       and neither is a rest pattern
       (see @(tsee range-end-start-p)).
       An identifier pattern ends where rustc's parser decides
       (see @(tsee identifier-pattern-follow-okp)).
       A literal at the start of a pattern is not a number
       with an invalid suffix [SC26] (see @(tsee literal-start-okp)).
       A path pattern is not one identifier, which is an identifier pattern,
       and a grouped pattern is not a rest pattern alone,
       which in parentheses is a tuple pattern [SC25].")
     (xdoc::p
      "Where the Reference and rustc's parser differ, we follow rustc's parser:
       the pattern after the @('&') of a reference pattern
       can be an obsolete range pattern
       (see @(tsee reference-pattern-operand-okp)),
       a literal pattern can have @('-') before any literal,
       and the bound of a range pattern can be any literal
       (see @(tsee range-pattern-bound))."))
    (b* ((follow (token-tree-list-fix follow)))
      (pattern-no-top-alt-case
       x
       :literal-pattern (and (literal-start-okp x.negative x.literal)
                             (not (next-range-op-p follow)))
       :identifier-pattern
       (and (pattern-no-top-alt-option-grammaticalp x.subpattern follow)
            (identifier-pattern-follow-okp x.ref x.subpattern follow))
       :wildcard-pattern t
       :rest-pattern (not (range-end-start-p follow))
       :reference-pattern
       (and (pattern-no-top-alt-grammaticalp x.pattern follow)
            (reference-pattern-mut-okp x.mut x.pattern)
            (reference-pattern-operand-okp x.pattern))
       :struct-pattern
       (b* ((end (struct-pattern-end-plain-token-trees (consp x.fields)
                                                       x.final-comma
                                                       x.et-cetera)))
         (and (path-in-expression-grammaticalp
               x.path
               (append (plain-braces
                        (append (struct-pattern-field-list-plain-token-trees
                                 x.fields)
                                end))
                       follow))
              (struct-pattern-field-list-grammaticalp x.fields end)
              (struct-pattern-elements-okp x.fields
                                           x.final-comma
                                           x.et-cetera)))
       :tuple-struct-pattern
       (b* ((end (plain-final-comma x.final-comma)))
         (and (path-in-expression-grammaticalp
               x.path
               (append (plain-parens
                        (append (pattern-list-plain-token-trees x.items)
                                end))
                       follow))
              (pattern-list-grammaticalp x.items end)
              (sep-after-element-okp (consp x.items) x.final-comma)))
       :tuple-pattern
       (and (pattern-list-grammaticalp x.items
                                       (plain-final-comma x.final-comma))
            (tuple-pattern-items-okp x.items x.final-comma))
       :grouped-pattern
       (and (pattern-grammaticalp x.pattern nil)
            (not (rest-pattern-alone-p x.pattern)))
       :slice-pattern
       (and (pattern-list-grammaticalp x.items
                                       (plain-final-comma x.final-comma))
            (sep-after-element-okp (consp x.items) x.final-comma))
       :path-pattern
       (and (path-expression-grammaticalp x.path follow)
            (not (single-identifier-path-expression-p x.path))
            (path-pattern-end-okp x.path follow))
       :macro-invocation (macro-invocation-grammaticalp x.invocation t)
       :range-exclusive-pattern
       (and (range-pattern-bound-grammaticalp
             x.lower
             (append (plain-punct "..")
                     (range-pattern-bound-plain-token-trees x.upper)
                     follow))
            (range-pattern-bound-grammaticalp x.upper follow)
            (range-lower-bound-okp x.lower))
       :range-inclusive-pattern
       (and (range-pattern-bound-grammaticalp
             x.lower
             (append (plain-punct "..=")
                     (range-pattern-bound-plain-token-trees x.upper)
                     follow))
            (range-pattern-bound-grammaticalp x.upper follow)
            (range-lower-bound-okp x.lower))
       :range-from-pattern
       (and (range-pattern-bound-grammaticalp
             x.lower
             (append (plain-punct "..") follow))
            (range-lower-bound-okp x.lower)
            (not (range-end-start-p follow)))
       :range-to-exclusive-pattern
       (range-pattern-bound-grammaticalp x.upper follow)
       :range-to-inclusive-pattern
       (range-pattern-bound-grammaticalp x.upper follow)
       :obsolete-range-pattern
       (and (range-pattern-bound-grammaticalp
             x.lower
             (append (plain-punct "...")
                     (range-pattern-bound-plain-token-trees x.upper)
                     follow))
            (range-pattern-bound-grammaticalp x.upper follow)
            (range-lower-bound-okp x.lower))))
    :measure (pattern-no-top-alt-count x))

  (define pattern-no-top-alt-list-grammaticalp
    ((x pattern-no-top-alt-listp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if patterns without alternatives at the top
            separated by @('|') are grammatical,
            where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (pattern-no-top-alt-grammaticalp
                (car x)
                (follow-in-list
                 (plain-punct "|")
                 (pattern-no-top-alt-list-plain-token-trees (cdr x))
                 follow))
               (pattern-no-top-alt-list-grammaticalp (cdr x) follow))))
    :measure (pattern-no-top-alt-list-count x))

  (define pattern-no-top-alt-option-grammaticalp
    ((x pattern-no-top-alt-optionp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an optional pattern without alternatives at the top
            is grammatical, where it is followed by @('follow')."
    (pattern-no-top-alt-option-case
     x
     :some (pattern-no-top-alt-grammaticalp x.val follow)
     :none t)
    :measure (pattern-no-top-alt-option-count x))

  (define range-pattern-bound-grammaticalp ((x range-pattern-boundp)
                                            (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a bound of a range pattern is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A literal can be any literal, with @('-') or not,
       as rustc's parser reads it (see @(tsee range-pattern-bound))."))
    (b* ((follow (token-tree-list-fix follow)))
      (range-pattern-bound-case
       x
       :literal t
       :path-expression (path-expression-grammaticalp x.path follow)))
    :measure (range-pattern-bound-count x))

  (define struct-pattern-field-grammaticalp ((x struct-pattern-fieldp)
                                             (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a field of a struct pattern is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A tuple index has a suffix that rustc's parser accepts [SC27]
       (see @(tsee tuple-index-okp)).
       A shorthand without @('ref') and @('mut') is not followed by @(':')
       [SC17] (see @(tsee shorthand-field-follow-okp)).
       The outer attributes are not followed
       by the start of another one [SC17]."))
    (b* ((follow (token-tree-list-fix follow))
         (after-attrs
          (append (struct-pattern-field-after-attrs-plain-token-trees x)
                  follow)))
      (struct-pattern-field-case
       x
       :tuple-index (and (attribute-list-grammaticalp x.attrs
                                                      (doc-style-outer)
                                                      after-attrs)
                         (pattern-grammaticalp x.pattern follow)
                         (tuple-index-okp x.index))
       :identifier (and (attribute-list-grammaticalp x.attrs
                                                     (doc-style-outer)
                                                     after-attrs)
                        (pattern-grammaticalp x.pattern follow))
       :shorthand (and (attribute-list-grammaticalp x.attrs
                                                    (doc-style-outer)
                                                    after-attrs)
                       (shorthand-field-follow-okp x.ref x.mut follow))
       :tuple-index-shorthand
       (and (attribute-list-grammaticalp x.attrs
                                         (doc-style-outer)
                                         after-attrs)
            (tuple-index-okp x.index)
            (shorthand-field-follow-okp x.ref x.mut follow))))
    :measure (struct-pattern-field-count x))

  (define struct-pattern-field-list-grammaticalp
    ((x struct-pattern-field-listp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if fields of a struct pattern separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (struct-pattern-field-grammaticalp
                (car x)
                (follow-in-list
                 (plain-punct ",")
                 (struct-pattern-field-list-plain-token-trees (cdr x))
                 follow))
               (struct-pattern-field-list-grammaticalp (cdr x) follow))))
    :measure (struct-pattern-field-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Types.

  (define type-grammaticalp ((x typep)
                             (allow-plus booleanp)
                             (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a type is grammatical,
            in a place where it may have bounds or not,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Where @('allow-plus') is @('nil'),
       the type is a @('TypeNoBounds') (see @(tsee type-no-bounds-p)).")
     (xdoc::p
      "The side condition @('[SC17]') is checked on these types:
       where @('+') is allowed,
       a parenthesized type that could be the first bound
       of a trait object type without @('dyn')
       (see @(tsee paren-first-bound-type-p))
       is not followed by @('+');
       a type path is not followed by @('!'),
       which would make it the path of a macro invocation,
       nor, where @('+') is allowed, by @('+');
       a bare function type or the function arguments of a path
       without a return type are not followed by @('->');
       and the lifetime after the @('&') of a reference type
       is the reference's (see @(tsee reference-type-lifetime-okp)).
       An impl trait type whose only bound is a lifetime
       is not followed by an identifier token [SC23]
       (see @(tsee impl-lifetime-bound-okp)).
       The bounds of a trait object type without @('dyn')
       are checked by @(tsee bare-trait-object-grammaticalp)."))
    (b* ((follow (token-tree-list-fix follow)))
      (and
       (type-case
        x
        :parenthesized-type
        (and (type-grammaticalp x.type t nil)
             (not (and allow-plus
                       (next-plus-like-p follow)
                       (paren-first-bound-type-p x.type))))
        :impl-trait-type (and (type-param-bounds-grammaticalp x.bounds follow)
                              (impl-lifetime-bound-okp x.bounds follow))
        :trait-object-type
        (if x.dyn
            (type-param-bounds-grammaticalp x.bounds follow)
          (bare-trait-object-grammaticalp x.bounds allow-plus follow))
        :type-path (and (type-path-grammaticalp x.path follow)
                        (not (next-punct-p "!" follow))
                        (not (and allow-plus (next-plus-like-p follow))))
        :tuple-type
        (and (type-list-grammaticalp x.elements
                                     (plain-final-comma x.final-comma))
             (tuple-type-elements-okp x.elements x.final-comma))
        :never-type t
        :raw-pointer-type (type-grammaticalp x.type nil follow)
        :reference-type
        (and (type-grammaticalp x.type nil follow)
             (reference-type-lifetime-okp x.lifetime x.mut x.type))
        :array-type
        (and (type-grammaticalp
              x.type
              t
              (append (plain-punct ";")
                      (expression-plain-token-trees x.length)))
             (expression-grammaticalp x.length
                                      (top-position)
                                      (no-restrictions)
                                      nil))
        :slice-type (type-grammaticalp x.type t nil)
        :inferred-type t
        :qualified-path-in-type
        (and (qualified-path-type-grammaticalp
              x.qualified-path-type
              (append (plain-punct "::")
                      (type-path-segment-list-plain-token-trees x.segments)
                      follow))
             (type-path-segment-list-grammaticalp x.segments follow)
             (consp x.segments))
        :bare-function-type
        (b* ((self (self-param-option-plain-token-trees x.self-param))
             (params (function-param-list-plain-token-trees x.parameters))
             (end (plain-final-comma x.final-comma)))
          (and (generic-params-option-grammaticalp x.for-lifetimes)
               (self-param-option-grammaticalp
                x.self-param
                (append (plain-comma-between self params) params end))
               (function-param-list-grammaticalp x.parameters t end)
               (type-option-grammaticalp x.return-type nil follow)
               (function-type-qualifiers-okp x.qualifiers)
               (bare-function-parameters-okp x.self-param
                                             x.parameters
                                             x.final-comma)
               (absent-or-not-followed-by-p x.return-type "->" follow)))
        :macro-invocation (macro-invocation-grammaticalp x.invocation nil)
        :typeof-type (expression-grammaticalp x.expression
                                              (top-position)
                                              (no-restrictions)
                                              nil))
       (or (and allow-plus t)
           (type-no-bounds-p x))))
    :measure (type-count x))

  (define type-list-grammaticalp ((x type-listp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if types separated by commas are grammatical,
            where they are followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Each type may have bounds."))
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (type-grammaticalp (car x)
                                  t
                                  (follow-in-list (plain-punct ",")
                                                  (type-list-plain-token-trees
                                                   (cdr x))
                                                  follow))
               (type-list-grammaticalp (cdr x) follow))))
    :measure (type-list-count x))

  (define type-option-grammaticalp ((x type-optionp)
                                    (allow-plus booleanp)
                                    (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an optional type is grammatical,
            in a place where it may have bounds or not,
            where it is followed by @('follow')."
    (type-option-case x
                      :some (type-grammaticalp x.val allow-plus follow)
                      :none t)
    :measure (type-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Paths.

  (define path-in-expression-grammaticalp ((x path-in-expressionp)
                                           (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a path in an expression is grammatical,
            where it is followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow))
         ((path-in-expression x) x))
      (and (path-expr-segment-list-grammaticalp x.segments follow)
           (consp x.segments)))
    :measure (path-in-expression-count x))

  (define path-expr-segment-grammaticalp ((x path-expr-segmentp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a segment of a path in an expression is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Without arguments, it is not followed by @('::')
       and the start of arguments [SC17]."))
    (b* ((follow (token-tree-list-fix follow))
         ((path-expr-segment x) x))
      (and (generic-args-option-grammaticalp x.generic-args)
           (type-path-fn-option-grammaticalp x.type-path-fn follow)
           (path-ident-segment-grammaticalp x.ident)
           (path-expr-segment-okp x.generic-args x.type-path-fn)
           (expr-segment-args-absent-okp x.generic-args
                                         x.type-path-fn
                                         follow)))
    :measure (path-expr-segment-count x))

  (define path-expr-segment-list-grammaticalp ((x path-expr-segment-listp)
                                               (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if segments of a path in an expression
            separated by @('::') are grammatical,
            where they are followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The path is not followed by @('::') and another segment [SC17]."))
    (b* ((follow (token-tree-list-fix follow)))
      (if (endp x)
          (not (path-continues-p follow))
        (and (path-expr-segment-grammaticalp
              (car x)
              (follow-in-list
               (plain-punct "::")
               (path-expr-segment-list-plain-token-trees (cdr x))
               follow))
             (path-expr-segment-list-grammaticalp (cdr x) follow))))
    :measure (path-expr-segment-list-count x))

  (define path-expression-grammaticalp ((x path-expressionp)
                                        (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a path expression is grammatical,
            where it is followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (path-expression-case
       x
       :path-in-expression (path-in-expression-grammaticalp x.path follow)
       :qualified-path-in-expression
       (and (qualified-path-type-grammaticalp
             x.qualified-path-type
             (append (plain-punct "::")
                     (path-expr-segment-list-plain-token-trees x.segments)
                     follow))
            (path-expr-segment-list-grammaticalp x.segments follow)
            (consp x.segments))))
    :measure (path-expression-count x))

  (define qualified-path-type-grammaticalp ((x qualified-path-typep)
                                            (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a qualified path type is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its type may have bounds."))
    (b* ((follow (token-tree-list-fix follow))
         ((qualified-path-type x) x)
         (close (append (plain-punct ">") follow)))
      (and (type-grammaticalp
            x.type
            t
            (append (as-trait-plain-token-trees x.trait) close))
           (type-path-option-grammaticalp x.trait close)))
    :measure (qualified-path-type-count x))

  (define type-path-grammaticalp ((x type-pathp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a type path is grammatical,
            where it is followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow))
         ((type-path x) x))
      (and (type-path-segment-list-grammaticalp x.segments follow)
           (consp x.segments)))
    :measure (type-path-count x))

  (define type-path-option-grammaticalp ((x type-path-optionp)
                                         (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if an optional type path is grammatical,
            where it is followed by @('follow')."
    (type-path-option-case x
                           :some (type-path-grammaticalp x.val follow)
                           :none t)
    :measure (type-path-option-count x))

  (define type-path-segment-grammaticalp ((x type-path-segmentp)
                                          (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a segment of a type path is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "See @(tsee type-path-segment-okp).
       Without arguments, it is not followed
       by the start of arguments [SC17]
       (see @(tsee type-path-args-start-p))."))
    (b* ((follow (token-tree-list-fix follow))
         ((type-path-segment x) x))
      (and (generic-args-option-grammaticalp x.generic-args)
           (type-path-fn-option-grammaticalp x.type-path-fn follow)
           (path-ident-segment-grammaticalp x.ident)
           (type-path-segment-okp x.colons x.generic-args x.type-path-fn)
           (segment-args-absent-okp x.generic-args x.type-path-fn follow)))
    :measure (type-path-segment-count x))

  (define type-path-segment-list-grammaticalp ((x type-path-segment-listp)
                                               (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if segments of a type path separated by @('::')
            are grammatical, where they are followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The path is not followed by @('::') and another segment [SC17]."))
    (b* ((follow (token-tree-list-fix follow)))
      (if (endp x)
          (not (path-continues-p follow))
        (and (type-path-segment-grammaticalp
              (car x)
              (follow-in-list
               (plain-punct "::")
               (type-path-segment-list-plain-token-trees (cdr x))
               follow))
             (type-path-segment-list-grammaticalp (cdr x) follow))))
    :measure (type-path-segment-list-count x))

  (define type-path-fn-grammaticalp ((x type-path-fnp)
                                     (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if the function arguments of a segment of a path
            are grammatical, where they are followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The inputs may have bounds; the output is a @('TypeNoBounds').
       A final comma is there only after an input.
       Without an output, they are not followed by @('->') [SC17].
       An output that ends with a type
       at the end of which rustc's parser recovers a qualified path
       is not followed by @('::') [SC23] (see @(tsee fn-output-okp))."))
    (b* ((follow (token-tree-list-fix follow))
         ((type-path-fn x) x))
      (and (type-list-grammaticalp x.inputs (plain-final-comma x.final-comma))
           (type-option-grammaticalp x.output nil follow)
           (sep-after-element-okp (consp x.inputs) x.final-comma)
           (absent-or-not-followed-by-p x.output "->" follow)
           (fn-output-okp x.output follow)))
    :measure (type-path-fn-count x))

  (define type-path-fn-option-grammaticalp ((x type-path-fn-optionp)
                                            (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if optional function arguments of a segment of a path
            are grammatical, where they are followed by @('follow')."
    (type-path-fn-option-case x
                              :some (type-path-fn-grammaticalp x.val follow)
                              :none t)
    :measure (type-path-fn-option-count x))

  (define macro-invocation-grammaticalp ((x macro-invocationp)
                                         (expression-style booleanp))
    :returns (yes/no booleanp)
    :short "Check if a macro invocation is grammatical,
            in a type or, if @('expression-style') holds,
            in an expression or a pattern."
    :long
    (xdoc::topstring
     (xdoc::p
      "Its path is a type path,
       which in an expression or a pattern
       has the form of a path in an expression
       (see @(tsee type-path-expression-style-p)),
       as rustc's parser reads it there.
       Its token tree is a delimited group, and is well-formed."))
    (b* (((macro-invocation x) x))
      (and (type-path-grammaticalp x.path
                                   (append (plain-punct "!") (list x.tree)))
           (or (not expression-style)
               (type-path-expression-style-p x.path))
           (token-tree-case x.tree :delimited)
           (token-tree-wfp x.tree)))
    :measure (macro-invocation-count x))

  (define generic-args-grammaticalp ((x generic-argsp))
    :returns (yes/no booleanp)
    :short "Check if generic arguments are grammatical."
    (b* (((generic-args x) x))
      (and (generic-arg-list-grammaticalp
            x.args
            (append (plain-final-comma x.final-comma) (plain-punct ">")))
           (sep-after-element-okp (consp x.args) x.final-comma)))
    :measure (generic-args-count x))

  (define generic-args-option-grammaticalp ((x generic-args-optionp))
    :returns (yes/no booleanp)
    :short "Check if optional generic arguments are grammatical."
    (generic-args-option-case x
                              :some (generic-args-grammaticalp x.val)
                              :none t)
    :measure (generic-args-option-count x))

  (define generic-arg-grammaticalp ((x generic-argp) (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if a generic argument is grammatical,
            where it is followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "A lifetime is not followed by @('+') [SC17],
       which would make it the first bound of a trait object type.
       A type is not the start of an associated item constraint [SC17],
       and starts as types do [SC24]
       (see @(tsee generic-arg-type-okp)),
       and so does the type after @('=') in a binding.
       A @('GenericArgsConst') holds a restricted expression
       (see @(tsee generic-args-const-expression-p))."))
    (b* ((follow (token-tree-list-fix follow)))
      (generic-arg-case
       x
       :lifetime (not (next-plus-like-p follow))
       :type (and (type-grammaticalp x.type t follow)
                  (generic-arg-type-okp x.type follow))
       :generic-args-const
       (and (expression-grammaticalp x.expression
                                     (expression-position-const-arg)
                                     (no-restrictions)
                                     follow)
            (generic-args-const-expression-p x.expression))
       :generic-args-binding
       (and (type-path-segment-grammaticalp
             x.segment
             (append (plain-punct "=") (type-plain-token-trees x.type) follow))
            (type-grammaticalp x.type t follow)
            (type-starts-as-types-do-p x.type))
       :generic-args-bounds
       (and (type-path-segment-grammaticalp
             x.segment
             (append (plain-punct ":")
                     (type-param-bounds-plain-token-trees x.bounds)
                     follow))
            (type-param-bounds-grammaticalp x.bounds follow))))
    :measure (generic-arg-count x))

  (define generic-arg-list-grammaticalp ((x generic-arg-listp)
                                         (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if generic arguments separated by commas
            are grammatical, where they are followed by @('follow')."
    (b* ((follow (token-tree-list-fix follow)))
      (or (endp x)
          (and (generic-arg-grammaticalp
                (car x)
                (follow-in-list (plain-punct ",")
                                (generic-arg-list-plain-token-trees (cdr x))
                                follow))
               (generic-arg-list-grammaticalp (cdr x) follow))))
    :measure (generic-arg-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Attributes.

  (define attribute-grammaticalp ((x attributep) (style doc-stylep))
    :returns (yes/no booleanp)
    :short "Check if an attribute is grammatical,
            where an attribute of a given style is written."
    :long
    (xdoc::topstring
     (xdoc::p
      "An inner attribute is where inner attributes are written,
       an outer one where outer ones are,
       and a doc comment has the style of the place."))
    (attribute-case
     x
     :inner-attribute (and (attr-grammaticalp x.attr)
                           (doc-style-case style :inner))
     :outer-attribute (and (attr-grammaticalp x.attr)
                           (doc-style-case style :outer))
     :doc-comment (equal x.style (doc-style-fix style)))
    :measure (attribute-count x))

  (define attribute-list-grammaticalp ((x attribute-listp)
                                       (style doc-stylep)
                                       (follow token-tree-listp))
    :returns (yes/no booleanp)
    :short "Check if attributes are grammatical,
            where attributes of a given style are written
            and they are followed by @('follow')."
    :long
    (xdoc::topstring
     (xdoc::p
      "They are not followed by the start of another attribute
       of that style [SC17]."))
    (b* ((follow (token-tree-list-fix follow)))
      (if (endp x)
          (not (attribute-start-p style follow))
        (and (attribute-grammaticalp (car x) style)
             (attribute-list-grammaticalp (cdr x) style follow))))
    :measure (attribute-list-count x))

  (define attr-grammaticalp ((x attrp))
    :returns (yes/no booleanp)
    :short "Check if the contents of an attribute are grammatical."
    :long
    (xdoc::topstring
     (xdoc::p
      "The contents end the group of the attribute,
       and, with @('unsafe'), the group after @('unsafe').
       The path is followed by the input."))
    (b* (((attr x) x))
      (and (attr-input-option-grammaticalp x.input)
           (simple-path-grammaticalp
            x.path
            (attr-input-option-plain-token-trees x.input))))
    :measure (attr-count x))

  (define attr-input-grammaticalp ((x attr-inputp))
    :returns (yes/no booleanp)
    :short "Check if the input of an attribute is grammatical."
    :long
    (xdoc::topstring
     (xdoc::p
      "A token tree is a delimited group, and is well-formed.
       An expression ends the group of the attribute."))
    (attr-input-case
     x
     :delim-token-tree (and (token-tree-case x.tree :delimited)
                            (token-tree-wfp x.tree))
     :expression (expression-grammaticalp x.expression
                                          (top-position)
                                          (no-restrictions)
                                          nil))
    :measure (attr-input-count x))

  (define attr-input-option-grammaticalp ((x attr-input-optionp))
    :returns (yes/no booleanp)
    :short "Check if the optional input of an attribute is grammatical."
    (attr-input-option-case x
                            :some (attr-input-grammaticalp x.val)
                            :none t)
    :measure (attr-input-option-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual abstract-syntax-grammaticality))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-grammaticalp ((x cratep))
  :returns (yes/no booleanp)
  :short "Check if a crate is grammatical."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its inner attributes are not followed by the start of another one
     [SC17], and its items are in a module."))
  (b* (((crate x) x))
    (and (attribute-list-grammaticalp x.attrs
                                      (doc-style-inner)
                                      (item-list-plain-token-trees x.items))
         (item-list-grammaticalp x.items (item-place-module) nil))))
