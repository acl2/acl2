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

(include-book "kestrel/fty/deffold-map" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ abstract-syntax-operations
  :parents (syntax-for-tools)
  :short "Operations on the abstract syntax of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define a witness of each fixtype of the abstract syntax
     (see @(see abstract-syntax-trees));
     the erasure of node information,
     modulo which the theorems about the abstract syntax are stated;
     and the precedences and associativities of the operators,
     after the Reference's table."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ abstract-syntax-witnesses
  :parents (abstract-syntax-operations)
  :short "Witnesses of the fixtypes of the abstract syntax."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is one for each fixtype that is a product or a sum.
     The witness of a list or an option fixtype is @('nil').
     See @(see rust::irr-edition) for the purpose of these witnesses."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-identifier
  :short "An identifier witness."
  :type identifierp
  :body (make-identifier :info (irr-node-info)
                         :name ""
                         :raw nil
                         :spelling ""))

(defirrelevant irr-identifier-or-underscore
  :short "An identifier-or-underscore witness."
  :type identifier-or-underscorep
  :body (identifier-or-underscore-underscore (irr-node-info)))

(defirrelevant irr-lifetime
  :short "A lifetime witness."
  :type lifetimep
  :body (make-lifetime :info (irr-node-info) :name "" :raw nil :spelling ""))

(defirrelevant irr-tuple-index
  :short "A tuple-index witness."
  :type tuple-indexp
  :body (make-tuple-index :info (irr-node-info) :literal (irr-lit)))

(defirrelevant irr-literal
  :short "A literal witness."
  :type literalp
  :body (literal-bool nil))

(defirrelevant irr-abi
  :short "An ABI witness."
  :type abip
  :body (make-abi :info (irr-node-info) :literal (irr-str-lit)))

(defirrelevant irr-item-safety
  :short "An item-safety witness."
  :type item-safetyp
  :body (item-safety-safe))

(defirrelevant irr-path-ident-segment
  :short "A path-identifier-segment witness."
  :type path-ident-segmentp
  :body (path-ident-segment-crate (irr-node-info)))

(defirrelevant irr-simple-path
  :short "A simple-path witness."
  :type simple-pathp
  :body (make-simple-path :info (irr-node-info)
                          :leading-colons nil
                          :segments nil))

(defirrelevant irr-visibility
  :short "A visibility witness."
  :type visibilityp
  :body (visibility-pub (irr-node-info)))

(defirrelevant irr-use-tree
  :short "A use-tree witness."
  :type use-treep
  :body (make-use-tree-glob :info (irr-node-info) :prefix nil :colons nil))

(defirrelevant irr-lifetime-bounds
  :short "A lifetime-bounds witness."
  :type lifetime-boundsp
  :body (make-lifetime-bounds :lifetimes nil :final-plus nil))

(defirrelevant irr-use-bound-generic-arg
  :short "A witness of the arguments of use bounds."
  :type use-bound-generic-argp
  :body (use-bound-generic-arg-self-upper (irr-node-info)))

(defirrelevant irr-function-qualifiers
  :short "A function-qualifiers witness."
  :type function-qualifiersp
  :body (make-function-qualifiers :const nil
                                  :async nil
                                  :safety nil
                                  :extern nil
                                  :abi nil))

(defirrelevant irr-function-type-qualifiers
  :short "A witness of the qualifiers of function pointer types."
  :type function-type-qualifiersp
  :body (make-function-type-qualifiers :safety nil :extern nil :abi nil))

(defirrelevant irr-arithmetic-or-logical-operator
  :short "An arithmetic-or-logical-operator witness."
  :type arithmetic-or-logical-operatorp
  :body (arithmetic-or-logical-operator-add))

(defirrelevant irr-comparison-operator
  :short "A comparison-operator witness."
  :type comparison-operatorp
  :body (comparison-operator-eq))

(defirrelevant irr-lazy-boolean-operator
  :short "A lazy-boolean-operator witness."
  :type lazy-boolean-operatorp
  :body (lazy-boolean-operator-or))

(defirrelevant irr-negation-operator
  :short "A negation-operator witness."
  :type negation-operatorp
  :body (negation-operator-neg))

(defirrelevant irr-expression
  :short "An expression witness."
  :type expressionp
  :body (make-literal-expression :info (irr-node-info)
                                 :attrs nil
                                 :literal (irr-literal)))

(defirrelevant irr-array-elements
  :short "A witness of the elements of array expressions."
  :type array-elementsp
  :body (make-array-elements-list :info (irr-node-info)
                                  :elements nil
                                  :final-comma nil))

(defirrelevant irr-struct-expr-field
  :short "A witness of the fields of struct expressions."
  :type struct-expr-fieldp
  :body (make-struct-expr-field-shorthand :info (irr-node-info)
                                          :attrs nil
                                          :name (irr-identifier)))

(defirrelevant irr-pattern-no-top-alt
  :short "A witness of the patterns without alternatives at the top."
  :type pattern-no-top-altp
  :body (wildcard-pattern (irr-node-info)))

(defirrelevant irr-pattern
  :short "A pattern witness."
  :type patternp
  :body (make-pattern :info (irr-node-info)
                      :leading-bar nil
                      :alternatives (list (irr-pattern-no-top-alt))))

(defirrelevant irr-closure-param
  :short "A witness of the parameters of closures."
  :type closure-paramp
  :body (make-closure-param :info (irr-node-info)
                            :attrs nil
                            :pattern (irr-pattern-no-top-alt)
                            :type nil))

(defirrelevant irr-match-arm
  :short "A match-arm witness."
  :type match-armp
  :body (make-match-arm :info (irr-node-info)
                        :attrs nil
                        :pattern (irr-pattern)
                        :guard nil
                        :body (irr-expression)
                        :comma nil))

(defirrelevant irr-conditions
  :short "A conditions witness."
  :type conditionsp
  :body (conditions-expression (irr-expression)))

(defirrelevant irr-let-chain-condition
  :short "A witness of the conditions of let chains."
  :type let-chain-conditionp
  :body (let-chain-condition-expression (irr-expression)))

(defirrelevant irr-block-expression
  :short "A block-expression witness."
  :type block-expressionp
  :body (make-block-expression :info (irr-node-info)
                               :inner-attrs nil
                               :statements nil
                               :final-operand nil))

(defirrelevant irr-statement
  :short "A statement witness."
  :type statementp
  :body (statement-empty (irr-node-info)))

(defirrelevant irr-item
  :short "An item witness."
  :type itemp
  :body (make-macro-invocation-semi
         :info (irr-node-info)
         :attrs nil
         :invocation (make-macro-invocation
                      :info (irr-node-info)
                      :path (make-type-path :info (irr-node-info)
                                            :leading-colons nil
                                            :segments nil)
                      :tree (irr-token-tree))))

(defirrelevant irr-function-param
  :short "A function-parameter witness."
  :type function-paramp
  :body (make-function-param-variadic :info (irr-node-info) :attrs nil))

(defirrelevant irr-self-param
  :short "A self-parameter witness."
  :type self-paramp
  :body (make-shorthand-self :info (irr-node-info)
                             :attrs nil
                             :reference nil
                             :lifetime nil
                             :mut nil))

(defirrelevant irr-type
  :short "A type witness."
  :type typep
  :body (inferred-type (irr-node-info)))

(defirrelevant irr-struct-field
  :short "A witness of the fields of structs."
  :type struct-fieldp
  :body (make-struct-field :info (irr-node-info)
                           :attrs nil
                           :vis nil
                           :name (irr-identifier)
                           :type (irr-type)))

(defirrelevant irr-tuple-field
  :short "A witness of the fields of tuple structs."
  :type tuple-fieldp
  :body (make-tuple-field :info (irr-node-info)
                          :attrs nil
                          :vis nil
                          :type (irr-type)))

(defirrelevant irr-enum-item
  :short "A witness of the items of enumerations."
  :type enum-itemp
  :body (make-enum-item :info (irr-node-info)
                        :attrs nil
                        :vis nil
                        :name (irr-identifier)
                        :fields nil
                        :discriminant nil))

(defirrelevant irr-enum-item-fields
  :short "A witness of the fields of the items of enumerations."
  :type enum-item-fieldsp
  :body (make-enum-item-tuple :info (irr-node-info)
                              :fields nil
                              :final-comma nil))

(defirrelevant irr-generic-params
  :short "A generic-parameters witness."
  :type generic-paramsp
  :body (make-generic-params :info (irr-node-info)
                             :params nil
                             :final-comma nil))

(defirrelevant irr-generic-param
  :short "A generic-parameter witness."
  :type generic-paramp
  :body (make-lifetime-param :info (irr-node-info)
                             :attrs nil
                             :lifetime (irr-lifetime)
                             :bounds nil))

(defirrelevant irr-where-clause
  :short "A where-clause witness."
  :type where-clausep
  :body (make-where-clause :info (irr-node-info)
                           :items nil
                           :final-comma nil))

(defirrelevant irr-where-clause-item
  :short "A witness of the items of where clauses."
  :type where-clause-itemp
  :body (make-lifetime-where-clause-item :info (irr-node-info)
                                         :lifetime (irr-lifetime)
                                         :bounds (irr-lifetime-bounds)))

(defirrelevant irr-type-param-bounds
  :short "A witness of type parameter bounds."
  :type type-param-boundsp
  :body (make-type-param-bounds :bounds nil :final-plus nil))

(defirrelevant irr-type-param-bound
  :short "A type-parameter-bound witness."
  :type type-param-boundp
  :body (type-param-bound-lifetime (irr-lifetime)))

(defirrelevant irr-range-pattern-bound
  :short "A witness of the bounds of range patterns."
  :type range-pattern-boundp
  :body (make-range-pattern-bound-literal :info (irr-node-info)
                                          :negative nil
                                          :literal (irr-literal)))

(defirrelevant irr-struct-pattern-field
  :short "A witness of the fields of struct patterns."
  :type struct-pattern-fieldp
  :body (make-struct-pattern-field-shorthand :info (irr-node-info)
                                             :attrs nil
                                             :ref nil
                                             :mut nil
                                             :name (irr-identifier)))

(defirrelevant irr-path-in-expression
  :short "A witness of paths in expressions."
  :type path-in-expressionp
  :body (make-path-in-expression :info (irr-node-info)
                                 :leading-colons nil
                                 :segments nil))

(defirrelevant irr-path-expr-segment
  :short "A witness of the segments of paths in expressions."
  :type path-expr-segmentp
  :body (make-path-expr-segment :info (irr-node-info)
                                :ident (irr-path-ident-segment)
                                :generic-args nil
                                :type-path-fn nil))

(defirrelevant irr-path-expression
  :short "A path-expression witness."
  :type path-expressionp
  :body (path-expression-path-in-expression (irr-path-in-expression)))

(defirrelevant irr-qualified-path-type
  :short "A qualified-path-type witness."
  :type qualified-path-typep
  :body (make-qualified-path-type :info (irr-node-info)
                                  :type (irr-type)
                                  :trait nil))

(defirrelevant irr-type-path
  :short "A type-path witness."
  :type type-pathp
  :body (make-type-path :info (irr-node-info)
                        :leading-colons nil
                        :segments nil))

(defirrelevant irr-macro-invocation
  :short "A macro-invocation witness."
  :type macro-invocationp
  :body (make-macro-invocation :info (irr-node-info)
                               :path (irr-type-path)
                               :tree (irr-token-tree)))

(defirrelevant irr-type-path-segment
  :short "A witness of the segments of type paths."
  :type type-path-segmentp
  :body (make-type-path-segment :info (irr-node-info)
                                :ident (irr-path-ident-segment)
                                :colons nil
                                :generic-args nil
                                :type-path-fn nil))

(defirrelevant irr-type-path-fn
  :short "A witness of the function arguments of type path segments."
  :type type-path-fnp
  :body (make-type-path-fn :info (irr-node-info)
                           :inputs nil
                           :final-comma nil
                           :output nil))

(defirrelevant irr-generic-args
  :short "A generic-arguments witness."
  :type generic-argsp
  :body (make-generic-args :info (irr-node-info)
                           :args nil
                           :final-comma nil))

(defirrelevant irr-generic-arg
  :short "A generic-argument witness."
  :type generic-argp
  :body (generic-arg-lifetime (irr-lifetime)))

(defirrelevant irr-attribute
  :short "An attribute witness."
  :type attributep
  :body (make-attribute-doc-comment :info (irr-node-info)
                                    :style (doc-style-outer)
                                    :block nil
                                    :content ""))

(defirrelevant irr-attr
  :short "A witness of the contents of attributes."
  :type attrp
  :body (make-attr :info (irr-node-info)
                   :unsafe nil
                   :path (irr-simple-path)
                   :input nil))

(defirrelevant irr-attr-input
  :short "A witness of the inputs of attributes."
  :type attr-inputp
  :body (attr-input-delim-token-tree (irr-token-tree)))

(defirrelevant irr-crate
  :short "A crate witness."
  :type cratep
  :body (make-crate :info (irr-node-info) :attrs nil :items nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deffold-map erase-info
  :types (span
          node-info
          token+span
          token-trees
          identifier
          identifier-or-underscore
          identifier-or-underscore-option
          lifetime
          lifetime-option
          lifetime-list
          tuple-index
          abi
          abi-option
          path-ident-segment
          path-ident-segment-list
          simple-path
          simple-path-option
          visibility
          visibility-option
          use-trees
          lifetime-bounds
          lifetime-bounds-option
          use-bound-generic-arg
          use-bound-generic-arg-list
          function-qualifiers
          function-type-qualifiers
          abstract-syntax-fixtypes
          crate)
  :override ((span (irr-span))
             (node-info (irr-node-info)))
  :name abstract-syntax-erasure
  :parents (abstract-syntax-operations)
  :short "Erasure of node information."
  :long
  (xdoc::topstring
   (xdoc::p
    "These functions replace the node information of every node
     by @(tsee irr-node-info),
     and the span of every token in the token trees that the nodes hold
     by @(tsee irr-span),
     leaving the rest unchanged.
     Two values of the abstract syntax are equal modulo node information
     when their erasures are equal.
     The spans in token trees are erased too:
     they say, like node information, where the tokens come from,
     and an abstract syntax tree is described by its tokens without them.")
   (xdoc::p
    "There is a function @('<type>-erase-info') for each fixtype
     whose values can contain node information or spans;
     the functions for @(tsee node-info) and @(tsee span)
     return the witnesses.")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ expression-precedence-and-associativity
  :parents (abstract-syntax-operations)
  :short "Precedence and associativity of expressions,
          after the Reference's table."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Reference gives the precedence of operators and expressions
     in a table
     ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.87.0/reference/expressions.html#expression-precedence"
     "Reference: Expression precedence")
    "].
     We number its rows from the weakest, 1, to the strongest, 19,
     and give 20 to the expressions that the table does not list,
     which are not operators.
     Binary operators at the same level are grouped
     as their associativity says.")
   (xdoc::codeblock
    "19  Paths"
    "18  Method calls"
    "17  Field expressions                     left to right"
    "16  Function calls, array indexing"
    "15  ?"
    "14  Unary - * ! & &mut"
    "13  as                                    left to right"
    "12  * / %                                 left to right"
    "11  + -                                   left to right"
    "10  << >>                                 left to right"
    " 9  &                                     left to right"
    " 8  ^                                     left to right"
    " 7  |                                     left to right"
    " 6  == != < > <= >=                       require parentheses"
    " 5  &&                                    left to right"
    " 4  ||                                    left to right"
    " 3  .. ..=                                require parentheses"
    " 2  = += -= *= /= %= &= |= ^= <<= >>=     right to left"
    " 1  return break closures")
   (xdoc::p
    "Await expressions and tuple indexing expressions,
     which the table does not list,
     are field expressions in rustc,
     so they have the level of field expressions.
     The range expressions are all at level 3,
     with or without operands.
     These functions state the table;
     the side conditions on operators,
     and the parser, use them."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum associativity
  :short "Fixtype of associativities."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the entries of the column of associativities
     of the Reference's table of precedences:
     left to right, right to left, and require parentheses."))
  (:left-to-right ())
  (:right-to-left ())
  (:require-parentheses ())
  :pred associativityp)

(fty::defoption associativity-option
  associativity
  :short "Fixtype of optional associativities."
  :pred associativity-optionp)

;;;;;;;;;;;;;;;;;;;;

(define expression-precedence ((expr expressionp))
  :returns (precedence posp :rule-classes :type-prescription)
  :short "Precedence of an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the level of the row of the table
     for the operator or expression at the top of @('expr')."))
  (expression-case
   expr
   :literal-expression 20
   :path-expression 19
   :borrow-expression 14
   :dereference-expression 14
   :error-propagation-expression 15
   :negation-expression 14
   :arithmetic-or-logical-expression
   (arithmetic-or-logical-operator-case expr.operator
                                        :mul 12
                                        :div 12
                                        :rem 12
                                        :add 11
                                        :sub 11
                                        :shl 10
                                        :shr 10
                                        :bit-and 9
                                        :bit-xor 8
                                        :bit-or 7)
   :comparison-expression 6
   :lazy-boolean-expression (lazy-boolean-operator-case expr.operator
                                                        :and 5
                                                        :or 4)
   :type-cast-expression 13
   :assignment-expression 2
   :compound-assignment-expression 2
   :grouped-expression 20
   :array-expression 20
   :await-expression 17
   :index-expression 16
   :tuple-expression 20
   :tuple-indexing-expression 17
   :struct-expr-struct 20
   :call-expression 16
   :method-call-expression 18
   :field-expression 17
   :closure-expression 1
   :async-block-expression 20
   :continue-expression 20
   :break-expression 1
   :range-expr 3
   :range-from-expr 3
   :range-to-expr 3
   :range-full-expr 3
   :range-inclusive-expr 3
   :range-to-inclusive-expr 3
   :return-expression 1
   :underscore-expression 20
   :macro-invocation 20
   :block-expression 20
   :const-block-expression 20
   :unsafe-block-expression 20
   :infinite-loop-expression 20
   :predicate-loop-expression 20
   :iterator-loop-expression 20
   :label-block-expression 20
   :if-expression 20
   :match-expression 20))

;;;;;;;;;;;;;;;;;;;;

(define precedence-associativity ((precedence natp))
  :returns (associativity associativity-optionp)
  :short "Associativity of a level of precedence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the associativity that the table gives to the level,
     if it gives one."))
  (case (lnfix precedence)
    ((17 13 12 11 10 9 8 7 5 4) (associativity-left-to-right))
    (2 (associativity-right-to-left))
    ((6 3) (associativity-require-parentheses))
    (t nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Basic checks.

; Erasure: 1 + 2 with spans, and with the witnesses for them.

(assert-event
 (b* ((one (literal-lit (lit-int (make-int-lit :radix (radix-dec)
                                               :digits "1"
                                               :suffix ""))))
      (two (literal-lit (lit-int (make-int-lit :radix (radix-dec)
                                               :digits "2"
                                               :suffix ""))))
      (with-spans
       (make-arithmetic-or-logical-expression
        :info (make-node-info :span (make-span :start 0 :end 5))
        :attrs nil
        :operator (arithmetic-or-logical-operator-add)
        :left (make-literal-expression
               :info (make-node-info :span (make-span :start 0 :end 1))
               :attrs nil
               :literal one)
        :right (make-literal-expression
                :info (make-node-info :span (make-span :start 4 :end 5))
                :attrs nil
                :literal two)))
      (without-spans
       (make-arithmetic-or-logical-expression
        :info (irr-node-info)
        :attrs nil
        :operator (arithmetic-or-logical-operator-add)
        :left (make-literal-expression :info (irr-node-info)
                                       :attrs nil
                                       :literal one)
        :right (make-literal-expression :info (irr-node-info)
                                        :attrs nil
                                        :literal two))))
   (and (equal (expression-erase-info with-spans) without-spans)
        (not (equal with-spans without-spans)))))

; Precedence: * binds more strongly than +, and + more strongly than ==,
; which requires parentheses.

(assert-event
 (b* ((e (irr-expression))
      (mul (make-arithmetic-or-logical-expression
            :info (irr-node-info)
            :attrs nil
            :operator (arithmetic-or-logical-operator-mul)
            :left e
            :right e))
      (add (change-arithmetic-or-logical-expression
            mul :operator (arithmetic-or-logical-operator-add)))
      (cmp (make-comparison-expression :info (irr-node-info)
                                       :attrs nil
                                       :operator (comparison-operator-eq)
                                       :left e
                                       :right e)))
   (and (> (expression-precedence mul) (expression-precedence add))
        (> (expression-precedence add) (expression-precedence cmp))
        (equal (precedence-associativity (expression-precedence cmp))
               (associativity-require-parentheses)))))
