; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../syntax/abstract-syntax-trees")
(include-book "../syntax/grammaticality")

(include-book "kestrel/fty/deffold-reduce" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/typed-lists-light/character-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ r0
  :parents (subsets)
  :short "The subset R0 of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "R0 is the first subset of Rust that this library gives a meaning to:
     one source file of functions, structs, and enumerations,
     over the integer types, @('bool'), and @('char'),
     with references and arrays,
     and without generics, traits, macros, the heap,
     or the standard library.
     Its static and dynamic semantics are defined
     on the abstract syntax of @(see rust$::syntax-for-tools).")
   (xdoc::p
    "A crate is in R0 when four conditions hold.
     The first is the predicate here, which is syntactic.
     The others need what names refer to and the types of expressions,
     which the syntax does not tell:
     the names of the crate are not beyond R0
     (see @(tsee crate-names-beyond-r0-p)),
     as @('Some(1)') or @('f64') are;
     the operations of the crate's elaboration are not beyond R0
     (see @(tsee crate-operations-beyond-r0-p)),
     as @('&1u8 + 2u8') is;
     and the elaboration states the types that the crate needs
     (see @(tsee crate-elaborates-to-p)),
     as it cannot do for the elements of @('[]') in @('f([][0])').
     The conditions on names and on operations
     are stated with the judgments of name resolution and of typing:
     what a judgment accepts only with its rules for what is beyond R0
     is beyond R0.
     A crate in R0 that the judgments reject is invalid,
     and rustc rejects it too.")
   (xdoc::p
    "A crate satisfies the predicate when it has none of the constructs
     that @(tsee outside-r0) collects.
     Its items are functions, structs (unit structs among them),
     and enumerations,
     without generic parameters or @('where') clauses;
     a function has no qualifier
     (@('const'), @('async'), @('unsafe'), @('extern')),
     no @('self') parameter, and a body,
     and its parameters are patterns with types;
     an enumeration gives no explicit discriminant.
     No item is in a block.
     The visibilities are @('pub'), @('pub(crate)'), and @('pub(self)'),
     which have no effect in one module.
     The attributes are those of @(see r0-attributes):
     lint attributes, documentation, @('inline'), @('deprecated'),
     @('crate_type'), and @('crate_name'),
     in well-formed shapes and in their places.")
   (xdoc::p
    "A @('let') statement has an initializer and no @('else').
     The expressions are:
     literals (integers, with no suffix or the name of an integer type;
     @('true') and @('false'); characters);
     the paths @('x'), @('E::V'), @('crate::x'), and @('crate::E::V'),
     without generic arguments;
     borrows that are not raw, dereferences, and negations;
     the binary operators;
     assignments and compound assignments to places;
     groupings; arrays, with an integer literal as the length of a repeat;
     indexing; tuples and tuple indexing; struct expressions;
     calls of paths; field access; casts;
     @('break'), @('continue'), and @('return');
     blocks, @('loop'), labeled blocks, and @('match');
     and @('if') and @('while') with one condition,
     which may be a @('let').")
   (xdoc::p
    "The patterns are those of the grammar
     but macro invocations, the obsolete ranges with @('...'),
     ranges with a path as a bound,
     and a range @('X..') as an element of a slice pattern
     (see @(tsee slice-element-range-from-p)).
     The types are paths to a primitive type, a struct, or an enumeration
     (@('T') or @('crate::T')),
     tuples, references without lifetimes,
     arrays with an integer literal as the length,
     parenthesized types,
     the placeholder @('_') in the type of a @('let'),
     and @('!') as the return type of a function.
     A cast to a type with @('_') is outside R0.
     A parameter, a result, or a field of a type with @('_')
     is invalid (error E0121 of rustc),
     which this predicate does not check."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod construct-outside-r0
  :short "Fixtype of the constructs that are outside R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "A construct has the span of its node
     and a description, such as @('a method call')."))
  ((span rust$::span)
   (description string))
  :pred construct-outside-r0-p)

(fty::deflist construct-outside-r0-list
  :short "Fixtype of lists of the constructs that are outside R0."
  :elt-type construct-outside-r0
  :true-listp t
  :elementp-of-nil nil
  :pred construct-outside-r0-listp)

(define construct-outside-r0-list-append ((x construct-outside-r0-listp)
                                          (y construct-outside-r0-listp))
  :returns (z construct-outside-r0-listp)
  :short "Put two lists of constructs outside R0 together."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee append) on these lists,
     with a result that is such a list without hypotheses,
     as the fold below needs for the results that it combines."))
  (mbe :logic (append (construct-outside-r0-list-fix x)
                      (construct-outside-r0-list-fix y))
       :exec (append x y)))

(defmacro construct-outside-r0-list-append* (&rest xs)
  (cond ((endp xs) nil)
        ((endp (cdr xs)) (car xs))
        (t `(construct-outside-r0-list-append
             ,(car xs)
             (construct-outside-r0-list-append* ,@(cdr xs))))))

(define outside-r0-if ((test booleanp)
                       (span rust$::spanp)
                       (description stringp))
  :returns (constructs construct-outside-r0-listp)
  :short "A construct outside R0, if a test holds, or none."
  (and test
       (list (make-construct-outside-r0 :span span
                                        :description description))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defconst *r0-integer-suffixes*
  ;; No suffix, and the names of the integer types.
  '("" "i8" "i16" "i32" "i64" "i128" "isize"
    "u8" "u16" "u32" "u64" "u128" "usize"))

(define lit-outside-r0 ((lit rust$::litp) (span rust$::spanp))
  :returns (constructs construct-outside-r0-listp)
  :short "The literal token of a literal, if it is outside R0."
  (rust$::lit-case
   lit
   :int (outside-r0-if (not (member-equal (rust$::int-lit->suffix lit.int)
                                          *r0-integer-suffixes*))
                       span
                       "an integer literal whose suffix is not an integer type")
   :float (outside-r0-if t span "a floating-point literal")
   :char (outside-r0-if (or (rust$::char-lit->byte lit.char)
                            (not (equal (rust$::char-lit->suffix lit.char) "")))
                        span
                        "a byte literal, or a character literal with a suffix")
   :str (outside-r0-if t span "a string literal")))

(define literal-outside-r0 ((literal rust$::literalp) (span rust$::spanp))
  :returns (constructs construct-outside-r0-listp)
  :short "A literal of an expression or a pattern, if it is outside R0."
  (rust$::literal-case literal
                       :lit (lit-outside-r0 literal.lit span)
                       :bool nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define path-ident-segment-name-p ((ident rust$::path-ident-segmentp))
  :returns (yes/no booleanp)
  :short "Check if a segment of a path is an identifier."
  (rust$::path-ident-segment-case ident :identifier))

(define path-ident-segment-crate-p ((ident rust$::path-ident-segmentp))
  :returns (yes/no booleanp)
  :short "Check if a segment of a path is @('crate')."
  (rust$::path-ident-segment-case ident :crate))

(define path-idents-r0p ((idents rust$::path-ident-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a path are those of a path of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are @('x'), @('E::V'), @('crate::x'), and @('crate::E::V')."))
  (b* ((idents (rust$::path-ident-segment-list-fix idents))
       ((unless (consp idents)) nil)
       (names (if (path-ident-segment-crate-p (car idents))
                  (cdr idents)
                idents)))
    (and (consp names)
         (path-ident-segment-name-p (car names))
         (or (endp (cdr names))
             (and (path-ident-segment-name-p (cadr names))
                  (endp (cddr names)))))))

(define path-expr-segments-plain-p ((segments rust$::path-expr-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a path have
          no generic arguments and no parenthesized arguments."
  (or (endp segments)
      (and (rust$::generic-args-option-case
            (rust$::path-expr-segment->generic-args (car segments))
            :none)
           (rust$::type-path-fn-option-case
            (rust$::path-expr-segment->type-path-fn (car segments))
            :none)
           (path-expr-segments-plain-p (cdr segments)))))

(define path-expr-segment-list-idents
  ((segments rust$::path-expr-segment-listp))
  :returns (idents rust$::path-ident-segment-listp)
  :short "The identifiers, or other names, of the segments of a path."
  (if (endp segments)
      nil
    (cons (rust$::path-expr-segment->ident (car segments))
          (path-expr-segment-list-idents (cdr segments)))))

(define path-in-expression-r0p ((path rust$::path-in-expressionp))
  :returns (yes/no booleanp)
  :short "Check if a path of an expression or a pattern is a path of R0."
  (b* (((rust$::path-in-expression path) path))
    (and (not path.leading-colons)
         (path-expr-segments-plain-p path.segments)
         (path-idents-r0p (path-expr-segment-list-idents path.segments)))))

(define path-expression-r0p ((path rust$::path-expressionp))
  :returns (yes/no booleanp)
  :short "Check if a path of an expression or a pattern,
          possibly qualified, is a path of R0."
  (rust$::path-expression-case
   path
   :path-in-expression (path-in-expression-r0p path.path)
   :qualified-path-in-expression nil))

(define path-expression-span ((path rust$::path-expressionp))
  :returns (span rust$::spanp)
  :short "The span of a path of an expression or a pattern."
  (rust$::node-info->span
   (rust$::path-expression-case
    path
    :path-in-expression (rust$::path-in-expression->info path.path)
    :qualified-path-in-expression path.info)))

(define type-path-segments-plain-p ((segments rust$::type-path-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a type path have
          no generic arguments and no parenthesized arguments."
  (or (endp segments)
      (and (rust$::generic-args-option-case
            (rust$::type-path-segment->generic-args (car segments))
            :none)
           (rust$::type-path-fn-option-case
            (rust$::type-path-segment->type-path-fn (car segments))
            :none)
           (type-path-segments-plain-p (cdr segments)))))

(define type-path-segment-list-idents
  ((segments rust$::type-path-segment-listp))
  :returns (idents rust$::path-ident-segment-listp)
  :short "The identifiers, or other names, of the segments of a type path."
  (if (endp segments)
      nil
    (cons (rust$::type-path-segment->ident (car segments))
          (type-path-segment-list-idents (cdr segments)))))

(define type-path-r0p ((path rust$::type-pathp))
  :returns (yes/no booleanp)
  :short "Check if a type path is one of R0: @('T') or @('crate::T')."
  (b* (((rust$::type-path path) path)
       (idents (type-path-segment-list-idents path.segments)))
    (and (not path.leading-colons)
         (type-path-segments-plain-p path.segments)
         (consp idents)
         (b* ((names (if (path-ident-segment-crate-p (car idents))
                         (cdr idents)
                       idents)))
           (and (consp names)
                (path-ident-segment-name-p (car names))
                (endp (cdr names)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ r0-attributes
  :parents (r0)
  :short "The attributes of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "R0 has six kinds of attributes, in the shapes that rustc accepts
     without lints and in the places where they mean something.")
   (xdoc::ul
    (xdoc::li
     "Lint attributes, @('allow'), @('warn'), @('deny'), @('forbid'),
      and @('expect'), with lint names in parentheses,
      separated by commas:
      identifiers, or @('clippy::x') and @('rustdoc::x'),
      possibly followed by @('reason = \"...\"').")
    (xdoc::li
     "Documentation: documentation comments,
      and @('doc = \"...\"') with a string literal.")
    (xdoc::li
     "@('inline'), @('inline(always)'), and @('inline(never)'),
      on functions.")
    (xdoc::li
     "@('deprecated'), @('deprecated = \"...\"'),
      and @('deprecated(...)') with @('since = \"...\"')
      and @('note = \"...\"'), each at most once,
      on items, fields, and variants.")
    (xdoc::li
     "@('crate_type = \"bin\"'), @('crate_type = \"lib\"'),
      and @('crate_type = \"rlib\"'), at the crate.")
    (xdoc::li
     "@('crate_name = \"...\"'), with a name of ASCII letters,
      digits, and underscores, at the crate."))
   (xdoc::p
    "A node has at most one attribute of each of the last four kinds.
     Lint attributes and documentation are also on statements,
     match arms, the fields of struct expressions and patterns,
     and expressions where rustc allows attributes on them
     (see @(tsee expression-attributes-outside-r0));
     lint attributes are on parameters, but not documentation.")
   (xdoc::p
    "Of these, only @('crate_type') changes what a program means:
     a crate of type @('lib') or @('rlib') needs no @('main') function.
     rustc 1.87.0 and 1.100.0 accept the others in more places
     and in more shapes, many only with lints,
     and their rules for malformed attributes differ."))
  :order-subtopics t
  :default-parent t)

(define attr-name ((attr rust$::attrp))
  :returns (name stringp)
  :short "The name of an attribute:
          the identifier that is its path,
          or the empty string if its path is not one identifier
          or if it is unsafe."
  (b* (((rust$::attr attr) attr)
       ((rust$::simple-path path) attr.path)
       ((when attr.unsafe) "")
       ((when path.leading-colons) "")
       ((unless (and (consp path.segments)
                     (endp (cdr path.segments))))
        "")
       (segment (car path.segments))
       ((unless (rust$::path-ident-segment-case segment :identifier)) "")
       (ident (rust$::path-ident-segment-identifier->identifier segment))
       ((when (rust$::identifier->raw ident)) ""))
    (rust$::identifier->name ident)))

(defconst *r0-attribute-names*
  '("allow" "warn" "deny" "forbid" "expect"
    "doc" "inline" "deprecated" "crate_type" "crate_name"))

(define lit-plain-string-p ((lit rust$::litp))
  :returns (yes/no booleanp)
  :short "Check if a literal is a string literal, raw or not,
          without a prefix or a suffix."
  (and (rust$::lit-case lit :str)
       (b* ((str (rust$::lit-str->str lit)))
         (and (rust$::str-kind-case (rust$::str-lit->kind str) :plain)
              (equal (rust$::str-lit->suffix str) ""))))
  ///
  (defrule lit-kind-when-lit-plain-string-p
    (implies (lit-plain-string-p lit)
             (equal (rust$::lit-kind lit) :str))
    :rule-classes :forward-chaining))

(define token-tree-ident-name ((tree rust$::token-treep))
  :returns (name stringp)
  :short "The name of a token tree that is an identifier, not raw,
          or the empty string if it is not one."
  (b* (((unless (rust$::token-tree-case tree :leaf)) "")
       (token (rust$::token+span->token (rust$::token-tree-leaf->token tree)))
       ((unless (rust$::token-case token :ident)) "")
       ((when (rust$::token-ident->raw token)) ""))
    (rust$::token-ident->name token)))

(define token-tree-punct-p ((tree rust$::token-treep) (value stringp))
  :returns (yes/no booleanp)
  :short "Check if a token tree is a punctuation token with a given text."
  (b* (((unless (rust$::token-tree-case tree :leaf)) nil)
       (token (rust$::token+span->token (rust$::token-tree-leaf->token tree))))
    (and (rust$::token-case token :punct)
         (equal (rust$::token-punct->value token) (acl2::str-fix value)))))

(define token-tree-plain-string-p ((tree rust$::token-treep))
  :returns (yes/no booleanp)
  :short "Check if a token tree is a string literal,
          raw or not, without a prefix or a suffix."
  (b* (((unless (rust$::token-tree-case tree :leaf)) nil)
       (token (rust$::token+span->token (rust$::token-tree-leaf->token tree))))
    (and (rust$::token-case token :lit)
         (lit-plain-string-p (rust$::token-lit->lit token)))))

(define attr-input-paren-trees ((input rust$::attr-input-optionp))
  :returns (mv (yes/no booleanp) (trees rust$::token-tree-listp))
  :short "The token trees in the parentheses of the input of an attribute,
          if the input is in parentheses."
  (b* (((unless (rust$::attr-input-option-case input :some)) (mv nil nil))
       (input (rust$::attr-input-option-some->val input))
       ((unless (rust$::attr-input-case input :delim-token-tree))
        (mv nil nil))
       (tree (rust$::attr-input-delim-token-tree->tree input))
       ((unless (rust$::token-tree-case tree :delimited)) (mv nil nil))
       ((unless (rust$::delim-case (rust$::token-tree-delimited->delim tree)
                                   :paren))
        (mv nil nil)))
    (mv t (rust$::token-tree-delimited->trees tree))))

(define attr-input-plain-string ((input rust$::attr-input-optionp))
  :returns (mv (yes/no booleanp) (text stringp))
  :short "The text of the string literal that is the input of an attribute,
          after @('='), if it is one."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is as written, with escapes not processed."))
  (b* (((unless (rust$::attr-input-option-case input :some)) (mv nil ""))
       (input (rust$::attr-input-option-some->val input))
       ((unless (rust$::attr-input-case input :expression)) (mv nil ""))
       (expr (rust$::attr-input-expression->expression input))
       ((unless (rust$::expression-case expr :literal-expression))
        (mv nil ""))
       ((when (consp (rust$::literal-expression->attrs expr))) (mv nil ""))
       (literal (rust$::literal-expression->literal expr))
       ((unless (rust$::literal-case literal :lit)) (mv nil ""))
       (lit (rust$::literal-lit->lit literal))
       ((unless (lit-plain-string-p lit)) (mv nil "")))
    (mv t (rust$::str-lit->text (rust$::lit-str->str lit)))))

(define reason-trees-p ((trees rust$::token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees after @('reason') in a lint attribute
          are @('= \"...\"'), possibly followed by a comma,
          and nothing else."
  (and (consp trees)
       (token-tree-punct-p (car trees) "=")
       (consp (cdr trees))
       (token-tree-plain-string-p (cadr trees))
       (or (endp (cddr trees))
           (and (token-tree-punct-p (caddr trees) ",")
                (endp (cdddr trees))))))

(define lint-attr-trees-p ((trees rust$::token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees in the parentheses of a lint attribute
          are lint names separated by commas,
          possibly followed by @('reason = \"...\"')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A lint name is an identifier other than @('reason'),
     or a lint of the tools @('clippy') and @('rustdoc'),
     such as @('clippy::all').
     A comma may follow the last element."))
  (b* (((when (endp trees)) t)
       (name (token-tree-ident-name (car trees)))
       ((when (equal name "")) nil)
       ((when (equal name "reason")) (reason-trees-p (cdr trees)))
       (tool (and (member-equal name '("clippy" "rustdoc"))
                  (consp (cdr trees))
                  (token-tree-punct-p (cadr trees) "::")))
       ((when (and tool
                   (not (and (consp (cddr trees))
                             (not (equal (token-tree-ident-name (caddr trees))
                                         ""))))))
        nil)
       (rest (if tool (cdddr trees) (cdr trees))))
    (or (endp rest)
        (and (token-tree-punct-p (car rest) ",")
             (lint-attr-trees-p (cdr rest))))))

(define deprecated-attr-trees-p ((trees rust$::token-tree-listp)
                                 (since-seen booleanp)
                                 (note-seen booleanp))
  :returns (yes/no booleanp)
  :short "Check if the token trees in the parentheses of
          a @('deprecated') attribute are @('since = \"...\"')
          and @('note = \"...\"'), each at most once,
          separated by commas."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('since-seen') and @('note-seen') say
     which keys are before these trees.
     A comma may follow the last element."))
  (b* (((when (endp trees)) t)
       (key (token-tree-ident-name (car trees)))
       ((unless (or (and (equal key "since") (not since-seen))
                    (and (equal key "note") (not note-seen))))
        nil)
       ((unless (and (consp (cdr trees))
                     (token-tree-punct-p (cadr trees) "=")
                     (consp (cddr trees))
                     (token-tree-plain-string-p (caddr trees))))
        nil)
       (rest (cdddr trees)))
    (or (endp rest)
        (and (token-tree-punct-p (car rest) ",")
             (deprecated-attr-trees-p (cdr rest)
                                      (or (and since-seen t)
                                          (equal key "since"))
                                      (or (and note-seen t)
                                          (equal key "note")))))))

(define inline-attr-trees-p ((trees rust$::token-tree-listp))
  :returns (yes/no booleanp)
  :short "Check if the token trees in the parentheses of
          an @('inline') attribute are @('always') or @('never')."
  (and (consp trees)
       (endp (cdr trees))
       (member-equal (token-tree-ident-name (car trees)) '("always" "never"))
       t))

(define crate-name-chars-p ((chars character-listp))
  :returns (yes/no booleanp)
  :short "Check if characters are ASCII letters, digits, and underscores."
  :hooks nil
  (or (endp chars)
      (b* ((code (char-code (car chars))))
        (and (or (and (<= 48 code) (<= code 57))
                 (and (<= 65 code) (<= code 90))
                 (and (<= 97 code) (<= code 122))
                 (= code 95))
             (crate-name-chars-p (cdr chars))))))

(define crate-name-text-p ((text stringp))
  :returns (yes/no booleanp)
  :short "Check if the text of a string literal is a crate name of R0:
          ASCII letters, digits, and underscores, at least one."
  (b* ((chars (acl2::explode (acl2::str-fix text))))
    (and (consp chars)
         (crate-name-chars-p chars))))

(define attr-kind ((attr rust$::attrp))
  :returns (kind symbolp)
  :short "The kind of an attribute of R0:
          @(':lint'), @(':doc'), @(':inline'), @(':deprecated'),
          @(':crate-type'), or @(':crate-name');
          or @('nil') if the attribute is not one of R0's
          or does not have one of their shapes."
  (b* ((name (attr-name attr))
       (input (rust$::attr->input attr))
       ((mv paren? trees) (attr-input-paren-trees input))
       ((mv string? text) (attr-input-plain-string input))
       (none? (rust$::attr-input-option-case input :none)))
    (cond ((member-equal name '("allow" "warn" "deny" "forbid" "expect"))
           (and paren? (lint-attr-trees-p trees) :lint))
          ((equal name "doc") (and string? :doc))
          ((equal name "inline")
           (and (or none? (and paren? (inline-attr-trees-p trees)))
                :inline))
          ((equal name "deprecated")
           (and (or none?
                    string?
                    (and paren? (deprecated-attr-trees-p trees nil nil)))
                :deprecated))
          ((equal name "crate_type")
           (and string?
                (member-equal text '("bin" "lib" "rlib"))
                :crate-type))
          ((equal name "crate_name")
           (and string? (crate-name-text-p text) :crate-name))
          (t nil))))

(define attribute-kind ((attribute rust$::attributep))
  :returns (kind symbolp)
  :short "The kind of an attribute of R0, as in @(tsee attr-kind),
          with documentation comments of kind @(':doc')."
  (rust$::attribute-case attribute
                         :inner-attribute (attr-kind attribute.attr)
                         :outer-attribute (attr-kind attribute.attr)
                         :doc-comment :doc))

(define attribute-name-of-r0-p ((attribute rust$::attributep))
  :returns (yes/no booleanp)
  :short "Check if an attribute has the name of an attribute of R0,
          whatever its shape."
  (rust$::attribute-case
   attribute
   :inner-attribute (and (member-equal (attr-name attribute.attr)
                                       *r0-attribute-names*)
                         t)
   :outer-attribute (and (member-equal (attr-name attribute.attr)
                                       *r0-attribute-names*)
                         t)
   :doc-comment t))

(define attribute-span ((attribute rust$::attributep))
  :returns (span rust$::spanp)
  :short "The span of an attribute."
  (rust$::node-info->span
   (rust$::attribute-case attribute
                          :inner-attribute attribute.info
                          :outer-attribute attribute.info
                          :doc-comment attribute.info)))

(define attribute-outside-r0-at ((attribute rust$::attributep)
                                 (kinds symbol-listp))
  :returns (constructs construct-outside-r0-listp)
  :short "An attribute, if it is outside R0 in a place
          that has attributes of some kinds."
  (b* ((kind (attribute-kind attribute))
       ((when (and kind (member-eq kind (acl2::symbol-list-fix kinds)))) nil))
    (list (make-construct-outside-r0
           :span (attribute-span attribute)
           :description (cond (kind "an attribute out of place")
                              ((attribute-name-of-r0-p attribute)
                               "a malformed attribute")
                              (t "an attribute that R0 does not have"))))))

(define attribute-list-has-kind-p ((attrs rust$::attribute-listp)
                                   (kind symbolp))
  :returns (yes/no booleanp)
  :short "Check if some attribute in a list has a kind."
  (and (consp attrs)
       (or (eq (attribute-kind (car attrs)) (acl2::symbol-fix kind))
           (attribute-list-has-kind-p (cdr attrs) kind))))

(define attribute-list-outside-r0-at ((attrs rust$::attribute-listp)
                                      (kinds symbol-listp))
  :returns (constructs construct-outside-r0-listp)
  :short "The attributes in a list that are outside R0 in a place
          that has attributes of some kinds,
          and those of the kinds that may be on a node at most once
          that another attribute after them repeats."
  (b* (((when (endp attrs)) nil)
       (attribute (car attrs))
       (kind (attribute-kind attribute)))
    (construct-outside-r0-list-append*
     (attribute-outside-r0-at attribute kinds)
     (outside-r0-if (and (member-eq kind
                                    '(:inline :deprecated
                                      :crate-type :crate-name))
                         (attribute-list-has-kind-p (cdr attrs) kind))
                    (attribute-span attribute)
                    "an attribute repeated")
     (attribute-list-outside-r0-at (cdr attrs) kinds)))
  :verify-guards :after-returns)

(define expression-inner-attributes ((expr rust$::expressionp))
  :returns (attrs rust$::attribute-listp)
  :short "The inner attributes of the block of an expression,
          or of a match."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser puts the inner attributes of a block
     on the expression that the block is the body of:
     a block expression, a loop, or a labeled block,
     and the inner attributes of a match on the match.
     So they are attributes of the expression,
     with its outer attributes."))
  (rust$::expression-case
   expr
   :block-expression (rust$::block-expression->inner-attrs expr.block)
   :infinite-loop-expression (rust$::block-expression->inner-attrs expr.block)
   :predicate-loop-expression (rust$::block-expression->inner-attrs
                               expr.block)
   :label-block-expression (rust$::block-expression->inner-attrs expr.block)
   :match-expression expr.inner-attrs
   :otherwise nil))

(define expression-attributes-outside-r0 ((expr rust$::expressionp))
  :returns (constructs construct-outside-r0-listp)
  :short "The attributes of an expression,
          for an expression in a place where rustc does not allow them."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc allows attributes on an expression
     (its outer attributes,
     and those of @(tsee expression-inner-attributes))
     only where the expression could be left out of the program:
     as the expression of a statement,
     the final operand of a block,
     an element of an array or a tuple,
     and an argument of a call;
     elsewhere they are unstable (error E0658).
     The parents of expressions in other places
     use this on those expressions.
     rustc's parser puts an attribute before a binary expression,
     a cast, or an assignment on its left operand,
     so such expressions have attributes only in parentheses."))
  (b* ((outer (rust$::expression-attrs expr))
       (attrs (if (consp outer) outer (expression-inner-attributes expr))))
    (outside-r0-if (consp attrs)
                   (if (consp attrs)
                       (attribute-span (car attrs))
                     (rust$::irr-span))
                   "an attribute out of place")))

(define expression-option-attributes-outside-r0
  ((expr? rust$::expression-optionp))
  :returns (constructs construct-outside-r0-listp)
  :short "Lift @(tsee expression-attributes-outside-r0)
          to optional expressions."
  (rust$::expression-option-case
   expr?
   :some (expression-attributes-outside-r0 expr?.val)
   :none nil))

(define let-chain-condition-attributes-outside-r0
  ((condition rust$::let-chain-conditionp))
  :returns (constructs construct-outside-r0-listp)
  :short "The attributes of a condition of a let chain,
          which rustc does not allow."
  (rust$::let-chain-condition-case
   condition
   :expression (expression-attributes-outside-r0 condition.expression)
   :let (construct-outside-r0-list-append
         (outside-r0-if (consp condition.attrs)
                        (rust$::node-info->span condition.info)
                        "an attribute out of place")
         (expression-attributes-outside-r0 condition.scrutinee))))

(define let-chain-condition-list-attributes-outside-r0
  ((conditions rust$::let-chain-condition-listp))
  :returns (constructs construct-outside-r0-listp)
  :short "Lift @(tsee let-chain-condition-attributes-outside-r0) to lists."
  (if (endp conditions)
      nil
    (construct-outside-r0-list-append
     (let-chain-condition-attributes-outside-r0 (car conditions))
     (let-chain-condition-list-attributes-outside-r0 (cdr conditions))))
  :verify-guards :after-returns)

(define conditions-attributes-outside-r0 ((conditions rust$::conditionsp))
  :returns (constructs construct-outside-r0-listp)
  :short "The attributes of the conditions of
          an @('if'), a @('while'), or a match guard,
          which rustc does not allow."
  (rust$::conditions-case
   conditions
   :expression (expression-attributes-outside-r0 conditions.expression)
   :let-chain (let-chain-condition-list-attributes-outside-r0
               conditions.conditions)))

(define conditions-option-attributes-outside-r0
  ((conditions? rust$::conditions-optionp))
  :returns (constructs construct-outside-r0-listp)
  :short "Lift @(tsee conditions-attributes-outside-r0)
          to optional conditions."
  (rust$::conditions-option-case
   conditions?
   :some (conditions-attributes-outside-r0 conditions?.val)
   :none nil))

(define array-elements-option-attributes-outside-r0
  ((elements? rust$::array-elements-optionp))
  :returns (constructs construct-outside-r0-listp)
  :short "The attributes of the operands of a repeat,
          which rustc does not allow
          (it allows them on the elements of a list)."
  (b* (((unless (rust$::array-elements-option-case elements? :some)) nil)
       (elements (rust$::array-elements-option-some->val elements?)))
    (rust$::array-elements-case
     elements
     :list nil
     :repeat (construct-outside-r0-list-append
              (expression-attributes-outside-r0 elements.repeat-operand)
              (expression-attributes-outside-r0 elements.length-operand)))))

(local (acl2::set-default-parents r0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define function-qualifiers-none-p ((qualifiers rust$::function-qualifiersp))
  :returns (yes/no booleanp)
  :short "Check if the qualifiers of a function are none:
          no @('const'), @('async'), safety, @('extern'), or ABI."
  (b* (((rust$::function-qualifiers qualifiers) qualifiers))
    (and (not qualifiers.const)
         (not qualifiers.async)
         (not qualifiers.extern)
         (rust$::item-safety-option-case qualifiers.safety :none)
         (rust$::abi-option-case qualifiers.abi :none))))

(define expression-place-form-p ((expr rust$::expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression has the form of a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "A path, a field, a tuple index, an index, a dereference,
     or one of these in parentheses.
     This is the left operand of an assignment in R0:
     the other forms are those of destructuring assignments."))
  (rust$::expression-case
   expr
   :path-expression t
   :field-expression t
   :tuple-indexing-expression t
   :index-expression t
   :dereference-expression t
   :grouped-expression (expression-place-form-p expr.expression)
   :otherwise nil)
  :measure (rust$::expression-count expr))

(define expression-length-literal-p ((expr rust$::expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is an integer literal
          with no suffix or the suffix @('usize'),
          as the length of an array type or of a repeat in R0."
  (b* (((unless (rust$::expression-case expr :literal-expression)) nil)
       (literal (rust$::literal-expression->literal expr))
       ((unless (rust$::literal-case literal :lit)) nil)
       (lit (rust$::literal-lit->lit literal))
       ((unless (rust$::lit-case lit :int)) nil)
       (suffix (rust$::int-lit->suffix (rust$::lit-int->int lit))))
    (or (equal suffix "")
        (equal suffix "usize"))))

(defines type-has-placeholder-p
  :short "Check if a syntactic type of R0 is or has the placeholder @('_')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This looks in the elements of tuples and of arrays,
     in the referents of references, and in parentheses.
     The other types of R0 have no types in them."))
  :flag-local nil

  (define type-has-placeholder-p ((type rust$::typep))
    :returns (yes/no booleanp)
    :measure (rust$::type-count type)
    (rust$::type-case
     type
     :parenthesized-type (type-has-placeholder-p type.type)
     :tuple-type (type-list-has-placeholder-p type.elements)
     :reference-type (type-has-placeholder-p type.type)
     :array-type (type-has-placeholder-p type.type)
     :inferred-type t
     :otherwise nil))

  (define type-list-has-placeholder-p ((types rust$::type-listp))
    :returns (yes/no booleanp)
    :measure (rust$::type-list-count types)
    (and (consp types)
         (or (type-has-placeholder-p (car types))
             (type-list-has-placeholder-p (cdr types)))))

  ///

  (fty::deffixequiv-mutual type-has-placeholder-p))

(define conditions-one-p ((conditions rust$::conditionsp))
  :returns (yes/no booleanp)
  :short "Check if the conditions of @('if') or @('while') are one:
          an expression, or one @('let')."
  (rust$::conditions-case
   conditions
   :expression t
   :let-chain (and (consp conditions.conditions)
                   (endp (cdr conditions.conditions)))))

(define slice-element-range-from-p ((pattern rust$::patternp))
  :returns (yes/no booleanp)
  :short "Check if an element of a slice pattern is @('X..') or @('x @ X..'),
          without parentheses."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc 1.87.0 and 1.100.0 put these behind a feature
     (@('half_open_range_patterns_in_slices'); error E0658),
     but not @('(X..)'), @('x @ (X..)'), or an alternative such as
     @('X.. | Y')."))
  (b* ((alternatives (rust$::pattern->alternatives pattern))
       ((unless (and (consp alternatives) (endp (cdr alternatives)))) nil)
       (pat (car alternatives))
       (pat (if (rust$::pattern-no-top-alt-case pat :identifier-pattern)
                (b* ((sub? (rust$::identifier-pattern->subpattern pat)))
                  (rust$::pattern-no-top-alt-option-case
                   sub?
                   :some sub?.val
                   :none pat))
              pat)))
    (rust$::pattern-no-top-alt-case pat :range-from-pattern)))

(define slice-element-list-range-from-p ((patterns rust$::pattern-listp))
  :returns (yes/no booleanp)
  :short "Check if an element of a slice pattern is @('X..') or @('x @ X..')
          (see @(tsee slice-element-range-from-p))."
  (and (consp patterns)
       (or (slice-element-range-from-p (car patterns))
           (slice-element-list-range-from-p (cdr patterns)))))

(define item-span ((item rust$::itemp))
  :returns (span rust$::spanp)
  :short "The span of an item."
  (rust$::node-info->span
   (rust$::item-case
    item
    :module item.info
    :extern-crate item.info
    :use-declaration item.info
    :function item.info
    :type-alias item.info
    :struct-struct item.info
    :tuple-struct item.info
    :enumeration item.info
    :union item.info
    :constant-item item.info
    :static-item item.info
    :trait item.info
    :inherent-impl item.info
    :trait-impl item.info
    :extern-block item.info
    :macro-invocation-semi item.info
    :macro-rules-definition item.info)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deffold-reduce outside-r0
  :types (rust$::tuple-index
          rust$::visibility
          rust$::visibility-option
          rust$::abstract-syntax-fixtypes
          rust$::crate)
  :result construct-outside-r0-listp
  :default nil
  :combine construct-outside-r0-list-append
  :name outside-r0
  :parents (r0)
  :short "The constructs of a tree that are outside R0."
  :override
  ((rust$::tuple-index
    (b* ((index rust$::tuple-index)
         (lit (rust$::tuple-index->literal index)))
      (outside-r0-if (not (and (rust$::lit-case lit :int)
                               (equal (rust$::int-lit->suffix
                                       (rust$::lit-int->int lit))
                                      "")))
                     (rust$::node-info->span (rust$::tuple-index->info index))
                     "a tuple index with a suffix")))
   (rust$::visibility
    :pub-super
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::visibility-pub-super->info rust$::visibility))
                   "pub(super)"))
   (rust$::visibility
    :pub-in
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::visibility-pub-in->info rust$::visibility))
                   "pub(in ...)"))
   ;; Attributes, in the places that have lint attributes
   ;; and documentation; the other places check their attributes.
   (rust$::attribute
    :inner-attribute
    (attribute-outside-r0-at rust$::attribute '(:lint :doc)))
   (rust$::attribute
    :outer-attribute
    (attribute-outside-r0-at rust$::attribute '(:lint :doc)))
   ;; Expressions.
   (rust$::expression
    :literal-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append
       (attribute-list-outside-r0 (rust$::literal-expression->attrs expr))
       (literal-outside-r0 (rust$::literal-expression->literal expr)
                           (rust$::node-info->span
                            (rust$::literal-expression->info expr))))))
   (rust$::expression
    :path-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append
       (outside-r0-if (not (path-expression-r0p
                            (rust$::expression-path-expression->path expr)))
                      (rust$::node-info->span
                       (rust$::expression-path-expression->info expr))
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (attribute-list-outside-r0
        (rust$::expression-path-expression->attrs expr)))))
   (rust$::expression
    :borrow-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::borrow-expression->raw expr)
                      (rust$::node-info->span
                       (rust$::borrow-expression->info expr))
                      "a raw borrow")
       (attribute-list-outside-r0 (rust$::borrow-expression->attrs expr))
       (expression-outside-r0 (rust$::borrow-expression->expression expr))
       (expression-attributes-outside-r0
        (rust$::borrow-expression->expression expr)))))
   (rust$::expression
    :assignment-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (expression-place-form-p
                            (rust$::assignment-expression->left expr)))
                      (rust$::node-info->span
                       (rust$::assignment-expression->info expr))
                      "a destructuring assignment")
       (attribute-list-outside-r0 (rust$::assignment-expression->attrs expr))
       (expression-outside-r0 (rust$::assignment-expression->left expr))
       (expression-outside-r0 (rust$::assignment-expression->right expr))
       (expression-attributes-outside-r0
        (rust$::assignment-expression->left expr))
       (expression-attributes-outside-r0
        (rust$::assignment-expression->right expr)))))
   (rust$::expression
    :compound-assignment-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if
        (not (expression-place-form-p
              (rust$::compound-assignment-expression->left expr)))
        (rust$::node-info->span
         (rust$::compound-assignment-expression->info expr))
        "a compound assignment to an expression that is not a place")
       (attribute-list-outside-r0
        (rust$::compound-assignment-expression->attrs expr))
       (expression-outside-r0
        (rust$::compound-assignment-expression->left expr))
       (expression-outside-r0
        (rust$::compound-assignment-expression->right expr))
       (expression-attributes-outside-r0
        (rust$::compound-assignment-expression->left expr))
       (expression-attributes-outside-r0
        (rust$::compound-assignment-expression->right expr)))))
   (rust$::expression
    :call-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (rust$::expression-case
                            (rust$::call-expression->function expr)
                            :path-expression))
                      (rust$::node-info->span
                       (rust$::call-expression->info expr))
                      "a call of an expression other than a path")
       (attribute-list-outside-r0 (rust$::call-expression->attrs expr))
       (expression-outside-r0 (rust$::call-expression->function expr))
       (expression-list-outside-r0
        (rust$::call-expression->arguments expr))
       (expression-attributes-outside-r0
        (rust$::call-expression->function expr)))))
   (rust$::expression
    :struct-expr-struct
    (b* ((expr rust$::expression)
         (span (rust$::node-info->span (rust$::struct-expr-struct->info expr))))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (path-in-expression-r0p
                            (rust$::struct-expr-struct->path expr)))
                      span
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (outside-r0-if (and (rust$::struct-expr-struct->et-cetera expr)
                           (rust$::expression-option-case
                            (rust$::struct-expr-struct->base expr)
                            :none))
                      span
                      "a struct expression with .. and no base")
       (attribute-list-outside-r0 (rust$::struct-expr-struct->attrs expr))
       (struct-expr-field-list-outside-r0
        (rust$::struct-expr-struct->fields expr))
       (expression-option-outside-r0
        (rust$::struct-expr-struct->base expr))
       (expression-option-attributes-outside-r0
        (rust$::struct-expr-struct->base expr)))))
   (rust$::expression
    :array-expression
    (b* ((expr rust$::expression)
         (elements (rust$::array-expression->elements expr)))
      (construct-outside-r0-list-append*
       (outside-r0-if
        (and (rust$::array-elements-option-case elements :some)
             (b* ((elems (rust$::array-elements-option-some->val elements)))
               (and (rust$::array-elements-case elems :repeat)
                    (not (expression-length-literal-p
                          (rust$::array-elements-repeat->length-operand
                           elems))))))
        (rust$::node-info->span (rust$::array-expression->info expr))
        "a repeat whose length is not an integer literal")
       (attribute-list-outside-r0 (rust$::array-expression->attrs expr))
       (array-elements-option-outside-r0 elements)
       (array-elements-option-attributes-outside-r0 elements))))
   (rust$::expression
    :if-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (conditions-one-p
                            (rust$::if-expression->conditions expr)))
                      (rust$::node-info->span (rust$::if-expression->info expr))
                      "a let chain")
       (attribute-list-outside-r0 (rust$::if-expression->attrs expr))
       (conditions-outside-r0 (rust$::if-expression->conditions expr))
       (block-expression-outside-r0 (rust$::if-expression->block expr))
       (expression-option-outside-r0 (rust$::if-expression->else expr))
       (conditions-attributes-outside-r0
        (rust$::if-expression->conditions expr)))))
   (rust$::expression
    :predicate-loop-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (conditions-one-p
                            (rust$::predicate-loop-expression->conditions
                             expr)))
                      (rust$::node-info->span
                       (rust$::predicate-loop-expression->info expr))
                      "a let chain")
       (attribute-list-outside-r0
        (rust$::predicate-loop-expression->attrs expr))
       (conditions-outside-r0
        (rust$::predicate-loop-expression->conditions expr))
       (block-expression-outside-r0
        (rust$::predicate-loop-expression->block expr))
       (conditions-attributes-outside-r0
        (rust$::predicate-loop-expression->conditions expr)))))
   ;; The other expressions whose operands may not have attributes.
   (rust$::expression
    :dereference-expression
    (b* ((expr rust$::expression)
         (operand (rust$::dereference-expression->expression expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::dereference-expression->attrs expr))
       (expression-outside-r0 operand)
       (expression-attributes-outside-r0 operand))))
   (rust$::expression
    :negation-expression
    (b* ((expr rust$::expression)
         (operand (rust$::negation-expression->expression expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::negation-expression->attrs expr))
       (expression-outside-r0 operand)
       (expression-attributes-outside-r0 operand))))
   (rust$::expression
    :arithmetic-or-logical-expression
    (b* ((expr rust$::expression)
         (left (rust$::arithmetic-or-logical-expression->left expr))
         (right (rust$::arithmetic-or-logical-expression->right expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0
        (rust$::arithmetic-or-logical-expression->attrs expr))
       (expression-outside-r0 left)
       (expression-outside-r0 right)
       (expression-attributes-outside-r0 left)
       (expression-attributes-outside-r0 right))))
   (rust$::expression
    :comparison-expression
    (b* ((expr rust$::expression)
         (left (rust$::comparison-expression->left expr))
         (right (rust$::comparison-expression->right expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::comparison-expression->attrs expr))
       (expression-outside-r0 left)
       (expression-outside-r0 right)
       (expression-attributes-outside-r0 left)
       (expression-attributes-outside-r0 right))))
   (rust$::expression
    :lazy-boolean-expression
    (b* ((expr rust$::expression)
         (left (rust$::lazy-boolean-expression->left expr))
         (right (rust$::lazy-boolean-expression->right expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0
        (rust$::lazy-boolean-expression->attrs expr))
       (expression-outside-r0 left)
       (expression-outside-r0 right)
       (expression-attributes-outside-r0 left)
       (expression-attributes-outside-r0 right))))
   (rust$::expression
    :type-cast-expression
    (b* ((expr rust$::expression)
         (operand (rust$::type-cast-expression->expression expr))
         (type (rust$::type-cast-expression->type expr)))
      (construct-outside-r0-list-append*
       (outside-r0-if (type-has-placeholder-p type)
                      (rust$::node-info->span
                       (rust$::type-cast-expression->info expr))
                      "a cast to a type with the placeholder _")
       (attribute-list-outside-r0 (rust$::type-cast-expression->attrs expr))
       (expression-outside-r0 operand)
       (type-outside-r0 type)
       (expression-attributes-outside-r0 operand))))
   (rust$::expression
    :grouped-expression
    (b* ((expr rust$::expression)
         (operand (rust$::grouped-expression->expression expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::grouped-expression->attrs expr))
       (expression-outside-r0 operand)
       (expression-attributes-outside-r0 operand))))
   (rust$::expression
    :index-expression
    (b* ((expr rust$::expression)
         (operand (rust$::index-expression->expression expr))
         (index (rust$::index-expression->index expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::index-expression->attrs expr))
       (expression-outside-r0 operand)
       (expression-outside-r0 index)
       (expression-attributes-outside-r0 operand)
       (expression-attributes-outside-r0 index))))
   (rust$::expression
    :tuple-indexing-expression
    (b* ((expr rust$::expression)
         (operand (rust$::tuple-indexing-expression->expression expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0
        (rust$::tuple-indexing-expression->attrs expr))
       (expression-outside-r0 operand)
       (tuple-index-outside-r0 (rust$::tuple-indexing-expression->index expr))
       (expression-attributes-outside-r0 operand))))
   (rust$::expression
    :field-expression
    (b* ((expr rust$::expression)
         (operand (rust$::field-expression->expression expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::field-expression->attrs expr))
       (expression-outside-r0 operand)
       (expression-attributes-outside-r0 operand))))
   (rust$::expression
    :break-expression
    (b* ((expr rust$::expression)
         (value? (rust$::break-expression->expression expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::break-expression->attrs expr))
       (expression-option-outside-r0 value?)
       (expression-option-attributes-outside-r0 value?))))
   (rust$::expression
    :return-expression
    (b* ((expr rust$::expression)
         (value? (rust$::return-expression->expression expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::return-expression->attrs expr))
       (expression-option-outside-r0 value?)
       (expression-option-attributes-outside-r0 value?))))
   (rust$::expression
    :match-expression
    (b* ((expr rust$::expression)
         (scrutinee (rust$::match-expression->scrutinee expr)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0 (rust$::match-expression->attrs expr))
       (expression-outside-r0 scrutinee)
       (attribute-list-outside-r0
        (rust$::match-expression->inner-attrs expr))
       (match-arm-list-outside-r0 (rust$::match-expression->arms expr))
       (expression-attributes-outside-r0 scrutinee))))
   (rust$::expression
    :error-propagation-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::error-propagation-expression->info
                     rust$::expression))
                   "the ? operator"))
   (rust$::expression
    :await-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::await-expression->info rust$::expression))
                   "await"))
   (rust$::expression
    :method-call-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::method-call-expression->info rust$::expression))
                   "a method call"))
   (rust$::expression
    :closure-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::closure-expression->info rust$::expression))
                   "a closure"))
   (rust$::expression
    :async-block-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::async-block-expression->info rust$::expression))
                   "an async block"))
   (rust$::expression
    :range-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-from-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-from-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-to-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-to-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-full-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-full-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-inclusive-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-inclusive-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-to-inclusive-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-to-inclusive-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :underscore-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::underscore-expression->info rust$::expression))
                   "an underscore expression"))
   (rust$::expression
    :macro-invocation
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::expression-macro-invocation->info
                     rust$::expression))
                   "a macro invocation"))
   (rust$::expression
    :const-block-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::const-block-expression->info rust$::expression))
                   "a const block"))
   (rust$::expression
    :unsafe-block-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::unsafe-block-expression->info rust$::expression))
                   "an unsafe block"))
   (rust$::expression
    :iterator-loop-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::iterator-loop-expression->info rust$::expression))
                   "a for loop"))
   ;; Statements.
   (rust$::statement
    :item
    (b* ((item (rust$::statement-item->item rust$::statement)))
      (outside-r0-if t
                     (item-span item)
                     (if (rust$::item-case item :macro-invocation-semi)
                         "a macro invocation"
                       "an item in a block"))))
   (rust$::statement
    :let-statement
    (b* ((stmt rust$::statement)
         (span (rust$::node-info->span (rust$::let-statement->info stmt))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::expression-option-case
                       (rust$::let-statement->expression stmt)
                       :none)
                      span
                      "a let without an initializer")
       (outside-r0-if (rust$::block-expression-option-case
                       (rust$::let-statement->else stmt)
                       :some)
                      span
                      "a let with else")
       (attribute-list-outside-r0 (rust$::let-statement->attrs stmt))
       (pattern-no-top-alt-outside-r0 (rust$::let-statement->pattern stmt))
       (type-option-outside-r0 (rust$::let-statement->type stmt))
       (expression-option-outside-r0
        (rust$::let-statement->expression stmt))
       (expression-option-attributes-outside-r0
        (rust$::let-statement->expression stmt)))))
   ;; Match arms.
   (rust$::match-arm
    (b* ((arm rust$::match-arm)
         (guard (rust$::match-arm->guard arm)))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::conditions-option-case
                       guard
                       :some (rust$::conditions-case guard.val :let-chain)
                       :none nil)
                      (rust$::node-info->span (rust$::match-arm->info arm))
                      "a let in a match guard")
       (attribute-list-outside-r0 (rust$::match-arm->attrs arm))
       (pattern-outside-r0 (rust$::match-arm->pattern arm))
       (conditions-option-outside-r0 guard)
       (expression-outside-r0 (rust$::match-arm->body arm))
       (conditions-option-attributes-outside-r0 guard)
       (expression-attributes-outside-r0 (rust$::match-arm->body arm)))))
   ;; Fields of struct expressions.
   (rust$::struct-expr-field
    :identifier
    (b* ((field rust$::struct-expr-field)
         (value (rust$::struct-expr-field-identifier->expression field)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0
        (rust$::struct-expr-field-identifier->attrs field))
       (expression-outside-r0 value)
       (expression-attributes-outside-r0 value))))
   (rust$::struct-expr-field
    :tuple-index
    (b* ((field rust$::struct-expr-field)
         (value (rust$::struct-expr-field-tuple-index->expression field)))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0
        (rust$::struct-expr-field-tuple-index->attrs field))
       (tuple-index-outside-r0
        (rust$::struct-expr-field-tuple-index->index field))
       (expression-outside-r0 value)
       (expression-attributes-outside-r0 value))))
   ;; Items.
   (rust$::item
    :function
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::function->info item)))
         (return-type (rust$::function->return-type item)))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (function-qualifiers-none-p
                            (rust$::function->qualifiers item)))
                      span
                      "a function with a qualifier")
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::function->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::function->where-clause item)
                       :some)
                      span
                      "a where clause")
       (outside-r0-if (rust$::self-param-option-case
                       (rust$::function->self-param item)
                       :some)
                      span
                      "a self parameter")
       (outside-r0-if (rust$::block-expression-option-case
                       (rust$::function->body item)
                       :none)
                      span
                      "a function without a body")
       (attribute-list-outside-r0-at (rust$::function->attrs item)
                                     '(:lint :doc :inline :deprecated))
       (visibility-option-outside-r0 (rust$::function->vis item))
       (function-param-list-outside-r0 (rust$::function->parameters item))
       (if (and (rust$::type-option-case return-type :some)
                (rust$::type-case (rust$::type-option-some->val return-type)
                                  :never-type))
           nil
         (type-option-outside-r0 (rust$::function->return-type item)))
       (block-expression-option-outside-r0 (rust$::function->body item)))))
   (rust$::item
    :struct-struct
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::struct-struct->info item))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::struct-struct->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::struct-struct->where-clause item)
                       :some)
                      span
                      "a where clause")
       (attribute-list-outside-r0-at (rust$::struct-struct->attrs item)
                                     '(:lint :doc :deprecated))
       (visibility-option-outside-r0 (rust$::struct-struct->vis item))
       (struct-field-list-outside-r0 (rust$::struct-struct->fields item)))))
   (rust$::item
    :tuple-struct
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::tuple-struct->info item))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::tuple-struct->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::tuple-struct->where-clause item)
                       :some)
                      span
                      "a where clause")
       (attribute-list-outside-r0-at (rust$::tuple-struct->attrs item)
                                     '(:lint :doc :deprecated))
       (visibility-option-outside-r0 (rust$::tuple-struct->vis item))
       (tuple-field-list-outside-r0 (rust$::tuple-struct->fields item)))))
   (rust$::item
    :enumeration
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::enumeration->info item))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::enumeration->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::enumeration->where-clause item)
                       :some)
                      span
                      "a where clause")
       (attribute-list-outside-r0-at (rust$::enumeration->attrs item)
                                     '(:lint :doc :deprecated))
       (visibility-option-outside-r0 (rust$::enumeration->vis item))
       (enum-item-list-outside-r0 (rust$::enumeration->items item)))))
   (rust$::item
    :module
    (outside-r0-if t (item-span rust$::item) "a module"))
   (rust$::item
    :extern-crate
    (outside-r0-if t (item-span rust$::item) "an extern crate"))
   (rust$::item
    :use-declaration
    (outside-r0-if t (item-span rust$::item) "a use declaration"))
   (rust$::item
    :type-alias
    (outside-r0-if t (item-span rust$::item) "a type alias"))
   (rust$::item
    :union
    (outside-r0-if t (item-span rust$::item) "a union"))
   (rust$::item
    :constant-item
    (outside-r0-if t (item-span rust$::item) "a constant"))
   (rust$::item
    :static-item
    (outside-r0-if t (item-span rust$::item) "a static"))
   (rust$::item
    :trait
    (outside-r0-if t (item-span rust$::item) "a trait"))
   (rust$::item
    :inherent-impl
    (outside-r0-if t (item-span rust$::item) "an implementation"))
   (rust$::item
    :trait-impl
    (outside-r0-if t (item-span rust$::item) "an implementation"))
   (rust$::item
    :extern-block
    (outside-r0-if t (item-span rust$::item) "an extern block"))
   (rust$::item
    :macro-invocation-semi
    (outside-r0-if t (item-span rust$::item) "a macro invocation"))
   (rust$::item
    :macro-rules-definition
    (outside-r0-if t (item-span rust$::item) "a macro definition"))
   (rust$::enum-item
    (b* ((variant rust$::enum-item))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::expression-option-case
                       (rust$::enum-item->discriminant variant)
                       :some)
                      (rust$::node-info->span (rust$::enum-item->info variant))
                      "an explicit discriminant")
       (attribute-list-outside-r0-at (rust$::enum-item->attrs variant)
                                     '(:lint :doc :deprecated))
       (visibility-option-outside-r0 (rust$::enum-item->vis variant))
       (enum-item-fields-option-outside-r0
        (rust$::enum-item->fields variant)))))
   (rust$::struct-field
    (b* ((field rust$::struct-field))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0-at (rust$::struct-field->attrs field)
                                     '(:lint :doc :deprecated))
       (visibility-option-outside-r0 (rust$::struct-field->vis field))
       (type-outside-r0 (rust$::struct-field->type field)))))
   (rust$::tuple-field
    (b* ((field rust$::tuple-field))
      (construct-outside-r0-list-append*
       (attribute-list-outside-r0-at (rust$::tuple-field->attrs field)
                                     '(:lint :doc :deprecated))
       (visibility-option-outside-r0 (rust$::tuple-field->vis field))
       (type-outside-r0 (rust$::tuple-field->type field)))))
   (rust$::function-param
    :function-param-pattern
    (b* ((param rust$::function-param))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::type-option-case
                       (rust$::function-param-pattern->type param)
                       :none)
                      (rust$::node-info->span
                       (rust$::function-param-pattern->info param))
                      "a parameter without a type")
       (attribute-list-outside-r0-at
        (rust$::function-param-pattern->attrs param)
        '(:lint))
       (pattern-no-top-alt-outside-r0
        (rust$::function-param-pattern->pattern param))
       (type-option-outside-r0 (rust$::function-param-pattern->type param)))))
   (rust$::function-param
    :variadic
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::function-param-variadic->info
                     rust$::function-param))
                   "a variadic parameter"))
   (rust$::function-param
    :type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::function-param-type->info rust$::function-param))
                   "a parameter without a pattern"))
   ;; Patterns.
   (rust$::pattern-no-top-alt
    :literal-pattern
    (literal-outside-r0 (rust$::literal-pattern->literal
                         rust$::pattern-no-top-alt)
                        (rust$::node-info->span
                         (rust$::literal-pattern->info
                          rust$::pattern-no-top-alt))))
   (rust$::pattern-no-top-alt
    :path-pattern
    (b* ((path (rust$::path-pattern->path rust$::pattern-no-top-alt)))
      (outside-r0-if (not (path-expression-r0p path))
                     (path-expression-span path)
                     "a path other than x, E::V, crate::x, and crate::E::V")))
   (rust$::pattern-no-top-alt
    :struct-pattern
    (b* ((pat rust$::pattern-no-top-alt))
      (construct-outside-r0-list-append
       (outside-r0-if (not (path-in-expression-r0p
                            (rust$::struct-pattern->path pat)))
                      (rust$::node-info->span (rust$::struct-pattern->info pat))
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (struct-pattern-field-list-outside-r0
        (rust$::struct-pattern->fields pat)))))
   (rust$::pattern-no-top-alt
    :tuple-struct-pattern
    (b* ((pat rust$::pattern-no-top-alt))
      (construct-outside-r0-list-append
       (outside-r0-if (not (path-in-expression-r0p
                            (rust$::tuple-struct-pattern->path pat)))
                      (rust$::node-info->span
                       (rust$::tuple-struct-pattern->info pat))
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (pattern-list-outside-r0 (rust$::tuple-struct-pattern->items pat)))))
   (rust$::pattern-no-top-alt
    :slice-pattern
    (b* ((pat rust$::pattern-no-top-alt))
      (construct-outside-r0-list-append
       (outside-r0-if (slice-element-list-range-from-p
                       (rust$::slice-pattern->items pat))
                      (rust$::node-info->span (rust$::slice-pattern->info pat))
                      "a range X.. as an element of a slice pattern")
       (pattern-list-outside-r0 (rust$::slice-pattern->items pat)))))
   (rust$::pattern-no-top-alt
    :macro-invocation
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::macro-invocation->info
                     (rust$::pattern-no-top-alt-macro-invocation->invocation
                      rust$::pattern-no-top-alt)))
                   "a macro invocation"))
   (rust$::pattern-no-top-alt
    :obsolete-range-pattern
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::obsolete-range-pattern->info
                     rust$::pattern-no-top-alt))
                   "a range pattern with ..."))
   (rust$::range-pattern-bound
    :literal
    (literal-outside-r0 (rust$::range-pattern-bound-literal->literal
                         rust$::range-pattern-bound)
                        (rust$::node-info->span
                         (rust$::range-pattern-bound-literal->info
                          rust$::range-pattern-bound))))
   (rust$::range-pattern-bound
    :path-expression
    (outside-r0-if t
                   (path-expression-span
                    (rust$::range-pattern-bound-path-expression->path
                     rust$::range-pattern-bound))
                   "a range pattern with a path as a bound"))
   ;; Types.
   (rust$::type
    :type-path
    (b* ((path (rust$::type-type-path->path rust$::type)))
      (outside-r0-if (not (type-path-r0p path))
                     (rust$::node-info->span (rust$::type-path->info path))
                     "a type path other than T and crate::T")))
   (rust$::type
    :never-type
    (outside-r0-if
     t
     (rust$::node-info->span (rust$::never-type->info rust$::type))
     "the never type, other than as the return type of a function"))
   (rust$::type
    :reference-type
    (b* ((type rust$::type))
      (construct-outside-r0-list-append
       (outside-r0-if (rust$::lifetime-option-case
                       (rust$::reference-type->lifetime type)
                       :some)
                      (rust$::node-info->span
                       (rust$::reference-type->info type))
                      "a lifetime")
       (type-outside-r0 (rust$::reference-type->type type)))))
   (rust$::type
    :array-type
    (b* ((type rust$::type))
      (construct-outside-r0-list-append
       (outside-r0-if (not (expression-length-literal-p
                            (rust$::array-type->length type)))
                      (rust$::node-info->span (rust$::array-type->info type))
                      "an array type whose length is not an integer literal")
       (type-outside-r0 (rust$::array-type->type type)))))
   (rust$::type
    :impl-trait-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::impl-trait-type->info rust$::type))
                   "an impl trait type"))
   (rust$::type
    :trait-object-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::trait-object-type->info rust$::type))
                   "a trait object type"))
   (rust$::type
    :raw-pointer-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::raw-pointer-type->info rust$::type))
                   "a raw pointer type"))
   (rust$::type
    :slice-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::slice-type->info rust$::type))
                   "a slice type"))
   (rust$::type
    :qualified-path-in-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::qualified-path-in-type->info rust$::type))
                   "a qualified path"))
   (rust$::type
    :bare-function-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::bare-function-type->info rust$::type))
                   "a function pointer type"))
   (rust$::type
    :macro-invocation
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::macro-invocation->info
                     (rust$::type-macro-invocation->invocation rust$::type)))
                   "a macro invocation"))
   (rust$::type
    :typeof-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::typeof-type->info rust$::type))
                   "typeof"))
   ;; Crates.
   (rust$::crate
    (b* ((crate rust$::crate))
      (construct-outside-r0-list-append
       (attribute-list-outside-r0-at (rust$::crate->attrs crate)
                                     '(:lint :doc :crate-type :crate-name))
       (item-list-outside-r0 (rust$::crate->items crate)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-r0p ((crate rust$::cratep))
  :returns (yes/no booleanp)
  :short "Check if a crate is in R0."
  (endp (crate-outside-r0 crate)))
