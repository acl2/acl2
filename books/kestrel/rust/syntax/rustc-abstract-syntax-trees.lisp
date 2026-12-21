; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc 1.87.0
; by the script tests/harness/gen_rustc_ast.py: it is not edited by hand.

(in-package "RUST$")

(include-book "centaur/fty/top" :dir :system)
(include-book "std/basic/controlled-configuration" :dir :system)
(include-book "std/basic/two-nats-measure" :dir :system)
(include-book "std/util/defval" :dir :system)

(local (include-book "kestrel/arithmetic-light/fix" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "kestrel/utilities/acl2-count" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc-abstract-syntax-trees
  :parents (syntax-for-tools)
  :short "The abstract syntax trees of the parser of rustc 1.87.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser builds a tree whose types are not those of
     the grammar of the Rust Reference,
     which our @(see abstract-syntax-trees) follow.
     We define fixtypes that mirror the types of rustc's tree,
     the crate @('rustc_ast') of rustc 1.87.0,
     so that a tree of ours can be mapped to rustc's shape in ACL2
     and compared with the tree that rustc itself makes of the same text.")
   (xdoc::h3 "Names")
   (xdoc::p
    "Each struct of @('rustc_ast') is a product,
     and each enum a tagged sum.
     Its name is @('rustc-') and rustc's name,
     written in lower case with hyphens,
     as the abstract syntax writes the names of the Reference's rules:
     the struct @('Expr') is @(tsee rustc-expr),
     and the enum @('ExprKind') is @(tsee rustc-expr-kind),
     whose variant @('MethodCall') is the kind @(':method-call').
     The fields of a struct keep rustc's names, with hyphens for underscores
     (@('fn_decl_span') is @('fn-decl-span')), and rustc's order;
     the variants of an enum keep rustc's order.")
   (xdoc::p
    "The fixtypes could instead have rustc's names as rustc spells them,
     between vertical bars.
     We keep the lower case, which the functions over these fixtypes
     are easier to read and write in,
     and we record rustc's spelling of each type and variant
     in @(tsee *rustc-fixtype-names*) and @(tsee *rustc-variant-names*),
     so that nothing depends on the rule that turns one spelling
     into the other.
     The generator checks that no two names become the same.")
   (xdoc::p
    "An argument of a variant has no name in rustc:
     the arguments are named @('a0'), @('a1'), and so on, by their position.
     The same holds for a struct without field names,
     such as @('TokenStream') or @('BindingMode').
     These are the names that the declarations of @('rustc-ast-driver'),
     the program that writes rustc's tree for us, give them.")
   (xdoc::h3 "The other types of rustc's tree")
   (xdoc::ul
    (xdoc::li
     "A box (@('P<T>'), @('Box<T>'), @('Arc<T>')) is its content.")
    (xdoc::li
     "A vector (@('ThinVec<T>'), @('Vec<T>')) is a list,
      whose fixtype has the name of the element's with @('-list').")
    (xdoc::li
     "An @('Option<T>') is a tagged sum with the kinds
      @(':none') and @(':some'), as rustc has it,
      whose fixtype has the name of the content's with @('-option').
      It is not made with @(tsee fty::defoption),
      whose absent value is @('nil'):
      some of the contents are lists or symbols,
      of which @('nil') is a value,
      and one way of writing options is simpler than two.")
    (xdoc::li
     "A @('Span') is a @(tsee rustc-span):
      the offsets of its two ends in the source text, in bytes,
      as rustc counts them.
      Our own spans are not used here:
      turning one into the other is part of the comparison.")
    (xdoc::li
     "A @('Symbol'), an interned string, is the list of its code points.
      An @('Ident') is a @(tsee rustc-ident), a symbol and a span.")
    (xdoc::li
     "A number is a natural number;
      so are a @('char'), by its code point,
      and the @('AttrId') of an attribute, which numbers the attributes
      of the file in the order in which the parser makes them.")
    (xdoc::li
     "An instance of a generic struct is a product of its own:
      @('Item<AssocItemKind>'), which rustc also calls @('AssocItem'),
      is @(tsee rustc-assoc-item).")
    (xdoc::li
     "A tuple of which one part is left out (see below) is the other part:
      an element of the nested items of a @('use') declaration,
      a use tree with a node id, is the use tree."))
   (xdoc::h3 "What is left out")
   (xdoc::p
    "The mirror is of the trees that rustc's parser makes
     of the syntax that we accept, not of all of @('rustc_ast').
     It leaves out the following;
     the topic of each fixtype says what it leaves out, if anything,
     and two constants list everything:
     @(tsee *rustc-omitted-variants*) and @(tsee *rustc-dropped-fields*).")
   (xdoc::ul
    (xdoc::li
     "The variants for the syntax of unstable features, which we reject;
      those that the parser makes only while recovering from an error;
      those that only macro expansion makes;
      and three kinds of tokens that are never in a token stream.")
    (xdoc::li
     "The fields that have the same value in every tree
      that the parser makes of what we accept:
      the node ids, which are placeholders until expansion numbers the nodes;
      @('is_placeholder'), which expansion uses;
      a few parts for unstable features, which are absent;
      and the marks that no error was recovered from.
      When a tree of rustc is turned into a value of these fixtypes,
      each of these fields is checked to have that value,
      so that leaving it out loses nothing.")
    (xdoc::li
     "The types that no remaining field or variant uses."))
   (xdoc::p
    "A variant that is wrongly left out does not go unnoticed:
     a text that we accept and that has it
     gives a tree of rustc that is not a value of these fixtypes.")
   (xdoc::h3 "How this book is made")
   (xdoc::p
    "This book is generated from rustc's sources
     by the script @('tests/harness/gen_rustc_ast.py'),
     which reads the definitions of the types
     and has the tables of what is left out, with the reason for each entry.
     The fixtypes are listed in an order in which
     each comes after those that it uses,
     but for the types that use each other,
     which are defined together:
     the token trees, and everything from attributes to items.
     The result is checked against the declarations of
     @('rustc-ast-driver'), which the Rust compiler
     checks against the definitions of rustc's types,
     and against the trees that rustc makes of a corpus of source files."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-span
  :short "The type @('Span') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "A span is the byte offsets of its two ends
     in the source text as rustc holds it
     (without a byte order mark, and with a line feed
     for each carriage return followed by a line feed),
     or nothing, where rustc has no location.
     Before macro expansion every span is in the source file,
     and has no syntax context."))
  (:none ())
  (:offsets ((lo nat)
             (hi nat)))
  :pred rustc-spanp)

(fty::defprod rustc-ident
  :short "The type @('Ident') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier is its name, as code points, and its span.
     rustc's tree does not record whether an identifier was written raw."))
  ((name nat-list)
   (span rustc-span))
  :pred rustc-identp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-safety
  :short "The enum @('Safety') of rustc."
  (:unsafe ((a0 rustc-span)))
  (:safe ((a0 rustc-span)))
  (:default ())
  :pred rustc-safetyp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-lifetime
  :short "The struct @('Lifetime') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's field @('id') (a node id)."))
  ((ident rustc-ident))
  :pred rustc-lifetimep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-bin-op-kind
  :short "The enum @('BinOpKind') of rustc."
  (:add ())
  (:sub ())
  (:mul ())
  (:div ())
  (:rem ())
  (:and ())
  (:or ())
  (:bit-xor ())
  (:bit-and ())
  (:bit-or ())
  (:shl ())
  (:shr ())
  (:eq ())
  (:lt ())
  (:le ())
  (:ne ())
  (:ge ())
  (:gt ())
  :pred rustc-bin-op-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-bin-op
  :short "The struct @('Spanned<BinOpKind>') of rustc, which rustc also calls
          @('BinOp')."
  ((node rustc-bin-op-kind)
   (span rustc-span))
  :pred rustc-bin-opp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-un-op
  :short "The enum @('UnOp') of rustc."
  (:deref ())
  (:not ())
  (:neg ())
  :pred rustc-un-opp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-lit-kind
  :short "The enum @('LitKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Err') (made only while recovering from an
    error)."))
  (:bool ())
  (:byte ())
  (:char ())
  (:integer ())
  (:float ())
  (:str ())
  (:str-raw ((a0 nat)))
  (:byte-str ())
  (:byte-str-raw ((a0 nat)))
  (:c-str ())
  (:c-str-raw ((a0 nat)))
  :pred rustc-lit-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-symbol-option
  :short "Optional symbols."
  (:none ())
  (:some ((value nat-list)))
  :pred rustc-symbol-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-lit
  :short "The struct @('Lit') of rustc."
  ((kind rustc-lit-kind)
   (symbol nat-list)
   (suffix rustc-symbol-option))
  :pred rustc-litp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-mutability
  :short "The enum @('Mutability') of rustc."
  (:not ())
  (:mut ())
  :pred rustc-mutabilityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-by-ref
  :short "The enum @('ByRef') of rustc."
  (:yes ((a0 rustc-mutability)))
  (:no ())
  :pred rustc-by-refp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-binding-mode
  :short "The struct @('BindingMode') of rustc."
  ((a0 rustc-by-ref)
   (a1 rustc-mutability))
  :pred rustc-binding-modep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-pat-fields-rest
  :short "The enum @('PatFieldsRest') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Recovered') (made only while recovering from an
    error)."))
  (:rest ())
  (:none ())
  :pred rustc-pat-fields-restp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-range-syntax
  :short "The enum @('RangeSyntax') of rustc."
  (:dot-dot-dot ())
  (:dot-dot-eq ())
  :pred rustc-range-syntaxp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-range-end
  :short "The enum @('RangeEnd') of rustc."
  (:included ((a0 rustc-range-syntax)))
  (:excluded ())
  :pred rustc-range-endp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-spanned-range-end
  :short "The struct @('Spanned<RangeEnd>') of rustc."
  ((node rustc-range-end)
   (span rustc-span))
  :pred rustc-spanned-range-endp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-delim-span
  :short "The struct @('DelimSpan') of rustc."
  ((open rustc-span)
   (close rustc-span))
  :pred rustc-delim-spanp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-delimiter
  :short "The enum @('Delimiter') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Invisible') (made only by macro expansion)."))
  (:parenthesis ())
  (:brace ())
  (:bracket ())
  :pred rustc-delimiterp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-ident-is-raw
  :short "The enum @('IdentIsRaw') of rustc."
  (:no ())
  (:yes ())
  :pred rustc-ident-is-rawp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-comment-kind
  :short "The enum @('CommentKind') of rustc."
  (:line ())
  (:block ())
  :pred rustc-comment-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-attr-style
  :short "The enum @('AttrStyle') of rustc."
  (:outer ())
  (:inner ())
  :pred rustc-attr-stylep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-token-kind
  :short "The enum @('TokenKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('OpenDelim'), @('CloseDelim'), @('Eof') (not in
    a token stream); @('NtIdent'), @('NtLifetime'), @('Interpolated')
    (made only by macro expansion)."))
  (:eq ())
  (:lt ())
  (:le ())
  (:eq-eq ())
  (:ne ())
  (:ge ())
  (:gt ())
  (:and-and ())
  (:or-or ())
  (:bang ())
  (:tilde ())
  (:plus ())
  (:minus ())
  (:star ())
  (:slash ())
  (:percent ())
  (:caret ())
  (:and ())
  (:or ())
  (:shl ())
  (:shr ())
  (:plus-eq ())
  (:minus-eq ())
  (:star-eq ())
  (:slash-eq ())
  (:percent-eq ())
  (:caret-eq ())
  (:and-eq ())
  (:or-eq ())
  (:shl-eq ())
  (:shr-eq ())
  (:at ())
  (:dot ())
  (:dot-dot ())
  (:dot-dot-dot ())
  (:dot-dot-eq ())
  (:comma ())
  (:semi ())
  (:colon ())
  (:path-sep ())
  (:r-arrow ())
  (:l-arrow ())
  (:fat-arrow ())
  (:pound ())
  (:dollar ())
  (:question ())
  (:single-quote ())
  (:literal ((a0 rustc-lit)))
  (:ident ((a0 nat-list)
           (a1 rustc-ident-is-raw)))
  (:lifetime ((a0 nat-list)
              (a1 rustc-ident-is-raw)))
  (:doc-comment ((a0 rustc-comment-kind)
                 (a1 rustc-attr-style)
                 (a2 nat-list)))
  :pred rustc-token-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-token
  :short "The struct @('Token') of rustc."
  ((kind rustc-token-kind)
   (span rustc-span))
  :pred rustc-tokenp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-spacing
  :short "The enum @('Spacing') of rustc."
  (:alone ())
  (:joint ())
  (:joint-hidden ())
  :pred rustc-spacingp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-delim-spacing
  :short "The struct @('DelimSpacing') of rustc."
  ((open rustc-spacing)
   (close rustc-spacing))
  :pred rustc-delim-spacingp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftypes rustc-token-trees
  (fty::defprod rustc-token-stream
    :short "The struct @('TokenStream') of rustc."
    ((a0 rustc-token-tree-list))
    :pred rustc-token-streamp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-token-tree
    :short "The enum @('TokenTree') of rustc."
    (:token ((a0 rustc-token)
             (a1 rustc-spacing)))
    (:delimited ((a0 rustc-delim-span)
                 (a1 rustc-delim-spacing)
                 (a2 rustc-delimiter)
                 (a3 rustc-token-stream)))
    :pred rustc-token-treep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-token-tree-list
    :short "Lists of values of @(tsee rustc-token-tree)."
    :elt-type rustc-token-tree
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-token-tree-listp
    :measure (two-nats-measure (acl2-count x) 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-delim-args
  :short "The struct @('DelimArgs') of rustc."
  ((dspan rustc-delim-span)
   (delim rustc-delimiter)
   (tokens rustc-token-stream))
  :pred rustc-delim-argsp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-span-option
  :short "Optional spans."
  (:none ())
  (:some ((value rustc-span)))
  :pred rustc-span-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-ident-option
  :short "Optional identifiers."
  (:none ())
  (:some ((value rustc-ident)))
  :pred rustc-ident-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-defaultness
  :short "The enum @('Defaultness') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Default') (syntax of unstable features)."))
  (:final ())
  :pred rustc-defaultnessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-bound-constness
  :short "The enum @('BoundConstness') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Always'), @('Maybe') (syntax of unstable
    features)."))
  (:never ())
  :pred rustc-bound-constnessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-bound-asyncness
  :short "The enum @('BoundAsyncness') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Async') (syntax of unstable features)."))
  (:normal ())
  :pred rustc-bound-asyncnessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-bound-polarity
  :short "The enum @('BoundPolarity') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Negative') (syntax of unstable features)."))
  (:positive ())
  (:maybe ((a0 rustc-span)))
  :pred rustc-bound-polarityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-trait-bound-modifiers
  :short "The struct @('TraitBoundModifiers') of rustc."
  ((constness rustc-bound-constness)
   (asyncness rustc-bound-asyncness)
   (polarity rustc-bound-polarity))
  :pred rustc-trait-bound-modifiersp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-coroutine-kind
  :short "The enum @('CoroutineKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without the field @('closure_id') of @('Async') (a node id), the
    field @('return_impl_trait_id') of @('Async') (a node id). Without
    rustc's @('Gen'), @('AsyncGen') (syntax of unstable features)."))
  (:async ((span rustc-span)))
  :pred rustc-coroutine-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-coroutine-kind-option
  :short "Optional values of @(tsee rustc-coroutine-kind)."
  (:none ())
  (:some ((value rustc-coroutine-kind)))
  :pred rustc-coroutine-kind-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-const
  :short "The enum @('Const') of rustc."
  (:yes ((a0 rustc-span)))
  (:no ())
  :pred rustc-constp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-str-style
  :short "The enum @('StrStyle') of rustc."
  (:cooked ())
  (:raw ((a0 nat)))
  :pred rustc-str-stylep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-str-lit
  :short "The struct @('StrLit') of rustc."
  ((symbol nat-list)
   (suffix rustc-symbol-option)
   (symbol-unescaped nat-list)
   (style rustc-str-style)
   (span rustc-span))
  :pred rustc-str-litp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-extern
  :short "The enum @('Extern') of rustc."
  (:none ())
  (:implicit ((a0 rustc-span)))
  (:explicit ((a0 rustc-str-lit)
              (a1 rustc-span)))
  :pred rustc-externp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-fn-header
  :short "The struct @('FnHeader') of rustc."
  ((safety rustc-safety)
   (coroutine-kind rustc-coroutine-kind-option)
   (constness rustc-const)
   (ext rustc-extern))
  :pred rustc-fn-headerp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-inline
  :short "The enum @('Inline') of rustc."
  (:yes ())
  (:no ())
  :pred rustc-inlinep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-mod-spans
  :short "The struct @('ModSpans') of rustc."
  ((inner-span rustc-span)
   (inject-use-span rustc-span))
  :pred rustc-mod-spansp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-str-lit-option
  :short "Optional values of @(tsee rustc-str-lit)."
  (:none ())
  (:some ((value rustc-str-lit)))
  :pred rustc-str-lit-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-ty-alias-where-clause
  :short "The struct @('TyAliasWhereClause') of rustc."
  ((has-where-token bool)
   (span rustc-span))
  :pred rustc-ty-alias-where-clausep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-ty-alias-where-clauses
  :short "The struct @('TyAliasWhereClauses') of rustc."
  ((before rustc-ty-alias-where-clause)
   (after rustc-ty-alias-where-clause)
   (split nat))
  :pred rustc-ty-alias-where-clausesp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-is-auto
  :short "The enum @('IsAuto') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Yes') (syntax of unstable features)."))
  (:no ())
  :pred rustc-is-autop)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-impl-polarity
  :short "The enum @('ImplPolarity') of rustc."
  (:positive ())
  (:negative ((a0 rustc-span)))
  :pred rustc-impl-polarityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-macro-def
  :short "The struct @('MacroDef') of rustc."
  ((body rustc-delim-args)
   (macro-rules bool))
  :pred rustc-macro-defp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-mac-stmt-style
  :short "The enum @('MacStmtStyle') of rustc."
  (:semicolon ())
  (:braces ())
  (:no-braces ())
  :pred rustc-mac-stmt-stylep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-unsafe-source
  :short "The enum @('UnsafeSource') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('CompilerGenerated') (made only by macro
    expansion)."))
  (:user-provided ())
  :pred rustc-unsafe-sourcep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-block-check-mode
  :short "The enum @('BlockCheckMode') of rustc."
  (:default ())
  (:unsafe ((a0 rustc-unsafe-source)))
  :pred rustc-block-check-modep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-label
  :short "The struct @('Label') of rustc."
  ((ident rustc-ident))
  :pred rustc-labelp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-label-option
  :short "Optional values of @(tsee rustc-label)."
  (:none ())
  (:some ((value rustc-label)))
  :pred rustc-label-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-for-loop-kind
  :short "The enum @('ForLoopKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('ForAwait') (syntax of unstable features)."))
  (:for ())
  :pred rustc-for-loop-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-match-kind
  :short "The enum @('MatchKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Postfix') (syntax of unstable features)."))
  (:prefix ())
  :pred rustc-match-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-closure-binder
  :short "The enum @('ClosureBinder') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('For') (syntax of unstable features)."))
  (:not-present ())
  :pred rustc-closure-binderp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-capture-by
  :short "The enum @('CaptureBy') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Use') (syntax of unstable features)."))
  (:value ((move-kw rustc-span)))
  (:ref ())
  :pred rustc-capture-byp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-movability
  :short "The enum @('Movability') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Static') (syntax of unstable features)."))
  (:movable ())
  :pred rustc-movabilityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-gen-block-kind
  :short "The enum @('GenBlockKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Gen'), @('AsyncGen') (syntax of unstable
    features)."))
  (:async ())
  :pred rustc-gen-block-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-range-limits
  :short "The enum @('RangeLimits') of rustc."
  (:half-open ())
  (:closed ())
  :pred rustc-range-limitsp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-borrow-kind
  :short "The enum @('BorrowKind') of rustc."
  (:ref ())
  (:raw ())
  :pred rustc-borrow-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-lifetime-option
  :short "Optional values of @(tsee rustc-lifetime)."
  (:none ())
  (:some ((value rustc-lifetime)))
  :pred rustc-lifetime-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc-trait-object-syntax
  :short "The enum @('TraitObjectSyntax') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('DynStar') (syntax of unstable features)."))
  (:dyn ())
  (:none ())
  :pred rustc-trait-object-syntaxp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftypes rustc-syntax-trees
  (fty::defprod rustc-attribute
    :short "The struct @('Attribute') of rustc."
    ((kind rustc-attr-kind)
     (id nat)
     (style rustc-attr-style)
     (span rustc-span))
    :pred rustc-attributep
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-attr-kind
    :short "The enum @('AttrKind') of rustc."
    (:normal ((a0 rustc-normal-attr)))
    (:doc-comment ((a0 rustc-comment-kind)
                   (a1 nat-list)))
    :pred rustc-attr-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-normal-attr
    :short "The struct @('NormalAttr') of rustc."
    ((item rustc-attr-item)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-normal-attrp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc-attr-item
    :short "The struct @('AttrItem') of rustc."
    ((unsafety rustc-safety)
     (path rustc-path)
     (args rustc-attr-args)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-attr-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-path
    :short "The struct @('Path') of rustc."
    ((span rustc-span)
     (segments rustc-path-segment-list)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-pathp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc-path-segment
    :short "The struct @('PathSegment') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((ident rustc-ident)
     (args rustc-generic-args-option))
    :pred rustc-path-segmentp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-generic-args
    :short "The enum @('GenericArgs') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('ParenthesizedElided') (syntax of unstable
      features)."))
    (:angle-bracketed ((a0 rustc-angle-bracketed-args)))
    (:parenthesized ((a0 rustc-parenthesized-args)))
    :base-case-override :angle-bracketed
    :pred rustc-generic-argsp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc-angle-bracketed-args
    :short "The struct @('AngleBracketedArgs') of rustc."
    ((span rustc-span)
     (args rustc-angle-bracketed-arg-list))
    :pred rustc-angle-bracketed-argsp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-angle-bracketed-arg
    :short "The enum @('AngleBracketedArg') of rustc."
    (:arg ((a0 rustc-generic-arg)))
    (:constraint ((a0 rustc-assoc-item-constraint)))
    :base-case-override :arg
    :pred rustc-angle-bracketed-argp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-generic-arg
    :short "The enum @('GenericArg') of rustc."
    (:lifetime ((a0 rustc-lifetime)))
    (:type ((a0 rustc-ty)))
    (:const ((a0 rustc-anon-const)))
    :pred rustc-generic-argp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-ty
    :short "The struct @('Ty') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc-ty-kind)
     (span rustc-span)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-typ
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-ty-kind
    :short "The enum @('TyKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the argument 0 of @('ImplTrait') (a node id). Without
      rustc's @('PinnedRef'), @('UnsafeBinder'), @('Pat') (syntax of
      unstable features); @('Err') (made only while recovering from an
      error)."))
    (:slice ((a0 rustc-ty)))
    (:array ((a0 rustc-ty)
             (a1 rustc-anon-const)))
    (:ptr ((a0 rustc-mut-ty)))
    (:ref ((a0 rustc-lifetime-option)
           (a1 rustc-mut-ty)))
    (:bare-fn ((a0 rustc-bare-fn-ty)))
    (:never ())
    (:tup ((a0 rustc-ty-list)))
    (:path ((a0 rustc-q-self-option)
            (a1 rustc-path)))
    (:trait-object ((a0 rustc-generic-bound-list)
                    (a1 rustc-trait-object-syntax)))
    (:impl-trait ((a1 rustc-generic-bound-list)))
    (:paren ((a0 rustc-ty)))
    (:typeof ((a0 rustc-anon-const)))
    (:infer ())
    (:implicit-self ())
    (:mac-call ((a0 rustc-mac-call)))
    (:c-var-args ())
    (:dummy ())
    :pred rustc-ty-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-anon-const
    :short "The struct @('AnonConst') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((value rustc-expr))
    :pred rustc-anon-constp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-expr
    :short "The struct @('Expr') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc-expr-kind)
     (span rustc-span)
     (attrs rustc-attribute-list)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-exprp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-expr-kind
    :short "The enum @('ExprKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the argument 3 of @('Let') (always @('Recovered::No')).
      Without rustc's @('Type'), @('InlineAsm'), @('OffsetOf'),
      @('IncludedBytes'), @('FormatArgs') (made only by macro
      expansion); @('Use'), @('TryBlock'), @('Yield'), @('Yeet'),
      @('Become'), @('UnsafeBinderCast') (syntax of unstable
      features); @('Err'), @('Dummy') (made only while recovering from
      an error)."))
    (:array ((a0 rustc-expr-list)))
    (:const-block ((a0 rustc-anon-const)))
    (:call ((a0 rustc-expr)
            (a1 rustc-expr-list)))
    (:method-call ((a0 rustc-method-call)))
    (:tup ((a0 rustc-expr-list)))
    (:binary ((a0 rustc-bin-op)
              (a1 rustc-expr)
              (a2 rustc-expr)))
    (:unary ((a0 rustc-un-op)
             (a1 rustc-expr)))
    (:lit ((a0 rustc-lit)))
    (:cast ((a0 rustc-expr)
            (a1 rustc-ty)))
    (:let ((a0 rustc-pat)
           (a1 rustc-expr)
           (a2 rustc-span)))
    (:if ((a0 rustc-expr)
          (a1 rustc-block)
          (a2 rustc-expr-option)))
    (:while ((a0 rustc-expr)
             (a1 rustc-block)
             (a2 rustc-label-option)))
    (:for-loop ((pat rustc-pat)
                (iter rustc-expr)
                (body rustc-block)
                (label rustc-label-option)
                (kind rustc-for-loop-kind)))
    (:loop ((a0 rustc-block)
            (a1 rustc-label-option)
            (a2 rustc-span)))
    (:match ((a0 rustc-expr)
             (a1 rustc-arm-list)
             (a2 rustc-match-kind)))
    (:closure ((a0 rustc-closure)))
    (:block ((a0 rustc-block)
             (a1 rustc-label-option)))
    (:gen ((a0 rustc-capture-by)
           (a1 rustc-block)
           (a2 rustc-gen-block-kind)
           (a3 rustc-span)))
    (:await ((a0 rustc-expr)
             (a1 rustc-span)))
    (:assign ((a0 rustc-expr)
              (a1 rustc-expr)
              (a2 rustc-span)))
    (:assign-op ((a0 rustc-bin-op)
                 (a1 rustc-expr)
                 (a2 rustc-expr)))
    (:field ((a0 rustc-expr)
             (a1 rustc-ident)))
    (:index ((a0 rustc-expr)
             (a1 rustc-expr)
             (a2 rustc-span)))
    (:range ((a0 rustc-expr-option)
             (a1 rustc-expr-option)
             (a2 rustc-range-limits)))
    (:underscore ())
    (:path ((a0 rustc-q-self-option)
            (a1 rustc-path)))
    (:addr-of ((a0 rustc-borrow-kind)
               (a1 rustc-mutability)
               (a2 rustc-expr)))
    (:break ((a0 rustc-label-option)
             (a1 rustc-expr-option)))
    (:continue ((a0 rustc-label-option)))
    (:ret ((a0 rustc-expr-option)))
    (:mac-call ((a0 rustc-mac-call)))
    (:struct ((a0 rustc-struct-expr)))
    (:repeat ((a0 rustc-expr)
              (a1 rustc-anon-const)))
    (:paren ((a0 rustc-expr)))
    (:try ((a0 rustc-expr)))
    :pred rustc-expr-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-method-call
    :short "The struct @('MethodCall') of rustc."
    ((seg rustc-path-segment)
     (receiver rustc-expr)
     (args rustc-expr-list)
     (span rustc-span))
    :pred rustc-method-callp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-pat
    :short "The struct @('Pat') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc-pat-kind)
     (span rustc-span)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-patp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-pat-kind
    :short "The enum @('PatKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('Box'), @('Deref'), @('Never'), @('Guard')
      (syntax of unstable features); @('Err') (made only while
      recovering from an error)."))
    (:wild ())
    (:ident ((a0 rustc-binding-mode)
             (a1 rustc-ident)
             (a2 rustc-pat-option)))
    (:struct ((a0 rustc-q-self-option)
              (a1 rustc-path)
              (a2 rustc-pat-field-list)
              (a3 rustc-pat-fields-rest)))
    (:tuple-struct ((a0 rustc-q-self-option)
                    (a1 rustc-path)
                    (a2 rustc-pat-list)))
    (:or ((a0 rustc-pat-list)))
    (:path ((a0 rustc-q-self-option)
            (a1 rustc-path)))
    (:tuple ((a0 rustc-pat-list)))
    (:ref ((a0 rustc-pat)
           (a1 rustc-mutability)))
    (:expr ((a0 rustc-expr)))
    (:range ((a0 rustc-expr-option)
             (a1 rustc-expr-option)
             (a2 rustc-spanned-range-end)))
    (:slice ((a0 rustc-pat-list)))
    (:rest ())
    (:paren ((a0 rustc-pat)))
    (:mac-call ((a0 rustc-mac-call)))
    :pred rustc-pat-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-q-self
    :short "The struct @('QSelf') of rustc."
    ((ty rustc-ty)
     (path-span rustc-span)
     (position nat))
    :pred rustc-q-selfp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-pat-field
    :short "The struct @('PatField') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((ident rustc-ident)
     (pat rustc-pat)
     (is-shorthand bool)
     (attrs rustc-attribute-list)
     (span rustc-span))
    :pred rustc-pat-fieldp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-mac-call
    :short "The struct @('MacCall') of rustc."
    ((path rustc-path)
     (args rustc-delim-args))
    :pred rustc-mac-callp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-lazy-attr-token-stream
    :short "The struct @('LazyAttrTokenStream') of rustc."
    ((a0 rustc-attr-token-stream))
    :pred rustc-lazy-attr-token-streamp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc-attr-token-stream
    :short "The struct @('AttrTokenStream') of rustc."
    ((a0 rustc-attr-token-tree-list))
    :pred rustc-attr-token-streamp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-attr-token-tree
    :short "The enum @('AttrTokenTree') of rustc."
    (:token ((a0 rustc-token)
             (a1 rustc-spacing)))
    (:delimited ((a0 rustc-delim-span)
                 (a1 rustc-delim-spacing)
                 (a2 rustc-delimiter)
                 (a3 rustc-attr-token-stream)))
    (:attrs-target ((a0 rustc-attrs-target)))
    :pred rustc-attr-token-treep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-attrs-target
    :short "The struct @('AttrsTarget') of rustc."
    ((attrs rustc-attribute-list)
     (tokens rustc-lazy-attr-token-stream))
    :pred rustc-attrs-targetp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-block
    :short "The struct @('Block') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((stmts rustc-stmt-list)
     (rules rustc-block-check-mode)
     (span rustc-span)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-blockp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc-stmt
    :short "The struct @('Stmt') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc-stmt-kind)
     (span rustc-span))
    :pred rustc-stmtp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-stmt-kind
    :short "The enum @('StmtKind') of rustc."
    (:let ((a0 rustc-local)))
    (:item ((a0 rustc-item)))
    (:expr ((a0 rustc-expr)))
    (:semi ((a0 rustc-expr)))
    (:empty ())
    (:mac-call ((a0 rustc-mac-call-stmt)))
    :pred rustc-stmt-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-local
    :short "The struct @('Local') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((pat rustc-pat)
     (ty rustc-ty-option)
     (kind rustc-local-kind)
     (span rustc-span)
     (colon-sp rustc-span-option)
     (attrs rustc-attribute-list)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-localp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc-local-kind
    :short "The enum @('LocalKind') of rustc."
    (:decl ())
    (:init ((a0 rustc-expr)))
    (:init-else ((a0 rustc-expr)
                 (a1 rustc-block)))
    :pred rustc-local-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-item-kind
    :short "The enum @('ItemKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('GlobalAsm') (made only by macro expansion);
      @('TraitAlias'), @('Delegation'), @('DelegationMac') (syntax of
      unstable features)."))
    (:extern-crate ((a0 rustc-symbol-option)))
    (:use ((a0 rustc-use-tree)))
    (:static ((a0 rustc-static-item)))
    (:const ((a0 rustc-const-item)))
    (:fn ((a0 rustc-fn)))
    (:mod ((a0 rustc-safety)
           (a1 rustc-mod-kind)))
    (:foreign-mod ((a0 rustc-foreign-mod)))
    (:ty-alias ((a0 rustc-ty-alias)))
    (:enum ((a0 rustc-enum-def)
            (a1 rustc-generics)))
    (:struct ((a0 rustc-variant-data)
              (a1 rustc-generics)))
    (:union ((a0 rustc-variant-data)
             (a1 rustc-generics)))
    (:trait ((a0 rustc-trait)))
    (:impl ((a0 rustc-impl)))
    (:mac-call ((a0 rustc-mac-call)))
    (:macro-def ((a0 rustc-macro-def)))
    :pred rustc-item-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-use-tree
    :short "The struct @('UseTree') of rustc."
    ((prefix rustc-path)
     (kind rustc-use-tree-kind)
     (span rustc-span))
    :pred rustc-use-treep
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc-use-tree-kind
    :short "The enum @('UseTreeKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Each element of @('items') of @('Nested') is a tuple in rustc:
      without its part 1 (a node id)."))
    (:simple ((a0 rustc-ident-option)))
    (:nested ((items rustc-use-tree-list)
              (span rustc-span)))
    (:glob ())
    :pred rustc-use-tree-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-static-item
    :short "The struct @('StaticItem') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('define_opaque') (always @('None'))."))
    ((ty rustc-ty)
     (safety rustc-safety)
     (mutability rustc-mutability)
     (expr rustc-expr-option))
    :pred rustc-static-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-const-item
    :short "The struct @('ConstItem') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('define_opaque') (always @('None'))."))
    ((defaultness rustc-defaultness)
     (generics rustc-generics)
     (ty rustc-ty)
     (expr rustc-expr-option))
    :pred rustc-const-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-generics
    :short "The struct @('Generics') of rustc."
    ((params rustc-generic-param-list)
     (where-clause rustc-where-clause)
     (span rustc-span))
    :pred rustc-genericsp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc-generic-param
    :short "The struct @('GenericParam') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((ident rustc-ident)
     (attrs rustc-attribute-list)
     (bounds rustc-generic-bound-list)
     (kind rustc-generic-param-kind)
     (colon-span rustc-span-option))
    :pred rustc-generic-paramp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-generic-bound
    :short "The enum @('GenericBound') of rustc."
    (:trait ((a0 rustc-poly-trait-ref)))
    (:outlives ((a0 rustc-lifetime)))
    (:use ((a0 rustc-precise-capturing-arg-list)
           (a1 rustc-span)))
    :pred rustc-generic-boundp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-poly-trait-ref
    :short "The struct @('PolyTraitRef') of rustc."
    ((bound-generic-params rustc-generic-param-list)
     (modifiers rustc-trait-bound-modifiers)
     (trait-ref rustc-trait-ref)
     (span rustc-span))
    :pred rustc-poly-trait-refp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc-trait-ref
    :short "The struct @('TraitRef') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('ref_id') (a node id)."))
    ((path rustc-path))
    :pred rustc-trait-refp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc-precise-capturing-arg
    :short "The enum @('PreciseCapturingArg') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the argument 1 of @('Arg') (a node id)."))
    (:lifetime ((a0 rustc-lifetime)))
    (:arg ((a0 rustc-path)))
    :pred rustc-precise-capturing-argp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-generic-param-kind
    :short "The enum @('GenericParamKind') of rustc."
    (:lifetime ())
    (:type ((default rustc-ty-option)))
    (:const ((ty rustc-ty)
             (kw-span rustc-span)
             (default rustc-anon-const-option)))
    :pred rustc-generic-param-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-where-clause
    :short "The struct @('WhereClause') of rustc."
    ((has-where-token bool)
     (predicates rustc-where-predicate-list)
     (span rustc-span))
    :pred rustc-where-clausep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-where-predicate
    :short "The struct @('WherePredicate') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc-attribute-list)
     (kind rustc-where-predicate-kind)
     (span rustc-span))
    :pred rustc-where-predicatep
    :measure (two-nats-measure (acl2-count x) 5))

  (fty::deftagsum rustc-where-predicate-kind
    :short "The enum @('WherePredicateKind') of rustc."
    (:bound-predicate ((a0 rustc-where-bound-predicate)))
    (:region-predicate ((a0 rustc-where-region-predicate)))
    (:eq-predicate ((a0 rustc-where-eq-predicate)))
    :base-case-override :bound-predicate
    :pred rustc-where-predicate-kindp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc-where-bound-predicate
    :short "The struct @('WhereBoundPredicate') of rustc."
    ((bound-generic-params rustc-generic-param-list)
     (bounded-ty rustc-ty)
     (bounds rustc-generic-bound-list))
    :pred rustc-where-bound-predicatep
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-where-region-predicate
    :short "The struct @('WhereRegionPredicate') of rustc."
    ((lifetime rustc-lifetime)
     (bounds rustc-generic-bound-list))
    :pred rustc-where-region-predicatep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-where-eq-predicate
    :short "The struct @('WhereEqPredicate') of rustc."
    ((lhs-ty rustc-ty)
     (rhs-ty rustc-ty))
    :pred rustc-where-eq-predicatep
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-fn
    :short "The struct @('Fn') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('contract') (always @('None')),
      @('define_opaque') (always @('None'))."))
    ((defaultness rustc-defaultness)
     (generics rustc-generics)
     (sig rustc-fn-sig)
     (body rustc-block-option))
    :pred rustc-fnp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc-fn-sig
    :short "The struct @('FnSig') of rustc."
    ((header rustc-fn-header)
     (decl rustc-fn-decl)
     (span rustc-span))
    :pred rustc-fn-sigp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-fn-decl
    :short "The struct @('FnDecl') of rustc."
    ((inputs rustc-param-list)
     (output rustc-fn-ret-ty))
    :pred rustc-fn-declp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc-param
    :short "The struct @('Param') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc-attribute-list)
     (ty rustc-ty)
     (pat rustc-pat)
     (span rustc-span))
    :pred rustc-paramp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc-fn-ret-ty
    :short "The enum @('FnRetTy') of rustc."
    (:default ((a0 rustc-span)))
    (:ty ((a0 rustc-ty)))
    :pred rustc-fn-ret-typ
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-mod-kind
    :short "The enum @('ModKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the argument 3 of @('Loaded') (always @('Ok(())'))."))
    (:loaded ((a0 rustc-item-list)
              (a1 rustc-inline)
              (a2 rustc-mod-spans)))
    (:unloaded ())
    :pred rustc-mod-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-item
    :short "The struct @('Item<ItemKind>') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((attrs rustc-attribute-list)
     (span rustc-span)
     (vis rustc-visibility)
     (ident rustc-ident)
     (kind rustc-item-kind)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-visibility
    :short "The struct @('Visibility') of rustc."
    ((kind rustc-visibility-kind)
     (span rustc-span)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-visibilityp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-visibility-kind
    :short "The enum @('VisibilityKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the field @('id') of @('Restricted') (a node id)."))
    (:public ())
    (:restricted ((path rustc-path)
                  (shorthand bool)))
    (:inherited ())
    :pred rustc-visibility-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-foreign-mod
    :short "The struct @('ForeignMod') of rustc."
    ((extern-span rustc-span)
     (safety rustc-safety)
     (abi rustc-str-lit-option)
     (items rustc-foreign-item-list))
    :pred rustc-foreign-modp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-foreign-item-kind
    :short "The enum @('ForeignItemKind') of rustc."
    (:static ((a0 rustc-static-item)))
    (:fn ((a0 rustc-fn)))
    (:ty-alias ((a0 rustc-ty-alias)))
    (:mac-call ((a0 rustc-mac-call)))
    :base-case-override :static
    :pred rustc-foreign-item-kindp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc-ty-alias
    :short "The struct @('TyAlias') of rustc."
    ((defaultness rustc-defaultness)
     (generics rustc-generics)
     (where-clauses rustc-ty-alias-where-clauses)
     (bounds rustc-generic-bound-list)
     (ty rustc-ty-option))
    :pred rustc-ty-aliasp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-foreign-item
    :short "The struct @('Item<ForeignItemKind>') of rustc, which rustc also
            calls @('ForeignItem')."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((attrs rustc-attribute-list)
     (span rustc-span)
     (vis rustc-visibility)
     (ident rustc-ident)
     (kind rustc-foreign-item-kind)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-foreign-itemp
    :measure (two-nats-measure (acl2-count x) 5))

  (fty::defprod rustc-enum-def
    :short "The struct @('EnumDef') of rustc."
    ((variants rustc-variant-list))
    :pred rustc-enum-defp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-variant
    :short "The struct @('Variant') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc-attribute-list)
     (span rustc-span)
     (vis rustc-visibility)
     (ident rustc-ident)
     (data rustc-variant-data)
     (disr-expr rustc-anon-const-option))
    :pred rustc-variantp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc-variant-data
    :short "The enum @('VariantData') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the field @('recovered') of @('Struct') (always
      @('Recovered::No')), the argument 1 of @('Tuple') (a node id),
      the argument 0 of @('Unit') (a node id)."))
    (:struct ((fields rustc-field-def-list)))
    (:tuple ((a0 rustc-field-def-list)))
    (:unit ())
    :pred rustc-variant-datap
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-field-def
    :short "The struct @('FieldDef') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('default') (always
      @('None')), @('is_placeholder') (always false)."))
    ((attrs rustc-attribute-list)
     (span rustc-span)
     (vis rustc-visibility)
     (safety rustc-safety)
     (ident rustc-ident-option)
     (ty rustc-ty))
    :pred rustc-field-defp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-trait
    :short "The struct @('Trait') of rustc."
    ((safety rustc-safety)
     (is-auto rustc-is-auto)
     (generics rustc-generics)
     (bounds rustc-generic-bound-list)
     (items rustc-assoc-item-list))
    :pred rustc-traitp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc-assoc-item-kind
    :short "The enum @('AssocItemKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('Delegation'), @('DelegationMac') (syntax of
      unstable features)."))
    (:const ((a0 rustc-const-item)))
    (:fn ((a0 rustc-fn)))
    (:type ((a0 rustc-ty-alias)))
    (:mac-call ((a0 rustc-mac-call)))
    :base-case-override :const
    :pred rustc-assoc-item-kindp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc-assoc-item
    :short "The struct @('Item<AssocItemKind>') of rustc, which rustc also
            calls @('AssocItem')."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((attrs rustc-attribute-list)
     (span rustc-span)
     (vis rustc-visibility)
     (ident rustc-ident)
     (kind rustc-assoc-item-kind)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-assoc-itemp
    :measure (two-nats-measure (acl2-count x) 5))

  (fty::defprod rustc-impl
    :short "The struct @('Impl') of rustc."
    ((defaultness rustc-defaultness)
     (safety rustc-safety)
     (generics rustc-generics)
     (constness rustc-const)
     (polarity rustc-impl-polarity)
     (of-trait rustc-trait-ref-option)
     (self-ty rustc-ty)
     (items rustc-assoc-item-list))
    :pred rustc-implp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-mac-call-stmt
    :short "The struct @('MacCallStmt') of rustc."
    ((mac rustc-mac-call)
     (style rustc-mac-stmt-style)
     (attrs rustc-attribute-list)
     (tokens rustc-lazy-attr-token-stream-option))
    :pred rustc-mac-call-stmtp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc-arm
    :short "The struct @('Arm') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc-attribute-list)
     (pat rustc-pat)
     (guard rustc-expr-option)
     (body rustc-expr-option)
     (span rustc-span))
    :pred rustc-armp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-closure
    :short "The struct @('Closure') of rustc."
    ((binder rustc-closure-binder)
     (capture-clause rustc-capture-by)
     (constness rustc-const)
     (coroutine-kind rustc-coroutine-kind-option)
     (movability rustc-movability)
     (fn-decl rustc-fn-decl)
     (body rustc-expr)
     (fn-decl-span rustc-span)
     (fn-arg-span rustc-span))
    :pred rustc-closurep
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-struct-expr
    :short "The struct @('StructExpr') of rustc."
    ((qself rustc-q-self-option)
     (path rustc-path)
     (fields rustc-expr-field-list)
     (rest rustc-struct-rest))
    :pred rustc-struct-exprp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-expr-field
    :short "The struct @('ExprField') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc-attribute-list)
     (span rustc-span)
     (ident rustc-ident)
     (expr rustc-expr)
     (is-shorthand bool))
    :pred rustc-expr-fieldp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc-struct-rest
    :short "The enum @('StructRest') of rustc."
    (:base ((a0 rustc-expr)))
    (:rest ((a0 rustc-span)))
    (:none ())
    :pred rustc-struct-restp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc-mut-ty
    :short "The struct @('MutTy') of rustc."
    ((ty rustc-ty)
     (mutbl rustc-mutability))
    :pred rustc-mut-typ
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-bare-fn-ty
    :short "The struct @('BareFnTy') of rustc."
    ((safety rustc-safety)
     (ext rustc-extern)
     (generic-params rustc-generic-param-list)
     (decl rustc-fn-decl)
     (decl-span rustc-span))
    :pred rustc-bare-fn-typ
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-assoc-item-constraint
    :short "The struct @('AssocItemConstraint') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((ident rustc-ident)
     (gen-args rustc-generic-args-option)
     (kind rustc-assoc-item-constraint-kind)
     (span rustc-span))
    :pred rustc-assoc-item-constraintp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-assoc-item-constraint-kind
    :short "The enum @('AssocItemConstraintKind') of rustc."
    (:equality ((term rustc-term)))
    (:bound ((bounds rustc-generic-bound-list)))
    :base-case-override :bound
    :pred rustc-assoc-item-constraint-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc-term
    :short "The enum @('Term') of rustc."
    (:ty ((a0 rustc-ty)))
    (:const ((a0 rustc-anon-const)))
    :base-case-override :ty
    :pred rustc-termp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc-parenthesized-args
    :short "The struct @('ParenthesizedArgs') of rustc."
    ((span rustc-span)
     (inputs rustc-ty-list)
     (inputs-span rustc-span)
     (output rustc-fn-ret-ty))
    :pred rustc-parenthesized-argsp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc-attr-args
    :short "The enum @('AttrArgs') of rustc."
    (:empty ())
    (:delimited ((a0 rustc-delim-args)))
    (:eq ((eq-span rustc-span)
          (expr rustc-expr)))
    :pred rustc-attr-argsp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-attribute-list
    :short "Lists of values of @(tsee rustc-attribute)."
    :elt-type rustc-attribute
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-attribute-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-item-list
    :short "Lists of values of @(tsee rustc-item)."
    :elt-type rustc-item
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-lazy-attr-token-stream-option
    :short "Optional values of @(tsee rustc-lazy-attr-token-stream)."
    (:none ())
    (:some ((value rustc-lazy-attr-token-stream)))
    :pred rustc-lazy-attr-token-stream-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-path-segment-list
    :short "Lists of values of @(tsee rustc-path-segment)."
    :elt-type rustc-path-segment
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-path-segment-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-generic-args-option
    :short "Optional values of @(tsee rustc-generic-args)."
    (:none ())
    (:some ((value rustc-generic-args)))
    :pred rustc-generic-args-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-angle-bracketed-arg-list
    :short "Lists of values of @(tsee rustc-angle-bracketed-arg)."
    :elt-type rustc-angle-bracketed-arg
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-angle-bracketed-arg-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-ty-list
    :short "Lists of values of @(tsee rustc-ty)."
    :elt-type rustc-ty
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-ty-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-q-self-option
    :short "Optional values of @(tsee rustc-q-self)."
    (:none ())
    (:some ((value rustc-q-self)))
    :pred rustc-q-self-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-generic-bound-list
    :short "Lists of values of @(tsee rustc-generic-bound)."
    :elt-type rustc-generic-bound
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-generic-bound-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-expr-list
    :short "Lists of values of @(tsee rustc-expr)."
    :elt-type rustc-expr
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-expr-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-expr-option
    :short "Optional values of @(tsee rustc-expr)."
    (:none ())
    (:some ((value rustc-expr)))
    :pred rustc-expr-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-arm-list
    :short "Lists of values of @(tsee rustc-arm)."
    :elt-type rustc-arm
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-arm-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-pat-option
    :short "Optional values of @(tsee rustc-pat)."
    (:none ())
    (:some ((value rustc-pat)))
    :pred rustc-pat-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-pat-field-list
    :short "Lists of values of @(tsee rustc-pat-field)."
    :elt-type rustc-pat-field
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-pat-field-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-pat-list
    :short "Lists of values of @(tsee rustc-pat)."
    :elt-type rustc-pat
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-pat-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-attr-token-tree-list
    :short "Lists of values of @(tsee rustc-attr-token-tree)."
    :elt-type rustc-attr-token-tree
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-attr-token-tree-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-stmt-list
    :short "Lists of values of @(tsee rustc-stmt)."
    :elt-type rustc-stmt
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-stmt-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-ty-option
    :short "Optional values of @(tsee rustc-ty)."
    (:none ())
    (:some ((value rustc-ty)))
    :pred rustc-ty-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-use-tree-list
    :short "Lists of values of @(tsee rustc-use-tree)."
    :elt-type rustc-use-tree
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-use-tree-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-generic-param-list
    :short "Lists of values of @(tsee rustc-generic-param)."
    :elt-type rustc-generic-param
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-generic-param-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-precise-capturing-arg-list
    :short "Lists of values of @(tsee rustc-precise-capturing-arg)."
    :elt-type rustc-precise-capturing-arg
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-precise-capturing-arg-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-anon-const-option
    :short "Optional values of @(tsee rustc-anon-const)."
    (:none ())
    (:some ((value rustc-anon-const)))
    :pred rustc-anon-const-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-where-predicate-list
    :short "Lists of values of @(tsee rustc-where-predicate)."
    :elt-type rustc-where-predicate
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-where-predicate-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-block-option
    :short "Optional values of @(tsee rustc-block)."
    (:none ())
    (:some ((value rustc-block)))
    :pred rustc-block-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-param-list
    :short "Lists of values of @(tsee rustc-param)."
    :elt-type rustc-param
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-param-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-foreign-item-list
    :short "Lists of values of @(tsee rustc-foreign-item)."
    :elt-type rustc-foreign-item
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-foreign-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-variant-list
    :short "Lists of values of @(tsee rustc-variant)."
    :elt-type rustc-variant
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-variant-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-field-def-list
    :short "Lists of values of @(tsee rustc-field-def)."
    :elt-type rustc-field-def
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-field-def-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc-assoc-item-list
    :short "Lists of values of @(tsee rustc-assoc-item)."
    :elt-type rustc-assoc-item
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-assoc-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc-trait-ref-option
    :short "Optional values of @(tsee rustc-trait-ref)."
    (:none ())
    (:some ((value rustc-trait-ref)))
    :pred rustc-trait-ref-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc-expr-field-list
    :short "Lists of values of @(tsee rustc-expr-field)."
    :elt-type rustc-expr-field
    :true-listp t
    :elementp-of-nil nil
    :pred rustc-expr-field-listp
    :measure (two-nats-measure (acl2-count x) 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc-crate
  :short "The struct @('Crate') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
    (always false)."))
  ((attrs rustc-attribute-list)
   (items rustc-item-list)
   (spans rustc-mod-spans))
  :pred rustc-cratep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc-fixtype-names*
  :short "The fixtypes of rustc's structs and enums,
          each with the type as rustc writes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "An instance of a generic type is written with its argument,
     as in @('Item<AssocItemKind>').
     The lists and the options are not here:
     their names are those of their elements and contents,
     with @('-list') and @('-option')."))
  '((rustc-crate . "Crate")
    (rustc-attribute . "Attribute")
    (rustc-attr-kind . "AttrKind")
    (rustc-normal-attr . "NormalAttr")
    (rustc-attr-item . "AttrItem")
    (rustc-safety . "Safety")
    (rustc-path . "Path")
    (rustc-path-segment . "PathSegment")
    (rustc-generic-args . "GenericArgs")
    (rustc-angle-bracketed-args . "AngleBracketedArgs")
    (rustc-angle-bracketed-arg . "AngleBracketedArg")
    (rustc-generic-arg . "GenericArg")
    (rustc-lifetime . "Lifetime")
    (rustc-ty . "Ty")
    (rustc-ty-kind . "TyKind")
    (rustc-anon-const . "AnonConst")
    (rustc-expr . "Expr")
    (rustc-expr-kind . "ExprKind")
    (rustc-method-call . "MethodCall")
    (rustc-bin-op-kind . "BinOpKind")
    (rustc-bin-op . "Spanned<BinOpKind>")
    (rustc-un-op . "UnOp")
    (rustc-lit . "Lit")
    (rustc-lit-kind . "LitKind")
    (rustc-pat . "Pat")
    (rustc-pat-kind . "PatKind")
    (rustc-binding-mode . "BindingMode")
    (rustc-by-ref . "ByRef")
    (rustc-mutability . "Mutability")
    (rustc-q-self . "QSelf")
    (rustc-pat-field . "PatField")
    (rustc-pat-fields-rest . "PatFieldsRest")
    (rustc-range-end . "RangeEnd")
    (rustc-range-syntax . "RangeSyntax")
    (rustc-spanned-range-end . "Spanned<RangeEnd>")
    (rustc-mac-call . "MacCall")
    (rustc-delim-args . "DelimArgs")
    (rustc-delim-span . "DelimSpan")
    (rustc-delimiter . "Delimiter")
    (rustc-token-stream . "TokenStream")
    (rustc-token-tree . "TokenTree")
    (rustc-token . "Token")
    (rustc-token-kind . "TokenKind")
    (rustc-ident-is-raw . "IdentIsRaw")
    (rustc-comment-kind . "CommentKind")
    (rustc-attr-style . "AttrStyle")
    (rustc-spacing . "Spacing")
    (rustc-delim-spacing . "DelimSpacing")
    (rustc-lazy-attr-token-stream . "LazyAttrTokenStream")
    (rustc-attr-token-stream . "AttrTokenStream")
    (rustc-attr-token-tree . "AttrTokenTree")
    (rustc-attrs-target . "AttrsTarget")
    (rustc-block . "Block")
    (rustc-stmt . "Stmt")
    (rustc-stmt-kind . "StmtKind")
    (rustc-local . "Local")
    (rustc-local-kind . "LocalKind")
    (rustc-item-kind . "ItemKind")
    (rustc-use-tree . "UseTree")
    (rustc-use-tree-kind . "UseTreeKind")
    (rustc-static-item . "StaticItem")
    (rustc-const-item . "ConstItem")
    (rustc-defaultness . "Defaultness")
    (rustc-generics . "Generics")
    (rustc-generic-param . "GenericParam")
    (rustc-generic-bound . "GenericBound")
    (rustc-poly-trait-ref . "PolyTraitRef")
    (rustc-trait-bound-modifiers . "TraitBoundModifiers")
    (rustc-bound-constness . "BoundConstness")
    (rustc-bound-asyncness . "BoundAsyncness")
    (rustc-bound-polarity . "BoundPolarity")
    (rustc-trait-ref . "TraitRef")
    (rustc-precise-capturing-arg . "PreciseCapturingArg")
    (rustc-generic-param-kind . "GenericParamKind")
    (rustc-where-clause . "WhereClause")
    (rustc-where-predicate . "WherePredicate")
    (rustc-where-predicate-kind . "WherePredicateKind")
    (rustc-where-bound-predicate . "WhereBoundPredicate")
    (rustc-where-region-predicate . "WhereRegionPredicate")
    (rustc-where-eq-predicate . "WhereEqPredicate")
    (rustc-fn . "Fn")
    (rustc-fn-sig . "FnSig")
    (rustc-fn-header . "FnHeader")
    (rustc-coroutine-kind . "CoroutineKind")
    (rustc-const . "Const")
    (rustc-extern . "Extern")
    (rustc-str-lit . "StrLit")
    (rustc-str-style . "StrStyle")
    (rustc-fn-decl . "FnDecl")
    (rustc-param . "Param")
    (rustc-fn-ret-ty . "FnRetTy")
    (rustc-mod-kind . "ModKind")
    (rustc-item . "Item<ItemKind>")
    (rustc-visibility . "Visibility")
    (rustc-visibility-kind . "VisibilityKind")
    (rustc-inline . "Inline")
    (rustc-mod-spans . "ModSpans")
    (rustc-foreign-mod . "ForeignMod")
    (rustc-foreign-item-kind . "ForeignItemKind")
    (rustc-ty-alias . "TyAlias")
    (rustc-ty-alias-where-clauses . "TyAliasWhereClauses")
    (rustc-ty-alias-where-clause . "TyAliasWhereClause")
    (rustc-foreign-item . "Item<ForeignItemKind>")
    (rustc-enum-def . "EnumDef")
    (rustc-variant . "Variant")
    (rustc-variant-data . "VariantData")
    (rustc-field-def . "FieldDef")
    (rustc-trait . "Trait")
    (rustc-is-auto . "IsAuto")
    (rustc-assoc-item-kind . "AssocItemKind")
    (rustc-assoc-item . "Item<AssocItemKind>")
    (rustc-impl . "Impl")
    (rustc-impl-polarity . "ImplPolarity")
    (rustc-macro-def . "MacroDef")
    (rustc-mac-call-stmt . "MacCallStmt")
    (rustc-mac-stmt-style . "MacStmtStyle")
    (rustc-block-check-mode . "BlockCheckMode")
    (rustc-unsafe-source . "UnsafeSource")
    (rustc-label . "Label")
    (rustc-for-loop-kind . "ForLoopKind")
    (rustc-arm . "Arm")
    (rustc-match-kind . "MatchKind")
    (rustc-closure . "Closure")
    (rustc-closure-binder . "ClosureBinder")
    (rustc-capture-by . "CaptureBy")
    (rustc-movability . "Movability")
    (rustc-gen-block-kind . "GenBlockKind")
    (rustc-range-limits . "RangeLimits")
    (rustc-borrow-kind . "BorrowKind")
    (rustc-struct-expr . "StructExpr")
    (rustc-expr-field . "ExprField")
    (rustc-struct-rest . "StructRest")
    (rustc-mut-ty . "MutTy")
    (rustc-bare-fn-ty . "BareFnTy")
    (rustc-trait-object-syntax . "TraitObjectSyntax")
    (rustc-assoc-item-constraint . "AssocItemConstraint")
    (rustc-assoc-item-constraint-kind . "AssocItemConstraintKind")
    (rustc-term . "Term")
    (rustc-parenthesized-args . "ParenthesizedArgs")
    (rustc-attr-args . "AttrArgs")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc-variant-names*
  :short "The kinds of the tagged sums of rustc's enums,
          each with the variant as rustc writes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each fixtype of an enum, in the order of rustc's definition.
     The kinds of the options, @(':none') and @(':some'), are not here."))
  '((rustc-attr-kind
     (:normal . "Normal")
     (:doc-comment . "DocComment"))
    (rustc-safety
     (:unsafe . "Unsafe")
     (:safe . "Safe")
     (:default . "Default"))
    (rustc-generic-args
     (:angle-bracketed . "AngleBracketed")
     (:parenthesized . "Parenthesized"))
    (rustc-angle-bracketed-arg
     (:arg . "Arg")
     (:constraint . "Constraint"))
    (rustc-generic-arg
     (:lifetime . "Lifetime")
     (:type . "Type")
     (:const . "Const"))
    (rustc-ty-kind
     (:slice . "Slice")
     (:array . "Array")
     (:ptr . "Ptr")
     (:ref . "Ref")
     (:bare-fn . "BareFn")
     (:never . "Never")
     (:tup . "Tup")
     (:path . "Path")
     (:trait-object . "TraitObject")
     (:impl-trait . "ImplTrait")
     (:paren . "Paren")
     (:typeof . "Typeof")
     (:infer . "Infer")
     (:implicit-self . "ImplicitSelf")
     (:mac-call . "MacCall")
     (:c-var-args . "CVarArgs")
     (:dummy . "Dummy"))
    (rustc-expr-kind
     (:array . "Array")
     (:const-block . "ConstBlock")
     (:call . "Call")
     (:method-call . "MethodCall")
     (:tup . "Tup")
     (:binary . "Binary")
     (:unary . "Unary")
     (:lit . "Lit")
     (:cast . "Cast")
     (:let . "Let")
     (:if . "If")
     (:while . "While")
     (:for-loop . "ForLoop")
     (:loop . "Loop")
     (:match . "Match")
     (:closure . "Closure")
     (:block . "Block")
     (:gen . "Gen")
     (:await . "Await")
     (:assign . "Assign")
     (:assign-op . "AssignOp")
     (:field . "Field")
     (:index . "Index")
     (:range . "Range")
     (:underscore . "Underscore")
     (:path . "Path")
     (:addr-of . "AddrOf")
     (:break . "Break")
     (:continue . "Continue")
     (:ret . "Ret")
     (:mac-call . "MacCall")
     (:struct . "Struct")
     (:repeat . "Repeat")
     (:paren . "Paren")
     (:try . "Try"))
    (rustc-bin-op-kind
     (:add . "Add")
     (:sub . "Sub")
     (:mul . "Mul")
     (:div . "Div")
     (:rem . "Rem")
     (:and . "And")
     (:or . "Or")
     (:bit-xor . "BitXor")
     (:bit-and . "BitAnd")
     (:bit-or . "BitOr")
     (:shl . "Shl")
     (:shr . "Shr")
     (:eq . "Eq")
     (:lt . "Lt")
     (:le . "Le")
     (:ne . "Ne")
     (:ge . "Ge")
     (:gt . "Gt"))
    (rustc-un-op
     (:deref . "Deref")
     (:not . "Not")
     (:neg . "Neg"))
    (rustc-lit-kind
     (:bool . "Bool")
     (:byte . "Byte")
     (:char . "Char")
     (:integer . "Integer")
     (:float . "Float")
     (:str . "Str")
     (:str-raw . "StrRaw")
     (:byte-str . "ByteStr")
     (:byte-str-raw . "ByteStrRaw")
     (:c-str . "CStr")
     (:c-str-raw . "CStrRaw"))
    (rustc-pat-kind
     (:wild . "Wild")
     (:ident . "Ident")
     (:struct . "Struct")
     (:tuple-struct . "TupleStruct")
     (:or . "Or")
     (:path . "Path")
     (:tuple . "Tuple")
     (:ref . "Ref")
     (:expr . "Expr")
     (:range . "Range")
     (:slice . "Slice")
     (:rest . "Rest")
     (:paren . "Paren")
     (:mac-call . "MacCall"))
    (rustc-by-ref
     (:yes . "Yes")
     (:no . "No"))
    (rustc-mutability
     (:not . "Not")
     (:mut . "Mut"))
    (rustc-pat-fields-rest
     (:rest . "Rest")
     (:none . "None"))
    (rustc-range-end
     (:included . "Included")
     (:excluded . "Excluded"))
    (rustc-range-syntax
     (:dot-dot-dot . "DotDotDot")
     (:dot-dot-eq . "DotDotEq"))
    (rustc-delimiter
     (:parenthesis . "Parenthesis")
     (:brace . "Brace")
     (:bracket . "Bracket"))
    (rustc-token-tree
     (:token . "Token")
     (:delimited . "Delimited"))
    (rustc-token-kind
     (:eq . "Eq")
     (:lt . "Lt")
     (:le . "Le")
     (:eq-eq . "EqEq")
     (:ne . "Ne")
     (:ge . "Ge")
     (:gt . "Gt")
     (:and-and . "AndAnd")
     (:or-or . "OrOr")
     (:bang . "Bang")
     (:tilde . "Tilde")
     (:plus . "Plus")
     (:minus . "Minus")
     (:star . "Star")
     (:slash . "Slash")
     (:percent . "Percent")
     (:caret . "Caret")
     (:and . "And")
     (:or . "Or")
     (:shl . "Shl")
     (:shr . "Shr")
     (:plus-eq . "PlusEq")
     (:minus-eq . "MinusEq")
     (:star-eq . "StarEq")
     (:slash-eq . "SlashEq")
     (:percent-eq . "PercentEq")
     (:caret-eq . "CaretEq")
     (:and-eq . "AndEq")
     (:or-eq . "OrEq")
     (:shl-eq . "ShlEq")
     (:shr-eq . "ShrEq")
     (:at . "At")
     (:dot . "Dot")
     (:dot-dot . "DotDot")
     (:dot-dot-dot . "DotDotDot")
     (:dot-dot-eq . "DotDotEq")
     (:comma . "Comma")
     (:semi . "Semi")
     (:colon . "Colon")
     (:path-sep . "PathSep")
     (:r-arrow . "RArrow")
     (:l-arrow . "LArrow")
     (:fat-arrow . "FatArrow")
     (:pound . "Pound")
     (:dollar . "Dollar")
     (:question . "Question")
     (:single-quote . "SingleQuote")
     (:literal . "Literal")
     (:ident . "Ident")
     (:lifetime . "Lifetime")
     (:doc-comment . "DocComment"))
    (rustc-ident-is-raw
     (:no . "No")
     (:yes . "Yes"))
    (rustc-comment-kind
     (:line . "Line")
     (:block . "Block"))
    (rustc-attr-style
     (:outer . "Outer")
     (:inner . "Inner"))
    (rustc-spacing
     (:alone . "Alone")
     (:joint . "Joint")
     (:joint-hidden . "JointHidden"))
    (rustc-attr-token-tree
     (:token . "Token")
     (:delimited . "Delimited")
     (:attrs-target . "AttrsTarget"))
    (rustc-stmt-kind
     (:let . "Let")
     (:item . "Item")
     (:expr . "Expr")
     (:semi . "Semi")
     (:empty . "Empty")
     (:mac-call . "MacCall"))
    (rustc-local-kind
     (:decl . "Decl")
     (:init . "Init")
     (:init-else . "InitElse"))
    (rustc-item-kind
     (:extern-crate . "ExternCrate")
     (:use . "Use")
     (:static . "Static")
     (:const . "Const")
     (:fn . "Fn")
     (:mod . "Mod")
     (:foreign-mod . "ForeignMod")
     (:ty-alias . "TyAlias")
     (:enum . "Enum")
     (:struct . "Struct")
     (:union . "Union")
     (:trait . "Trait")
     (:impl . "Impl")
     (:mac-call . "MacCall")
     (:macro-def . "MacroDef"))
    (rustc-use-tree-kind
     (:simple . "Simple")
     (:nested . "Nested")
     (:glob . "Glob"))
    (rustc-defaultness
     (:final . "Final"))
    (rustc-generic-bound
     (:trait . "Trait")
     (:outlives . "Outlives")
     (:use . "Use"))
    (rustc-bound-constness
     (:never . "Never"))
    (rustc-bound-asyncness
     (:normal . "Normal"))
    (rustc-bound-polarity
     (:positive . "Positive")
     (:maybe . "Maybe"))
    (rustc-precise-capturing-arg
     (:lifetime . "Lifetime")
     (:arg . "Arg"))
    (rustc-generic-param-kind
     (:lifetime . "Lifetime")
     (:type . "Type")
     (:const . "Const"))
    (rustc-where-predicate-kind
     (:bound-predicate . "BoundPredicate")
     (:region-predicate . "RegionPredicate")
     (:eq-predicate . "EqPredicate"))
    (rustc-coroutine-kind
     (:async . "Async"))
    (rustc-const
     (:yes . "Yes")
     (:no . "No"))
    (rustc-extern
     (:none . "None")
     (:implicit . "Implicit")
     (:explicit . "Explicit"))
    (rustc-str-style
     (:cooked . "Cooked")
     (:raw . "Raw"))
    (rustc-fn-ret-ty
     (:default . "Default")
     (:ty . "Ty"))
    (rustc-mod-kind
     (:loaded . "Loaded")
     (:unloaded . "Unloaded"))
    (rustc-visibility-kind
     (:public . "Public")
     (:restricted . "Restricted")
     (:inherited . "Inherited"))
    (rustc-inline
     (:yes . "Yes")
     (:no . "No"))
    (rustc-foreign-item-kind
     (:static . "Static")
     (:fn . "Fn")
     (:ty-alias . "TyAlias")
     (:mac-call . "MacCall"))
    (rustc-variant-data
     (:struct . "Struct")
     (:tuple . "Tuple")
     (:unit . "Unit"))
    (rustc-is-auto
     (:no . "No"))
    (rustc-assoc-item-kind
     (:const . "Const")
     (:fn . "Fn")
     (:type . "Type")
     (:mac-call . "MacCall"))
    (rustc-impl-polarity
     (:positive . "Positive")
     (:negative . "Negative"))
    (rustc-mac-stmt-style
     (:semicolon . "Semicolon")
     (:braces . "Braces")
     (:no-braces . "NoBraces"))
    (rustc-block-check-mode
     (:default . "Default")
     (:unsafe . "Unsafe"))
    (rustc-unsafe-source
     (:user-provided . "UserProvided"))
    (rustc-for-loop-kind
     (:for . "For"))
    (rustc-match-kind
     (:prefix . "Prefix"))
    (rustc-closure-binder
     (:not-present . "NotPresent"))
    (rustc-capture-by
     (:value . "Value")
     (:ref . "Ref"))
    (rustc-movability
     (:movable . "Movable"))
    (rustc-gen-block-kind
     (:async . "Async"))
    (rustc-range-limits
     (:half-open . "HalfOpen")
     (:closed . "Closed"))
    (rustc-borrow-kind
     (:ref . "Ref")
     (:raw . "Raw"))
    (rustc-struct-rest
     (:base . "Base")
     (:rest . "Rest")
     (:none . "None"))
    (rustc-trait-object-syntax
     (:dyn . "Dyn")
     (:none . "None"))
    (rustc-assoc-item-constraint-kind
     (:equality . "Equality")
     (:bound . "Bound"))
    (rustc-term
     (:ty . "Ty")
     (:const . "Const"))
    (rustc-attr-args
     (:empty . "Empty")
     (:delimited . "Delimited")
     (:eq . "Eq"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc-omitted-variants*
  :short "The variants of rustc's enums that the fixtypes leave out."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each entry is rustc's enum, its variant, and the reason:
     @(':unstable') for the syntax of an unstable feature,
     which we reject;
     @(':recovery') for what the parser makes
     only while recovering from an error;
     @(':expansion') for what only macro expansion makes;
     and @(':not-in-a-stream') for a kind of token
     that is not in a token stream
     (a delimiter is a group of the stream,
     and the end of the file is not one of its tokens)."))
  '(("GenericArgs" "ParenthesizedElided" :unstable)
    ("TyKind" "PinnedRef" :unstable)
    ("TyKind" "UnsafeBinder" :unstable)
    ("TyKind" "Pat" :unstable)
    ("TyKind" "Err" :recovery)
    ("ExprKind" "Type" :expansion)
    ("ExprKind" "Use" :unstable)
    ("ExprKind" "TryBlock" :unstable)
    ("ExprKind" "InlineAsm" :expansion)
    ("ExprKind" "OffsetOf" :expansion)
    ("ExprKind" "Yield" :unstable)
    ("ExprKind" "Yeet" :unstable)
    ("ExprKind" "Become" :unstable)
    ("ExprKind" "IncludedBytes" :expansion)
    ("ExprKind" "FormatArgs" :expansion)
    ("ExprKind" "UnsafeBinderCast" :unstable)
    ("ExprKind" "Err" :recovery)
    ("ExprKind" "Dummy" :recovery)
    ("LitKind" "Err" :recovery)
    ("PatKind" "Box" :unstable)
    ("PatKind" "Deref" :unstable)
    ("PatKind" "Never" :unstable)
    ("PatKind" "Guard" :unstable)
    ("PatKind" "Err" :recovery)
    ("PatFieldsRest" "Recovered" :recovery)
    ("Delimiter" "Invisible" :expansion)
    ("TokenKind" "OpenDelim" :not-in-a-stream)
    ("TokenKind" "CloseDelim" :not-in-a-stream)
    ("TokenKind" "NtIdent" :expansion)
    ("TokenKind" "NtLifetime" :expansion)
    ("TokenKind" "Interpolated" :expansion)
    ("TokenKind" "Eof" :not-in-a-stream)
    ("ItemKind" "GlobalAsm" :expansion)
    ("ItemKind" "TraitAlias" :unstable)
    ("ItemKind" "Delegation" :unstable)
    ("ItemKind" "DelegationMac" :unstable)
    ("Defaultness" "Default" :unstable)
    ("BoundConstness" "Always" :unstable)
    ("BoundConstness" "Maybe" :unstable)
    ("BoundAsyncness" "Async" :unstable)
    ("BoundPolarity" "Negative" :unstable)
    ("CoroutineKind" "Gen" :unstable)
    ("CoroutineKind" "AsyncGen" :unstable)
    ("IsAuto" "Yes" :unstable)
    ("AssocItemKind" "Delegation" :unstable)
    ("AssocItemKind" "DelegationMac" :unstable)
    ("UnsafeSource" "CompilerGenerated" :expansion)
    ("ForLoopKind" "ForAwait" :unstable)
    ("MatchKind" "Postfix" :unstable)
    ("ClosureBinder" "For" :unstable)
    ("CaptureBy" "Use" :unstable)
    ("Movability" "Static" :unstable)
    ("GenBlockKind" "Gen" :unstable)
    ("GenBlockKind" "AsyncGen" :unstable)
    ("TraitObjectSyntax" "DynStar" :unstable)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc-dropped-fields*
  :short "The fields of rustc's structs and variants
          that the fixtypes leave out."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each entry is rustc's struct or enum; the variant, or @('nil')
     for a field of a struct; the field, or @('a0'), @('a1'), and so on
     for the arguments of a variant; and the value that the field has
     in every tree that the parser makes of what we accept:")
   (xdoc::ul
    (xdoc::li
     "@(':node-id'): the node id that the parser gives every node,
      4294967040, until expansion numbers the nodes.")
    (xdoc::li
     "@(':false'): @('is_placeholder'), which expansion uses.")
    (xdoc::li
     "@(':none'): @('None'), for a part that belongs to an unstable feature
      or that expansion fills.")
    (xdoc::li
     "@(':ok') and @(':no'): @('Ok(())') and @('Recovered::No'),
      which say that no error was recovered from."))
   (xdoc::p
    "An entry with a fifth component, a number,
     is for a field whose elements are tuples in rustc:
     the part of each tuple at that position (from 0) is left out,
     and the element is the other part."))
  '(("Crate" nil "id" :node-id)
    ("Crate" nil "is_placeholder" :false)
    ("PathSegment" nil "id" :node-id)
    ("Lifetime" nil "id" :node-id)
    ("Ty" nil "id" :node-id)
    ("TyKind" "ImplTrait" "a0" :node-id)
    ("AnonConst" nil "id" :node-id)
    ("Expr" nil "id" :node-id)
    ("ExprKind" "Let" "a3" :no)
    ("Pat" nil "id" :node-id)
    ("PatField" nil "id" :node-id)
    ("PatField" nil "is_placeholder" :false)
    ("Block" nil "id" :node-id)
    ("Stmt" nil "id" :node-id)
    ("Local" nil "id" :node-id)
    ("UseTreeKind" "Nested" "items" :node-id 1)
    ("StaticItem" nil "define_opaque" :none)
    ("ConstItem" nil "define_opaque" :none)
    ("GenericParam" nil "id" :node-id)
    ("GenericParam" nil "is_placeholder" :false)
    ("TraitRef" nil "ref_id" :node-id)
    ("PreciseCapturingArg" "Arg" "a1" :node-id)
    ("WherePredicate" nil "id" :node-id)
    ("WherePredicate" nil "is_placeholder" :false)
    ("Fn" nil "contract" :none)
    ("Fn" nil "define_opaque" :none)
    ("CoroutineKind" "Async" "closure_id" :node-id)
    ("CoroutineKind" "Async" "return_impl_trait_id" :node-id)
    ("Param" nil "id" :node-id)
    ("Param" nil "is_placeholder" :false)
    ("ModKind" "Loaded" "a3" :ok)
    ("Item<ItemKind>" nil "id" :node-id)
    ("VisibilityKind" "Restricted" "id" :node-id)
    ("Item<ForeignItemKind>" nil "id" :node-id)
    ("Variant" nil "id" :node-id)
    ("Variant" nil "is_placeholder" :false)
    ("VariantData" "Struct" "recovered" :no)
    ("VariantData" "Tuple" "a1" :node-id)
    ("VariantData" "Unit" "a0" :node-id)
    ("FieldDef" nil "id" :node-id)
    ("FieldDef" nil "default" :none)
    ("FieldDef" nil "is_placeholder" :false)
    ("Item<AssocItemKind>" nil "id" :node-id)
    ("Arm" nil "id" :node-id)
    ("Arm" nil "is_placeholder" :false)
    ("ExprField" nil "id" :node-id)
    ("ExprField" nil "is_placeholder" :false)
    ("AssocItemConstraint" nil "id" :node-id)))
