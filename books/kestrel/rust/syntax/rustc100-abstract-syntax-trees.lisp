; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc 1.100.0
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

(defxdoc+ rustc100-abstract-syntax-trees
  :parents (syntax-for-tools)
  :short "The abstract syntax trees of the parser of rustc 1.100.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser builds a tree whose types are not those of
     the grammar of the Rust Reference,
     which our @(see abstract-syntax-trees) follow.
     We define fixtypes that mirror the types of rustc's tree,
     the crate @('rustc_ast') of rustc 1.100.0,
     so that a tree of ours can be mapped to rustc's shape in ACL2
     and compared with the tree that rustc itself makes of the same text.")
   (xdoc::h3 "Names")
   (xdoc::p
    "Each struct of @('rustc_ast') is a product,
     and each enum a tagged sum.
     Its name is @('rustc100-') and rustc's name,
     written in lower case with hyphens,
     as the abstract syntax writes the names of the Reference's rules:
     the struct @('Expr') is @(tsee rustc100-expr),
     and the enum @('ExprKind') is @(tsee rustc100-expr-kind),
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
     in @(tsee *rustc100-fixtype-names*) and @(tsee *rustc100-variant-names*),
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
     "A box (@('Box<T>'), @('Arc<T>')) is its content.")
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
     "A @('Span') is a @(tsee rustc100-span):
      the offsets of its two ends in the source text, in bytes,
      as rustc counts them.
      Our own spans are not used here:
      turning one into the other is part of the comparison.")
    (xdoc::li
     "A @('Symbol'), an interned string, is the list of its code points.
      A @('ByteSymbol'), an interned byte string,
      is the list of its bytes.
      An @('Ident') is a @(tsee rustc100-ident), a symbol and a span.")
    (xdoc::li
     "A number is a natural number;
      so are a @('char'), by its code point,
      and the @('AttrId') of an attribute, which numbers the attributes
      of the file in the order in which the parser makes them.")
    (xdoc::li
     "An instance of a generic struct is a product of its own:
      @('Item<AssocItemKind>'), which rustc also calls @('AssocItem'),
      is @(tsee rustc100-assoc-item)."))
   (xdoc::h3 "What is left out")
   (xdoc::p
    "The mirror is of the trees that rustc's parser makes
     of the syntax that we accept, not of all of @('rustc_ast').
     It leaves out the following;
     the topic of each fixtype says what it leaves out, if anything,
     and two constants list everything:
     @(tsee *rustc100-omitted-variants*) and @(tsee *rustc100-dropped-fields*).")
   (xdoc::ul
    (xdoc::li
     "The variants for the syntax of unstable features, which we reject;
      those that the parser makes only while recovering from an error;
      those that only macro expansion makes;
      and nine kinds of tokens that are never in a token stream.")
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

(fty::deftagsum rustc100-span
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
  :pred rustc100-spanp)

(fty::defprod rustc100-ident
  :short "The type @('Ident') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier is its name, as code points, and its span.
     rustc's tree does not record whether an identifier was written raw."))
  ((name nat-list)
   (span rustc100-span))
  :pred rustc100-identp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-safety
  :short "The enum @('Safety') of rustc."
  (:unsafe ((a0 rustc100-span)))
  (:safe ((a0 rustc100-span)))
  (:default ())
  :pred rustc100-safetyp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-lifetime
  :short "The struct @('Lifetime') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's field @('id') (a node id)."))
  ((ident rustc100-ident))
  :pred rustc100-lifetimep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-bin-op-kind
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
  :pred rustc100-bin-op-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-bin-op
  :short "The struct @('Spanned<BinOpKind>') of rustc, which rustc also calls
          @('BinOp')."
  ((node rustc100-bin-op-kind)
   (span rustc100-span))
  :pred rustc100-bin-opp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-un-op
  :short "The enum @('UnOp') of rustc."
  (:deref ())
  (:not ())
  (:neg ())
  :pred rustc100-un-opp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-lit-kind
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
  :pred rustc100-lit-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-symbol-option
  :short "Optional symbols."
  (:none ())
  (:some ((value nat-list)))
  :pred rustc100-symbol-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-lit
  :short "The struct @('Lit') of rustc."
  ((kind rustc100-lit-kind)
   (symbol nat-list)
   (suffix rustc100-symbol-option))
  :pred rustc100-litp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-pinnedness
  :short "The enum @('Pinnedness') of rustc."
  (:not ())
  (:pinned ())
  :pred rustc100-pinnednessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-mutability
  :short "The enum @('Mutability') of rustc."
  (:not ())
  (:mut ())
  :pred rustc100-mutabilityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-by-ref
  :short "The enum @('ByRef') of rustc."
  (:yes ((a0 rustc100-pinnedness)
         (a1 rustc100-mutability)))
  (:no ())
  :pred rustc100-by-refp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-binding-mode
  :short "The struct @('BindingMode') of rustc."
  ((a0 rustc100-by-ref)
   (a1 rustc100-mutability))
  :pred rustc100-binding-modep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-pat-fields-rest
  :short "The enum @('PatFieldsRest') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Recovered') (made only while recovering from an
    error)."))
  (:rest ((a0 rustc100-span)))
  (:none ())
  :pred rustc100-pat-fields-restp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-range-syntax
  :short "The enum @('RangeSyntax') of rustc."
  (:dot-dot-dot ())
  (:dot-dot-eq ())
  :pred rustc100-range-syntaxp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-range-end
  :short "The enum @('RangeEnd') of rustc."
  (:included ((a0 rustc100-range-syntax)))
  (:excluded ())
  :pred rustc100-range-endp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-spanned-range-end
  :short "The struct @('Spanned<RangeEnd>') of rustc."
  ((node rustc100-range-end)
   (span rustc100-span))
  :pred rustc100-spanned-range-endp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-delim-span
  :short "The struct @('DelimSpan') of rustc."
  ((open rustc100-span)
   (close rustc100-span))
  :pred rustc100-delim-spanp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-delimiter
  :short "The enum @('Delimiter') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Invisible') (made only by macro expansion)."))
  (:parenthesis ())
  (:brace ())
  (:bracket ())
  :pred rustc100-delimiterp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-ident-kind
  :short "The enum @('IdentKind') of rustc."
  (:normal ())
  (:raw ())
  :pred rustc100-ident-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-comment-kind
  :short "The enum @('CommentKind') of rustc."
  (:line ())
  (:block ())
  :pred rustc100-comment-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-attr-style
  :short "The enum @('AttrStyle') of rustc."
  (:outer ())
  (:inner ())
  :pred rustc100-attr-stylep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-token-kind
  :short "The enum @('TokenKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('OpenParen'), @('CloseParen'), @('OpenBrace'),
    @('CloseBrace'), @('OpenBracket'), @('CloseBracket'),
    @('OpenInvisible'), @('CloseInvisible'), @('Eof') (not in a token
    stream); @('NtIdent'), @('NtLifetime') (made only by macro
    expansion)."))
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
  (:literal ((a0 rustc100-lit)))
  (:ident ((a0 nat-list)
           (a1 rustc100-ident-kind)))
  (:lifetime ((a0 nat-list)
              (a1 rustc100-ident-kind)))
  (:doc-comment ((a0 rustc100-comment-kind)
                 (a1 rustc100-attr-style)
                 (a2 nat-list)))
  :pred rustc100-token-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-token
  :short "The struct @('Token') of rustc."
  ((kind rustc100-token-kind)
   (span rustc100-span))
  :pred rustc100-tokenp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-spacing
  :short "The enum @('Spacing') of rustc."
  (:alone ())
  (:joint ())
  (:joint-hidden ())
  :pred rustc100-spacingp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-delim-spacing
  :short "The struct @('DelimSpacing') of rustc."
  ((open rustc100-spacing)
   (close rustc100-spacing))
  :pred rustc100-delim-spacingp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftypes rustc100-token-trees
  (fty::defprod rustc100-token-stream
    :short "The struct @('TokenStream') of rustc."
    ((a0 rustc100-token-tree-list))
    :pred rustc100-token-streamp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-token-tree
    :short "The enum @('TokenTree') of rustc."
    (:token ((a0 rustc100-token)
             (a1 rustc100-spacing)))
    (:delimited ((a0 rustc100-delim-span)
                 (a1 rustc100-delim-spacing)
                 (a2 rustc100-delimiter)
                 (a3 rustc100-token-stream)))
    :pred rustc100-token-treep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-token-tree-list
    :short "Lists of values of @(tsee rustc100-token-tree)."
    :elt-type rustc100-token-tree
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-token-tree-listp
    :measure (two-nats-measure (acl2-count x) 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-delim-args
  :short "The struct @('DelimArgs') of rustc."
  ((dspan rustc100-delim-span)
   (delim rustc100-delimiter)
   (tokens rustc100-token-stream))
  :pred rustc100-delim-argsp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-span-option
  :short "Optional spans."
  (:none ())
  (:some ((value rustc100-span)))
  :pred rustc100-span-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-ident-option
  :short "Optional identifiers."
  (:none ())
  (:some ((value rustc100-ident)))
  :pred rustc100-ident-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-defaultness
  :short "The enum @('Defaultness') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Default'), @('Final') (syntax of unstable
    features)."))
  (:implicit ())
  :pred rustc100-defaultnessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-bound-constness
  :short "The enum @('BoundConstness') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Always'), @('Maybe') (syntax of unstable
    features)."))
  (:never ())
  :pred rustc100-bound-constnessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-bound-asyncness
  :short "The enum @('BoundAsyncness') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Async') (syntax of unstable features)."))
  (:normal ())
  :pred rustc100-bound-asyncnessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-bound-polarity
  :short "The enum @('BoundPolarity') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Negative') (syntax of unstable features)."))
  (:positive ())
  (:maybe ((a0 rustc100-span)))
  :pred rustc100-bound-polarityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-trait-bound-modifiers
  :short "The struct @('TraitBoundModifiers') of rustc."
  ((constness rustc100-bound-constness)
   (asyncness rustc100-bound-asyncness)
   (polarity rustc100-bound-polarity))
  :pred rustc100-trait-bound-modifiersp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-parens
  :short "The enum @('Parens') of rustc."
  (:yes ())
  (:no ())
  :pred rustc100-parensp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-const
  :short "The enum @('Const') of rustc."
  (:yes ((a0 rustc100-span)))
  (:no ())
  :pred rustc100-constp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-coroutine-kind
  :short "The enum @('CoroutineKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Gen'), @('AsyncGen') (syntax of unstable
    features)."))
  (:async ())
  :pred rustc100-coroutine-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-coroutine-marker
  :short "The struct @('CoroutineMarker') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's fields @('closure_id') (a node id),
    @('return_impl_trait_id') (a node id)."))
  ((kind rustc100-coroutine-kind)
   (span rustc100-span))
  :pred rustc100-coroutine-markerp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-coroutine-marker-option
  :short "Optional values of @(tsee rustc100-coroutine-marker)."
  (:none ())
  (:some ((value rustc100-coroutine-marker)))
  :pred rustc100-coroutine-marker-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-str-style
  :short "The enum @('StrStyle') of rustc."
  (:cooked ())
  (:raw ((a0 nat)))
  :pred rustc100-str-stylep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-str-lit
  :short "The struct @('StrLit') of rustc."
  ((symbol nat-list)
   (suffix rustc100-symbol-option)
   (symbol-unescaped nat-list)
   (style rustc100-str-style)
   (span rustc100-span))
  :pred rustc100-str-litp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-extern
  :short "The enum @('Extern') of rustc."
  (:none ())
  (:implicit ((a0 rustc100-span)))
  (:explicit ((a0 rustc100-str-lit)
              (a1 rustc100-span)))
  :pred rustc100-externp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-fn-header
  :short "The struct @('FnHeader') of rustc."
  ((constness rustc100-const)
   (coroutine-marker rustc100-coroutine-marker-option)
   (safety rustc100-safety)
   (ext rustc100-extern))
  :pred rustc100-fn-headerp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-inline
  :short "The enum @('Inline') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without the field @('had_parse_error') of @('No') (always
    @('Ok(())'))."))
  (:yes ())
  (:no ())
  :pred rustc100-inlinep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-mod-spans
  :short "The struct @('ModSpans') of rustc."
  ((inner-span rustc100-span)
   (inject-use-span rustc100-span))
  :pred rustc100-mod-spansp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-str-lit-option
  :short "Optional values of @(tsee rustc100-str-lit)."
  (:none ())
  (:some ((value rustc100-str-lit)))
  :pred rustc100-str-lit-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-restriction-kind
  :short "The enum @('RestrictionKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Restricted') (syntax of unstable features)."))
  (:unrestricted ())
  :pred rustc100-restriction-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-impl-restriction
  :short "The struct @('ImplRestriction') of rustc."
  ((kind rustc100-restriction-kind)
   (span rustc100-span))
  :pred rustc100-impl-restrictionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-is-auto
  :short "The enum @('IsAuto') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Yes') (syntax of unstable features)."))
  (:no ())
  :pred rustc100-is-autop)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-impl-polarity
  :short "The enum @('ImplPolarity') of rustc."
  (:positive ())
  (:negative ((a0 rustc100-span)))
  :pred rustc100-impl-polarityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-macro-def
  :short "The struct @('MacroDef') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's field @('eii_declaration') (always @('None'))."))
  ((body rustc100-delim-args)
   (macro-rules bool))
  :pred rustc100-macro-defp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-mac-stmt-style
  :short "The enum @('MacStmtStyle') of rustc."
  (:semicolon ())
  (:braces ())
  (:no-braces ())
  :pred rustc100-mac-stmt-stylep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-unsafe-source
  :short "The enum @('UnsafeSource') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('CompilerGenerated') (made only by macro
    expansion)."))
  (:user-provided ())
  :pred rustc100-unsafe-sourcep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-block-check-mode
  :short "The enum @('BlockCheckMode') of rustc."
  (:default ())
  (:unsafe ((a0 rustc100-unsafe-source)))
  :pred rustc100-block-check-modep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-label
  :short "The struct @('Label') of rustc."
  ((ident rustc100-ident))
  :pred rustc100-labelp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-label-option
  :short "Optional values of @(tsee rustc100-label)."
  (:none ())
  (:some ((value rustc100-label)))
  :pred rustc100-label-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-for-loop-kind
  :short "The enum @('ForLoopKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('ForAwait') (syntax of unstable features)."))
  (:for ())
  :pred rustc100-for-loop-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-match-kind
  :short "The enum @('MatchKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Postfix') (syntax of unstable features)."))
  (:prefix ())
  :pred rustc100-match-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-closure-binder
  :short "The enum @('ClosureBinder') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('For') (syntax of unstable features)."))
  (:not-present ())
  :pred rustc100-closure-binderp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-capture-by
  :short "The enum @('CaptureBy') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Use') (syntax of unstable features)."))
  (:value ((move-kw rustc100-span)))
  (:ref ())
  :pred rustc100-capture-byp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-movability
  :short "The enum @('Movability') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Static') (syntax of unstable features)."))
  (:movable ())
  :pred rustc100-movabilityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-assign-op-kind
  :short "The enum @('AssignOpKind') of rustc."
  (:add-assign ())
  (:sub-assign ())
  (:mul-assign ())
  (:div-assign ())
  (:rem-assign ())
  (:bit-xor-assign ())
  (:bit-and-assign ())
  (:bit-or-assign ())
  (:shl-assign ())
  (:shr-assign ())
  :pred rustc100-assign-op-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-assign-op
  :short "The struct @('Spanned<AssignOpKind>') of rustc, which rustc also
          calls @('AssignOp')."
  ((node rustc100-assign-op-kind)
   (span rustc100-span))
  :pred rustc100-assign-opp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-range-limits
  :short "The enum @('RangeLimits') of rustc."
  (:half-open ())
  (:closed ())
  :pred rustc100-range-limitsp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-borrow-kind
  :short "The enum @('BorrowKind') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's @('Pin') (syntax of unstable features)."))
  (:ref ())
  (:raw ())
  :pred rustc100-borrow-kindp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-lifetime-option
  :short "Optional values of @(tsee rustc100-lifetime)."
  (:none ())
  (:some ((value rustc100-lifetime)))
  :pred rustc100-lifetime-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum rustc100-trait-object-syntax
  :short "The enum @('TraitObjectSyntax') of rustc."
  (:dyn ())
  (:none ())
  :pred rustc100-trait-object-syntaxp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftypes rustc100-syntax-trees
  (fty::defprod rustc100-attribute
    :short "The struct @('Attribute') of rustc."
    ((kind rustc100-attr-kind)
     (id nat)
     (style rustc100-attr-style)
     (span rustc100-span))
    :pred rustc100-attributep
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-attr-kind
    :short "The enum @('AttrKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('Synthetic') (made only by macro
      expansion)."))
    (:normal ((a0 rustc100-normal-attr)))
    (:doc-comment ((a0 rustc100-comment-kind)
                   (a1 nat-list)))
    :pred rustc100-attr-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-normal-attr
    :short "The struct @('NormalAttr') of rustc."
    ((item rustc100-attr-item)
     (tokens rustc100-lazy-attr-token-stream-option))
    :pred rustc100-normal-attrp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-attr-item
    :short "The struct @('AttrItem') of rustc."
    ((unsafety rustc100-safety)
     (path rustc100-path)
     (args rustc100-attr-args)
     (span rustc100-span))
    :pred rustc100-attr-itemp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc100-path
    :short "The struct @('Path') of rustc."
    ((span rustc100-span)
     (segments rustc100-path-segment-list))
    :pred rustc100-pathp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-path-segment
    :short "The struct @('PathSegment') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((ident rustc100-ident)
     (args rustc100-generic-args-option))
    :pred rustc100-path-segmentp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-generic-args
    :short "The enum @('GenericArgs') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('ParenthesizedElided') (syntax of unstable
      features)."))
    (:angle-bracketed ((a0 rustc100-angle-bracketed-args)))
    (:parenthesized ((a0 rustc100-parenthesized-args)))
    :base-case-override :angle-bracketed
    :pred rustc100-generic-argsp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc100-angle-bracketed-args
    :short "The struct @('AngleBracketedArgs') of rustc."
    ((span rustc100-span)
     (args rustc100-angle-bracketed-arg-list))
    :pred rustc100-angle-bracketed-argsp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-angle-bracketed-arg
    :short "The enum @('AngleBracketedArg') of rustc."
    (:arg ((a0 rustc100-generic-arg)))
    (:constraint ((a0 rustc100-assoc-item-constraint)))
    :base-case-override :arg
    :pred rustc100-angle-bracketed-argp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-generic-arg
    :short "The enum @('GenericArg') of rustc."
    (:lifetime ((a0 rustc100-lifetime)))
    (:type ((a0 rustc100-ty)))
    (:const ((a0 rustc100-anon-const)))
    :pred rustc100-generic-argp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-ty
    :short "The struct @('Ty') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc100-ty-kind)
     (span rustc100-span))
    :pred rustc100-typ
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-ty-kind
    :short "The enum @('TyKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the argument 0 of @('ImplTrait') (a node id). Without
      rustc's @('PinnedRef'), @('UnsafeBinder'), @('Pat'), @('View'),
      @('GcaMacro') (syntax of unstable features); @('FieldOf') (made
      only by macro expansion); @('Err') (made only while recovering
      from an error)."))
    (:slice ((a0 rustc100-ty)))
    (:array ((a0 rustc100-ty)
             (a1 rustc100-anon-const)))
    (:ptr ((a0 rustc100-mut-ty)))
    (:ref ((a0 rustc100-lifetime-option)
           (a1 rustc100-mut-ty)))
    (:fn-ptr ((a0 rustc100-fn-ptr-ty)))
    (:never ())
    (:tup ((a0 rustc100-ty-list)))
    (:path ((a0 rustc100-q-self-option)
            (a1 rustc100-path)))
    (:trait-object ((a0 rustc100-generic-bound-list)
                    (a1 rustc100-trait-object-syntax)))
    (:impl-trait ((a1 rustc100-generic-bound-list)))
    (:paren ((a0 rustc100-ty)))
    (:infer ())
    (:implicit-self ())
    (:mac-call ((a0 rustc100-mac-call)))
    (:c-var-args ())
    (:dummy ())
    :pred rustc100-ty-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-anon-const
    :short "The struct @('AnonConst') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((value rustc100-expr))
    :pred rustc100-anon-constp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-expr
    :short "The struct @('Expr') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc100-expr-kind)
     (span rustc100-span)
     (attrs rustc100-attribute-list)
     (tokens rustc100-lazy-attr-token-stream-option))
    :pred rustc100-exprp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-expr-kind
    :short "The enum @('ExprKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the argument 3 of @('Let') (always @('Recovered::No')).
      Without rustc's @('Move'), @('Use'), @('TryBlock'), @('Yield'),
      @('Yeet'), @('Become'), @('UnsafeBinderCast'), @('GcaMacro')
      (syntax of unstable features); @('Type'), @('InlineAsm'),
      @('OffsetOf'), @('IncludedBytes'), @('FormatArgs') (made only by
      macro expansion); @('Err'), @('Dummy') (made only while
      recovering from an error)."))
    (:array ((a0 rustc100-expr-list)))
    (:const-block ((a0 rustc100-anon-const)))
    (:call ((a0 rustc100-expr)
            (a1 rustc100-expr-list)))
    (:method-call ((a0 rustc100-method-call)))
    (:tup ((a0 rustc100-expr-list)))
    (:binary ((a0 rustc100-bin-op)
              (a1 rustc100-expr)
              (a2 rustc100-expr)))
    (:unary ((a0 rustc100-un-op)
             (a1 rustc100-expr)))
    (:lit ((a0 rustc100-lit)))
    (:cast ((a0 rustc100-expr)
            (a1 rustc100-ty)))
    (:let ((a0 rustc100-pat)
           (a1 rustc100-expr)
           (a2 rustc100-span)))
    (:if ((a0 rustc100-expr)
          (a1 rustc100-block)
          (a2 rustc100-expr-option)))
    (:while ((a0 rustc100-expr)
             (a1 rustc100-block)
             (a2 rustc100-label-option)))
    (:for-loop ((a0 rustc100-for-loop)))
    (:loop ((a0 rustc100-block)
            (a1 rustc100-label-option)
            (a2 rustc100-span)))
    (:match ((a0 rustc100-expr)
             (a1 rustc100-arm-list)
             (a2 rustc100-match-kind)))
    (:closure ((a0 rustc100-closure)))
    (:block ((a0 rustc100-block)
             (a1 rustc100-label-option)))
    (:gen ((a0 rustc100-capture-by)
           (a1 rustc100-block)
           (a2 rustc100-coroutine-kind)
           (a3 rustc100-span)))
    (:await ((a0 rustc100-expr)
             (a1 rustc100-span)))
    (:assign ((a0 rustc100-expr)
              (a1 rustc100-expr)
              (a2 rustc100-span)))
    (:assign-op ((a0 rustc100-assign-op)
                 (a1 rustc100-expr)
                 (a2 rustc100-expr)))
    (:field ((a0 rustc100-expr)
             (a1 rustc100-ident)))
    (:index ((a0 rustc100-expr)
             (a1 rustc100-expr)
             (a2 rustc100-span)))
    (:range ((a0 rustc100-expr-option)
             (a1 rustc100-expr-option)
             (a2 rustc100-range-limits)))
    (:underscore ())
    (:path ((a0 rustc100-q-self-option)
            (a1 rustc100-path)))
    (:addr-of ((a0 rustc100-borrow-kind)
               (a1 rustc100-mutability)
               (a2 rustc100-expr)))
    (:break ((a0 rustc100-label-option)
             (a1 rustc100-expr-option)))
    (:continue ((a0 rustc100-label-option)))
    (:ret ((a0 rustc100-expr-option)))
    (:mac-call ((a0 rustc100-mac-call)))
    (:struct ((a0 rustc100-struct-expr)))
    (:repeat ((a0 rustc100-expr)
              (a1 rustc100-anon-const)))
    (:paren ((a0 rustc100-expr)))
    (:try ((a0 rustc100-expr)))
    :pred rustc100-expr-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-method-call
    :short "The struct @('MethodCall') of rustc."
    ((seg rustc100-path-segment)
     (receiver rustc100-expr)
     (args rustc100-expr-list)
     (span rustc100-span))
    :pred rustc100-method-callp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-pat
    :short "The struct @('Pat') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc100-pat-kind)
     (span rustc100-span))
    :pred rustc100-patp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-pat-kind
    :short "The enum @('PatKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('Deref'), @('Never'), @('Guard') (syntax of
      unstable features); @('Err') (made only while recovering from an
      error)."))
    (:missing ())
    (:wild ())
    (:ident ((a0 rustc100-binding-mode)
             (a1 rustc100-ident)
             (a2 rustc100-pat-option)))
    (:struct ((a0 rustc100-q-self-option)
              (a1 rustc100-path)
              (a2 rustc100-pat-field-list)
              (a3 rustc100-pat-fields-rest)))
    (:tuple-struct ((a0 rustc100-q-self-option)
                    (a1 rustc100-path)
                    (a2 rustc100-pat-list)))
    (:or ((a0 rustc100-pat-list)))
    (:path ((a0 rustc100-q-self-option)
            (a1 rustc100-path)))
    (:tuple ((a0 rustc100-pat-list)))
    (:ref ((a0 rustc100-pat)
           (a1 rustc100-pinnedness)
           (a2 rustc100-mutability)))
    (:expr ((a0 rustc100-expr)))
    (:range ((a0 rustc100-expr-option)
             (a1 rustc100-expr-option)
             (a2 rustc100-spanned-range-end)))
    (:slice ((a0 rustc100-pat-list)))
    (:rest ())
    (:paren ((a0 rustc100-pat)))
    (:mac-call ((a0 rustc100-mac-call)))
    :pred rustc100-pat-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-q-self
    :short "The struct @('QSelf') of rustc."
    ((ty rustc100-ty)
     (path-span rustc100-span)
     (position nat))
    :pred rustc100-q-selfp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-pat-field
    :short "The struct @('PatField') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((ident rustc100-ident)
     (pat rustc100-pat)
     (is-shorthand bool)
     (attrs rustc100-attribute-list)
     (span rustc100-span))
    :pred rustc100-pat-fieldp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-mac-call
    :short "The struct @('MacCall') of rustc."
    ((path rustc100-path)
     (args rustc100-delim-args))
    :pred rustc100-mac-callp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc100-block
    :short "The struct @('Block') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((stmts rustc100-stmt-list)
     (rules rustc100-block-check-mode)
     (span rustc100-span))
    :pred rustc100-blockp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-stmt
    :short "The struct @('Stmt') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((kind rustc100-stmt-kind)
     (span rustc100-span))
    :pred rustc100-stmtp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-stmt-kind
    :short "The enum @('StmtKind') of rustc."
    (:let ((a0 rustc100-local)))
    (:item ((a0 rustc100-item)))
    (:expr ((a0 rustc100-expr)))
    (:semi ((a0 rustc100-expr)))
    (:empty ())
    (:mac-call ((a0 rustc100-mac-call-stmt)))
    :pred rustc100-stmt-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-local
    :short "The struct @('Local') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('super_') (always
      @('None'))."))
    ((pat rustc100-pat)
     (ty rustc100-ty-option)
     (kind rustc100-local-kind)
     (span rustc100-span)
     (colon-sp rustc100-span-option)
     (attrs rustc100-attribute-list)
     (tokens rustc100-lazy-attr-token-stream-option))
    :pred rustc100-localp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc100-local-kind
    :short "The enum @('LocalKind') of rustc."
    (:decl ())
    (:init ((a0 rustc100-expr)))
    (:init-else ((a0 rustc100-expr)
                 (a1 rustc100-block)))
    :pred rustc100-local-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-lazy-attr-token-stream
    :short "The struct @('LazyAttrTokenStream') of rustc."
    ((a0 rustc100-attr-token-stream))
    :pred rustc100-lazy-attr-token-streamp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc100-attr-token-stream
    :short "The struct @('AttrTokenStream') of rustc."
    ((a0 rustc100-attr-token-tree-list))
    :pred rustc100-attr-token-streamp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-attr-token-tree
    :short "The enum @('AttrTokenTree') of rustc."
    (:token ((a0 rustc100-token)
             (a1 rustc100-spacing)))
    (:delimited ((a0 rustc100-delim-span)
                 (a1 rustc100-delim-spacing)
                 (a2 rustc100-delimiter)
                 (a3 rustc100-attr-token-stream)))
    (:attrs-target ((a0 rustc100-attrs-target)))
    :pred rustc100-attr-token-treep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-attrs-target
    :short "The struct @('AttrsTarget') of rustc."
    ((attrs rustc100-attribute-list)
     (tokens rustc100-lazy-attr-token-stream))
    :pred rustc100-attrs-targetp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc100-item-kind
    :short "The enum @('ItemKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('ConstBlock'), @('TraitAlias'),
      @('Delegation'), @('DelegationMac'), @('TestBinderConstraints')
      (syntax of unstable features); @('GlobalAsm') (made only by
      macro expansion)."))
    (:extern-crate ((a0 rustc100-symbol-option)
                    (a1 rustc100-ident)))
    (:use ((a0 rustc100-use-tree)))
    (:static ((a0 rustc100-static-item)))
    (:const ((a0 rustc100-const-item)))
    (:fn ((a0 rustc100-fn)))
    (:mod ((a0 rustc100-safety)
           (a1 rustc100-ident)
           (a2 rustc100-mod-kind)))
    (:foreign-mod ((a0 rustc100-foreign-mod)))
    (:ty-alias ((a0 rustc100-ty-alias)))
    (:enum ((a0 rustc100-ident)
            (a1 rustc100-generics)
            (a2 rustc100-enum-def)))
    (:struct ((a0 rustc100-ident)
              (a1 rustc100-generics)
              (a2 rustc100-variant-data)))
    (:union ((a0 rustc100-ident)
             (a1 rustc100-generics)
             (a2 rustc100-variant-data)))
    (:trait ((a0 rustc100-trait)))
    (:impl ((a0 rustc100-impl)))
    (:mac-call ((a0 rustc100-mac-call)))
    (:macro-def ((a0 rustc100-ident)
                 (a1 rustc100-macro-def)))
    :pred rustc100-item-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-use-tree
    :short "The struct @('UseTree') of rustc."
    ((prefix rustc100-path)
     (kind rustc100-use-tree-kind))
    :pred rustc100-use-treep
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-use-tree-kind
    :short "The enum @('UseTreeKind') of rustc."
    (:simple ((a0 rustc100-ident-option)))
    (:nested ((items rustc100-use-tree-and-id-list)
              (span rustc100-span)))
    (:glob ((a0 rustc100-span)))
    :pred rustc100-use-tree-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-use-tree-and-id
    :short "The struct @('UseTreeAndId') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((inner rustc100-use-tree))
    :pred rustc100-use-tree-and-idp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-static-item
    :short "The struct @('StaticItem') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('define_opaque') (always @('None')),
      @('eii_impl') (always @('None'))."))
    ((ident rustc100-ident)
     (ty rustc100-ty)
     (safety rustc100-safety)
     (mutability rustc100-mutability)
     (expr rustc100-expr-option))
    :pred rustc100-static-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-const-item
    :short "The struct @('ConstItem') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('define_opaque') (always @('None'))."))
    ((defaultness rustc100-defaultness)
     (ident rustc100-ident)
     (generics rustc100-generics)
     (ty rustc100-ty)
     (body rustc100-expr-option))
    :pred rustc100-const-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-generics
    :short "The struct @('Generics') of rustc."
    ((params rustc100-generic-param-list)
     (where-clause rustc100-where-clause)
     (span rustc100-span))
    :pred rustc100-genericsp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc100-generic-param
    :short "The struct @('GenericParam') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((ident rustc100-ident)
     (attrs rustc100-attribute-list)
     (bounds rustc100-generic-bound-list)
     (kind rustc100-generic-param-kind)
     (colon-span rustc100-span-option))
    :pred rustc100-generic-paramp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-generic-bound
    :short "The enum @('GenericBound') of rustc."
    (:trait ((a0 rustc100-poly-trait-ref)))
    (:outlives ((a0 rustc100-lifetime)))
    (:use ((a0 rustc100-precise-capturing-arg-list)
           (a1 rustc100-span)))
    :pred rustc100-generic-boundp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-poly-trait-ref
    :short "The struct @('PolyTraitRef') of rustc."
    ((bound-generic-params rustc100-generic-param-list)
     (modifiers rustc100-trait-bound-modifiers)
     (trait-ref rustc100-trait-ref)
     (span rustc100-span)
     (parens rustc100-parens))
    :pred rustc100-poly-trait-refp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-trait-ref
    :short "The struct @('TraitRef') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('ref_id') (a node id)."))
    ((path rustc100-path))
    :pred rustc100-trait-refp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-precise-capturing-arg
    :short "The enum @('PreciseCapturingArg') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the argument 1 of @('Arg') (a node id)."))
    (:lifetime ((a0 rustc100-lifetime)))
    (:arg ((a0 rustc100-path)))
    :pred rustc100-precise-capturing-argp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-generic-param-kind
    :short "The enum @('GenericParamKind') of rustc."
    (:lifetime ())
    (:type ((default rustc100-ty-option)))
    (:const ((ty rustc100-ty)
             (span rustc100-span)
             (default rustc100-anon-const-option)))
    :pred rustc100-generic-param-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-where-clause
    :short "The struct @('WhereClause') of rustc."
    ((has-where-token bool)
     (predicates rustc100-where-predicate-list)
     (span rustc100-span))
    :pred rustc100-where-clausep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-where-predicate
    :short "The struct @('WherePredicate') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc100-attribute-list)
     (kind rustc100-where-predicate-kind)
     (span rustc100-span))
    :pred rustc100-where-predicatep
    :measure (two-nats-measure (acl2-count x) 5))

  (fty::deftagsum rustc100-where-predicate-kind
    :short "The enum @('WherePredicateKind') of rustc."
    (:bound-predicate ((a0 rustc100-where-bound-predicate)))
    (:region-predicate ((a0 rustc100-where-region-predicate)))
    :base-case-override :bound-predicate
    :pred rustc100-where-predicate-kindp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc100-where-bound-predicate
    :short "The struct @('WhereBoundPredicate') of rustc."
    ((bound-generic-params rustc100-generic-param-list)
     (bounded-ty rustc100-ty)
     (bounds rustc100-generic-bound-list))
    :pred rustc100-where-bound-predicatep
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-where-region-predicate
    :short "The struct @('WhereRegionPredicate') of rustc."
    ((lifetime rustc100-lifetime)
     (bounds rustc100-generic-bound-list))
    :pred rustc100-where-region-predicatep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-fn
    :short "The struct @('Fn') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('contract') (always @('None')),
      @('define_opaque') (always @('None')), @('eii_impl') (always
      @('None'))."))
    ((defaultness rustc100-defaultness)
     (ident rustc100-ident)
     (generics rustc100-generics)
     (sig rustc100-fn-sig)
     (body rustc100-block-option))
    :pred rustc100-fnp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc100-fn-sig
    :short "The struct @('FnSig') of rustc."
    ((header rustc100-fn-header)
     (decl rustc100-fn-decl)
     (span rustc100-span))
    :pred rustc100-fn-sigp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-fn-decl
    :short "The struct @('FnDecl') of rustc."
    ((inputs rustc100-param-list)
     (output rustc100-fn-ret-ty))
    :pred rustc100-fn-declp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc100-param
    :short "The struct @('Param') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc100-attribute-list)
     (ty rustc100-ty)
     (pat rustc100-pat)
     (span rustc100-span))
    :pred rustc100-paramp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc100-fn-ret-ty
    :short "The enum @('FnRetTy') of rustc."
    (:default ((a0 rustc100-span)))
    (:ty ((a0 rustc100-ty)))
    :pred rustc100-fn-ret-typ
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-mod-kind
    :short "The enum @('ModKind') of rustc."
    (:loaded ((a0 rustc100-item-list)
              (a1 rustc100-inline)
              (a2 rustc100-mod-spans)))
    (:unloaded ())
    :pred rustc100-mod-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-item
    :short "The struct @('Item<ItemKind>') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((attrs rustc100-attribute-list)
     (span rustc100-span)
     (vis rustc100-visibility)
     (kind rustc100-item-kind)
     (tokens rustc100-lazy-attr-token-stream-option))
    :pred rustc100-itemp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-visibility
    :short "The struct @('Visibility') of rustc."
    ((kind rustc100-visibility-kind)
     (span rustc100-span))
    :pred rustc100-visibilityp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-visibility-kind
    :short "The enum @('VisibilityKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the field @('id') of @('Restricted') (a node id)."))
    (:public ())
    (:restricted ((path rustc100-path)
                  (shorthand bool)))
    (:inherited ())
    :pred rustc100-visibility-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-foreign-mod
    :short "The struct @('ForeignMod') of rustc."
    ((extern-span rustc100-span)
     (safety rustc100-safety)
     (abi rustc100-str-lit-option)
     (items rustc100-foreign-item-list))
    :pred rustc100-foreign-modp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-foreign-item-kind
    :short "The enum @('ForeignItemKind') of rustc."
    (:static ((a0 rustc100-static-item)))
    (:fn ((a0 rustc100-fn)))
    (:ty-alias ((a0 rustc100-ty-alias)))
    (:mac-call ((a0 rustc100-mac-call)))
    :base-case-override :static
    :pred rustc100-foreign-item-kindp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc100-ty-alias
    :short "The struct @('TyAlias') of rustc."
    ((defaultness rustc100-defaultness)
     (ident rustc100-ident)
     (generics rustc100-generics)
     (after-where-clause rustc100-where-clause)
     (bounds rustc100-generic-bound-list)
     (ty rustc100-ty-option))
    :pred rustc100-ty-aliasp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-foreign-item
    :short "The struct @('Item<ForeignItemKind>') of rustc, which rustc also
            calls @('ForeignItem')."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((attrs rustc100-attribute-list)
     (span rustc100-span)
     (vis rustc100-visibility)
     (kind rustc100-foreign-item-kind)
     (tokens rustc100-lazy-attr-token-stream-option))
    :pred rustc100-foreign-itemp
    :measure (two-nats-measure (acl2-count x) 5))

  (fty::defprod rustc100-enum-def
    :short "The struct @('EnumDef') of rustc."
    ((variants rustc100-variant-list))
    :pred rustc100-enum-defp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-variant
    :short "The struct @('Variant') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc100-attribute-list)
     (span rustc100-span)
     (vis rustc100-visibility)
     (ident rustc100-ident)
     (data rustc100-variant-data)
     (disr-expr rustc100-anon-const-option))
    :pred rustc100-variantp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc100-variant-data
    :short "The enum @('VariantData') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without the field @('recovered') of @('Struct') (always
      @('Recovered::No')), the argument 1 of @('Tuple') (a node id),
      the argument 0 of @('Unit') (a node id)."))
    (:struct ((fields rustc100-field-def-list)))
    (:tuple ((a0 rustc100-field-def-list)))
    (:unit ())
    :pred rustc100-variant-datap
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-field-def
    :short "The struct @('FieldDef') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('extras') (always
      @('None')), @('is_placeholder') (always false)."))
    ((attrs rustc100-attribute-list)
     (span rustc100-span)
     (vis rustc100-visibility)
     (ident rustc100-ident-option)
     (ty rustc100-ty))
    :pred rustc100-field-defp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-trait
    :short "The struct @('Trait') of rustc."
    ((impl-restriction rustc100-impl-restriction)
     (constness rustc100-const)
     (safety rustc100-safety)
     (is-auto rustc100-is-auto)
     (ident rustc100-ident)
     (generics rustc100-generics)
     (bounds rustc100-generic-bound-list)
     (items rustc100-assoc-item-list))
    :pred rustc100-traitp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc100-assoc-item-kind
    :short "The enum @('AssocItemKind') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('Delegation'), @('DelegationMac') (syntax of
      unstable features)."))
    (:const ((a0 rustc100-const-item)))
    (:fn ((a0 rustc100-fn)))
    (:type ((a0 rustc100-ty-alias)))
    (:mac-call ((a0 rustc100-mac-call)))
    :base-case-override :const
    :pred rustc100-assoc-item-kindp
    :measure (two-nats-measure (acl2-count x) 4))

  (fty::defprod rustc100-assoc-item
    :short "The struct @('Item<AssocItemKind>') of rustc, which rustc also
            calls @('AssocItem')."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((attrs rustc100-attribute-list)
     (span rustc100-span)
     (vis rustc100-visibility)
     (kind rustc100-assoc-item-kind)
     (tokens rustc100-lazy-attr-token-stream-option))
    :pred rustc100-assoc-itemp
    :measure (two-nats-measure (acl2-count x) 5))

  (fty::defprod rustc100-impl
    :short "The struct @('Impl') of rustc."
    ((generics rustc100-generics)
     (constness rustc100-const)
     (of-trait rustc100-trait-impl-header-option)
     (self-ty rustc100-ty)
     (items rustc100-assoc-item-list))
    :pred rustc100-implp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-trait-impl-header
    :short "The struct @('TraitImplHeader') of rustc."
    ((defaultness rustc100-defaultness)
     (safety rustc100-safety)
     (polarity rustc100-impl-polarity)
     (trait-ref rustc100-trait-ref))
    :pred rustc100-trait-impl-headerp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-mac-call-stmt
    :short "The struct @('MacCallStmt') of rustc."
    ((mac rustc100-mac-call)
     (style rustc100-mac-stmt-style)
     (attrs rustc100-attribute-list)
     (tokens rustc100-lazy-attr-token-stream-option))
    :pred rustc100-mac-call-stmtp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-for-loop
    :short "The struct @('ForLoop') of rustc."
    ((pat rustc100-pat)
     (iter rustc100-expr)
     (body rustc100-block)
     (label rustc100-label-option)
     (kind rustc100-for-loop-kind))
    :pred rustc100-for-loopp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-arm
    :short "The struct @('Arm') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc100-attribute-list)
     (pat rustc100-pat)
     (guard rustc100-guard-option)
     (body rustc100-expr-option)
     (span rustc100-span))
    :pred rustc100-armp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-guard
    :short "The struct @('Guard') of rustc."
    ((cond rustc100-expr)
     (span-with-leading-if rustc100-span))
    :pred rustc100-guardp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-closure
    :short "The struct @('Closure') of rustc."
    ((binder rustc100-closure-binder)
     (capture-clause rustc100-capture-by)
     (constness rustc100-const)
     (coroutine-marker rustc100-coroutine-marker-option)
     (movability rustc100-movability)
     (fn-decl rustc100-fn-decl)
     (body rustc100-expr)
     (fn-decl-span rustc100-span)
     (fn-arg-span rustc100-span))
    :pred rustc100-closurep
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-struct-expr
    :short "The struct @('StructExpr') of rustc."
    ((qself rustc100-q-self-option)
     (path rustc100-path)
     (fields rustc100-expr-field-list)
     (rest rustc100-struct-rest))
    :pred rustc100-struct-exprp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::defprod rustc100-expr-field
    :short "The struct @('ExprField') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
      (always false)."))
    ((attrs rustc100-attribute-list)
     (span rustc100-span)
     (ident rustc100-ident)
     (expr rustc100-expr)
     (is-shorthand bool))
    :pred rustc100-expr-fieldp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::deftagsum rustc100-struct-rest
    :short "The enum @('StructRest') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's @('NoneWithError') (made only while recovering
      from an error)."))
    (:base ((a0 rustc100-expr)))
    (:rest ((a0 rustc100-span)))
    (:none ())
    :pred rustc100-struct-restp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::defprod rustc100-mut-ty
    :short "The struct @('MutTy') of rustc."
    ((ty rustc100-ty)
     (mutbl rustc100-mutability))
    :pred rustc100-mut-typ
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-fn-ptr-ty
    :short "The struct @('FnPtrTy') of rustc."
    ((safety rustc100-safety)
     (ext rustc100-extern)
     (generic-params rustc100-generic-param-list)
     (decl rustc100-fn-decl)
     (decl-span rustc100-span))
    :pred rustc100-fn-ptr-typ
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-assoc-item-constraint
    :short "The struct @('AssocItemConstraint') of rustc."
    :long
    (xdoc::topstring
     (xdoc::p "Without rustc's field @('id') (a node id)."))
    ((ident rustc100-ident)
     (gen-args rustc100-generic-args-option)
     (kind rustc100-assoc-item-constraint-kind)
     (span rustc100-span))
    :pred rustc100-assoc-item-constraintp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-assoc-item-constraint-kind
    :short "The enum @('AssocItemConstraintKind') of rustc."
    (:equality ((term rustc100-term)))
    (:bound ((bounds rustc100-generic-bound-list)))
    :base-case-override :bound
    :pred rustc100-assoc-item-constraint-kindp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-term
    :short "The enum @('Term') of rustc."
    (:ty ((a0 rustc100-ty)))
    (:const ((a0 rustc100-anon-const)))
    :base-case-override :ty
    :pred rustc100-termp
    :measure (two-nats-measure (acl2-count x) 3))

  (fty::defprod rustc100-parenthesized-args
    :short "The struct @('ParenthesizedArgs') of rustc."
    ((span rustc100-span)
     (inputs rustc100-param-list)
     (inputs-span rustc100-span)
     (output rustc100-fn-ret-ty))
    :pred rustc100-parenthesized-argsp
    :measure (two-nats-measure (acl2-count x) 2))

  (fty::deftagsum rustc100-attr-args
    :short "The enum @('AttrArgs') of rustc."
    (:empty ())
    (:delimited ((a0 rustc100-delim-args)))
    (:eq ((eq-span rustc100-span)
          (expr rustc100-expr)))
    :pred rustc100-attr-argsp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-attribute-list
    :short "Lists of values of @(tsee rustc100-attribute)."
    :elt-type rustc100-attribute
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-attribute-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-item-list
    :short "Lists of values of @(tsee rustc100-item)."
    :elt-type rustc100-item
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-lazy-attr-token-stream-option
    :short "Optional values of @(tsee rustc100-lazy-attr-token-stream)."
    (:none ())
    (:some ((value rustc100-lazy-attr-token-stream)))
    :pred rustc100-lazy-attr-token-stream-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-path-segment-list
    :short "Lists of values of @(tsee rustc100-path-segment)."
    :elt-type rustc100-path-segment
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-path-segment-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-generic-args-option
    :short "Optional values of @(tsee rustc100-generic-args)."
    (:none ())
    (:some ((value rustc100-generic-args)))
    :pred rustc100-generic-args-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-angle-bracketed-arg-list
    :short "Lists of values of @(tsee rustc100-angle-bracketed-arg)."
    :elt-type rustc100-angle-bracketed-arg
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-angle-bracketed-arg-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-ty-list
    :short "Lists of values of @(tsee rustc100-ty)."
    :elt-type rustc100-ty
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-ty-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-q-self-option
    :short "Optional values of @(tsee rustc100-q-self)."
    (:none ())
    (:some ((value rustc100-q-self)))
    :pred rustc100-q-self-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-generic-bound-list
    :short "Lists of values of @(tsee rustc100-generic-bound)."
    :elt-type rustc100-generic-bound
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-generic-bound-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-expr-list
    :short "Lists of values of @(tsee rustc100-expr)."
    :elt-type rustc100-expr
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-expr-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-expr-option
    :short "Optional values of @(tsee rustc100-expr)."
    (:none ())
    (:some ((value rustc100-expr)))
    :pred rustc100-expr-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-arm-list
    :short "Lists of values of @(tsee rustc100-arm)."
    :elt-type rustc100-arm
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-arm-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-pat-option
    :short "Optional values of @(tsee rustc100-pat)."
    (:none ())
    (:some ((value rustc100-pat)))
    :pred rustc100-pat-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-pat-field-list
    :short "Lists of values of @(tsee rustc100-pat-field)."
    :elt-type rustc100-pat-field
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-pat-field-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-pat-list
    :short "Lists of values of @(tsee rustc100-pat)."
    :elt-type rustc100-pat
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-pat-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-stmt-list
    :short "Lists of values of @(tsee rustc100-stmt)."
    :elt-type rustc100-stmt
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-stmt-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-ty-option
    :short "Optional values of @(tsee rustc100-ty)."
    (:none ())
    (:some ((value rustc100-ty)))
    :pred rustc100-ty-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-attr-token-tree-list
    :short "Lists of values of @(tsee rustc100-attr-token-tree)."
    :elt-type rustc100-attr-token-tree
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-attr-token-tree-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-use-tree-and-id-list
    :short "Lists of values of @(tsee rustc100-use-tree-and-id)."
    :elt-type rustc100-use-tree-and-id
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-use-tree-and-id-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-generic-param-list
    :short "Lists of values of @(tsee rustc100-generic-param)."
    :elt-type rustc100-generic-param
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-generic-param-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-precise-capturing-arg-list
    :short "Lists of values of @(tsee rustc100-precise-capturing-arg)."
    :elt-type rustc100-precise-capturing-arg
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-precise-capturing-arg-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-anon-const-option
    :short "Optional values of @(tsee rustc100-anon-const)."
    (:none ())
    (:some ((value rustc100-anon-const)))
    :pred rustc100-anon-const-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-where-predicate-list
    :short "Lists of values of @(tsee rustc100-where-predicate)."
    :elt-type rustc100-where-predicate
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-where-predicate-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-block-option
    :short "Optional values of @(tsee rustc100-block)."
    (:none ())
    (:some ((value rustc100-block)))
    :pred rustc100-block-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-param-list
    :short "Lists of values of @(tsee rustc100-param)."
    :elt-type rustc100-param
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-param-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-foreign-item-list
    :short "Lists of values of @(tsee rustc100-foreign-item)."
    :elt-type rustc100-foreign-item
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-foreign-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-variant-list
    :short "Lists of values of @(tsee rustc100-variant)."
    :elt-type rustc100-variant
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-variant-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-field-def-list
    :short "Lists of values of @(tsee rustc100-field-def)."
    :elt-type rustc100-field-def
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-field-def-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deflist rustc100-assoc-item-list
    :short "Lists of values of @(tsee rustc100-assoc-item)."
    :elt-type rustc100-assoc-item
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-assoc-item-listp
    :measure (two-nats-measure (acl2-count x) 0))

  (fty::deftagsum rustc100-trait-impl-header-option
    :short "Optional values of @(tsee rustc100-trait-impl-header)."
    (:none ())
    (:some ((value rustc100-trait-impl-header)))
    :pred rustc100-trait-impl-header-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deftagsum rustc100-guard-option
    :short "Optional values of @(tsee rustc100-guard)."
    (:none ())
    (:some ((value rustc100-guard)))
    :pred rustc100-guard-optionp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist rustc100-expr-field-list
    :short "Lists of values of @(tsee rustc100-expr-field)."
    :elt-type rustc100-expr-field
    :true-listp t
    :elementp-of-nil nil
    :pred rustc100-expr-field-listp
    :measure (two-nats-measure (acl2-count x) 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod rustc100-crate
  :short "The struct @('Crate') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p "Without rustc's fields @('id') (a node id), @('is_placeholder')
    (always false)."))
  ((attrs rustc100-attribute-list)
   (items rustc100-item-list)
   (spans rustc100-mod-spans))
  :pred rustc100-cratep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc100-fixtype-names*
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
  '((rustc100-crate . "Crate")
    (rustc100-attribute . "Attribute")
    (rustc100-attr-kind . "AttrKind")
    (rustc100-normal-attr . "NormalAttr")
    (rustc100-attr-item . "AttrItem")
    (rustc100-safety . "Safety")
    (rustc100-path . "Path")
    (rustc100-path-segment . "PathSegment")
    (rustc100-generic-args . "GenericArgs")
    (rustc100-angle-bracketed-args . "AngleBracketedArgs")
    (rustc100-angle-bracketed-arg . "AngleBracketedArg")
    (rustc100-generic-arg . "GenericArg")
    (rustc100-lifetime . "Lifetime")
    (rustc100-ty . "Ty")
    (rustc100-ty-kind . "TyKind")
    (rustc100-anon-const . "AnonConst")
    (rustc100-expr . "Expr")
    (rustc100-expr-kind . "ExprKind")
    (rustc100-method-call . "MethodCall")
    (rustc100-bin-op-kind . "BinOpKind")
    (rustc100-bin-op . "Spanned<BinOpKind>")
    (rustc100-un-op . "UnOp")
    (rustc100-lit . "Lit")
    (rustc100-lit-kind . "LitKind")
    (rustc100-pat . "Pat")
    (rustc100-pat-kind . "PatKind")
    (rustc100-binding-mode . "BindingMode")
    (rustc100-by-ref . "ByRef")
    (rustc100-pinnedness . "Pinnedness")
    (rustc100-mutability . "Mutability")
    (rustc100-q-self . "QSelf")
    (rustc100-pat-field . "PatField")
    (rustc100-pat-fields-rest . "PatFieldsRest")
    (rustc100-range-end . "RangeEnd")
    (rustc100-range-syntax . "RangeSyntax")
    (rustc100-spanned-range-end . "Spanned<RangeEnd>")
    (rustc100-mac-call . "MacCall")
    (rustc100-delim-args . "DelimArgs")
    (rustc100-delim-span . "DelimSpan")
    (rustc100-delimiter . "Delimiter")
    (rustc100-token-stream . "TokenStream")
    (rustc100-token-tree . "TokenTree")
    (rustc100-token . "Token")
    (rustc100-token-kind . "TokenKind")
    (rustc100-ident-kind . "IdentKind")
    (rustc100-comment-kind . "CommentKind")
    (rustc100-attr-style . "AttrStyle")
    (rustc100-spacing . "Spacing")
    (rustc100-delim-spacing . "DelimSpacing")
    (rustc100-block . "Block")
    (rustc100-stmt . "Stmt")
    (rustc100-stmt-kind . "StmtKind")
    (rustc100-local . "Local")
    (rustc100-local-kind . "LocalKind")
    (rustc100-lazy-attr-token-stream . "LazyAttrTokenStream")
    (rustc100-attr-token-stream . "AttrTokenStream")
    (rustc100-attr-token-tree . "AttrTokenTree")
    (rustc100-attrs-target . "AttrsTarget")
    (rustc100-item-kind . "ItemKind")
    (rustc100-use-tree . "UseTree")
    (rustc100-use-tree-kind . "UseTreeKind")
    (rustc100-use-tree-and-id . "UseTreeAndId")
    (rustc100-static-item . "StaticItem")
    (rustc100-const-item . "ConstItem")
    (rustc100-defaultness . "Defaultness")
    (rustc100-generics . "Generics")
    (rustc100-generic-param . "GenericParam")
    (rustc100-generic-bound . "GenericBound")
    (rustc100-poly-trait-ref . "PolyTraitRef")
    (rustc100-trait-bound-modifiers . "TraitBoundModifiers")
    (rustc100-bound-constness . "BoundConstness")
    (rustc100-bound-asyncness . "BoundAsyncness")
    (rustc100-bound-polarity . "BoundPolarity")
    (rustc100-trait-ref . "TraitRef")
    (rustc100-parens . "Parens")
    (rustc100-precise-capturing-arg . "PreciseCapturingArg")
    (rustc100-generic-param-kind . "GenericParamKind")
    (rustc100-where-clause . "WhereClause")
    (rustc100-where-predicate . "WherePredicate")
    (rustc100-where-predicate-kind . "WherePredicateKind")
    (rustc100-where-bound-predicate . "WhereBoundPredicate")
    (rustc100-where-region-predicate . "WhereRegionPredicate")
    (rustc100-fn . "Fn")
    (rustc100-fn-sig . "FnSig")
    (rustc100-fn-header . "FnHeader")
    (rustc100-const . "Const")
    (rustc100-coroutine-marker . "CoroutineMarker")
    (rustc100-coroutine-kind . "CoroutineKind")
    (rustc100-extern . "Extern")
    (rustc100-str-lit . "StrLit")
    (rustc100-str-style . "StrStyle")
    (rustc100-fn-decl . "FnDecl")
    (rustc100-param . "Param")
    (rustc100-fn-ret-ty . "FnRetTy")
    (rustc100-mod-kind . "ModKind")
    (rustc100-item . "Item<ItemKind>")
    (rustc100-visibility . "Visibility")
    (rustc100-visibility-kind . "VisibilityKind")
    (rustc100-inline . "Inline")
    (rustc100-mod-spans . "ModSpans")
    (rustc100-foreign-mod . "ForeignMod")
    (rustc100-foreign-item-kind . "ForeignItemKind")
    (rustc100-ty-alias . "TyAlias")
    (rustc100-foreign-item . "Item<ForeignItemKind>")
    (rustc100-enum-def . "EnumDef")
    (rustc100-variant . "Variant")
    (rustc100-variant-data . "VariantData")
    (rustc100-field-def . "FieldDef")
    (rustc100-trait . "Trait")
    (rustc100-impl-restriction . "ImplRestriction")
    (rustc100-restriction-kind . "RestrictionKind")
    (rustc100-is-auto . "IsAuto")
    (rustc100-assoc-item-kind . "AssocItemKind")
    (rustc100-assoc-item . "Item<AssocItemKind>")
    (rustc100-impl . "Impl")
    (rustc100-trait-impl-header . "TraitImplHeader")
    (rustc100-impl-polarity . "ImplPolarity")
    (rustc100-macro-def . "MacroDef")
    (rustc100-mac-call-stmt . "MacCallStmt")
    (rustc100-mac-stmt-style . "MacStmtStyle")
    (rustc100-block-check-mode . "BlockCheckMode")
    (rustc100-unsafe-source . "UnsafeSource")
    (rustc100-label . "Label")
    (rustc100-for-loop . "ForLoop")
    (rustc100-for-loop-kind . "ForLoopKind")
    (rustc100-arm . "Arm")
    (rustc100-guard . "Guard")
    (rustc100-match-kind . "MatchKind")
    (rustc100-closure . "Closure")
    (rustc100-closure-binder . "ClosureBinder")
    (rustc100-capture-by . "CaptureBy")
    (rustc100-movability . "Movability")
    (rustc100-assign-op-kind . "AssignOpKind")
    (rustc100-assign-op . "Spanned<AssignOpKind>")
    (rustc100-range-limits . "RangeLimits")
    (rustc100-borrow-kind . "BorrowKind")
    (rustc100-struct-expr . "StructExpr")
    (rustc100-expr-field . "ExprField")
    (rustc100-struct-rest . "StructRest")
    (rustc100-mut-ty . "MutTy")
    (rustc100-fn-ptr-ty . "FnPtrTy")
    (rustc100-trait-object-syntax . "TraitObjectSyntax")
    (rustc100-assoc-item-constraint . "AssocItemConstraint")
    (rustc100-assoc-item-constraint-kind . "AssocItemConstraintKind")
    (rustc100-term . "Term")
    (rustc100-parenthesized-args . "ParenthesizedArgs")
    (rustc100-attr-args . "AttrArgs")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc100-variant-names*
  :short "The kinds of the tagged sums of rustc's enums,
          each with the variant as rustc writes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each fixtype of an enum, in the order of rustc's definition.
     The kinds of the options, @(':none') and @(':some'), are not here."))
  '((rustc100-attr-kind
     (:normal . "Normal")
     (:doc-comment . "DocComment"))
    (rustc100-safety
     (:unsafe . "Unsafe")
     (:safe . "Safe")
     (:default . "Default"))
    (rustc100-generic-args
     (:angle-bracketed . "AngleBracketed")
     (:parenthesized . "Parenthesized"))
    (rustc100-angle-bracketed-arg
     (:arg . "Arg")
     (:constraint . "Constraint"))
    (rustc100-generic-arg
     (:lifetime . "Lifetime")
     (:type . "Type")
     (:const . "Const"))
    (rustc100-ty-kind
     (:slice . "Slice")
     (:array . "Array")
     (:ptr . "Ptr")
     (:ref . "Ref")
     (:fn-ptr . "FnPtr")
     (:never . "Never")
     (:tup . "Tup")
     (:path . "Path")
     (:trait-object . "TraitObject")
     (:impl-trait . "ImplTrait")
     (:paren . "Paren")
     (:infer . "Infer")
     (:implicit-self . "ImplicitSelf")
     (:mac-call . "MacCall")
     (:c-var-args . "CVarArgs")
     (:dummy . "Dummy"))
    (rustc100-expr-kind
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
    (rustc100-bin-op-kind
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
    (rustc100-un-op
     (:deref . "Deref")
     (:not . "Not")
     (:neg . "Neg"))
    (rustc100-lit-kind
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
    (rustc100-pat-kind
     (:missing . "Missing")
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
    (rustc100-by-ref
     (:yes . "Yes")
     (:no . "No"))
    (rustc100-pinnedness
     (:not . "Not")
     (:pinned . "Pinned"))
    (rustc100-mutability
     (:not . "Not")
     (:mut . "Mut"))
    (rustc100-pat-fields-rest
     (:rest . "Rest")
     (:none . "None"))
    (rustc100-range-end
     (:included . "Included")
     (:excluded . "Excluded"))
    (rustc100-range-syntax
     (:dot-dot-dot . "DotDotDot")
     (:dot-dot-eq . "DotDotEq"))
    (rustc100-delimiter
     (:parenthesis . "Parenthesis")
     (:brace . "Brace")
     (:bracket . "Bracket"))
    (rustc100-token-tree
     (:token . "Token")
     (:delimited . "Delimited"))
    (rustc100-token-kind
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
    (rustc100-ident-kind
     (:normal . "Normal")
     (:raw . "Raw"))
    (rustc100-comment-kind
     (:line . "Line")
     (:block . "Block"))
    (rustc100-attr-style
     (:outer . "Outer")
     (:inner . "Inner"))
    (rustc100-spacing
     (:alone . "Alone")
     (:joint . "Joint")
     (:joint-hidden . "JointHidden"))
    (rustc100-stmt-kind
     (:let . "Let")
     (:item . "Item")
     (:expr . "Expr")
     (:semi . "Semi")
     (:empty . "Empty")
     (:mac-call . "MacCall"))
    (rustc100-local-kind
     (:decl . "Decl")
     (:init . "Init")
     (:init-else . "InitElse"))
    (rustc100-attr-token-tree
     (:token . "Token")
     (:delimited . "Delimited")
     (:attrs-target . "AttrsTarget"))
    (rustc100-item-kind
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
    (rustc100-use-tree-kind
     (:simple . "Simple")
     (:nested . "Nested")
     (:glob . "Glob"))
    (rustc100-defaultness
     (:implicit . "Implicit"))
    (rustc100-generic-bound
     (:trait . "Trait")
     (:outlives . "Outlives")
     (:use . "Use"))
    (rustc100-bound-constness
     (:never . "Never"))
    (rustc100-bound-asyncness
     (:normal . "Normal"))
    (rustc100-bound-polarity
     (:positive . "Positive")
     (:maybe . "Maybe"))
    (rustc100-parens
     (:yes . "Yes")
     (:no . "No"))
    (rustc100-precise-capturing-arg
     (:lifetime . "Lifetime")
     (:arg . "Arg"))
    (rustc100-generic-param-kind
     (:lifetime . "Lifetime")
     (:type . "Type")
     (:const . "Const"))
    (rustc100-where-predicate-kind
     (:bound-predicate . "BoundPredicate")
     (:region-predicate . "RegionPredicate"))
    (rustc100-const
     (:yes . "Yes")
     (:no . "No"))
    (rustc100-coroutine-kind
     (:async . "Async"))
    (rustc100-extern
     (:none . "None")
     (:implicit . "Implicit")
     (:explicit . "Explicit"))
    (rustc100-str-style
     (:cooked . "Cooked")
     (:raw . "Raw"))
    (rustc100-fn-ret-ty
     (:default . "Default")
     (:ty . "Ty"))
    (rustc100-mod-kind
     (:loaded . "Loaded")
     (:unloaded . "Unloaded"))
    (rustc100-visibility-kind
     (:public . "Public")
     (:restricted . "Restricted")
     (:inherited . "Inherited"))
    (rustc100-inline
     (:yes . "Yes")
     (:no . "No"))
    (rustc100-foreign-item-kind
     (:static . "Static")
     (:fn . "Fn")
     (:ty-alias . "TyAlias")
     (:mac-call . "MacCall"))
    (rustc100-variant-data
     (:struct . "Struct")
     (:tuple . "Tuple")
     (:unit . "Unit"))
    (rustc100-restriction-kind
     (:unrestricted . "Unrestricted"))
    (rustc100-is-auto
     (:no . "No"))
    (rustc100-assoc-item-kind
     (:const . "Const")
     (:fn . "Fn")
     (:type . "Type")
     (:mac-call . "MacCall"))
    (rustc100-impl-polarity
     (:positive . "Positive")
     (:negative . "Negative"))
    (rustc100-mac-stmt-style
     (:semicolon . "Semicolon")
     (:braces . "Braces")
     (:no-braces . "NoBraces"))
    (rustc100-block-check-mode
     (:default . "Default")
     (:unsafe . "Unsafe"))
    (rustc100-unsafe-source
     (:user-provided . "UserProvided"))
    (rustc100-for-loop-kind
     (:for . "For"))
    (rustc100-match-kind
     (:prefix . "Prefix"))
    (rustc100-closure-binder
     (:not-present . "NotPresent"))
    (rustc100-capture-by
     (:value . "Value")
     (:ref . "Ref"))
    (rustc100-movability
     (:movable . "Movable"))
    (rustc100-assign-op-kind
     (:add-assign . "AddAssign")
     (:sub-assign . "SubAssign")
     (:mul-assign . "MulAssign")
     (:div-assign . "DivAssign")
     (:rem-assign . "RemAssign")
     (:bit-xor-assign . "BitXorAssign")
     (:bit-and-assign . "BitAndAssign")
     (:bit-or-assign . "BitOrAssign")
     (:shl-assign . "ShlAssign")
     (:shr-assign . "ShrAssign"))
    (rustc100-range-limits
     (:half-open . "HalfOpen")
     (:closed . "Closed"))
    (rustc100-borrow-kind
     (:ref . "Ref")
     (:raw . "Raw"))
    (rustc100-struct-rest
     (:base . "Base")
     (:rest . "Rest")
     (:none . "None"))
    (rustc100-trait-object-syntax
     (:dyn . "Dyn")
     (:none . "None"))
    (rustc100-assoc-item-constraint-kind
     (:equality . "Equality")
     (:bound . "Bound"))
    (rustc100-term
     (:ty . "Ty")
     (:const . "Const"))
    (rustc100-attr-args
     (:empty . "Empty")
     (:delimited . "Delimited")
     (:eq . "Eq"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc100-omitted-variants*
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
  '(("AttrKind" "Synthetic" :expansion)
    ("GenericArgs" "ParenthesizedElided" :unstable)
    ("TyKind" "PinnedRef" :unstable)
    ("TyKind" "UnsafeBinder" :unstable)
    ("TyKind" "Pat" :unstable)
    ("TyKind" "FieldOf" :expansion)
    ("TyKind" "View" :unstable)
    ("TyKind" "GcaMacro" :unstable)
    ("TyKind" "Err" :recovery)
    ("ExprKind" "Move" :unstable)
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
    ("ExprKind" "GcaMacro" :unstable)
    ("ExprKind" "Err" :recovery)
    ("ExprKind" "Dummy" :recovery)
    ("LitKind" "Err" :recovery)
    ("PatKind" "Deref" :unstable)
    ("PatKind" "Never" :unstable)
    ("PatKind" "Guard" :unstable)
    ("PatKind" "Err" :recovery)
    ("PatFieldsRest" "Recovered" :recovery)
    ("Delimiter" "Invisible" :expansion)
    ("TokenKind" "OpenParen" :not-in-a-stream)
    ("TokenKind" "CloseParen" :not-in-a-stream)
    ("TokenKind" "OpenBrace" :not-in-a-stream)
    ("TokenKind" "CloseBrace" :not-in-a-stream)
    ("TokenKind" "OpenBracket" :not-in-a-stream)
    ("TokenKind" "CloseBracket" :not-in-a-stream)
    ("TokenKind" "OpenInvisible" :not-in-a-stream)
    ("TokenKind" "CloseInvisible" :not-in-a-stream)
    ("TokenKind" "NtIdent" :expansion)
    ("TokenKind" "NtLifetime" :expansion)
    ("TokenKind" "Eof" :not-in-a-stream)
    ("ItemKind" "ConstBlock" :unstable)
    ("ItemKind" "GlobalAsm" :expansion)
    ("ItemKind" "TraitAlias" :unstable)
    ("ItemKind" "Delegation" :unstable)
    ("ItemKind" "DelegationMac" :unstable)
    ("ItemKind" "TestBinderConstraints" :unstable)
    ("Defaultness" "Default" :unstable)
    ("Defaultness" "Final" :unstable)
    ("BoundConstness" "Always" :unstable)
    ("BoundConstness" "Maybe" :unstable)
    ("BoundAsyncness" "Async" :unstable)
    ("BoundPolarity" "Negative" :unstable)
    ("CoroutineKind" "Gen" :unstable)
    ("CoroutineKind" "AsyncGen" :unstable)
    ("RestrictionKind" "Restricted" :unstable)
    ("IsAuto" "Yes" :unstable)
    ("AssocItemKind" "Delegation" :unstable)
    ("AssocItemKind" "DelegationMac" :unstable)
    ("UnsafeSource" "CompilerGenerated" :expansion)
    ("ForLoopKind" "ForAwait" :unstable)
    ("MatchKind" "Postfix" :unstable)
    ("ClosureBinder" "For" :unstable)
    ("CaptureBy" "Use" :unstable)
    ("Movability" "Static" :unstable)
    ("BorrowKind" "Pin" :unstable)
    ("StructRest" "NoneWithError" :recovery)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *rustc100-dropped-fields*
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
    ("Local" nil "super_" :none)
    ("UseTreeAndId" nil "id" :node-id)
    ("StaticItem" nil "define_opaque" :none)
    ("StaticItem" nil "eii_impl" :none)
    ("ConstItem" nil "define_opaque" :none)
    ("GenericParam" nil "id" :node-id)
    ("GenericParam" nil "is_placeholder" :false)
    ("TraitRef" nil "ref_id" :node-id)
    ("PreciseCapturingArg" "Arg" "a1" :node-id)
    ("WherePredicate" nil "id" :node-id)
    ("WherePredicate" nil "is_placeholder" :false)
    ("Fn" nil "contract" :none)
    ("Fn" nil "define_opaque" :none)
    ("Fn" nil "eii_impl" :none)
    ("CoroutineMarker" nil "closure_id" :node-id)
    ("CoroutineMarker" nil "return_impl_trait_id" :node-id)
    ("Param" nil "id" :node-id)
    ("Param" nil "is_placeholder" :false)
    ("Item<ItemKind>" nil "id" :node-id)
    ("VisibilityKind" "Restricted" "id" :node-id)
    ("Inline" "No" "had_parse_error" :ok)
    ("Item<ForeignItemKind>" nil "id" :node-id)
    ("Variant" nil "id" :node-id)
    ("Variant" nil "is_placeholder" :false)
    ("VariantData" "Struct" "recovered" :no)
    ("VariantData" "Tuple" "a1" :node-id)
    ("VariantData" "Unit" "a0" :node-id)
    ("FieldDef" nil "id" :node-id)
    ("FieldDef" nil "extras" :none)
    ("FieldDef" nil "is_placeholder" :false)
    ("Item<AssocItemKind>" nil "id" :node-id)
    ("MacroDef" nil "eii_declaration" :none)
    ("Arm" nil "id" :node-id)
    ("Arm" nil "is_placeholder" :false)
    ("ExprField" nil "id" :node-id)
    ("ExprField" nil "is_placeholder" :false)
    ("AssocItemConstraint" nil "id" :node-id)))
