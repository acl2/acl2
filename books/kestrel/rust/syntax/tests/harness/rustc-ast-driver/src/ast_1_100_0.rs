// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! The declarations of the types of the syntax tree of rustc 1.100.0,
//! which `main.rs` includes when rustc 1.100.0 builds the program.

// The types of rustc_ast::ast (compiler/rustc_ast/src/ast.rs), in the order
// of that file, and those of rustc_ast_ir that it exports.
// (rustfmt would put each field of a declaration on a line of its own.)

#[rustfmt::skip]
mod ast_types {
    use rustc_ast::ast::*;

    use crate::{Out, Sx};

    st!(Label { ident });
    st!(Lifetime { id, ident });
    st!(Path { span, segments });
    st!(PathSegment { ident, id, args });
    en!(GenericArgs { AngleBracketed(a0), Parenthesized(a0), ParenthesizedElided(a0) });
    en!(GenericArg { Lifetime(a0), Type(a0), Const(a0) });
    st!(AngleBracketedArgs { span, args });
    en!(AngleBracketedArg { Arg(a0), Constraint(a0) });
    st!(ParenthesizedArgs { span, inputs, inputs_span, output });
    st!(TraitBoundModifiers { constness, asyncness, polarity });
    en!(GenericBound { Trait(a0), Outlives(a0), Use(a0, a1) });
    en!(GenericParamKind { Lifetime, Type { default }, Const { ty, span, default } });
    st!(GenericParam { id, ident, attrs, bounds, is_placeholder, kind, colon_span });
    st!(Generics { params, where_clause, span });
    st!(WhereClause { has_where_token, predicates, span });
    st!(WherePredicate { attrs, kind, id, span, is_placeholder });
    en!(WherePredicateKind { BoundPredicate(a0), RegionPredicate(a0) });
    st!(WhereBoundPredicate { bound_generic_params, bounded_ty, bounds });
    st!(WhereRegionPredicate { lifetime, bounds });
    st!(Crate { id, attrs, items, spans, is_placeholder });
    st!(MetaItem { unsafety, path, kind, span });
    en!(MetaItemKind { Word, List(a0), NameValue(a0) });
    en!(MetaItemInner { MetaItem(a0), Lit(a0) });
    st!(Block { stmts, id, rules, span });
    st!(Pat { id, kind, span });
    st!(PatField { ident, pat, is_shorthand, attrs, id, span, is_placeholder });
    en!(ByRef { Yes(a0, a1), No });
    tu!(BindingMode(a0, a1));
    en!(RangeEnd { Included(a0), Excluded });
    en!(RangeSyntax { DotDotDot, DotDotEq });
    en!(PatKind {
        Missing,
        Wild,
        Ident(a0, a1, a2),
        Struct(a0, a1, a2, a3),
        TupleStruct(a0, a1, a2),
        Or(a0),
        Path(a0, a1),
        Tuple(a0),
        Deref(a0),
        Ref(a0, a1, a2),
        Expr(a0),
        Range(a0, a1, a2),
        Slice(a0),
        Rest,
        Never,
        Guard(a0, a1),
        Paren(a0),
        MacCall(a0),
        Err(a0),
    });
    en!(PatFieldsRest { Rest(a0), Recovered(a0), None });
    en!(BorrowKind { Ref, Raw, Pin });
    en!(BinOpKind {
        Add,
        Sub,
        Mul,
        Div,
        Rem,
        And,
        Or,
        BitXor,
        BitAnd,
        BitOr,
        Shl,
        Shr,
        Eq,
        Lt,
        Le,
        Ne,
        Ge,
        Gt,
    });
    en!(AssignOpKind {
        AddAssign,
        SubAssign,
        MulAssign,
        DivAssign,
        RemAssign,
        BitXorAssign,
        BitAndAssign,
        BitOrAssign,
        ShlAssign,
        ShrAssign,
    });
    en!(UnOp { Deref, Not, Neg });
    st!(Stmt { id, kind, span });
    en!(StmtKind { Let(a0), Item(a0), Expr(a0), Semi(a0), Empty, MacCall(a0) });
    st!(MacCallStmt { mac, style, attrs, tokens });
    en!(MacStmtStyle { Semicolon, Braces, NoBraces });
    st!(Local { id, super_, pat, ty, kind, span, colon_sp, attrs, tokens });
    en!(LocalKind { Decl, Init(a0), InitElse(a0, a1) });
    st!(Arm { attrs, pat, guard, body, span, id, is_placeholder });
    st!(ExprField { attrs, id, span, ident, expr, is_shorthand, is_placeholder });
    en!(BlockCheckMode { Default, Unsafe(a0) });
    en!(UnsafeSource { CompilerGenerated, UserProvided });
    st!(AnonConst { id, value });
    st!(Expr { id, kind, span, attrs, tokens });
    st!(ForLoop { pat, iter, body, label, kind });
    st!(Closure {
        binder,
        capture_clause,
        constness,
        coroutine_marker,
        movability,
        fn_decl,
        body,
        fn_decl_span,
        fn_arg_span
    });
    en!(RangeLimits { HalfOpen, Closed });
    st!(MethodCall { seg, receiver, args, span });
    en!(StructRest { Base(a0), Rest(a0), None, NoneWithError(a0) });
    st!(StructExpr { qself, path, fields, rest });
    en!(ExprKind {
        Array(a0),
        ConstBlock(a0),
        Call(a0, a1),
        MethodCall(a0),
        Tup(a0),
        Binary(a0, a1, a2),
        Unary(a0, a1),
        Move(a0, a1),
        Lit(a0),
        Cast(a0, a1),
        Type(a0, a1),
        Let(a0, a1, a2, a3),
        If(a0, a1, a2),
        While(a0, a1, a2),
        ForLoop(a0),
        Loop(a0, a1, a2),
        Match(a0, a1, a2),
        Closure(a0),
        Block(a0, a1),
        Gen(a0, a1, a2, a3),
        Await(a0, a1),
        Use(a0, a1),
        TryBlock(a0, a1),
        Assign(a0, a1, a2),
        AssignOp(a0, a1, a2),
        Field(a0, a1),
        Index(a0, a1, a2),
        Range(a0, a1, a2),
        Underscore,
        Path(a0, a1),
        AddrOf(a0, a1, a2),
        Break(a0, a1),
        Continue(a0),
        Ret(a0),
        InlineAsm(a0),
        OffsetOf(a0, a1),
        MacCall(a0),
        Struct(a0),
        Repeat(a0, a1),
        Paren(a0),
        Try(a0),
        Yield(a0),
        Yeet(a0),
        Become(a0),
        IncludedBytes(a0),
        FormatArgs(a0),
        UnsafeBinderCast(a0, a1, a2),
        GcaMacro(a0),
        Err(a0),
        Dummy,
    });
    en!(ForLoopKind { For, ForAwait });
    en!(CoroutineKind { Async, Gen, AsyncGen });
    en!(UnsafeBinderCastKind { Wrap, Unwrap });
    st!(QSelf { ty, path_span, position });
    en!(CaptureBy { Value { move_kw }, Ref, Use { use_kw } });
    en!(ClosureBinder { NotPresent, For { span, generic_params } });
    st!(MacCall { path, args });
    en!(AttrArgs { Empty, Delimited(a0), Eq { eq_span, expr } });
    st!(DelimArgs { dspan, delim, tokens });
    st!(MacroDef { body, macro_rules, eii_declaration });
    st!(EiiDecl { foreign_item, impl_unsafe });
    en!(StrStyle { Cooked, Raw(a0) });
    en!(MatchKind { Prefix, Postfix });
    en!(YieldKind { Prefix(a0), Postfix(a0) });
    st!(MetaItemLit { symbol, suffix, kind, span });
    st!(StrLit { symbol, suffix, symbol_unescaped, style, span });
    en!(LitIntType { Signed(a0), Unsigned(a0), Unsuffixed });
    en!(LitFloatType { Suffixed(a0), Unsuffixed });
    en!(LitKind {
        Str(a0, a1),
        ByteStr(a0, a1),
        CStr(a0, a1),
        Byte(a0),
        Char(a0),
        Int(a0, a1),
        Float(a0, a1),
        Bool(a0),
        Err(a0),
    });
    st!(MutTy { ty, mutbl });
    st!(FnSig { header, decl, span });
    st!(AssocItemConstraint { id, ident, gen_args, kind, span });
    en!(Term { Ty(a0), Const(a0) });
    en!(AssocItemConstraintKind { Equality { term }, Bound { bounds } });
    st!(Ty { id, kind, span });
    st!(FnPtrTy { safety, ext, generic_params, decl, decl_span });
    st!(UnsafeBinderTy { generic_params, inner_ty });
    en!(TyKind {
        Slice(a0),
        Array(a0, a1),
        Ptr(a0),
        Ref(a0, a1),
        PinnedRef(a0, a1),
        FnPtr(a0),
        UnsafeBinder(a0),
        Never,
        Tup(a0),
        Path(a0, a1),
        TraitObject(a0, a1),
        ImplTrait(a0, a1),
        Paren(a0),
        Infer,
        ImplicitSelf,
        MacCall(a0),
        CVarArgs,
        Pat(a0, a1),
        FieldOf(a0, a1, a2),
        View(a0, a1),
        GcaMacro(a0),
        Dummy,
        Err(a0),
    });
    st!(TyPat { id, kind, span });
    en!(TyPatKind { Range(a0, a1, a2), NotNull, Or(a0), Err(a0) });
    en!(TraitObjectSyntax { Dyn, None });
    en!(PreciseCapturingArg { Lifetime(a0), Arg(a0, a1) });
    st!(Param { attrs, ty, pat, id, span, is_placeholder });
    en!(SelfKind { Value(a0), Region(a0, a1), Pinned(a0, a1), Explicit(a0, a1) });
    st!(FnDecl { inputs, output });
    en!(IsAuto { Yes, No });
    en!(Safety { Unsafe(a0), Safe(a0), Default });
    st!(CoroutineMarker { kind, span, closure_id, return_impl_trait_id });
    en!(Const { Yes(a0), No });
    en!(Defaultness { Implicit, Default(a0), Final(a0) });
    en!(ImplPolarity { Positive, Negative(a0) });
    en!(BoundPolarity { Positive, Negative(a0), Maybe(a0) });
    en!(BoundConstness { Never, Always(a0), Maybe(a0) });
    en!(BoundAsyncness { Normal, Async(a0) });
    en!(FnRetTy { Default(a0), Ty(a0) });
    en!(Inline { Yes, No { had_parse_error } });
    en!(ModKind { Loaded(a0, a1, a2), Unloaded });
    st!(ModSpans { inner_span, inject_use_span });
    st!(ForeignMod { extern_span, safety, abi, items });
    st!(EnumDef { variants });
    st!(Variant { attrs, id, span, vis, ident, data, disr_expr, is_placeholder });
    en!(UseTreeKind { Simple(a0), Nested { items, span }, Glob(a0) });
    st!(UseTree { prefix, kind });
    st!(UseTreeAndId { inner, id });
    en!(AttrStyle { Outer, Inner });
    st!(Attribute { kind, id, style, span });
    en!(AttrKind { Normal(a0), Synthetic(a0), DocComment(a0, a1) });
    st!(NormalAttr { item, tokens });
    st!(AttrItem { unsafety, path, args, span });
    st!(TraitRef { path, ref_id });
    en!(Parens { Yes, No });
    st!(PolyTraitRef { bound_generic_params, modifiers, trait_ref, span, parens });
    st!(Visibility { kind, span });
    en!(VisibilityKind { Public, Restricted { path, id, shorthand }, Inherited });
    st!(ImplRestriction { kind, span });
    st!(MutRestriction { kind, span });
    en!(RestrictionKind { Unrestricted, Restricted { path, id, shorthand } });
    st!(FieldDef { attrs, id, span, vis, extras, ident, ty, is_placeholder });
    st!(FieldDefExtras { safety, mut_restriction, default });
    en!(Recovered { No, Yes(a0) });
    en!(VariantData { Struct { fields, recovered }, Tuple(a0, a1), Unit(a0) });
    st!(Item<K> { attrs, id, span, vis, kind, tokens });
    en!(Extern { None, Implicit(a0), Explicit(a0, a1) });
    st!(FnHeader { constness, coroutine_marker, safety, ext });
    st!(TraitAlias { constness, ident, generics, bounds });
    st!(Trait { impl_restriction, constness, safety, is_auto, ident, generics, bounds, items });
    st!(TyAlias { defaultness, ident, generics, after_where_clause, bounds, ty });
    st!(Impl { generics, constness, of_trait, self_ty, items });
    st!(TraitImplHeader { defaultness, safety, polarity, trait_ref });
    st!(FnContract { declarations, requires, ensures });
    st!(Fn { defaultness, ident, generics, sig, contract, define_opaque, body, eii_impl });
    st!(EiiImpl {
        node_id,
        eii_macro_path,
        known_eii_macro_resolution,
        impl_safety,
        span,
        inner_span,
        is_default
    });
    en!(DelegationSource { Single, List(a0), Glob });
    st!(Delegation { id, qself, path, ident, rename, body, source });
    en!(DelegationSuffixes { List(a0), Glob(a0) });
    st!(DelegationMac { qself, prefix, suffixes, body });
    st!(StaticItem { ident, ty, safety, mutability, expr, define_opaque, eii_impl });
    st!(ConstItem { defaultness, ident, generics, ty, body, define_opaque });
    st!(ConstBlockItem { id, span, block });
    st!(Guard { cond, span_with_leading_if });
    st!(TestBinderConstraints { generics, body });
    st!(TestBinderBody { foralls, exists, constraints, predicates });
    st!(TestBinderForall { span, node_id, generics, body, assert_on_exit });
    st!(TestBinderExists { span, node_id, params, body });
    en!(TestBinderConstraint {
        And { items },
        Or { items },
        Lifetime { lhs, rhs },
        PlaceholderOutlives { lhs, rhs },
        AliasOutlives { bound_type_constraint },
    });
    st!(TestBinderBoundTypeConstraint { span, node_id, params, lhs, rhs });
    en!(ItemKind {
        ExternCrate(a0, a1),
        Use(a0),
        Static(a0),
        Const(a0),
        ConstBlock(a0),
        Fn(a0),
        Mod(a0, a1, a2),
        ForeignMod(a0),
        GlobalAsm(a0),
        TyAlias(a0),
        Enum(a0, a1, a2),
        Struct(a0, a1, a2),
        Union(a0, a1, a2),
        Trait(a0),
        TraitAlias(a0),
        Impl(a0),
        MacCall(a0),
        MacroDef(a0, a1),
        Delegation(a0),
        DelegationMac(a0),
        TestBinderConstraints(a0),
    });
    en!(AssocItemKind {
        Const(a0),
        Fn(a0),
        Type(a0),
        MacCall(a0),
        Delegation(a0),
        DelegationMac(a0),
    });
    en!(ForeignItemKind { Static(a0), Fn(a0), TyAlias(a0), MacCall(a0) });
    en!(IntTy { Isize, I8, I16, I32, I64, I128 });
    en!(UintTy { Usize, U8, U16, U32, U64, U128 });
    en!(FloatTy { F16, F32, F64, F128 });
    en!(Movability { Static, Movable });
    en!(Mutability { Not, Mut });
    en!(Pinnedness { Not, Pinned });

    // Made by the expansion of format_args! and of asm!, and of cfg and
    // cfg_attr, which leave a synthetic attribute.
    unexported!(FormatArgs, InlineAsm, SyntheticAttr);
}

// The types of rustc_ast::token (compiler/rustc_ast/src/token.rs).

#[rustfmt::skip]
mod token_types {
    use rustc_ast::token::*;

    use crate::{Out, Sx};

    en!(CommentKind { Line, Block });
    en!(InvisibleOrigin { MetaVar(a0), ProcMacro });
    en!(MetaVarKind {
        Item,
        Block,
        Stmt,
        Pat(a0),
        Expr { kind, can_begin_literal_maybe_minus, can_begin_string_literal },
        Ty { is_path },
        Ident,
        Lifetime,
        Literal,
        Meta { has_meta_form },
        Path,
        Vis,
        Guard,
        TT,
    });
    en!(Delimiter { Parenthesis, Brace, Bracket, Invisible(a0) });
    en!(LitKind {
        Bool,
        Byte,
        Char,
        Integer,
        Float,
        Str,
        StrRaw(a0),
        ByteStr,
        ByteStrRaw(a0),
        CStr,
        CStrRaw(a0),
        Err(a0),
    });
    st!(Lit { kind, symbol, suffix });
    en!(IdentKind { Normal, Raw });
    en!(TokenKind {
        Eq,
        Lt,
        Le,
        EqEq,
        Ne,
        Ge,
        Gt,
        AndAnd,
        OrOr,
        Bang,
        Tilde,
        Plus,
        Minus,
        Star,
        Slash,
        Percent,
        Caret,
        And,
        Or,
        Shl,
        Shr,
        PlusEq,
        MinusEq,
        StarEq,
        SlashEq,
        PercentEq,
        CaretEq,
        AndEq,
        OrEq,
        ShlEq,
        ShrEq,
        At,
        Dot,
        DotDot,
        DotDotDot,
        DotDotEq,
        Comma,
        Semi,
        Colon,
        PathSep,
        RArrow,
        LArrow,
        FatArrow,
        Pound,
        Dollar,
        Question,
        SingleQuote,
        OpenParen,
        CloseParen,
        OpenBrace,
        CloseBrace,
        OpenBracket,
        CloseBracket,
        OpenInvisible(a0),
        CloseInvisible(a0),
        Literal(a0),
        Ident(a0, a1),
        NtIdent(a0, a1),
        Lifetime(a0, a1),
        NtLifetime(a0, a1),
        DocComment(a0, a1, a2),
        Eof,
    });
    st!(Token { kind, span });
    en!(NtPatKind { PatWithOr, PatParam { inferred } });
    en!(NtExprKind { Expr, Expr2021 { inferred } });
}

// The types of rustc_ast::tokenstream
// (compiler/rustc_ast/src/tokenstream.rs).

#[rustfmt::skip]
mod tokenstream_types {
    use rustc_ast::tokenstream::*;

    use crate::{Out, Sx};

    en!(TokenTree { Token(a0, a1), Delimited(a0, a1, a2, a3) });
    en!(Spacing { Alone, Joint, JointHidden });
    st!(DelimSpan { open, close });
    st!(DelimSpacing { open, close });

    // Its field is private: the token trees come from its iterator.
    impl Sx for TokenStream {
        fn sx(&self, o: &mut Out<'_>) {
            o.open("TokenStream");
            o.arg();
            o.s.push_str("(:l");
            for tree in self.iter() {
                o.arg();
                tree.sx(o);
            }
            o.s.push(')');
            o.close();
        }
    }

    // The tokens of a node, which the parser keeps for some nodes (an
    // attribute, and what has attributes).  Its field is private: the tokens
    // come from its conversion.
    impl Sx for LazyAttrTokenStream {
        fn sx(&self, o: &mut Out<'_>) {
            o.open("LazyAttrTokenStream");
            o.arg();
            self.to_attr_token_stream().sx(o);
            o.close();
        }
    }
    tu!(AttrTokenStream(a0));
    en!(AttrTokenTree { Token(a0, a1), Delimited(a0, a1, a2, a3), AttrsTarget(a0) });
    st!(AttrsTarget { attrs, tokens });
}
