// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the syntax tree that rustc 1.87.0's parser makes of a source file,
//! as an S-expression.
//!
//! usage: rustc-ast-driver --edition 2021|2024 FILE
//!
//! The arguments are those of rustc.  The tree goes to the standard output;
//! if rustc reports an error, nothing is written and the exit status is not 0.
//!
//! This is a driver: a program linked with the libraries of the released
//! compiler, the ones that its own `rustc` loads.  It runs the compiler up
//! to the end of parsing, takes the tree from the callback
//! `after_crate_root_parsing`, before macro expansion and before `cfg`
//! removes anything, and writes it itself.  rustc can also print this tree,
//! with its Debug code (`rustc -Zunpretty=ast-tree`); this program does not
//! use that code, so that the two outputs can be checked against each other.
//!
//! Every type of the tree is written by a declaration below that names all
//! its fields, or all its variants with their arguments.  The declarations
//! expand to patterns without `..` and to matches without a catch-all arm,
//! so the compiler rejects a declaration that forgets a field or a variant,
//! or that names one that the type does not have.
//!
//! The output:
//!
//! ```text
//! (:s "Name" ("field" VALUE) ...)   a struct, or a variant with fields
//! (:t "Name" VALUE ...)             a tuple struct, or a variant; a plain
//!                                   tuple has the name ""
//! (:l VALUE ...)                    a list
//! (:bool t)  (:bool nil)  (:int N)  (:char CODE)
//! (:str STRING)  (:sym STRING)      a string, an interned string
//! (:ident STRING SPAN)              an identifier
//! (:span LO HI)                     the byte offsets of the two ends in
//!                                   the source text as rustc holds it
//!                                   (without a byte order mark, and with
//!                                   LF for CR LF); (:span) if rustc has
//!                                   no location
//! (:node-id N)  (:attr-id N)
//! (:unexported "Name")              a type that only macro expansion makes
//! ```
//!
//! A STRING is `"..."` when all its characters are printable ASCII (with
//! `\"` for `"` and `\\` for `\`), and otherwise `(:chars CODE ...)`, the
//! code points.

#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_span;
extern crate thin_vec;

use std::fmt::Write as _;
use std::sync::Arc;

use rustc_ast::ptr::P;
use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_span::source_map::{SourceMap, Spanned};
use rustc_span::{AttrId, ErrorGuaranteed, Ident, Span, Symbol};
use thin_vec::ThinVec;

/// The output, as it is written.
pub struct Out<'a> {
    s: String,
    source_map: &'a SourceMap,
    // For each form that is open, where its kind (the `t` of `:t`) is in `s`.
    kinds: Vec<usize>,
}

impl Out<'_> {
    /// Start `(:t "name"`; a field turns it into `(:s "name"`.
    fn open(&mut self, name: &str) {
        self.s.push_str("(:t \"");
        self.kinds.push(self.s.len() - 3);
        self.s.push_str(name);
        self.s.push('"');
    }
    fn arg(&mut self) {
        self.s.push(' ');
    }
    fn field(&mut self, name: &str) {
        let kind = *self.kinds.last().unwrap();
        self.s.replace_range(kind..kind + 1, "s");
        self.s.push('\n');
        for _ in 0..self.kinds.len() {
            self.s.push(' ');
        }
        self.s.push_str("(\"");
        self.s.push_str(name);
        self.s.push_str("\" ");
    }
    fn end_field(&mut self) {
        self.s.push(')');
    }
    fn close(&mut self) {
        self.kinds.pop();
        self.s.push(')');
    }
    fn string(&mut self, text: &str) {
        if text.chars().all(|c| (' '..='~').contains(&c)) {
            self.s.push('"');
            for c in text.chars() {
                if c == '"' || c == '\\' {
                    self.s.push('\\');
                }
                self.s.push(c);
            }
            self.s.push('"');
        } else {
            self.s.push_str("(:chars");
            for c in text.chars() {
                write!(self.s, " {}", c as u32).unwrap();
            }
            self.s.push(')');
        }
    }
    fn leaf(&mut self, tag: &str, value: impl std::fmt::Display) {
        write!(self.s, "({tag} {value})").unwrap();
    }
}

/// What is written as an S-expression.
pub trait Sx {
    fn sx(&self, o: &mut Out<'_>);
}

// A struct with named fields; with one type parameter if it has one.
macro_rules! st {
    ($ty:ident < $g:ident > { $($f:ident),* }) => {
        impl<$g: Sx> Sx for $ty<$g> {
            fn sx(&self, o: &mut Out<'_>) {
                let $ty { $($f),* } = self;
                o.open(stringify!($ty));
                $( o.field(stringify!($f)); $f.sx(o); o.end_field(); )*
                o.close();
            }
        }
    };
    ($ty:ident { $($f:ident),* }) => {
        impl Sx for $ty {
            fn sx(&self, o: &mut Out<'_>) {
                let $ty { $($f),* } = self;
                o.open(stringify!($ty));
                $( o.field(stringify!($f)); $f.sx(o); o.end_field(); )*
                o.close();
            }
        }
    };
}

// A tuple struct.
macro_rules! tu {
    ($ty:ident ( $($a:ident),* )) => {
        impl Sx for $ty {
            fn sx(&self, o: &mut Out<'_>) {
                let $ty ( $($a),* ) = self;
                o.open(stringify!($ty));
                $( o.arg(); $a.sx(o); )*
                o.close();
            }
        }
    };
}

// An enum: each variant alone, with arguments, or with named fields.
macro_rules! en {
    ($ty:ident { $( $v:ident $( ( $($a:ident),* ) )? $( { $($f:ident),* } )? ),* $(,)? }) => {
        impl Sx for $ty {
            fn sx(&self, o: &mut Out<'_>) {
                match self {
                    $( $ty::$v $( ( $($a),* ) )? $( { $($f),* } )? => {
                        o.open(stringify!($v));
                        $( $( o.arg(); $a.sx(o); )* )?
                        $( $( o.field(stringify!($f)); $f.sx(o); o.end_field(); )* )?
                        o.close();
                    } )*
                }
            }
        }
    };
}

// A type that the parser does not make: only macro expansion does.
macro_rules! unexported {
    ($($ty:ident),*) => {
        $( impl Sx for $ty {
            fn sx(&self, o: &mut Out<'_>) {
                o.s.push_str("(:unexported \"");
                o.s.push_str(stringify!($ty));
                o.s.push_str("\")");
            }
        } )*
    };
}

// The leaves.

impl Sx for bool {
    fn sx(&self, o: &mut Out<'_>) {
        o.s.push_str(if *self { "(:bool t)" } else { "(:bool nil)" });
    }
}

macro_rules! int {
    ($($ty:ty),*) => {
        $( impl Sx for $ty {
            fn sx(&self, o: &mut Out<'_>) {
                o.leaf(":int", self);
            }
        } )*
    };
}
int!(u8, u16, u32, u64, u128, usize);

// The value of an integer literal.
impl Sx for rustc_data_structures::packed::Pu128 {
    fn sx(&self, o: &mut Out<'_>) {
        o.leaf(":int", self.get());
    }
}

impl Sx for char {
    fn sx(&self, o: &mut Out<'_>) {
        o.leaf(":char", *self as u32);
    }
}

impl Sx for str {
    fn sx(&self, o: &mut Out<'_>) {
        o.s.push_str("(:str ");
        o.string(self);
        o.s.push(')');
    }
}

impl Sx for Symbol {
    fn sx(&self, o: &mut Out<'_>) {
        o.s.push_str("(:sym ");
        o.string(self.as_str());
        o.s.push(')');
    }
}

impl Sx for Span {
    fn sx(&self, o: &mut Out<'_>) {
        if self.is_dummy() {
            o.s.push_str("(:span)");
            return;
        }
        let lo = o.source_map.lookup_byte_offset(self.lo());
        let hi = o.source_map.lookup_byte_offset(self.hi());
        write!(o.s, "(:span {} {}", lo.pos.0, hi.pos.0).unwrap();
        // Not expected before expansion: another file, a syntax context.
        if lo.sf.start_pos.0 != 0 || hi.sf.start_pos.0 != 0 {
            write!(o.s, " :file {} {}", lo.sf.start_pos.0, hi.sf.start_pos.0).unwrap();
        }
        if !self.ctxt().is_root() {
            write!(o.s, " :ctxt \"{:?}\"", self.ctxt()).unwrap();
        }
        o.s.push(')');
    }
}

impl Sx for Ident {
    fn sx(&self, o: &mut Out<'_>) {
        let Ident { name, span } = self;
        o.s.push_str("(:ident ");
        o.string(name.as_str());
        o.s.push(' ');
        span.sx(o);
        o.s.push(')');
    }
}

impl Sx for rustc_ast::node_id::NodeId {
    fn sx(&self, o: &mut Out<'_>) {
        o.leaf(":node-id", self.as_u32());
    }
}

impl Sx for AttrId {
    fn sx(&self, o: &mut Out<'_>) {
        o.leaf(":attr-id", self.as_u32());
    }
}

// The mark of a tree that the parser made while recovering from an error.
impl Sx for ErrorGuaranteed {
    fn sx(&self, o: &mut Out<'_>) {
        o.open("ErrorGuaranteed");
        o.close();
    }
}

// The types of the standard library, and the pointers and lists of rustc.

impl Sx for () {
    fn sx(&self, o: &mut Out<'_>) {
        o.open("");
        o.close();
    }
}

impl<T: Sx> Sx for Option<T> {
    fn sx(&self, o: &mut Out<'_>) {
        match self {
            None => {
                o.open("None");
                o.close();
            }
            Some(a0) => {
                o.open("Some");
                o.arg();
                a0.sx(o);
                o.close();
            }
        }
    }
}

impl<T: Sx, E: Sx> Sx for Result<T, E> {
    fn sx(&self, o: &mut Out<'_>) {
        match self {
            Ok(a0) => {
                o.open("Ok");
                o.arg();
                a0.sx(o);
                o.close();
            }
            Err(a0) => {
                o.open("Err");
                o.arg();
                a0.sx(o);
                o.close();
            }
        }
    }
}

impl<T: Sx> Sx for [T] {
    fn sx(&self, o: &mut Out<'_>) {
        o.s.push_str("(:l");
        for x in self {
            o.arg();
            x.sx(o);
        }
        o.s.push(')');
    }
}

impl<T: Sx> Sx for ThinVec<T> {
    fn sx(&self, o: &mut Out<'_>) {
        self[..].sx(o);
    }
}

impl<T: Sx> Sx for Vec<T> {
    fn sx(&self, o: &mut Out<'_>) {
        self[..].sx(o);
    }
}

impl<T: Sx + ?Sized> Sx for P<T> {
    fn sx(&self, o: &mut Out<'_>) {
        (**self).sx(o);
    }
}

impl<T: Sx + ?Sized> Sx for Box<T> {
    fn sx(&self, o: &mut Out<'_>) {
        (**self).sx(o);
    }
}

impl<T: Sx + ?Sized> Sx for Arc<T> {
    fn sx(&self, o: &mut Out<'_>) {
        (**self).sx(o);
    }
}

impl<T: Sx + ?Sized> Sx for &T {
    fn sx(&self, o: &mut Out<'_>) {
        (**self).sx(o);
    }
}

impl<A: Sx, B: Sx> Sx for (A, B) {
    fn sx(&self, o: &mut Out<'_>) {
        let (a0, a1) = self;
        o.open("");
        o.arg();
        a0.sx(o);
        o.arg();
        a1.sx(o);
        o.close();
    }
}

impl<A: Sx, B: Sx, C: Sx> Sx for (A, B, C) {
    fn sx(&self, o: &mut Out<'_>) {
        let (a0, a1, a2) = self;
        o.open("");
        o.arg();
        a0.sx(o);
        o.arg();
        a1.sx(o);
        o.arg();
        a2.sx(o);
        o.close();
    }
}

impl<T: Sx> Sx for Spanned<T> {
    fn sx(&self, o: &mut Out<'_>) {
        let Spanned { node, span } = self;
        o.open("Spanned");
        o.field("node");
        node.sx(o);
        o.end_field();
        o.field("span");
        span.sx(o);
        o.end_field();
        o.close();
    }
}

// The types of rustc_ast::ast (compiler/rustc_ast/src/ast.rs), in the order
// of that file, and those of rustc_ast_ir that it exports.
// (rustfmt would put each field of a declaration on a line of its own.)

#[rustfmt::skip]
mod ast_types {
    use rustc_ast::ast::*;

    use crate::{Out, Sx};

    st!(Label { ident });
    st!(Lifetime { id, ident });
    st!(Path { span, segments, tokens });
    st!(PathSegment { ident, id, args });
    en!(GenericArgs { AngleBracketed(a0), Parenthesized(a0), ParenthesizedElided(a0) });
    en!(GenericArg { Lifetime(a0), Type(a0), Const(a0) });
    st!(AngleBracketedArgs { span, args });
    en!(AngleBracketedArg { Arg(a0), Constraint(a0) });
    st!(ParenthesizedArgs { span, inputs, inputs_span, output });
    st!(TraitBoundModifiers { constness, asyncness, polarity });
    en!(GenericBound { Trait(a0), Outlives(a0), Use(a0, a1) });
    en!(GenericParamKind { Lifetime, Type { default }, Const { ty, kw_span, default } });
    st!(GenericParam { id, ident, attrs, bounds, is_placeholder, kind, colon_span });
    st!(Generics { params, where_clause, span });
    st!(WhereClause { has_where_token, predicates, span });
    st!(WherePredicate { attrs, kind, id, span, is_placeholder });
    en!(WherePredicateKind { BoundPredicate(a0), RegionPredicate(a0), EqPredicate(a0) });
    st!(WhereBoundPredicate { bound_generic_params, bounded_ty, bounds });
    st!(WhereRegionPredicate { lifetime, bounds });
    st!(WhereEqPredicate { lhs_ty, rhs_ty });
    st!(Crate { attrs, items, spans, id, is_placeholder });
    st!(MetaItem { unsafety, path, kind, span });
    en!(MetaItemKind { Word, List(a0), NameValue(a0) });
    en!(MetaItemInner { MetaItem(a0), Lit(a0) });
    st!(Block { stmts, id, rules, span, tokens });
    st!(Pat { id, kind, span, tokens });
    st!(PatField { ident, pat, is_shorthand, attrs, id, span, is_placeholder });
    en!(ByRef { Yes(a0), No });
    tu!(BindingMode(a0, a1));
    en!(RangeEnd { Included(a0), Excluded });
    en!(RangeSyntax { DotDotDot, DotDotEq });
    en!(PatKind {
        Wild,
        Ident(a0, a1, a2),
        Struct(a0, a1, a2, a3),
        TupleStruct(a0, a1, a2),
        Or(a0),
        Path(a0, a1),
        Tuple(a0),
        Box(a0),
        Deref(a0),
        Ref(a0, a1),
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
    en!(PatFieldsRest { Rest, Recovered(a0), None });
    en!(BorrowKind { Ref, Raw });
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
    en!(UnOp { Deref, Not, Neg });
    st!(Stmt { id, kind, span });
    en!(StmtKind { Let(a0), Item(a0), Expr(a0), Semi(a0), Empty, MacCall(a0) });
    st!(MacCallStmt { mac, style, attrs, tokens });
    en!(MacStmtStyle { Semicolon, Braces, NoBraces });
    st!(Local { id, pat, ty, kind, span, colon_sp, attrs, tokens });
    en!(LocalKind { Decl, Init(a0), InitElse(a0, a1) });
    st!(Arm { attrs, pat, guard, body, span, id, is_placeholder });
    st!(ExprField { attrs, id, span, ident, expr, is_shorthand, is_placeholder });
    en!(BlockCheckMode { Default, Unsafe(a0) });
    en!(UnsafeSource { CompilerGenerated, UserProvided });
    st!(AnonConst { id, value });
    st!(Expr { id, kind, span, attrs, tokens });
    st!(Closure {
        binder,
        capture_clause,
        constness,
        coroutine_kind,
        movability,
        fn_decl,
        body,
        fn_decl_span,
        fn_arg_span
    });
    en!(RangeLimits { HalfOpen, Closed });
    st!(MethodCall { seg, receiver, args, span });
    en!(StructRest { Base(a0), Rest(a0), None });
    st!(StructExpr { qself, path, fields, rest });
    en!(ExprKind {
        Array(a0),
        ConstBlock(a0),
        Call(a0, a1),
        MethodCall(a0),
        Tup(a0),
        Binary(a0, a1, a2),
        Unary(a0, a1),
        Lit(a0),
        Cast(a0, a1),
        Type(a0, a1),
        Let(a0, a1, a2, a3),
        If(a0, a1, a2),
        While(a0, a1, a2),
        ForLoop { pat, iter, body, label, kind },
        Loop(a0, a1, a2),
        Match(a0, a1, a2),
        Closure(a0),
        Block(a0, a1),
        Gen(a0, a1, a2, a3),
        Await(a0, a1),
        Use(a0, a1),
        TryBlock(a0),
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
        Err(a0),
        Dummy,
    });
    en!(ForLoopKind { For, ForAwait });
    en!(GenBlockKind { Async, Gen, AsyncGen });
    en!(UnsafeBinderCastKind { Wrap, Unwrap });
    st!(QSelf { ty, path_span, position });
    en!(CaptureBy { Value { move_kw }, Ref, Use { use_kw } });
    en!(ClosureBinder { NotPresent, For { span, generic_params } });
    st!(MacCall { path, args });
    en!(AttrArgs { Empty, Delimited(a0), Eq { eq_span, expr } });
    st!(DelimArgs { dspan, delim, tokens });
    st!(MacroDef { body, macro_rules });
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
    en!(FloatTy { F16, F32, F64, F128 });
    en!(IntTy { Isize, I8, I16, I32, I64, I128 });
    en!(UintTy { Usize, U8, U16, U32, U64, U128 });
    st!(AssocItemConstraint { id, ident, gen_args, kind, span });
    en!(Term { Ty(a0), Const(a0) });
    en!(AssocItemConstraintKind { Equality { term }, Bound { bounds } });
    st!(Ty { id, kind, span, tokens });
    st!(BareFnTy { safety, ext, generic_params, decl, decl_span });
    st!(UnsafeBinderTy { generic_params, inner_ty });
    en!(TyKind {
        Slice(a0),
        Array(a0, a1),
        Ptr(a0),
        Ref(a0, a1),
        PinnedRef(a0, a1),
        BareFn(a0),
        UnsafeBinder(a0),
        Never,
        Tup(a0),
        Path(a0, a1),
        TraitObject(a0, a1),
        ImplTrait(a0, a1),
        Paren(a0),
        Typeof(a0),
        Infer,
        ImplicitSelf,
        MacCall(a0),
        CVarArgs,
        Pat(a0, a1),
        Dummy,
        Err(a0),
    });
    st!(TyPat { id, kind, span, tokens });
    en!(TyPatKind { Range(a0, a1, a2), Err(a0) });
    en!(TraitObjectSyntax { Dyn, DynStar, None });
    en!(PreciseCapturingArg { Lifetime(a0), Arg(a0, a1) });
    st!(Param { attrs, ty, pat, id, span, is_placeholder });
    en!(SelfKind { Value(a0), Region(a0, a1), Pinned(a0, a1), Explicit(a0, a1) });
    st!(FnDecl { inputs, output });
    en!(IsAuto { Yes, No });
    en!(Safety { Unsafe(a0), Safe(a0), Default });
    en!(CoroutineKind {
        Async { span, closure_id, return_impl_trait_id },
        Gen { span, closure_id, return_impl_trait_id },
        AsyncGen { span, closure_id, return_impl_trait_id },
    });
    en!(Const { Yes(a0), No });
    en!(Defaultness { Default(a0), Final });
    en!(ImplPolarity { Positive, Negative(a0) });
    en!(BoundPolarity { Positive, Negative(a0), Maybe(a0) });
    en!(BoundConstness { Never, Always(a0), Maybe(a0) });
    en!(BoundAsyncness { Normal, Async(a0) });
    en!(FnRetTy { Default(a0), Ty(a0) });
    en!(Inline { Yes, No });
    en!(ModKind { Loaded(a0, a1, a2, a3), Unloaded });
    st!(ModSpans { inner_span, inject_use_span });
    st!(ForeignMod { extern_span, safety, abi, items });
    st!(EnumDef { variants });
    st!(Variant { attrs, id, span, vis, ident, data, disr_expr, is_placeholder });
    en!(UseTreeKind { Simple(a0), Nested { items, span }, Glob });
    st!(UseTree { prefix, kind, span });
    en!(AttrStyle { Outer, Inner });
    st!(Attribute { kind, id, style, span });
    en!(AttrKind { Normal(a0), DocComment(a0, a1) });
    st!(NormalAttr { item, tokens });
    st!(AttrItem { unsafety, path, args, tokens });
    st!(TraitRef { path, ref_id });
    st!(PolyTraitRef { bound_generic_params, modifiers, trait_ref, span });
    st!(Visibility { kind, span, tokens });
    en!(VisibilityKind { Public, Restricted { path, id, shorthand }, Inherited });
    st!(FieldDef { attrs, id, span, vis, safety, ident, ty, default, is_placeholder });
    en!(Recovered { No, Yes(a0) });
    en!(VariantData { Struct { fields, recovered }, Tuple(a0, a1), Unit(a0) });
    st!(Item<K> { attrs, id, span, vis, ident, kind, tokens });
    en!(Extern { None, Implicit(a0), Explicit(a0, a1) });
    st!(FnHeader { safety, coroutine_kind, constness, ext });
    st!(Trait { safety, is_auto, generics, bounds, items });
    st!(TyAliasWhereClause { has_where_token, span });
    st!(TyAliasWhereClauses { before, after, split });
    st!(TyAlias { defaultness, generics, where_clauses, bounds, ty });
    st!(Impl { defaultness, safety, generics, constness, polarity, of_trait, self_ty, items });
    st!(FnContract { requires, ensures });
    st!(Fn { defaultness, generics, sig, contract, define_opaque, body });
    st!(Delegation { id, qself, path, rename, body, from_glob });
    st!(DelegationMac { qself, prefix, suffixes, body });
    st!(StaticItem { ty, safety, mutability, expr, define_opaque });
    st!(ConstItem { defaultness, generics, ty, expr, define_opaque });
    en!(ItemKind {
        ExternCrate(a0),
        Use(a0),
        Static(a0),
        Const(a0),
        Fn(a0),
        Mod(a0, a1),
        ForeignMod(a0),
        GlobalAsm(a0),
        TyAlias(a0),
        Enum(a0, a1),
        Struct(a0, a1),
        Union(a0, a1),
        Trait(a0),
        TraitAlias(a0, a1),
        Impl(a0),
        MacCall(a0),
        MacroDef(a0),
        Delegation(a0),
        DelegationMac(a0),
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
    en!(Movability { Static, Movable });
    en!(Mutability { Not, Mut });
    en!(Pinnedness { Not, Pinned });

    // Made by the expansion of format_args! and of asm!.
    unexported!(FormatArgs, InlineAsm);
}

// The types of rustc_ast::token (compiler/rustc_ast/src/token.rs).

#[rustfmt::skip]
mod token_types {
    use rustc_ast::token::*;

    use crate::{Out, Sx};

    en!(CommentKind { Line, Block });
    en!(InvisibleOrigin { MetaVar(a0), ProcMacro, FlattenToken });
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
    en!(IdentIsRaw { No, Yes });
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
        OpenDelim(a0),
        CloseDelim(a0),
        Literal(a0),
        Ident(a0, a1),
        NtIdent(a0, a1),
        Lifetime(a0, a1),
        NtLifetime(a0, a1),
        Interpolated(a0),
        DocComment(a0, a1, a2),
        Eof,
    });
    st!(Token { kind, span });
    en!(NtPatKind { PatWithOr, PatParam { inferred } });
    en!(NtExprKind { Expr, Expr2021 { inferred } });
    en!(Nonterminal { NtBlock(a0), NtExpr(a0), NtLiteral(a0) });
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

struct Export;

impl Callbacks for Export {
    fn after_crate_root_parsing(
        &mut self,
        compiler: &Compiler,
        krate: &mut rustc_ast::ast::Crate,
    ) -> Compilation {
        // A tree that the parser made while recovering from an error is
        // not written.
        if compiler.sess.dcx().has_errors().is_none() {
            let mut o = Out {
                s: String::new(),
                source_map: compiler.sess.source_map(),
                kinds: Vec::new(),
            };
            krate.sx(&mut o);
            println!("{}", o.s);
        }
        Compilation::Stop
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let code =
        rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut Export));
    std::process::exit(code)
}
