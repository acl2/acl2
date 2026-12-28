// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write a syntax tree of the parser of the crate regex-syntax in the
//! notation that the book ../tree-reader.lisp reads into the fixtypes of
//! the book syntax-trees of kestrel/rust/crates/regex.
//!
//! A struct is written as the list of its fields, in the order of its
//! declaration.  A variant of an enum is written as a list of a keyword,
//! the name of the variant in lower case with hyphens, and its fields.  A
//! vector is a list; a box is its content; a number and a char are a
//! number; a bool is t or nil; and a String is the list of its scalar
//! values.
//!
//! There is one function for each type of the module ast of the crate
//! but Error and ErrorKind.  Each takes a struct apart by the names of
//! all its fields, and an enum by all its variants, with no pattern that
//! stands for the rest: if a type of the version of regex-syntax that the
//! program is built with had another field or variant, or lacked one,
//! the program would not compile.

use regex_syntax::ast::*;
use std::collections::BTreeMap;

/// The text written so far, and how many times each variant was written.
pub struct Writer {
    pub out: String,
    pub seen: BTreeMap<(&'static str, &'static str), usize>,
    space: bool,
}

impl Writer {
    pub fn new() -> Writer {
        Writer {
            out: String::new(),
            seen: BTreeMap::new(),
            space: false,
        }
    }

    fn atom(&mut self, text: &str) {
        if self.space {
            self.out.push(' ');
        }
        self.out.push_str(text);
        self.space = true;
    }

    fn open(&mut self) {
        if self.space {
            self.out.push(' ');
        }
        self.out.push('(');
        self.space = false;
    }

    fn close(&mut self) {
        self.out.push(')');
        self.space = true;
    }

    fn number(&mut self, n: u64) {
        self.atom(&n.to_string());
    }

    fn boolean(&mut self, b: bool) {
        self.atom(if b { "t" } else { "nil" });
    }

    fn string(&mut self, s: &str) {
        self.open();
        for c in s.chars() {
            self.number(c as u64);
        }
        self.close();
    }

    fn variant(&mut self, name: &'static str, keyword: &'static str) {
        self.open();
        self.atom(keyword);
        *self.seen.entry((name, keyword)).or_insert(0) += 1;
    }
}

/// Write a tree with its comments, and return the text.
pub fn tree_of(tree: &WithComments, w: &mut Writer) -> String {
    w.out.clear();
    w.space = false;
    w_with_comments(tree, w);
    std::mem::take(&mut w.out)
}

fn w_span(x: &Span, w: &mut Writer) {
    let Span { start, end } = x;
    w.open();
    w_position(start, w);
    w_position(end, w);
    w.close();
}

fn w_position(x: &Position, w: &mut Writer) {
    let Position { offset, line, column } = x;
    w.open();
    w.number(*offset as u64);
    w.number(*line as u64);
    w.number(*column as u64);
    w.close();
}

fn w_with_comments(x: &WithComments, w: &mut Writer) {
    let WithComments { ast, comments } = x;
    w.open();
    w_ast(ast, w);
    w.open();
    for item in comments {
        w_comment(item, w);
    }
    w.close();
    w.close();
}

fn w_comment(x: &Comment, w: &mut Writer) {
    let Comment { span, comment } = x;
    w.open();
    w_span(span, w);
    w.string(comment);
    w.close();
}

fn w_ast(x: &Ast, w: &mut Writer) {
    match x {
        Ast::Empty(a0) => {
            w.variant("Ast", ":empty");
            w_span(a0, w);
            w.close();
        }
        Ast::Flags(a0) => {
            w.variant("Ast", ":flags");
            w_set_flags(a0, w);
            w.close();
        }
        Ast::Literal(a0) => {
            w.variant("Ast", ":literal");
            w_literal(a0, w);
            w.close();
        }
        Ast::Dot(a0) => {
            w.variant("Ast", ":dot");
            w_span(a0, w);
            w.close();
        }
        Ast::Assertion(a0) => {
            w.variant("Ast", ":assertion");
            w_assertion(a0, w);
            w.close();
        }
        Ast::ClassUnicode(a0) => {
            w.variant("Ast", ":class-unicode");
            w_class_unicode(a0, w);
            w.close();
        }
        Ast::ClassPerl(a0) => {
            w.variant("Ast", ":class-perl");
            w_class_perl(a0, w);
            w.close();
        }
        Ast::ClassBracketed(a0) => {
            w.variant("Ast", ":class-bracketed");
            w_class_bracketed(a0, w);
            w.close();
        }
        Ast::Repetition(a0) => {
            w.variant("Ast", ":repetition");
            w_repetition(a0, w);
            w.close();
        }
        Ast::Group(a0) => {
            w.variant("Ast", ":group");
            w_group(a0, w);
            w.close();
        }
        Ast::Alternation(a0) => {
            w.variant("Ast", ":alternation");
            w_alternation(a0, w);
            w.close();
        }
        Ast::Concat(a0) => {
            w.variant("Ast", ":concat");
            w_concat(a0, w);
            w.close();
        }
    }
}

fn w_alternation(x: &Alternation, w: &mut Writer) {
    let Alternation { span, asts } = x;
    w.open();
    w_span(span, w);
    w.open();
    for item in asts {
        w_ast(item, w);
    }
    w.close();
    w.close();
}

fn w_concat(x: &Concat, w: &mut Writer) {
    let Concat { span, asts } = x;
    w.open();
    w_span(span, w);
    w.open();
    for item in asts {
        w_ast(item, w);
    }
    w.close();
    w.close();
}

fn w_literal(x: &Literal, w: &mut Writer) {
    let Literal { span, kind, c } = x;
    w.open();
    w_span(span, w);
    w_literal_kind(kind, w);
    w.number(*c as u64);
    w.close();
}

fn w_literal_kind(x: &LiteralKind, w: &mut Writer) {
    match x {
        LiteralKind::Verbatim => {
            w.variant("LiteralKind", ":verbatim");
            w.close();
        }
        LiteralKind::Meta => {
            w.variant("LiteralKind", ":meta");
            w.close();
        }
        LiteralKind::Superfluous => {
            w.variant("LiteralKind", ":superfluous");
            w.close();
        }
        LiteralKind::Octal => {
            w.variant("LiteralKind", ":octal");
            w.close();
        }
        LiteralKind::HexFixed(a0) => {
            w.variant("LiteralKind", ":hex-fixed");
            w_hex_literal_kind(a0, w);
            w.close();
        }
        LiteralKind::HexBrace(a0) => {
            w.variant("LiteralKind", ":hex-brace");
            w_hex_literal_kind(a0, w);
            w.close();
        }
        LiteralKind::Special(a0) => {
            w.variant("LiteralKind", ":special");
            w_special_literal_kind(a0, w);
            w.close();
        }
    }
}

fn w_special_literal_kind(x: &SpecialLiteralKind, w: &mut Writer) {
    let kind = match x {
        SpecialLiteralKind::Bell => ":bell",
        SpecialLiteralKind::FormFeed => ":form-feed",
        SpecialLiteralKind::Tab => ":tab",
        SpecialLiteralKind::LineFeed => ":line-feed",
        SpecialLiteralKind::CarriageReturn => ":carriage-return",
        SpecialLiteralKind::VerticalTab => ":vertical-tab",
        SpecialLiteralKind::Space => ":space",
    };
    w.variant("SpecialLiteralKind", kind);
    w.close();
}

fn w_hex_literal_kind(x: &HexLiteralKind, w: &mut Writer) {
    let kind = match x {
        HexLiteralKind::X => ":x",
        HexLiteralKind::UnicodeShort => ":unicode-short",
        HexLiteralKind::UnicodeLong => ":unicode-long",
    };
    w.variant("HexLiteralKind", kind);
    w.close();
}

fn w_class_perl(x: &ClassPerl, w: &mut Writer) {
    let ClassPerl { span, kind, negated } = x;
    w.open();
    w_span(span, w);
    w_class_perl_kind(kind, w);
    w.boolean(*negated);
    w.close();
}

fn w_class_perl_kind(x: &ClassPerlKind, w: &mut Writer) {
    let kind = match x {
        ClassPerlKind::Digit => ":digit",
        ClassPerlKind::Space => ":space",
        ClassPerlKind::Word => ":word",
    };
    w.variant("ClassPerlKind", kind);
    w.close();
}

fn w_class_ascii(x: &ClassAscii, w: &mut Writer) {
    let ClassAscii { span, kind, negated } = x;
    w.open();
    w_span(span, w);
    w_class_ascii_kind(kind, w);
    w.boolean(*negated);
    w.close();
}

fn w_class_ascii_kind(x: &ClassAsciiKind, w: &mut Writer) {
    let kind = match x {
        ClassAsciiKind::Alnum => ":alnum",
        ClassAsciiKind::Alpha => ":alpha",
        ClassAsciiKind::Ascii => ":ascii",
        ClassAsciiKind::Blank => ":blank",
        ClassAsciiKind::Cntrl => ":cntrl",
        ClassAsciiKind::Digit => ":digit",
        ClassAsciiKind::Graph => ":graph",
        ClassAsciiKind::Lower => ":lower",
        ClassAsciiKind::Print => ":print",
        ClassAsciiKind::Punct => ":punct",
        ClassAsciiKind::Space => ":space",
        ClassAsciiKind::Upper => ":upper",
        ClassAsciiKind::Word => ":word",
        ClassAsciiKind::Xdigit => ":xdigit",
    };
    w.variant("ClassAsciiKind", kind);
    w.close();
}

fn w_class_unicode(x: &ClassUnicode, w: &mut Writer) {
    let ClassUnicode { span, negated, kind } = x;
    w.open();
    w_span(span, w);
    w.boolean(*negated);
    w_class_unicode_kind(kind, w);
    w.close();
}

fn w_class_unicode_kind(x: &ClassUnicodeKind, w: &mut Writer) {
    match x {
        ClassUnicodeKind::OneLetter(a0) => {
            w.variant("ClassUnicodeKind", ":one-letter");
            w.number(*a0 as u64);
            w.close();
        }
        ClassUnicodeKind::Named(a0) => {
            w.variant("ClassUnicodeKind", ":named");
            w.string(a0);
            w.close();
        }
        ClassUnicodeKind::NamedValue { op, name, value } => {
            w.variant("ClassUnicodeKind", ":named-value");
            w_class_unicode_op_kind(op, w);
            w.string(name);
            w.string(value);
            w.close();
        }
    }
}

fn w_class_unicode_op_kind(x: &ClassUnicodeOpKind, w: &mut Writer) {
    let kind = match x {
        ClassUnicodeOpKind::Equal => ":equal",
        ClassUnicodeOpKind::Colon => ":colon",
        ClassUnicodeOpKind::NotEqual => ":not-equal",
    };
    w.variant("ClassUnicodeOpKind", kind);
    w.close();
}

fn w_class_bracketed(x: &ClassBracketed, w: &mut Writer) {
    let ClassBracketed { span, negated, kind } = x;
    w.open();
    w_span(span, w);
    w.boolean(*negated);
    w_class_set(kind, w);
    w.close();
}

fn w_class_set(x: &ClassSet, w: &mut Writer) {
    match x {
        ClassSet::Item(a0) => {
            w.variant("ClassSet", ":item");
            w_class_set_item(a0, w);
            w.close();
        }
        ClassSet::BinaryOp(a0) => {
            w.variant("ClassSet", ":binary-op");
            w_class_set_binary_op(a0, w);
            w.close();
        }
    }
}

fn w_class_set_item(x: &ClassSetItem, w: &mut Writer) {
    match x {
        ClassSetItem::Empty(a0) => {
            w.variant("ClassSetItem", ":empty");
            w_span(a0, w);
            w.close();
        }
        ClassSetItem::Literal(a0) => {
            w.variant("ClassSetItem", ":literal");
            w_literal(a0, w);
            w.close();
        }
        ClassSetItem::Range(a0) => {
            w.variant("ClassSetItem", ":range");
            w_class_set_range(a0, w);
            w.close();
        }
        ClassSetItem::Ascii(a0) => {
            w.variant("ClassSetItem", ":ascii");
            w_class_ascii(a0, w);
            w.close();
        }
        ClassSetItem::Unicode(a0) => {
            w.variant("ClassSetItem", ":unicode");
            w_class_unicode(a0, w);
            w.close();
        }
        ClassSetItem::Perl(a0) => {
            w.variant("ClassSetItem", ":perl");
            w_class_perl(a0, w);
            w.close();
        }
        ClassSetItem::Bracketed(a0) => {
            w.variant("ClassSetItem", ":bracketed");
            w_class_bracketed(a0, w);
            w.close();
        }
        ClassSetItem::Union(a0) => {
            w.variant("ClassSetItem", ":union");
            w_class_set_union(a0, w);
            w.close();
        }
    }
}

fn w_class_set_range(x: &ClassSetRange, w: &mut Writer) {
    let ClassSetRange { span, start, end } = x;
    w.open();
    w_span(span, w);
    w_literal(start, w);
    w_literal(end, w);
    w.close();
}

fn w_class_set_union(x: &ClassSetUnion, w: &mut Writer) {
    let ClassSetUnion { span, items } = x;
    w.open();
    w_span(span, w);
    w.open();
    for item in items {
        w_class_set_item(item, w);
    }
    w.close();
    w.close();
}

fn w_class_set_binary_op(x: &ClassSetBinaryOp, w: &mut Writer) {
    let ClassSetBinaryOp { span, kind, lhs, rhs } = x;
    w.open();
    w_span(span, w);
    w_class_set_binary_op_kind(kind, w);
    w_class_set(lhs, w);
    w_class_set(rhs, w);
    w.close();
}

fn w_class_set_binary_op_kind(x: &ClassSetBinaryOpKind, w: &mut Writer) {
    let kind = match x {
        ClassSetBinaryOpKind::Intersection => ":intersection",
        ClassSetBinaryOpKind::Difference => ":difference",
        ClassSetBinaryOpKind::SymmetricDifference => ":symmetric-difference",
    };
    w.variant("ClassSetBinaryOpKind", kind);
    w.close();
}

fn w_assertion(x: &Assertion, w: &mut Writer) {
    let Assertion { span, kind } = x;
    w.open();
    w_span(span, w);
    w_assertion_kind(kind, w);
    w.close();
}

fn w_assertion_kind(x: &AssertionKind, w: &mut Writer) {
    let kind = match x {
        AssertionKind::StartLine => ":start-line",
        AssertionKind::EndLine => ":end-line",
        AssertionKind::StartText => ":start-text",
        AssertionKind::EndText => ":end-text",
        AssertionKind::WordBoundary => ":word-boundary",
        AssertionKind::NotWordBoundary => ":not-word-boundary",
        AssertionKind::WordBoundaryStart => ":word-boundary-start",
        AssertionKind::WordBoundaryEnd => ":word-boundary-end",
        AssertionKind::WordBoundaryStartAngle => ":word-boundary-start-angle",
        AssertionKind::WordBoundaryEndAngle => ":word-boundary-end-angle",
        AssertionKind::WordBoundaryStartHalf => ":word-boundary-start-half",
        AssertionKind::WordBoundaryEndHalf => ":word-boundary-end-half",
    };
    w.variant("AssertionKind", kind);
    w.close();
}

fn w_repetition(x: &Repetition, w: &mut Writer) {
    let Repetition { span, op, greedy, ast } = x;
    w.open();
    w_span(span, w);
    w_repetition_op(op, w);
    w.boolean(*greedy);
    w_ast(ast, w);
    w.close();
}

fn w_repetition_op(x: &RepetitionOp, w: &mut Writer) {
    let RepetitionOp { span, kind } = x;
    w.open();
    w_span(span, w);
    w_repetition_kind(kind, w);
    w.close();
}

fn w_repetition_kind(x: &RepetitionKind, w: &mut Writer) {
    match x {
        RepetitionKind::ZeroOrOne => {
            w.variant("RepetitionKind", ":zero-or-one");
            w.close();
        }
        RepetitionKind::ZeroOrMore => {
            w.variant("RepetitionKind", ":zero-or-more");
            w.close();
        }
        RepetitionKind::OneOrMore => {
            w.variant("RepetitionKind", ":one-or-more");
            w.close();
        }
        RepetitionKind::Range(a0) => {
            w.variant("RepetitionKind", ":range");
            w_repetition_range(a0, w);
            w.close();
        }
    }
}

fn w_repetition_range(x: &RepetitionRange, w: &mut Writer) {
    match x {
        RepetitionRange::Exactly(a0) => {
            w.variant("RepetitionRange", ":exactly");
            w.number(*a0 as u64);
            w.close();
        }
        RepetitionRange::AtLeast(a0) => {
            w.variant("RepetitionRange", ":at-least");
            w.number(*a0 as u64);
            w.close();
        }
        RepetitionRange::Bounded(a0, a1) => {
            w.variant("RepetitionRange", ":bounded");
            w.number(*a0 as u64);
            w.number(*a1 as u64);
            w.close();
        }
    }
}

fn w_group(x: &Group, w: &mut Writer) {
    let Group { span, kind, ast } = x;
    w.open();
    w_span(span, w);
    w_group_kind(kind, w);
    w_ast(ast, w);
    w.close();
}

fn w_group_kind(x: &GroupKind, w: &mut Writer) {
    match x {
        GroupKind::CaptureIndex(a0) => {
            w.variant("GroupKind", ":capture-index");
            w.number(*a0 as u64);
            w.close();
        }
        GroupKind::CaptureName { starts_with_p, name } => {
            w.variant("GroupKind", ":capture-name");
            w.boolean(*starts_with_p);
            w_capture_name(name, w);
            w.close();
        }
        GroupKind::NonCapturing(a0) => {
            w.variant("GroupKind", ":non-capturing");
            w_flags(a0, w);
            w.close();
        }
    }
}

fn w_capture_name(x: &CaptureName, w: &mut Writer) {
    let CaptureName { span, name, index } = x;
    w.open();
    w_span(span, w);
    w.string(name);
    w.number(*index as u64);
    w.close();
}

fn w_set_flags(x: &SetFlags, w: &mut Writer) {
    let SetFlags { span, flags } = x;
    w.open();
    w_span(span, w);
    w_flags(flags, w);
    w.close();
}

fn w_flags(x: &Flags, w: &mut Writer) {
    let Flags { span, items } = x;
    w.open();
    w_span(span, w);
    w.open();
    for item in items {
        w_flags_item(item, w);
    }
    w.close();
    w.close();
}

fn w_flags_item(x: &FlagsItem, w: &mut Writer) {
    let FlagsItem { span, kind } = x;
    w.open();
    w_span(span, w);
    w_flags_item_kind(kind, w);
    w.close();
}

fn w_flags_item_kind(x: &FlagsItemKind, w: &mut Writer) {
    match x {
        FlagsItemKind::Negation => {
            w.variant("FlagsItemKind", ":negation");
            w.close();
        }
        FlagsItemKind::Flag(a0) => {
            w.variant("FlagsItemKind", ":flag");
            w_flag(a0, w);
            w.close();
        }
    }
}

fn w_flag(x: &Flag, w: &mut Writer) {
    let kind = match x {
        Flag::CaseInsensitive => ":case-insensitive",
        Flag::MultiLine => ":multi-line",
        Flag::DotMatchesNewLine => ":dot-matches-new-line",
        Flag::SwapGreed => ":swap-greed",
        Flag::Unicode => ":unicode",
        Flag::CRLF => ":crlf",
        Flag::IgnoreWhitespace => ":ignore-whitespace",
    };
    w.variant("Flag", kind);
    w.close();
}

/// Every variant of every enum: the type and the keyword.
pub const VARIANTS: [(&str, &str); 96] = [
    ("Ast", ":empty"),
    ("Ast", ":flags"),
    ("Ast", ":literal"),
    ("Ast", ":dot"),
    ("Ast", ":assertion"),
    ("Ast", ":class-unicode"),
    ("Ast", ":class-perl"),
    ("Ast", ":class-bracketed"),
    ("Ast", ":repetition"),
    ("Ast", ":group"),
    ("Ast", ":alternation"),
    ("Ast", ":concat"),
    ("LiteralKind", ":verbatim"),
    ("LiteralKind", ":meta"),
    ("LiteralKind", ":superfluous"),
    ("LiteralKind", ":octal"),
    ("LiteralKind", ":hex-fixed"),
    ("LiteralKind", ":hex-brace"),
    ("LiteralKind", ":special"),
    ("SpecialLiteralKind", ":bell"),
    ("SpecialLiteralKind", ":form-feed"),
    ("SpecialLiteralKind", ":tab"),
    ("SpecialLiteralKind", ":line-feed"),
    ("SpecialLiteralKind", ":carriage-return"),
    ("SpecialLiteralKind", ":vertical-tab"),
    ("SpecialLiteralKind", ":space"),
    ("HexLiteralKind", ":x"),
    ("HexLiteralKind", ":unicode-short"),
    ("HexLiteralKind", ":unicode-long"),
    ("ClassPerlKind", ":digit"),
    ("ClassPerlKind", ":space"),
    ("ClassPerlKind", ":word"),
    ("ClassAsciiKind", ":alnum"),
    ("ClassAsciiKind", ":alpha"),
    ("ClassAsciiKind", ":ascii"),
    ("ClassAsciiKind", ":blank"),
    ("ClassAsciiKind", ":cntrl"),
    ("ClassAsciiKind", ":digit"),
    ("ClassAsciiKind", ":graph"),
    ("ClassAsciiKind", ":lower"),
    ("ClassAsciiKind", ":print"),
    ("ClassAsciiKind", ":punct"),
    ("ClassAsciiKind", ":space"),
    ("ClassAsciiKind", ":upper"),
    ("ClassAsciiKind", ":word"),
    ("ClassAsciiKind", ":xdigit"),
    ("ClassUnicodeKind", ":one-letter"),
    ("ClassUnicodeKind", ":named"),
    ("ClassUnicodeKind", ":named-value"),
    ("ClassUnicodeOpKind", ":equal"),
    ("ClassUnicodeOpKind", ":colon"),
    ("ClassUnicodeOpKind", ":not-equal"),
    ("ClassSet", ":item"),
    ("ClassSet", ":binary-op"),
    ("ClassSetItem", ":empty"),
    ("ClassSetItem", ":literal"),
    ("ClassSetItem", ":range"),
    ("ClassSetItem", ":ascii"),
    ("ClassSetItem", ":unicode"),
    ("ClassSetItem", ":perl"),
    ("ClassSetItem", ":bracketed"),
    ("ClassSetItem", ":union"),
    ("ClassSetBinaryOpKind", ":intersection"),
    ("ClassSetBinaryOpKind", ":difference"),
    ("ClassSetBinaryOpKind", ":symmetric-difference"),
    ("AssertionKind", ":start-line"),
    ("AssertionKind", ":end-line"),
    ("AssertionKind", ":start-text"),
    ("AssertionKind", ":end-text"),
    ("AssertionKind", ":word-boundary"),
    ("AssertionKind", ":not-word-boundary"),
    ("AssertionKind", ":word-boundary-start"),
    ("AssertionKind", ":word-boundary-end"),
    ("AssertionKind", ":word-boundary-start-angle"),
    ("AssertionKind", ":word-boundary-end-angle"),
    ("AssertionKind", ":word-boundary-start-half"),
    ("AssertionKind", ":word-boundary-end-half"),
    ("RepetitionKind", ":zero-or-one"),
    ("RepetitionKind", ":zero-or-more"),
    ("RepetitionKind", ":one-or-more"),
    ("RepetitionKind", ":range"),
    ("RepetitionRange", ":exactly"),
    ("RepetitionRange", ":at-least"),
    ("RepetitionRange", ":bounded"),
    ("GroupKind", ":capture-index"),
    ("GroupKind", ":capture-name"),
    ("GroupKind", ":non-capturing"),
    ("FlagsItemKind", ":negation"),
    ("FlagsItemKind", ":flag"),
    ("Flag", ":case-insensitive"),
    ("Flag", ":multi-line"),
    ("Flag", ":dot-matches-new-line"),
    ("Flag", ":swap-greed"),
    ("Flag", ":unicode"),
    ("Flag", ":crlf"),
    ("Flag", ":ignore-whitespace"),
];
