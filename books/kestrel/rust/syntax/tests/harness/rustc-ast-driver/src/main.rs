// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the syntax tree that the parser of rustc 1.87.0 or 1.100.0 makes
//! of a source file, as an S-expression.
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
//! Every type of the tree is written by a declaration that names all its
//! fields, or all its variants with their arguments.  The declarations
//! expand to patterns without `..` and to matches without a catch-all arm,
//! so the compiler rejects a declaration that forgets a field or a variant,
//! or that names one that the type does not have.
//!
//! The types of the tree differ from one version of rustc to the next, so
//! their declarations are in a file for each version, `ast_1_87_0.rs` and
//! `ast_1_100_0.rs`.  The build script (`build.rs`) picks the file of the
//! version of the compiler that builds the program, which is the version
//! whose libraries the program is linked with.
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

#[cfg(rustc_1_87_0)]
use rustc_ast::ptr::P;
use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_span::source_map::SourceMap;
#[cfg(rustc_1_87_0)]
use rustc_span::source_map::Spanned;
#[cfg(rustc_1_100_0)]
use rustc_span::Spanned;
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

// An interned byte string, which rustc 1.100.0 has where rustc 1.87.0 has
// the bytes (Arc<[u8]>): its bytes, as rustc's debug code prints them.
#[cfg(rustc_1_100_0)]
impl Sx for rustc_span::ByteSymbol {
    fn sx(&self, o: &mut Out<'_>) {
        self.as_byte_str().sx(o);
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

// The expansion of a macro, which a node of an unstable feature of
// rustc 1.100.0 records (the delegation of a list of functions): only
// macro expansion makes one.
#[cfg(rustc_1_100_0)]
impl Sx for rustc_span::LocalExpnId {
    fn sx(&self, o: &mut Out<'_>) {
        o.leaf(":int", self.as_u32());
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

// The pointer of rustc 1.87.0's tree, which rustc 1.100.0 replaced by Box.
#[cfg(rustc_1_87_0)]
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

// The declarations of the types of rustc's tree, for the version of the
// compiler that builds the program (see build.rs).

#[cfg(rustc_1_87_0)]
#[path = "ast_1_87_0.rs"]
mod types;

#[cfg(rustc_1_100_0)]
#[path = "ast_1_100_0.rs"]
mod types;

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

#[cfg(rustc_1_87_0)]
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let code =
        rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut Export));
    std::process::exit(code)
}

#[cfg(rustc_1_100_0)]
fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().collect();
    rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut Export))
}
