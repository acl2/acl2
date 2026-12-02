// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Run test inputs through rustc's lexer, the crate rustc_lexer of rustc
//! 1.87.0, and turn its tokens into those that rustc 1.87.0's parser gets.
//!
//! usage: rustc-lexer-driver TESTS OUT --edition 2021|2024 [CATEGORY...]
//!
//! TESTS is a JSON file holding a list of {"id": str, "text": str}, and
//! OUT is a JSON file; or TESTS is a directory of such files (those that
//! gen_tests.py writes), and OUT is a directory, which gets a file for each
//! of them (or for each named category).  A file of results maps each id to
//! {"errs": [str], "n": int, "deep": int, "toks": [[start, end, kind, suffix, hashes]]}.
//!
//! "toks" are the tokens, whitespace and comments included: the code-point
//! offsets of the start and the end of each in the input (end exclusive);
//! its kind (see `lex`); for a literal, the offset where its suffix starts
//! (its end if it has none); and for a raw string literal, its number of
//! `#`.  As to_acl2.py and the probe of run_rustc.py do, a line feed is
//! appended to the input, and then each CR LF pair is replaced by LF.
//!
//! rustc_lexer marks errors on its tokens instead of rejecting the input.
//! "errs" lists the errors that rustc reports from the kinds of the tokens
//! alone; rustc finds others in the text of tokens (escapes, the digits of
//! a number, a carriage return in a doc comment) and in the delimiters.
//! "n" is the number of top-level token trees, and "deep" the number of
//! all the tokens, as run_rustc.py counts them without and with --deep.

use ra_ap_rustc_lexer::{Base, Cursor, DocStyle, LiteralKind as L, TokenKind as K};
use std::collections::BTreeMap;

struct Tok {
    start: usize,
    end: usize,
    kind: String,
    suffix: Option<usize>,
    hashes: Option<u8>,
    punct: Option<String>,
    trivia: bool,
}

fn doc(style: DocStyle, form: &str) -> String {
    match style {
        DocStyle::Outer => format!("doc-outer-{form}"),
        DocStyle::Inner => format!("doc-inner-{form}"),
    }
}

fn int_kind(base: Base) -> &'static str {
    match base {
        Base::Binary => "int-bin",
        Base::Octal => "int-oct",
        Base::Decimal => "int-dec",
        Base::Hexadecimal => "int-hex",
    }
}

// Symbol::can_be_raw at 1.87.0 (rustc_span/src/symbol.rs),
// on the names that an identifier can have:
// not `_`, and not a keyword that can be a path segment.
// (rustc applies it to the NFC form of the name;
// no name changes into one of these under NFC.)
fn can_be_raw(name: &str) -> bool {
    !matches!(name, "_" | "super" | "self" | "Self" | "crate")
}

// Token::glue at 1.87.0 (rustc_ast/src/token.rs), on punctuation.
fn glue(a: &str, b: &str) -> Option<&'static str> {
    Some(match (a, b) {
        ("=", "=") => "==",
        ("=", ">") => "=>",
        ("<", "=") => "<=",
        ("<", "<") => "<<",
        ("<", "<=") => "<<=",
        ("<", "-") => "<-",
        (">", "=") => ">=",
        (">", ">") => ">>",
        (">", ">=") => ">>=",
        ("!", "=") => "!=",
        ("+", "=") => "+=",
        ("-", "=") => "-=",
        ("-", ">") => "->",
        ("*", "=") => "*=",
        ("/", "=") => "/=",
        ("%", "=") => "%=",
        ("^", "=") => "^=",
        ("&", "=") => "&=",
        ("&", "&") => "&&",
        ("|", "=") => "|=",
        ("|", "|") => "||",
        ("<<", "=") => "<<=",
        (">>", "=") => ">>=",
        (".", ".") => "..",
        (".", "..") => "...",
        ("..", ".") => "...",
        ("..", "=") => "..=",
        (":", ":") => "::",
        _ => return None,
    })
}

// The tokens of rustc_lexer, with the steps of rustc's lexer above it
// (rustc_parse/src/lexer/mod.rs at 1.87.0) that change the tokens
// of an input that rustc accepts in edition 2021 or 2024.
// There is one: a reserved guard, `#"` or `##`,
// which is an error in edition 2024,
// and of which rustc takes the `#` alone in edition 2021,
// lexing again after it.
// (rustc also splits c-strings, raw lifetimes, and unknown prefixes
// in the editions before 2021, and rejects unknown prefixes from 2021 on.)
//
// The kinds are: whitespace, line-comment, block-comment;
// doc-outer-line, doc-inner-line, doc-outer-block, doc-inner-block;
// ident (an identifier or a keyword: rustc_lexer does not tell them apart),
// raw-ident, lifetime, raw-lifetime;
// int-dec, int-bin, int-oct, int-hex, float, char, byte,
// str, byte-str, c-str, raw-str, raw-byte-str, raw-c-str;
// punct (`_` included, which rustc_lexer lexes as an identifier),
// open-delim, close-delim; and error.
fn lex(src: &str, e2024: bool) -> (Vec<Tok>, Vec<String>) {
    let mut toks: Vec<Tok> = Vec::new();
    let mut errs = Vec::new();
    let mut pos = 0usize;
    let mut cursor = Cursor::new(src);
    loop {
        let before = cursor.as_str();
        let t = cursor.advance_token();
        if t.kind == K::Eof {
            break;
        }
        let start = pos;
        let mut end = pos + t.len as usize;
        let text = &src[start..end];
        let (mut suffix, mut hashes, mut punct, mut trivia) = (None, None, None, false);
        let mut err = |e: &str| errs.push(format!("{e} at byte {start}"));
        let kind: String = match t.kind {
            K::Whitespace => {
                trivia = true;
                "whitespace".into()
            }
            K::LineComment { doc_style: None } => {
                trivia = true;
                "line-comment".into()
            }
            K::BlockComment { doc_style: None, terminated } => {
                if !terminated {
                    err("unterminated block comment");
                }
                trivia = true;
                "block-comment".into()
            }
            K::LineComment { doc_style: Some(s) } => doc(s, "line"),
            K::BlockComment { doc_style: Some(s), terminated } => {
                if !terminated {
                    err("unterminated block doc comment");
                }
                doc(s, "block")
            }
            K::Ident if text == "_" => {
                punct = Some("_".to_string());
                "punct".into()
            }
            K::Ident => "ident".into(),
            K::RawIdent => {
                if !can_be_raw(&text[2..]) {
                    err("cannot be a raw identifier");
                }
                "raw-ident".into()
            }
            K::Lifetime { starts_with_number } => {
                if starts_with_number {
                    err("lifetime starting with a number");
                }
                "lifetime".into()
            }
            K::RawLifetime => {
                if !can_be_raw(&text[3..]) {
                    err("cannot be a raw lifetime");
                }
                "raw-lifetime".into()
            }
            K::GuardedStrPrefix if e2024 => {
                err("reserved guard");
                "error".into()
            }
            K::GuardedStrPrefix => {
                end = start + 1;
                cursor = Cursor::new(&before[1..]);
                punct = Some("#".to_string());
                "punct".into()
            }
            K::Literal { kind, suffix_start } => {
                let s = start + suffix_start as usize;
                suffix = Some(s);
                if &src[s..end] == "_" {
                    err("underscore suffix");
                }
                let mut terminated = |ok: bool| {
                    if !ok {
                        err("unterminated literal");
                    }
                };
                match kind {
                    L::Int { base, empty_int } => {
                        if empty_int {
                            err("no digits");
                        }
                        int_kind(base).into()
                    }
                    L::Float { base, empty_exponent } => {
                        if empty_exponent {
                            err("no digits in the exponent");
                        }
                        if base != Base::Decimal {
                            err("float literal with a radix");
                        }
                        "float".into()
                    }
                    L::Char { terminated: ok } => {
                        terminated(ok);
                        "char".into()
                    }
                    L::Byte { terminated: ok } => {
                        terminated(ok);
                        "byte".into()
                    }
                    L::Str { terminated: ok } => {
                        terminated(ok);
                        "str".into()
                    }
                    L::ByteStr { terminated: ok } => {
                        terminated(ok);
                        "byte-str".into()
                    }
                    L::CStr { terminated: ok } => {
                        terminated(ok);
                        "c-str".into()
                    }
                    L::RawStr { n_hashes } | L::RawByteStr { n_hashes } | L::RawCStr { n_hashes } => {
                        if n_hashes.is_none() {
                            err("invalid raw string literal");
                        }
                        hashes = n_hashes;
                        match kind {
                            L::RawStr { .. } => "raw-str".into(),
                            L::RawByteStr { .. } => "raw-byte-str".into(),
                            _ => "raw-c-str".into(),
                        }
                    }
                }
            }
            K::UnknownPrefix => {
                err("unknown prefix");
                "error".into()
            }
            K::UnknownPrefixLifetime => {
                err("unknown prefix of a lifetime");
                "error".into()
            }
            K::InvalidIdent => {
                err("identifier with an emoji");
                "error".into()
            }
            K::Unknown => {
                err("unknown start of a token");
                "error".into()
            }
            K::OpenParen | K::OpenBrace | K::OpenBracket => "open-delim".into(),
            K::CloseParen | K::CloseBrace | K::CloseBracket => "close-delim".into(),
            K::Semi | K::Comma | K::Dot | K::At | K::Pound | K::Tilde | K::Question | K::Colon
            | K::Dollar | K::Eq | K::Bang | K::Lt | K::Gt | K::Minus | K::And | K::Or | K::Plus
            | K::Star | K::Slash | K::Caret | K::Percent => {
                punct = Some(text.to_string());
                "punct".into()
            }
            K::Eof => unreachable!(),
        };
        toks.push(Tok { start, end, kind, suffix, hashes, punct, trivia });
        pos = end;
    }
    (join(toks), errs)
}

// Join punctuation as rustc's token-tree reader does
// (rustc_parse/src/lexer/tokentrees.rs at 1.87.0, `bump`):
// a token is glued to the one before it
// unless whitespace or a comment that is not a doc comment
// comes between them.
fn join(toks: Vec<Tok>) -> Vec<Tok> {
    let mut out: Vec<Tok> = Vec::new();
    let mut last: Option<usize> = None;
    let mut spaced = true;
    for t in toks {
        if t.trivia {
            spaced = true;
            out.push(t);
            continue;
        }
        if !spaced {
            if let Some(i) = last {
                if let (Some(a), Some(b)) = (&out[i].punct, &t.punct) {
                    if let Some(g) = glue(a, b) {
                        out[i].punct = Some(g.to_string());
                        out[i].end = t.end;
                        continue;
                    }
                }
            }
        }
        spaced = false;
        last = Some(out.len());
        out.push(t);
    }
    out
}

fn run_one(text: &str, e2024: bool) -> serde_json::Value {
    let src = format!("{text}\n").replace("\r\n", "\n");
    let (toks, errs) = lex(&src, e2024);
    let mut cp = vec![0usize; src.len() + 1];
    let mut n = 0;
    for (i, (b, _)) in src.char_indices().enumerate() {
        cp[b] = i;
        n = i + 1;
    }
    cp[src.len()] = n;
    let (mut top, mut deep, mut depth) = (0usize, 0usize, 0usize);
    let mut out = Vec::new();
    for t in &toks {
        if !t.trivia {
            match t.kind.as_str() {
                "close-delim" => depth = depth.saturating_sub(1),
                k => {
                    // rustc turns a doc comment into the tokens of an attribute.
                    let (trees, tokens) = match k {
                        "doc-outer-line" | "doc-outer-block" => (2, 5),
                        "doc-inner-line" | "doc-inner-block" => (3, 6),
                        _ => (1, 1),
                    };
                    if depth == 0 {
                        top += trees;
                    }
                    deep += tokens;
                    if k == "open-delim" {
                        depth += 1;
                    }
                }
            }
        }
        out.push(serde_json::json!([
            cp[t.start],
            cp[t.end],
            t.kind,
            t.suffix.map(|s| cp[s]),
            t.hashes
        ]));
    }
    serde_json::json!({"errs": errs, "n": top, "deep": deep, "toks": out})
}

fn run_file(path: &str, e2024: bool) -> (BTreeMap<String, serde_json::Value>, usize) {
    let tests: Vec<serde_json::Value> =
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let mut out = BTreeMap::new();
    for t in &tests {
        out.insert(
            t["id"].as_str().unwrap().to_string(),
            run_one(t["text"].as_str().unwrap(), e2024),
        );
    }
    (out, tests.len())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 5 || args[3] != "--edition" || !matches!(args[4].as_str(), "2021" | "2024") {
        eprintln!("usage: rustc-lexer-driver TESTS OUT --edition 2021|2024 [CATEGORY...]");
        std::process::exit(2);
    }
    let (tests, out_path, e2024, cats) = (&args[1], &args[2], args[4] == "2024", &args[5..]);
    if std::path::Path::new(tests).is_file() {
        let (out, n) = run_file(tests, e2024);
        std::fs::write(out_path, serde_json::to_string(&out).unwrap()).unwrap();
        println!("{tests}: {n} tests");
        return;
    }
    std::fs::create_dir_all(out_path).unwrap();
    let mut names: Vec<String> = std::fs::read_dir(tests)
        .unwrap()
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .filter(|f| f.ends_with(".json"))
        .filter(|f| cats.is_empty() || cats.iter().any(|c| *f == format!("{c}.json")))
        .collect();
    names.sort();
    for name in names {
        let (out, n) = run_file(&format!("{tests}/{name}"), e2024);
        std::fs::write(format!("{out_path}/{name}"), serde_json::to_string(&out).unwrap())
            .unwrap();
        println!("{name}: {n} tests");
    }
}
