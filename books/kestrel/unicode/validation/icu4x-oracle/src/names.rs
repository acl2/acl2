// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the names that the crate icu_properties of ICU4X gives to the
//! values of its enumerated properties, and what its parsers make of
//! names, for comparison with the ACL2 library: see the book
//! compare-property-names in the directory above, and the section
//! "Validation" of ../../README.md.
//!
//! This source file is built by the Cargo packages of this directory, one
//! for each version of Unicode, as the program `names`.  Usage:
//!
//!     names VERSION [FILE] > OUTPUT
//!
//! VERSION must be the version of Unicode of the data of the crate, which
//! the program checks as the program `oracle` does (see main.rs).  FILE, if
//! given, has lines of the form `PROPERTY NAME`, where PROPERTY is the
//! short name of a property as PropertyValueAliases.txt writes it; the book
//! compare-property-names writes such a file, with every alias of the
//! library and names that match one loosely.
//!
//! The output is one ACL2 object, a list of cases:
//!
//!   (:names PROPERTY number short long)
//!       a value of the property, with a number that tells it apart, and
//!       the names that PropertyNamesShort and PropertyNamesLong give it
//!   (:parse PROPERTY name strict loose)
//!       the short names of the values that get_strict and get_loose of
//!       PropertyParser find for the name, each nil if none is found
//!   (:group name strict loose)
//!       whether get_strict and get_loose of the parser of
//!       GeneralCategoryGroup find a group for the name (t or nil)
//!
//! The cases :names are for every value with names: the program goes
//! through the numbers that the crate makes values from (for blk, through
//! the blocks of the code points, each with its first code point).  The
//! cases :parse are for the two names of each of these values, each in
//! ten forms (as it is, in small and in capital letters, with spaces or
//! hyphens for the underscores, without the underscores, with white space
//! around it, after `is` and after `Is_`, and with a letter added), and
//! for the names of FILE.  The cases :group are for the names of FILE
//! whose property is gc.
//!
//! The properties are those whose types have names in the crate: bc, ea,
//! gc, GCB, hst, InSC, jt, lb, sc, SB, vo and WB, and InCB, jg, nt and blk
//! in the versions of the crate that have them with names.

// The crate marks as deprecated the conversion of a number to a value of
// a property.  This program uses it to go through the values.
#![allow(deprecated)]

use icu_properties::props::*;
use icu_properties::{
    CodePointMapData, PropertyNamesLong, PropertyNamesShort, PropertyParser,
};
use std::io::{self, BufWriter, Write};

fn die(message: &str) -> ! {
    eprintln!("names: error: {message}");
    std::process::exit(2)
}

/// A string of ACL2.  The names have no quotation marks or backslashes.
fn lisp(text: &str) -> String {
    if text.contains('"') || text.contains('\\') || !text.is_ascii() {
        die(&format!("a name that cannot be written: {text:?}"));
    }
    format!("\"{text}\"")
}

fn variants(name: &str) -> Vec<String> {
    vec![
        name.to_string(),
        name.to_ascii_lowercase(),
        name.to_ascii_uppercase(),
        name.replace('_', " "),
        name.replace('_', "-"),
        name.replace('_', ""),
        format!(" {name}\t"),
        format!("is{name}"),
        format!("Is_{name}"),
        format!("{name}x"),
    ]
}

macro_rules! property {
    ($out:expr, $extra:expr, $name:literal, $ty:ty, $from:expr) => {{
        let short = PropertyNamesShort::<$ty>::new();
        let long = PropertyNamesLong::<$ty>::new();
        let parser = PropertyParser::<$ty>::new();
        let mut inputs: Vec<String> = Vec::new();
        let values: Vec<(u32, $ty)> = $from;
        for (number, value) in values {
            let (Some(s), Some(l)) = (short.get(value), long.get(value))
            else {
                continue;
            };
            writeln!(
                $out,
                " (:names {} {number} {} {})",
                lisp($name),
                lisp(s),
                lisp(l)
            )?;
            inputs.extend(variants(s));
            inputs.extend(variants(l));
        }
        for (property, name) in $extra {
            if property == $name {
                inputs.push(name.clone());
            }
        }
        for input in &inputs {
            let strict = parser.get_strict(input).and_then(|v| short.get(v));
            let loose = parser.get_loose(input).and_then(|v| short.get(v));
            writeln!(
                $out,
                " (:parse {} {} {} {})",
                lisp($name),
                lisp(input),
                strict.map_or("nil".to_string(), lisp),
                loose.map_or("nil".to_string(), lisp)
            )?;
        }
    }};
}

/// The values that a function makes from the numbers 0 to 255.
fn from_u8<T>(make: fn(u8) -> T) -> Vec<(u32, T)> {
    (0..=255u8).map(|number| (number as u32, make(number))).collect()
}

fn main() -> io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 && args.len() != 3 {
        die("usage: names VERSION [FILE]");
    }
    let version = args[1].as_str();

    let gc = CodePointMapData::<GeneralCategory>::new();
    let assigned = |cp: u32| gc.get32(cp) != GeneralCategory::Unassigned;
    let data_version = match (assigned(0x088F), assigned(0x0558)) {
        (false, false) => "16.0.0",
        (true, false) => "17.0.0",
        (true, true) => "18.0.0",
        (false, true) => die("the data are of no version that is known here"),
    };
    if version != data_version {
        die(&format!(
            "the data of the crate are for Unicode {data_version}, \
             not {version}"
        ));
    }

    let mut extra: Vec<(String, String)> = Vec::new();
    if let Some(file) = args.get(2) {
        let text = std::fs::read_to_string(file)
            .unwrap_or_else(|_| die("cannot read FILE"));
        for line in text.lines() {
            // The name can have spaces, and can be empty.
            let Some((property, name)) = line.split_once(' ') else {
                die("a line of FILE without a space");
            };
            extra.push((property.to_string(), name.to_string()));
        }
    }

    let out = io::stdout();
    let mut out = BufWriter::new(out.lock());
    writeln!(out, "(")?;

    property!(
        out,
        &extra,
        "bc",
        BidiClass,
        from_u8(BidiClass::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "ea",
        EastAsianWidth,
        from_u8(EastAsianWidth::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "gc",
        GeneralCategory,
        GeneralCategory::ALL_VALUES
            .iter()
            .map(|&value| (value as u32, value))
            .collect()
    );
    property!(
        out,
        &extra,
        "GCB",
        GraphemeClusterBreak,
        from_u8(GraphemeClusterBreak::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "hst",
        HangulSyllableType,
        from_u8(HangulSyllableType::from_icu4c_value)
    );
    #[cfg(feature = "have-indic-conjunct-break-names")]
    property!(
        out,
        &extra,
        "InCB",
        IndicConjunctBreak,
        from_u8(IndicConjunctBreak::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "InSC",
        IndicSyllabicCategory,
        from_u8(IndicSyllabicCategory::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "jt",
        JoiningType,
        from_u8(JoiningType::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "lb",
        LineBreak,
        from_u8(LineBreak::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "sc",
        Script,
        (0..=65535u16)
            .map(|number| (number as u32, Script::from_icu4c_value(number)))
            .collect()
    );
    property!(
        out,
        &extra,
        "SB",
        SentenceBreak,
        from_u8(SentenceBreak::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "vo",
        VerticalOrientation,
        from_u8(VerticalOrientation::from_icu4c_value)
    );
    property!(
        out,
        &extra,
        "WB",
        WordBreak,
        from_u8(WordBreak::from_icu4c_value)
    );
    #[cfg(feature = "have-joining-group")]
    property!(
        out,
        &extra,
        "jg",
        JoiningGroup,
        from_u8(JoiningGroup::from_icu4c_value)
    );
    #[cfg(feature = "have-numeric-type")]
    property!(
        out,
        &extra,
        "nt",
        NumericType,
        from_u8(NumericType::from_icu4c_value)
    );
    #[cfg(feature = "have-block")]
    property!(out, &extra, "blk", Block, {
        // The crate makes no block from a number: the blocks are those of
        // the code points, each with its first code point as its number.
        let blocks = CodePointMapData::<Block>::new();
        let mut values: Vec<(u32, Block)> = Vec::new();
        for cp in 0..=0x10FFFFu32 {
            let block = blocks.get32(cp);
            if values.last().map(|&(_, last)| last) != Some(block)
                && !values.iter().any(|&(_, seen)| seen == block)
            {
                values.push((cp, block));
            }
        }
        values
    });

    let groups = PropertyParser::<GeneralCategoryGroup>::new();
    for (property, name) in &extra {
        if property == "gc" {
            writeln!(
                out,
                " (:group {} {} {})",
                lisp(name),
                if groups.get_strict(name).is_some() { "t" } else { "nil" },
                if groups.get_loose(name).is_some() { "t" } else { "nil" }
            )?;
        }
    }

    writeln!(out, ")")?;
    Ok(())
}
