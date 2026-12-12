// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write what the crate icu_properties of ICU4X says about every code point,
//! in the format of ../../dump.lisp, for comparison with the ACL2 library.
//!
//! This one source file is built by one Cargo package for each version of
//! Unicode (v16.0.0, v17.0.0 and v18.0.0, in this directory), which pins the
//! version of the crate whose data are for that version of Unicode.  Usage:
//!
//!     oracle VERSION > FILE
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode of the data of the
//! crate.  The crate does not say which version its data are for, so the
//! program checks the General_Category of two code points: U+088F, to which
//! Unicode 17.0.0 assigns a character, and U+0558, to which Unicode 18.0.0
//! does.  It stops if they do not have the values of VERSION.
//!
//! The output has a header line and one line for each code point.  Each
//! column is named `property@icu4x`, where the property is a column of
//! dump.lisp, with the same format, except that blk is the name of the
//! Block in the form of PropertyValueAliases.txt (Latin_1_Supplement), as
//! in the output of ../icu-oracle.py; compare.py compares it accordingly.
//! The crate takes code points as numbers, so the surrogates have values
//! too; but the field bemojivs of a surrogate, which cannot be in a string
//! of Rust, is `!`, which means "cannot say".
//!
//! Where the columns come from: every binary property of the module props
//! of the crate, as a set of code points (CodePointSetData); every
//! enumerated property of that module, as a map (CodePointMapData), with
//! the names of the values that the crate gives (PropertyNamesShort and
//! PropertyNamesLong); Script_Extensions (ScriptWithExtensions); and
//! Basic_Emoji (EmojiSetData).  The properties that a version of the crate
//! does not have are left out by the features of its package.

// The crate marks as deprecated the six properties that are not properties
// of Unicode (Case_Sensitive, Segment_Starter and the four inert
// properties), and the conversion of a combining class to its number.
// This program writes them all.
#![allow(deprecated)]

use icu_properties::props::*;
use icu_properties::script::ScriptWithExtensions;
use icu_properties::{
    CodePointMapData, CodePointSetData, CodePointSetDataBorrowed, EmojiSetData,
    PropertyNamesLong, PropertyNamesShort,
};
use std::io::{self, BufWriter, Write};

const MAX_CP: u32 = 0x10FFFF;

fn die(message: &str) -> ! {
    eprintln!("icu4x-oracle: error: {message}");
    std::process::exit(2)
}

/// The binary properties: the column of dump.lisp and the set.
fn binary_properties(
) -> Vec<(&'static str, CodePointSetDataBorrowed<'static>)> {
    #[allow(unused_mut)]
    let mut sets = vec![
        ("alnum", CodePointSetData::new::<Alnum>()),
        ("alpha", CodePointSetData::new::<Alphabetic>()),
        ("ahex", CodePointSetData::new::<AsciiHexDigit>()),
        ("bidic", CodePointSetData::new::<BidiControl>()),
        ("bidim", CodePointSetData::new::<BidiMirrored>()),
        ("blank", CodePointSetData::new::<Blank>()),
        ("ci", CodePointSetData::new::<CaseIgnorable>()),
        ("csens", CodePointSetData::new::<CaseSensitive>()),
        ("cased", CodePointSetData::new::<Cased>()),
        ("cwcf", CodePointSetData::new::<ChangesWhenCasefolded>()),
        ("cwcm", CodePointSetData::new::<ChangesWhenCasemapped>()),
        ("cwl", CodePointSetData::new::<ChangesWhenLowercased>()),
        ("cwkcf", CodePointSetData::new::<ChangesWhenNfkcCasefolded>()),
        ("cwt", CodePointSetData::new::<ChangesWhenTitlecased>()),
        ("cwu", CodePointSetData::new::<ChangesWhenUppercased>()),
        ("dash", CodePointSetData::new::<Dash>()),
        ("di", CodePointSetData::new::<DefaultIgnorableCodePoint>()),
        ("dep", CodePointSetData::new::<Deprecated>()),
        ("dia", CodePointSetData::new::<Diacritic>()),
        ("emoji", CodePointSetData::new::<Emoji>()),
        ("ecomp", CodePointSetData::new::<EmojiComponent>()),
        ("emod", CodePointSetData::new::<EmojiModifier>()),
        ("ebase", CodePointSetData::new::<EmojiModifierBase>()),
        ("epres", CodePointSetData::new::<EmojiPresentation>()),
        ("extpict", CodePointSetData::new::<ExtendedPictographic>()),
        ("ext", CodePointSetData::new::<Extender>()),
        ("fce", CodePointSetData::new::<FullCompositionExclusion>()),
        ("graph", CodePointSetData::new::<Graph>()),
        ("gbase", CodePointSetData::new::<GraphemeBase>()),
        ("gext", CodePointSetData::new::<GraphemeExtend>()),
        ("glink", CodePointSetData::new::<GraphemeLink>()),
        ("hex", CodePointSetData::new::<HexDigit>()),
        ("hyphen", CodePointSetData::new::<Hyphen>()),
        ("idc", CodePointSetData::new::<IdContinue>()),
        ("ids", CodePointSetData::new::<IdStart>()),
        ("ideo", CodePointSetData::new::<Ideographic>()),
        ("idsbin", CodePointSetData::new::<IdsBinaryOperator>()),
        ("idstri", CodePointSetData::new::<IdsTrinaryOperator>()),
        ("jc", CodePointSetData::new::<JoinControl>()),
        ("loe", CodePointSetData::new::<LogicalOrderException>()),
        ("lower", CodePointSetData::new::<Lowercase>()),
        ("math", CodePointSetData::new::<Math>()),
        ("nfci", CodePointSetData::new::<NfcInert>()),
        ("nfdi", CodePointSetData::new::<NfdInert>()),
        ("nfkci", CodePointSetData::new::<NfkcInert>()),
        ("nfkdi", CodePointSetData::new::<NfkdInert>()),
        ("nchar", CodePointSetData::new::<NoncharacterCodePoint>()),
        ("psyn", CodePointSetData::new::<PatternSyntax>()),
        ("pws", CodePointSetData::new::<PatternWhiteSpace>()),
        ("pcm", CodePointSetData::new::<PrependedConcatenationMark>()),
        ("print", CodePointSetData::new::<Print>()),
        ("qmark", CodePointSetData::new::<QuotationMark>()),
        ("radical", CodePointSetData::new::<Radical>()),
        ("ri", CodePointSetData::new::<RegionalIndicator>()),
        ("segst", CodePointSetData::new::<SegmentStarter>()),
        ("sterm", CodePointSetData::new::<SentenceTerminal>()),
        ("sd", CodePointSetData::new::<SoftDotted>()),
        ("term", CodePointSetData::new::<TerminalPunctuation>()),
        ("uideo", CodePointSetData::new::<UnifiedIdeograph>()),
        ("upper", CodePointSetData::new::<Uppercase>()),
        ("vs", CodePointSetData::new::<VariationSelector>()),
        ("wspace", CodePointSetData::new::<WhiteSpace>()),
        ("xdigit", CodePointSetData::new::<Xdigit>()),
        ("xidc", CodePointSetData::new::<XidContinue>()),
        ("xids", CodePointSetData::new::<XidStart>()),
    ];
    #[cfg(feature = "have-newer-binary-properties")]
    sets.extend([
        ("icmc", CodePointSetData::new::<IdCompatMathContinue>()),
        ("icms", CodePointSetData::new::<IdCompatMathStart>()),
        ("idsun", CodePointSetData::new::<IdsUnaryOperator>()),
        ("mcm", CodePointSetData::new::<ModifierCombiningMark>()),
    ]);
    sets
}

/// The columns of the enumerated properties, in the order in which
/// `enumerated` writes them.
fn enumerated_columns() -> Vec<&'static str> {
    #[allow(unused_mut)]
    let mut columns = vec![
        "ccc", "gc", "sc", "scx", "bc", "gcb", "incb", "wb", "sb", "eaw", "jt",
        "lb", "vo", "hst", "insc", "bmg", "bpt",
    ];
    #[cfg(feature = "have-joining-group")]
    columns.push("jg");
    #[cfg(feature = "have-numeric-type")]
    columns.push("nt");
    #[cfg(feature = "have-block")]
    columns.push("blk");
    columns
}

fn name(found: Option<&'static str>, what: &str, cp: u32) -> &'static str {
    match found {
        Some(name) => name,
        None => die(&format!("no name for the {what} of U+{cp:04X}")),
    }
}

fn main() -> io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        die("usage: oracle VERSION");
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
    eprintln!(
        "icu4x-oracle: the data of icu_properties are for Unicode {version}"
    );

    let binary = binary_properties();
    let gc_names = PropertyNamesShort::<GeneralCategory>::new();
    let ccc = CodePointMapData::<CanonicalCombiningClass>::new();
    let script_names = PropertyNamesShort::<Script>::new();
    let scripts = ScriptWithExtensions::new();
    let bc = CodePointMapData::<BidiClass>::new();
    let bc_names = PropertyNamesShort::<BidiClass>::new();
    let gcb = CodePointMapData::<GraphemeClusterBreak>::new();
    let gcb_names = PropertyNamesLong::<GraphemeClusterBreak>::new();
    let incb = CodePointMapData::<IndicConjunctBreak>::new();
    let wb = CodePointMapData::<WordBreak>::new();
    let wb_names = PropertyNamesLong::<WordBreak>::new();
    let sb = CodePointMapData::<SentenceBreak>::new();
    let sb_names = PropertyNamesLong::<SentenceBreak>::new();
    let eaw = CodePointMapData::<EastAsianWidth>::new();
    let eaw_names = PropertyNamesShort::<EastAsianWidth>::new();
    let jt = CodePointMapData::<JoiningType>::new();
    let jt_names = PropertyNamesShort::<JoiningType>::new();
    let lb = CodePointMapData::<LineBreak>::new();
    let lb_names = PropertyNamesShort::<LineBreak>::new();
    let vo = CodePointMapData::<VerticalOrientation>::new();
    let vo_names = PropertyNamesShort::<VerticalOrientation>::new();
    let hst = CodePointMapData::<HangulSyllableType>::new();
    let hst_names = PropertyNamesShort::<HangulSyllableType>::new();
    let insc = CodePointMapData::<IndicSyllabicCategory>::new();
    let insc_names = PropertyNamesLong::<IndicSyllabicCategory>::new();
    let bmg = CodePointMapData::<BidiMirroringGlyph>::new();
    #[cfg(feature = "have-joining-group")]
    let jg = CodePointMapData::<JoiningGroup>::new();
    #[cfg(feature = "have-joining-group")]
    let jg_names = PropertyNamesLong::<JoiningGroup>::new();
    #[cfg(feature = "have-numeric-type")]
    let nt = CodePointMapData::<NumericType>::new();
    #[cfg(feature = "have-numeric-type")]
    let nt_names = PropertyNamesLong::<NumericType>::new();
    #[cfg(feature = "have-block")]
    let blk = CodePointMapData::<Block>::new();
    #[cfg(feature = "have-block")]
    let blk_names = PropertyNamesLong::<Block>::new();
    let basic_emoji = EmojiSetData::new::<BasicEmoji>();

    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    write!(out, "#cp")?;
    for (column, _) in &binary {
        write!(out, ";{column}@icu4x")?;
    }
    for column in enumerated_columns() {
        write!(out, ";{column}@icu4x")?;
    }
    writeln!(out, ";bemoji@icu4x;bemojivs@icu4x")?;

    for cp in 0..=MAX_CP {
        write!(out, "{cp}")?;
        for (_, set) in &binary {
            write!(out, ";{}", u8::from(set.contains32(cp)))?;
        }
        write!(out, ";{}", ccc.get32(cp).to_icu4c_value())?;
        write!(out, ";{}", name(gc_names.get(gc.get32(cp)), "gc", cp))?;
        let script = scripts.get_script_val32(cp);
        write!(out, ";{}", name(script_names.get(script), "sc", cp))?;
        let mut extensions: Vec<&str> = scripts
            .get_script_extensions_val32(cp)
            .iter()
            .map(|script| name(script_names.get(script), "scx", cp))
            .collect();
        extensions.sort_unstable();
        write!(out, ";{}", extensions.join(" "))?;
        write!(out, ";{}", name(bc_names.get(bc.get32(cp)), "bc", cp))?;
        write!(out, ";{}", name(gcb_names.get(gcb.get32(cp)), "gcb", cp))?;
        let incb_value = incb.get32(cp);
        let incb_name = if incb_value == IndicConjunctBreak::None {
            "None"
        } else if incb_value == IndicConjunctBreak::Linker {
            "Linker"
        } else if incb_value == IndicConjunctBreak::Consonant {
            "Consonant"
        } else if incb_value == IndicConjunctBreak::Extend {
            "Extend"
        } else {
            die(&format!("unknown Indic_Conjunct_Break at U+{cp:04X}"))
        };
        write!(out, ";{incb_name}")?;
        write!(out, ";{}", name(wb_names.get(wb.get32(cp)), "wb", cp))?;
        write!(out, ";{}", name(sb_names.get(sb.get32(cp)), "sb", cp))?;
        write!(out, ";{}", name(eaw_names.get(eaw.get32(cp)), "eaw", cp))?;
        write!(out, ";{}", name(jt_names.get(jt.get32(cp)), "jt", cp))?;
        write!(out, ";{}", name(lb_names.get(lb.get32(cp)), "lb", cp))?;
        write!(out, ";{}", name(vo_names.get(vo.get32(cp)), "vo", cp))?;
        write!(out, ";{}", name(hst_names.get(hst.get32(cp)), "hst", cp))?;
        write!(out, ";{}", name(insc_names.get(insc.get32(cp)), "insc", cp))?;
        let mirroring = bmg.get32(cp);
        match mirroring.mirroring_glyph {
            Some(glyph) => write!(out, ";{}", u32::from(glyph))?,
            None => write!(out, ";-")?,
        }
        let bracket = match mirroring.paired_bracket_type {
            BidiPairedBracketType::Open => "o",
            BidiPairedBracketType::Close => "c",
            BidiPairedBracketType::None => "n",
            _ => die(&format!(
                "unknown Bidi_Paired_Bracket_Type at U+{cp:04X}"
            )),
        };
        write!(out, ";{bracket}")?;
        #[cfg(feature = "have-joining-group")]
        write!(out, ";{}", name(jg_names.get(jg.get32(cp)), "jg", cp))?;
        #[cfg(feature = "have-numeric-type")]
        write!(out, ";{}", name(nt_names.get(nt.get32(cp)), "nt", cp))?;
        #[cfg(feature = "have-block")]
        write!(out, ";{}", name(blk_names.get(blk.get32(cp)), "blk", cp))?;
        write!(out, ";{}", u8::from(basic_emoji.contains32(cp)))?;
        match char::from_u32(cp) {
            Some(c) => {
                let mut text = String::new();
                text.push(c);
                text.push('\u{FE0F}');
                write!(out, ";{}", u8::from(basic_emoji.contains_str(&text)))?;
            }
            None => write!(out, ";!")?,
        }
        writeln!(out)?;
    }
    out.flush()
}
