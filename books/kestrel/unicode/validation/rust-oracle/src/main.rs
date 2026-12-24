// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write what the Unicode crates that rustc uses say about every code point,
//! in the format of ../../dump.lisp, for comparison with the ACL2 library.
//!
//! This one source file is built by one Cargo package for each version of
//! Unicode (v16.0.0, v17.0.0 and so on, in this directory), which pins the
//! versions of the crates that implement that version of Unicode.  Usage:
//!
//!     oracle VERSION code-points > FILE
//!     oracle VERSION pairs PAIRS-FILE
//!     oracle VERSION stream-safe STREAM-SAFE-FILE
//!     oracle VERSION quick-check QUICK-CHECK-FILE
//!     oracle VERSION display-order
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode that the crates
//! implement; the program stops if a crate says otherwise.
//!
//! The first form writes a header line and one line for each code point.
//! Each column is named `property@crate`.  A surrogate is not a `char`,
//! so its fields are all `!`, which means "cannot say".
//! Besides the crates that rustc uses, the columns come from
//! unicode-script (Script and Script_Extensions), unicode-bidi (Bidi_Class),
//! unicode-security (Identifier_Status, augmented script sets, skeletons and
//! potential mixed-script confusables) and unicode-width (the width of a
//! character in columns, outside and in an East Asian context), for the
//! versions of Unicode for which those crates have a release, from the emoji
//! status of unicode-properties, and from the standard library: White_Space
//! (char::is_whitespace) for every version, and, when the standard library
//! of the toolchain implements VERSION (char::UNICODE_VERSION), Alphabetic,
//! Lowercase and Uppercase (char::is_alphabetic, char::is_lowercase and
//! char::is_uppercase) and char::is_alphanumeric, char::is_numeric and
//! char::is_control, and the full case mappings Uppercase_Mapping and
//! Lowercase_Mapping (char::to_uppercase and char::to_lowercase).
//!
//! The second form reads a file written by DUMP-PAIRS of ../../dump.lisp,
//! with lines `first second composite nfc...` (composite is `-` if the two
//! code points do not compose), and checks each line against
//! unicode-normalization.  It exits with status 1 if any line differs.
//!
//! The third form reads a file written by DUMP-STREAM-SAFE of
//! ../../dump.lisp, with lines `sequence > result`, and checks that the
//! result is what the stream_safe iterator of unicode-normalization gives
//! for the sequence.  It exits with status 1 if any line differs.
//!
//! The fourth form reads a file written by DUMP-QUICK-CHECK of
//! ../../dump.lisp, with lines `sequence > nfd nfc nfkd nfkc`, where each
//! of the four answers is Y, N or M (yes, no, maybe), and checks that the
//! answers are what the functions is_nfd_quick, is_nfc_quick,
//! is_nfkd_quick and is_nfkc_quick of unicode-normalization give for the
//! sequence.  It exits with status 1 if any line differs.
//!
//! Each of those three files ends with the line `#end`, which is written
//! last.  A file without that line is not complete: the program stops
//! with an error.
//!
//! The fifth form, which needs unicode-bidi, tests with that crate a
//! theorem of the library, BIDI-DISPLAY-ORDER-WHEN-RIGHT-TO-LEFT-FREE-P of
//! ../../../bidi-left-to-right.lisp: a text with no character of the six
//! classes that RIGHT-TO-LEFT-CODE-POINT-P of
//! ../../../right-to-left-free.lisp recognizes is displayed, in a
//! paragraph from left to right, in the order in which it is stored.
//! See the function display_order.
//!
//! The sixth form, which needs unicode-bidi, writes how that crate
//! resolves random strings, for comparison with the functions
//! BIDI-PARAGRAPH-EMBEDDING-LEVEL, BIDI-LEVELS and BIDI-DISPLAY-ORDER of the
//! ACL2 library by ../compare-bidi-levels.lisp:
//!
//!     oracle VERSION bidi-cases SEED COUNT MAX-LENGTH [kept] > FILE
//!
//! SEED is the seed of the random numbers, COUNT the number of strings,
//! and MAX-LENGTH the greatest length of a string.  The strings are made of
//! the 35 characters of the alphabet of ../icu-display.py; with `kept`,
//! they have none of the characters that rule X9 removes.  Each string is
//! in a paragraph from left to right, from right to left, or with the
//! direction of its first strong character.  The output is one Lisp
//! object, a list of cases
//!
//!     (DIRECTION (CODE-POINT ...) PARAGRAPH-LEVEL (LEVEL ...) (POSITION ...))
//!
//! where DIRECTION is :ltr, :rtl or :fs, the levels are those of
//! reordered_levels_per_char, which applies rule L1, with nil for the
//! characters that rule X9 removes, and the positions are the order of
//! display of the other characters, which reorder_visual (rule L2) gives
//! from their levels.
//!
//! The seventh form, which needs unicode-bidi, does the same for a line
//! of each string, for comparison with the functions BIDI-LEVELS-OF-LINE
//! and BIDI-DISPLAY-ORDER-OF-LINE of the ACL2 library by
//! ../compare-bidi-levels.lisp:
//!
//!     oracle VERSION bidi-line-cases SEED COUNT MAX-LENGTH [kept] > FILE
//!
//! The strings are those of the sixth form.  The line of a string is
//! drawn at random: it starts at a position START and ends before a
//! position END, with START at most END, and END at most the length of
//! the string.  The output is one Lisp object, a list of cases
//!
//!     (DIRECTION (CODE-POINT ...) START END (LEVEL ...) (POSITION ...))
//!
//! where the levels are those of the characters of the line, which
//! reordered_levels_per_char gives for the line, with nil for the
//! characters that rule X9 removes, and the positions are the order of
//! display of the other characters of the line, as positions in the
//! string.
//!
//! The eighth form, which needs regex-syntax, writes the sets of code
//! points of the classes \p{Age=V} of that crate, for comparison with the
//! function AGE-AT-MOST-RANGES of the ACL2 library by
//! ../compare-ages.lisp:
//!
//!     oracle VERSION ages > FILE
//!
//! The output is one Lisp object, a list with an element
//!
//!     ("V" ((FIRST LAST) ...))
//!
//! for each version V of Unicode from 1.1 to that of the crate: the name
//! of the version, as in the file DerivedAge.txt, and the ranges of the
//! code points of the class.

use std::io::{self, BufRead, BufWriter, Write};
use unicode_normalization::char::{canonical_combining_class, compose};
use unicode_normalization::UnicodeNormalization;
use unicode_normalization::{
    is_nfc_quick, is_nfd_quick, is_nfkc_quick, is_nfkd_quick, IsNormalized,
};

const USAGE: &str = "usage: oracle VERSION code-points \
                     | oracle VERSION pairs FILE \
                     | oracle VERSION stream-safe FILE \
                     | oracle VERSION quick-check FILE \
                     | oracle VERSION display-order \
                     | oracle VERSION bidi-cases SEED COUNT MAX-LENGTH [kept] \
                     | oracle VERSION bidi-line-cases SEED COUNT MAX-LENGTH \
                       [kept] \
                     | oracle VERSION ages";

fn die(message: &str) -> ! {
    eprintln!("oracle: error: {message}");
    std::process::exit(2)
}

fn parse_version(s: &str) -> (u64, u64, u64) {
    let parts: Vec<u64> = s
        .split('.')
        .map(|p| p.parse().unwrap_or_else(|_| die("bad version")))
        .collect();
    if parts.len() != 3 {
        die("the version must be written in full, like 16.0.0");
    }
    (parts[0], parts[1], parts[2])
}

fn check_version(name: &str, actual: (u64, u64, u64), expected: (u64, u64, u64)) {
    if actual != expected {
        die(&format!(
            "{name} implements Unicode {}.{}.{}, not {}.{}.{}",
            actual.0, actual.1, actual.2, expected.0, expected.1, expected.2
        ));
    }
    eprintln!(
        "oracle: {name} implements Unicode {}.{}.{}",
        actual.0, actual.1, actual.2
    );
}

/// The set of the code points that match a Unicode property class,
/// according to regex-syntax.
#[cfg(feature = "have-regex-syntax")]
fn regex_syntax_set(property: &str) -> Vec<bool> {
    use regex_syntax::hir::{Class, HirKind};
    let pattern = format!(r"\p{{{property}}}");
    let hir = regex_syntax::Parser::new()
        .parse(&pattern)
        .unwrap_or_else(|e| die(&format!("regex-syntax: {e}")));
    let mut set = vec![false; 0x110000];
    match hir.kind() {
        HirKind::Class(Class::Unicode(class)) => {
            for range in class.iter() {
                for cp in (range.start() as u32)..=(range.end() as u32) {
                    set[cp as usize] = true;
                }
            }
        }
        _ => die("regex-syntax: not a Unicode class"),
    }
    set
}

fn join(chars: impl Iterator<Item = char>) -> String {
    chars
        .map(|c| (c as u32).to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

fn flag(b: bool) -> &'static str {
    if b {
        "1"
    } else {
        "0"
    }
}

/// The two-letter abbreviation of a General_Category of unicode-properties,
/// from the name of the variant.
fn general_category_abbreviation(c: char) -> &'static str {
    use unicode_properties::UnicodeGeneralCategory;
    let name = format!("{:?}", c.general_category());
    match name.as_str() {
        "UppercaseLetter" => "Lu",
        "LowercaseLetter" => "Ll",
        "TitlecaseLetter" => "Lt",
        "ModifierLetter" => "Lm",
        "OtherLetter" => "Lo",
        "NonspacingMark" => "Mn",
        "SpacingMark" => "Mc",
        "EnclosingMark" => "Me",
        "DecimalNumber" => "Nd",
        "LetterNumber" => "Nl",
        "OtherNumber" => "No",
        "ConnectorPunctuation" => "Pc",
        "DashPunctuation" => "Pd",
        "OpenPunctuation" => "Ps",
        "ClosePunctuation" => "Pe",
        "InitialPunctuation" => "Pi",
        "FinalPunctuation" => "Pf",
        "OtherPunctuation" => "Po",
        "MathSymbol" => "Sm",
        "CurrencySymbol" => "Sc",
        "ModifierSymbol" => "Sk",
        "OtherSymbol" => "So",
        "SpaceSeparator" => "Zs",
        "LineSeparator" => "Zl",
        "ParagraphSeparator" => "Zp",
        "Control" => "Cc",
        "Format" => "Cf",
        "Surrogate" => "Cs",
        "PrivateUse" => "Co",
        "Unassigned" => "Cn",
        _ => die(&format!("unicode-properties: unknown category {name}")),
    }
}

/// The four-letter code of a script according to unicode-script.
/// The crate gives the empty string as the code of the script Unknown,
/// whose code in PropertyValueAliases.txt is Zzzz.
#[cfg(feature = "have-unicode-script")]
fn script_code(script: unicode_script::Script) -> &'static str {
    if script == unicode_script::Script::Unknown {
        "Zzzz"
    } else {
        script.short_name()
    }
}

/// The Script_Extensions of a character according to unicode-script,
/// as the four-letter codes of the scripts in the order of the codes.
/// The crate has special values for the sets of one script that are
/// Common, Inherited and Unknown.
#[cfg(feature = "have-unicode-script")]
fn script_extension_codes(c: char) -> String {
    use unicode_script::{Script, UnicodeScript};
    let extension = c.script_extension();
    if extension.is_common() {
        return script_code(Script::Common).to_string();
    }
    if extension.is_inherited() {
        return script_code(Script::Inherited).to_string();
    }
    if extension.is_empty() {
        return script_code(Script::Unknown).to_string();
    }
    let mut codes: Vec<&str> = extension.iter().map(script_code).collect();
    codes.sort_unstable();
    codes.join(" ")
}

/// The augmented script set of a character (UTS #39, Section 5.1)
/// according to unicode-security: ALL, or the four-letter codes of the
/// scripts, in the order of the codes, and then those of Hanb, Jpan and
/// Kore that the set has.  The crate does not have the writing system
/// Hntl, which UTS #39 has from Unicode 18.0.0 on.  And for a character
/// whose Script_Extensions is the one script Unknown, the crate has the
/// empty set; we write Zzzz, the code of that script.
#[cfg(feature = "have-unicode-security")]
fn augmented_script_set_codes(c: char) -> String {
    use unicode_security::mixed_script::AugmentedScriptSet;
    let set = AugmentedScriptSet::from(c);
    if set.is_all() {
        return "ALL".to_string();
    }
    if set.is_empty() {
        return script_code(unicode_script::Script::Unknown).to_string();
    }
    let mut codes: Vec<&str> = set.base.iter().map(script_code).collect();
    codes.sort_unstable();
    if set.hanb {
        codes.push("Hanb");
    }
    if set.jpan {
        codes.push("Jpan");
    }
    if set.kore {
        codes.push("Kore");
    }
    codes.join(" ")
}

/// The skeleton of a string according to unicode-security, as code
/// points in decimal separated by spaces.  Up to its version for
/// Unicode 16.0.0, the crate does not remove the default ignorable code
/// points; from its version for Unicode 18.0.0 on, it does, and this
/// is the internal skeleton of UTS #39, Section 4.
#[cfg(feature = "have-unicode-security")]
fn skeleton_code_points(s: &str) -> String {
    unicode_security::skeleton(s)
        .map(|c| (c as u32).to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

/// The width of a character in columns according to unicode-width, outside
/// or in an East Asian context, or `-` for a control character, for which
/// the crate gives no width.
#[cfg(feature = "have-unicode-width")]
fn width_field(width: Option<usize>) -> String {
    match width {
        Some(width) => width.to_string(),
        None => "-".to_string(),
    }
}

/// The Bidi_Class of a character according to unicode-bidi, or `!` (not
/// compared) for an unassigned code point.  For those, the crate does not
/// follow the defaults of DerivedBidiClass.txt everywhere: in its version
/// for Unicode 16.0.0 it gives L where the default is BN (noncharacters
/// and unassigned default ignorable code points), and R to some of the
/// unassigned code points whose default is AL.
#[cfg(feature = "have-unicode-bidi")]
fn bidi_class_abbreviation(c: char) -> String {
    use unicode_properties::{GeneralCategory, UnicodeGeneralCategory};
    if c.general_category() == GeneralCategory::Unassigned {
        return "!".to_string();
    }
    format!("{:?}", unicode_bidi::bidi_class(c))
}

fn code_points(
    out: &mut impl Write,
    version: (u64, u64, u64),
) -> io::Result<()> {
    // The methods of char in the standard library implement the version of
    // Unicode of the toolchain, so they are compared only for that version.
    let (a, b, c) = char::UNICODE_VERSION;
    let have_std_version = (a as u64, b as u64, c as u64) == version;
    let mut columns = vec![
        "xids@unicode-ident",
        "xidc@unicode-ident",
        "rustc_id_start@rustc_lexer",
        "rustc_id_continue@rustc_lexer",
        "rustc_whitespace@rustc_lexer",
        "ccc@unicode-normalization",
        "nfd@unicode-normalization",
        "nfc@unicode-normalization",
        "nfkd@unicode-normalization",
        "nfkc@unicode-normalization",
        "gc@unicode-properties",
        "emoji_status@unicode-properties",
        "wspace@std",
    ];
    if cfg!(feature = "have-unicode-script") {
        columns.extend(["sc@unicode-script", "scx@unicode-script"]);
    }
    if cfg!(feature = "have-unicode-bidi") {
        columns.push("bc@unicode-bidi");
    }
    if cfg!(feature = "have-unicode-security") {
        columns.push("idst@unicode-security");
        columns.push("ass_no_hntl@unicode-security");
        columns.push("pmsc@unicode-security");
        if cfg!(feature = "unicode-security-removes-default-ignorables") {
            columns.push("skel@unicode-security");
            columns.push("skelm@unicode-security");
        } else {
            columns.push("skelk@unicode-security");
        }
    }
    if cfg!(feature = "have-unicode-width") {
        columns.extend(["dw@unicode-width", "dwea@unicode-width"]);
    }
    if cfg!(feature = "have-unicode-xid") {
        columns.extend(["xids@unicode-xid", "xidc@unicode-xid"]);
    }
    if cfg!(feature = "have-regex-syntax") {
        columns.extend([
            "xids@regex-syntax",
            "xidc@regex-syntax",
            "pws@regex-syntax",
            "bidic@regex-syntax",
            "di@regex-syntax",
            "vs@regex-syntax",
            "jc@regex-syntax",
            "nchar@regex-syntax",
            "dep@regex-syntax",
            "pcm@regex-syntax",
            "psyn@regex-syntax",
            "ids@regex-syntax",
            "idc@regex-syntax",
            "emoji@regex-syntax",
            "epres@regex-syntax",
            "emod@regex-syntax",
            "ebase@regex-syntax",
            "ecomp@regex-syntax",
            "extpict@regex-syntax",
            "ri@regex-syntax",
            "wspace@regex-syntax",
            "cwl@regex-syntax",
            "cwu@regex-syntax",
            "cwt@regex-syntax",
            "cwcm@regex-syntax",
        ]);
    }
    if have_std_version {
        columns.extend([
            "alpha@std",
            "lower@std",
            "upper@std",
            "rust_alphanumeric@std",
            "rust_numeric@std",
            "rust_control@std",
            "uc@std",
            "lc@std",
        ]);
    }
    #[cfg(feature = "have-regex-syntax")]
    let sets = [
        regex_syntax_set("XID_Start"),
        regex_syntax_set("XID_Continue"),
        regex_syntax_set("Pattern_White_Space"),
        regex_syntax_set("Bidi_Control"),
        regex_syntax_set("Default_Ignorable_Code_Point"),
        regex_syntax_set("Variation_Selector"),
        regex_syntax_set("Join_Control"),
        regex_syntax_set("Noncharacter_Code_Point"),
        regex_syntax_set("Deprecated"),
        regex_syntax_set("Prepended_Concatenation_Mark"),
        regex_syntax_set("Pattern_Syntax"),
        regex_syntax_set("ID_Start"),
        regex_syntax_set("ID_Continue"),
        regex_syntax_set("Emoji"),
        regex_syntax_set("Emoji_Presentation"),
        regex_syntax_set("Emoji_Modifier"),
        regex_syntax_set("Emoji_Modifier_Base"),
        regex_syntax_set("Emoji_Component"),
        regex_syntax_set("Extended_Pictographic"),
        regex_syntax_set("Regional_Indicator"),
        regex_syntax_set("White_Space"),
        regex_syntax_set("Changes_When_Lowercased"),
        regex_syntax_set("Changes_When_Uppercased"),
        regex_syntax_set("Changes_When_Titlecased"),
        regex_syntax_set("Changes_When_Casemapped"),
    ];

    writeln!(out, "#cp;{}", columns.join(";"))?;
    for cp in 0..=0x10FFFFu32 {
        let Some(c) = char::from_u32(cp) else {
            writeln!(out, "{cp}{}", ";!".repeat(columns.len()))?;
            continue;
        };
        write!(
            out,
            "{cp};{};{};{};{};{};{};{};{};{};{};{};{:?};{}",
            flag(unicode_ident::is_xid_start(c)),
            flag(unicode_ident::is_xid_continue(c)),
            flag(ra_ap_rustc_lexer::is_id_start(c)),
            flag(ra_ap_rustc_lexer::is_id_continue(c)),
            flag(ra_ap_rustc_lexer::is_whitespace(c)),
            canonical_combining_class(c),
            join(std::iter::once(c).nfd()),
            join(std::iter::once(c).nfc()),
            join(std::iter::once(c).nfkd()),
            join(std::iter::once(c).nfkc()),
            general_category_abbreviation(c),
            unicode_properties::UnicodeEmoji::emoji_status(c),
            flag(c.is_whitespace()),
        )?;
        #[cfg(feature = "have-unicode-script")]
        write!(
            out,
            ";{};{}",
            script_code(unicode_script::UnicodeScript::script(&c)),
            script_extension_codes(c),
        )?;
        #[cfg(feature = "have-unicode-bidi")]
        write!(out, ";{}", bidi_class_abbreviation(c))?;
        #[cfg(feature = "have-unicode-security")]
        {
            use unicode_security::GeneralSecurityProfile;
            write!(out, ";{}", flag(c.identifier_allowed()))?;
            write!(out, ";{}", augmented_script_set_codes(c))?;
            let pmsc =
                unicode_security::is_potential_mixed_script_confusable_char(c);
            write!(out, ";{}", flag(pmsc))?;
            write!(out, ";{}", skeleton_code_points(&c.to_string()))?;
            #[cfg(feature = "unicode-security-removes-default-ignorables")]
            {
                let marked: String =
                    ['a', c, '\u{301}', '\u{327}'].iter().collect();
                write!(out, ";{}", skeleton_code_points(&marked))?;
            }
        }
        #[cfg(feature = "have-unicode-width")]
        {
            use unicode_width::UnicodeWidthChar;
            write!(out, ";{}", width_field(c.width()))?;
            write!(out, ";{}", width_field(c.width_cjk()))?;
        }
        #[cfg(feature = "have-unicode-xid")]
        write!(
            out,
            ";{};{}",
            flag(unicode_xid::UnicodeXID::is_xid_start(c)),
            flag(unicode_xid::UnicodeXID::is_xid_continue(c)),
        )?;
        #[cfg(feature = "have-regex-syntax")]
        for set in &sets {
            write!(out, ";{}", flag(set[cp as usize]))?;
        }
        if have_std_version {
            write!(
                out,
                ";{};{};{};{};{};{};{};{}",
                flag(c.is_alphabetic()),
                flag(c.is_lowercase()),
                flag(c.is_uppercase()),
                flag(c.is_alphanumeric()),
                flag(c.is_numeric()),
                flag(c.is_control()),
                join(c.to_uppercase()),
                join(c.to_lowercase()),
            )?;
        }
        writeln!(out)?;
    }
    Ok(())
}

/// The lines of a file that the ACL2 functions dump-pairs,
/// dump-stream-safe and dump-quick-check write, without the lines that
/// start with #.
/// Those functions write the line #end last: a file without it,
/// for example an empty file or one that ACL2 did not finish, is
/// rejected, and so is a file with lines after it.
fn complete_lines(path: &str) -> io::Result<Vec<String>> {
    let file = std::fs::File::open(path)?;
    let mut lines = Vec::new();
    let mut ended = false;
    for line in io::BufReader::new(file).lines() {
        let line = line?;
        if line.starts_with('#') {
            ended = ended || line == "#end";
            continue;
        }
        if ended {
            die(&format!("{path} has lines after #end"));
        }
        lines.push(line);
    }
    if !ended {
        die(&format!(
            "{path} does not end with the line #end: it is not complete"
        ));
    }
    Ok(lines)
}

fn pairs(path: &str) -> io::Result<bool> {
    let (mut lines, mut skipped, mut differences) = (0u64, 0u64, 0u64);
    for line in complete_lines(path)? {
        lines += 1;
        let fields: Vec<&str> = line.split(' ').collect();
        if fields.len() < 4 {
            die(&format!("bad line: {line}"));
        }
        let cp = |s: &str| -> Option<char> {
            char::from_u32(s.parse().unwrap_or_else(|_| die("bad number")))
        };
        let (Some(first), Some(second)) = (cp(fields[0]), cp(fields[1])) else {
            skipped += 1;
            continue;
        };
        let composite = match compose(first, second) {
            Some(c) => (c as u32).to_string(),
            None => "-".to_string(),
        };
        let nfc = join([first, second].into_iter().nfc());
        if composite != fields[2] || nfc != fields[3..].join(" ") {
            differences += 1;
            if differences <= 20 {
                println!("DIFFERENT: {line} (here: {composite} {nfc})");
            }
        }
    }
    println!(
        "pairs@unicode-normalization: {lines} pairs, \
         {skipped} skipped (surrogates), {differences} different"
    );
    Ok(differences == 0)
}

fn stream_safe(path: &str) -> io::Result<bool> {
    let (mut lines, mut skipped, mut differences) = (0u64, 0u64, 0u64);
    for line in complete_lines(path)? {
        lines += 1;
        let Some((sequence, result)) = line.split_once(" > ") else {
            die(&format!("bad line: {line}"));
        };
        let cp = |s: &str| -> Option<char> {
            char::from_u32(s.parse().unwrap_or_else(|_| die("bad number")))
        };
        let chars: Option<Vec<char>> = sequence.split(' ').map(cp).collect();
        let Some(chars) = chars else {
            skipped += 1;
            continue;
        };
        let here = join(chars.into_iter().stream_safe());
        if here != result {
            differences += 1;
            if differences <= 20 {
                println!("DIFFERENT: {line} (here: {here})");
            }
        }
    }
    println!(
        "stream-safe@unicode-normalization: {lines} sequences, \
         {skipped} skipped (surrogates), {differences} different"
    );
    Ok(differences == 0)
}

/// The answer of a quick check, as the letter that dump-quick-check writes.
fn quick_check_letter(answer: IsNormalized) -> &'static str {
    match answer {
        IsNormalized::Yes => "Y",
        IsNormalized::No => "N",
        IsNormalized::Maybe => "M",
    }
}

fn quick_check(path: &str) -> io::Result<bool> {
    let (mut lines, mut skipped, mut differences) = (0u64, 0u64, 0u64);
    let (mut yes, mut no, mut maybe) = (0u64, 0u64, 0u64);
    for line in complete_lines(path)? {
        lines += 1;
        let Some((sequence, result)) = line.split_once(" > ") else {
            die(&format!("bad line: {line}"));
        };
        let cp = |s: &str| -> Option<char> {
            char::from_u32(s.parse().unwrap_or_else(|_| die("bad number")))
        };
        let chars: Option<Vec<char>> = sequence.split(' ').map(cp).collect();
        let Some(chars) = chars else {
            skipped += 1;
            continue;
        };
        let answers = [
            quick_check_letter(is_nfd_quick(chars.iter().copied())),
            quick_check_letter(is_nfc_quick(chars.iter().copied())),
            quick_check_letter(is_nfkd_quick(chars.iter().copied())),
            quick_check_letter(is_nfkc_quick(chars.iter().copied())),
        ];
        for answer in answers {
            match answer {
                "Y" => yes += 1,
                "N" => no += 1,
                _ => maybe += 1,
            }
        }
        let here = answers.join(" ");
        if here != result {
            differences += 1;
            if differences <= 20 {
                println!("DIFFERENT: {line} (here: {here})");
            }
        }
    }
    println!(
        "quick-check@unicode-normalization: {lines} sequences, \
         {skipped} skipped (surrogates), {differences} different \
         (answers here: {yes} yes, {no} no, {maybe} maybe)"
    );
    Ok(differences == 0)
}

/// The explicit directional formatting characters.  They are default
/// ignorable, so the skeleton of UTS #39 removes them: the test below
/// compares the order of the other characters.
#[cfg(feature = "have-unicode-bidi")]
const EXPLICIT_FORMATTING: [char; 9] = [
    '\u{202A}', '\u{202B}', '\u{202C}', '\u{202D}', '\u{202E}', '\u{2066}',
    '\u{2067}', '\u{2068}', '\u{2069}',
];

/// Count the strings of 1 to MAX characters of ALPHABET, containing MUST
/// if it is given, that unicode-bidi displays, in a paragraph from left to
/// right, with their characters other than the explicit formatting ones
/// in another order than the one in which they are stored.
/// Return the number of strings, the number displayed in another order,
/// and the first of those with its display.
#[cfg(feature = "have-unicode-bidi")]
fn count_reordered(
    alphabet: &[char],
    must: Option<char>,
    max: usize,
) -> (u64, u64, Option<(String, String)>) {
    use unicode_bidi::{BidiInfo, Level};
    let kept = |s: &str| -> Vec<char> {
        s.chars().filter(|c| !EXPLICIT_FORMATTING.contains(c)).collect()
    };
    let (mut total, mut reordered, mut first) = (0u64, 0u64, None);
    for len in 1..=max {
        let mut digits = vec![0usize; len];
        'strings: loop {
            let s: String = digits.iter().map(|&i| alphabet[i]).collect();
            if must.map_or(true, |m| s.contains(m)) {
                total += 1;
                let info = BidiInfo::new(&s, Some(Level::ltr()));
                let para = &info.paragraphs[0];
                let shown = info.reorder_line(para, para.range.clone());
                if info.paragraphs.len() != 1 || kept(&shown) != kept(&s) {
                    reordered += 1;
                    first.get_or_insert((s.clone(), shown.into_owned()));
                }
            }
            for k in (0..len).rev() {
                digits[k] += 1;
                if digits[k] < alphabet.len() {
                    continue 'strings;
                }
                digits[k] = 0;
            }
            break;
        }
    }
    (total, reordered, first)
}

/// Test, with unicode-bidi, the theorem about RIGHT-TO-LEFT-FREE-P of
/// ../../../right-to-left-free.lisp that the top of this file names.
/// The alphabet has twenty characters of sixteen
/// of the seventeen classes that the predicate allows; the seventeenth is
/// B, the paragraph separators, which only cut a text into paragraphs.
/// Every string of up to six of them must be displayed in the order in
/// which it is stored; and for each of the six classes that the predicate
/// excludes, some string of up to four characters with one character of
/// that class added to the alphabet must be displayed in another order.
#[cfg(feature = "have-unicode-bidi")]
fn display_order() -> bool {
    use unicode_bidi::BidiClass::*;
    let allowed = [
        ('a', L), ('b', L), ('1', EN), (' ', WS), ('!', ON), ('(', ON),
        (')', ON), ('+', ES), ('%', ET), (',', CS), ('\u{301}', NSM),
        ('\u{200B}', BN), ('\u{1}', BN), ('\t', S), ('\u{202A}', LRE),
        ('\u{202D}', LRO), ('\u{2066}', LRI), ('\u{2068}', FSI),
        ('\u{202C}', PDF), ('\u{2069}', PDI),
    ];
    let excluded = [
        ('\u{5D0}', R), ('\u{627}', AL), ('\u{663}', AN), ('\u{202B}', RLE),
        ('\u{202E}', RLO), ('\u{2067}', RLI),
    ];
    for (c, class) in allowed.iter().chain(excluded.iter()) {
        if unicode_bidi::bidi_class(*c) != *class {
            die("a character of the test is not of the expected class");
        }
    }
    let show = |s: &str| -> String {
        s.chars()
            .map(|c| format!("{:04X}", c as u32))
            .collect::<Vec<_>>()
            .join(" ")
    };
    let mut ok = true;
    let alphabet: Vec<char> = allowed.iter().map(|(c, _)| *c).collect();
    let (total, reordered, first) = count_reordered(&alphabet, None, 6);
    println!(
        "display-order@unicode-bidi: {total} strings without \
         R, AL, AN, RLE, RLO, RLI: {reordered} displayed in another order"
    );
    if let Some((s, shown)) = first {
        println!("    {} is displayed as {}", show(&s), show(&shown));
        ok = false;
    }
    for (c, class) in excluded {
        let mut with = alphabet.clone();
        with.push(c);
        let (total, reordered, first) = count_reordered(&with, Some(c), 4);
        println!(
            "display-order@unicode-bidi: {total} strings with {class:?}: \
             {reordered} displayed in another order"
        );
        match first {
            Some((s, shown)) => {
                println!("    {} is displayed as {}", show(&s), show(&shown))
            }
            None => ok = false,
        }
    }
    ok
}

/// The characters of the strings of the sixth form: those of the alphabet
/// of ../icu-display.py, characters of the classes that the algorithm
/// tells apart, whose properties are the same in the versions of Unicode
/// since 6.3.
#[cfg(feature = "have-unicode-bidi")]
const BIDI_CASES_ALPHABET: [char; 35] = [
    'a', 'b', // L
    '1', '2', // EN
    ' ', // WS
    '(', ')', '[', ']', // ON, paired brackets
    '<', '>', '\u{AB}', // ON, mirrored, not brackets
    '!', // ON
    ',', '+', '$', // CS, ES, ET
    '\t', // S
    '\u{5D0}', '\u{5D1}', // R
    '\u{627}', // AL
    '\u{661}', // AN
    '\u{301}', '\u{5B0}', // NSM
    '\u{202A}', '\u{202B}', '\u{202C}', // LRE RLE PDF
    '\u{202D}', '\u{202E}', // LRO RLO
    '\u{2066}', '\u{2067}', '\u{2068}', '\u{2069}', // LRI RLI FSI PDI
    '\u{200E}', '\u{200F}', // L and R: the two marks
    '\u{200D}', // BN
];

/// The random numbers of the sixth form: SplitMix64, which gives the same
/// numbers for the same seed on every machine.
#[cfg(feature = "have-unicode-bidi")]
struct SplitMix64(u64);

#[cfg(feature = "have-unicode-bidi")]
impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number from 0 to N - 1.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// Write how unicode-bidi resolves random short strings, as test cases
/// for the functions bidi-paragraph-embedding-level, bidi-levels and
/// bidi-display-order of the ACL2 library: see the top of this file.
#[cfg(feature = "have-unicode-bidi")]
fn bidi_cases(
    out: &mut impl Write,
    seed: u64,
    count: u64,
    max_length: usize,
    kept: bool,
) -> io::Result<()> {
    use unicode_bidi::BidiClass::*;
    use unicode_bidi::{Level, ParagraphBidiInfo};
    // The characters that rule X9 removes.
    let removed = |c: char| {
        matches!(
            unicode_bidi::bidi_class(c),
            RLE | LRE | RLO | LRO | PDF | BN
        )
    };
    let alphabet: Vec<char> = BIDI_CASES_ALPHABET
        .iter()
        .copied()
        .filter(|&c| !(kept && removed(c)))
        .collect();
    let directions = [
        (Some(Level::ltr()), ":ltr"),
        (Some(Level::rtl()), ":rtl"),
        (None, ":fs"),
    ];
    let mut random = SplitMix64(seed);
    writeln!(out, "(")?;
    for _ in 0..count {
        let length = 1 + random.below(max_length);
        let chars: Vec<char> = (0..length)
            .map(|_| alphabet[random.below(alphabet.len())])
            .collect();
        let (level, direction) = directions[random.below(directions.len())];
        let text: String = chars.iter().collect();
        let info = ParagraphBidiInfo::new(&text, level);
        let levels = info.reordered_levels_per_char(0..text.len());
        let positions: Vec<usize> =
            (0..chars.len()).filter(|&i| !removed(chars[i])).collect();
        let kept_levels: Vec<Level> =
            positions.iter().map(|&i| levels[i]).collect();
        let order: Vec<usize> = ParagraphBidiInfo::reorder_visual(&kept_levels)
            .into_iter()
            .map(|k| positions[k])
            .collect();
        let show_levels: Vec<String> = (0..chars.len())
            .map(|i| {
                if removed(chars[i]) {
                    "nil".to_string()
                } else {
                    levels[i].number().to_string()
                }
            })
            .collect();
        writeln!(
            out,
            "({direction} ({}) {} ({}) ({}))",
            join(chars.iter().copied()),
            info.paragraph_level.number(),
            show_levels.join(" "),
            order
                .iter()
                .map(|p| p.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        )?;
    }
    writeln!(out, ")")
}

/// Write how unicode-bidi resolves a line of each of some random strings.
#[cfg(feature = "have-unicode-bidi")]
fn bidi_line_cases(
    out: &mut impl Write,
    seed: u64,
    count: u64,
    max_length: usize,
    kept: bool,
) -> io::Result<()> {
    use unicode_bidi::BidiClass::*;
    use unicode_bidi::{Level, ParagraphBidiInfo};
    // The characters that rule X9 removes.
    let removed = |c: char| {
        matches!(
            unicode_bidi::bidi_class(c),
            RLE | LRE | RLO | LRO | PDF | BN
        )
    };
    let alphabet: Vec<char> = BIDI_CASES_ALPHABET
        .iter()
        .copied()
        .filter(|&c| !(kept && removed(c)))
        .collect();
    let directions = [
        (Some(Level::ltr()), ":ltr"),
        (Some(Level::rtl()), ":rtl"),
        (None, ":fs"),
    ];
    let mut random = SplitMix64(seed);
    writeln!(out, "(")?;
    for _ in 0..count {
        let length = 1 + random.below(max_length);
        let chars: Vec<char> = (0..length)
            .map(|_| alphabet[random.below(alphabet.len())])
            .collect();
        let (level, direction) = directions[random.below(directions.len())];
        let start = random.below(length + 1);
        let end = start + random.below(length + 1 - start);
        let text: String = chars.iter().collect();
        // The offset in bytes of each character, and the length in bytes.
        let mut offsets: Vec<usize> =
            text.char_indices().map(|(offset, _)| offset).collect();
        offsets.push(text.len());
        let info = ParagraphBidiInfo::new(&text, level);
        let levels =
            info.reordered_levels_per_char(offsets[start]..offsets[end]);
        let positions: Vec<usize> =
            (start..end).filter(|&i| !removed(chars[i])).collect();
        let kept_levels: Vec<Level> =
            positions.iter().map(|&i| levels[i]).collect();
        let order: Vec<usize> = ParagraphBidiInfo::reorder_visual(&kept_levels)
            .into_iter()
            .map(|k| positions[k])
            .collect();
        let show_levels: Vec<String> = (start..end)
            .map(|i| {
                if removed(chars[i]) {
                    "nil".to_string()
                } else {
                    levels[i].number().to_string()
                }
            })
            .collect();
        writeln!(
            out,
            "({direction} ({}) {start} {end} ({}) ({}))",
            join(chars.iter().copied()),
            show_levels.join(" "),
            order
                .iter()
                .map(|p| p.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        )?;
    }
    writeln!(out, ")")
}

/// The versions of Unicode in which code points were assigned, as the file
/// DerivedAge.txt names them.
#[cfg(feature = "have-regex-syntax")]
const AGES: &[&str] = &[
    "1.1", "2.0", "2.1", "3.0", "3.1", "3.2", "4.0", "4.1", "5.0", "5.1",
    "5.2", "6.0", "6.1", "6.2", "6.3", "7.0", "8.0", "9.0", "10.0", "11.0",
    "12.0", "12.1", "13.0", "14.0", "15.0", "15.1", "16.0", "17.0", "18.0",
];

/// Write the sets of the classes \p{Age=V} of regex-syntax, for the
/// versions V up to that of the crate.
#[cfg(feature = "have-regex-syntax")]
fn ages(out: &mut impl Write, version: (u64, u64, u64)) -> io::Result<()> {
    writeln!(out, "(")?;
    for age in AGES {
        let parts: Vec<u64> =
            age.split('.').map(|p| p.parse().unwrap()).collect();
        if (parts[0], parts[1]) > (version.0, version.1) {
            break;
        }
        let set = regex_syntax_set(&format!("Age={age}"));
        write!(out, "(\"{age}\" (")?;
        let mut first: Option<usize> = None;
        for cp in 0..=0x110000 {
            let yes = cp < 0x110000 && set[cp];
            match (yes, first) {
                (true, None) => first = Some(cp),
                (false, Some(start)) => {
                    write!(out, "({} {})", start, cp - 1)?;
                    first = None;
                }
                _ => {}
            }
        }
        writeln!(out, "))")?;
    }
    writeln!(out, ")")
}

fn main() -> io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        die(USAGE);
    }
    let version = parse_version(&args[1]);

    let (a, b, c) = unicode_normalization::UNICODE_VERSION;
    check_version(
        "unicode-normalization",
        (a as u64, b as u64, c as u64),
        version,
    );
    #[cfg(feature = "have-unicode-ident-version")]
    {
        let (a, b, c) = unicode_ident::UNICODE_VERSION;
        check_version("unicode-ident", (a as u64, b as u64, c as u64), version);
    }
    #[cfg(feature = "have-unicode-xid")]
    {
        let (a, b, c) = unicode_xid::UNICODE_VERSION;
        check_version("unicode-xid", (a, b, c), version);
    }
    check_version(
        "unicode-properties",
        unicode_properties::UNICODE_VERSION,
        version,
    );
    #[cfg(feature = "have-unicode-script")]
    check_version("unicode-script", unicode_script::UNICODE_VERSION, version);
    #[cfg(feature = "have-unicode-bidi")]
    check_version("unicode-bidi", unicode_bidi::UNICODE_VERSION, version);
    #[cfg(feature = "have-unicode-security")]
    check_version(
        "unicode-security",
        unicode_security::UNICODE_VERSION,
        version,
    );
    #[cfg(feature = "have-unicode-width")]
    {
        let (a, b, c) = unicode_width::UNICODE_VERSION;
        check_version(
            "unicode-width",
            (u64::from(a), u64::from(b), u64::from(c)),
            version,
        );
    }

    match (args[2].as_str(), args.len()) {
        ("code-points", 3) => {
            let stdout = io::stdout();
            let mut out = BufWriter::new(stdout.lock());
            code_points(&mut out, version)?;
            out.flush()
        }
        ("pairs", 4) => {
            if !pairs(&args[3])? {
                std::process::exit(1);
            }
            Ok(())
        }
        ("stream-safe", 4) => {
            if !stream_safe(&args[3])? {
                std::process::exit(1);
            }
            Ok(())
        }
        ("quick-check", 4) => {
            if !quick_check(&args[3])? {
                std::process::exit(1);
            }
            Ok(())
        }
        #[cfg(feature = "have-unicode-bidi")]
        ("display-order", 3) => {
            if !display_order() {
                std::process::exit(1);
            }
            Ok(())
        }
        #[cfg(feature = "have-unicode-bidi")]
        ("bidi-cases", 6) | ("bidi-cases", 7) => {
            let number =
                |s: &str| -> u64 { s.parse().unwrap_or_else(|_| die(USAGE)) };
            let kept = match args.get(6).map(String::as_str) {
                None => false,
                Some("kept") => true,
                Some(_) => die(USAGE),
            };
            let max_length = number(&args[5]) as usize;
            if max_length == 0 {
                die(USAGE);
            }
            let stdout = io::stdout();
            let mut out = BufWriter::new(stdout.lock());
            bidi_cases(
                &mut out,
                number(&args[3]),
                number(&args[4]),
                max_length,
                kept,
            )?;
            out.flush()
        }
        #[cfg(feature = "have-unicode-bidi")]
        ("bidi-line-cases", 6) | ("bidi-line-cases", 7) => {
            let number =
                |s: &str| -> u64 { s.parse().unwrap_or_else(|_| die(USAGE)) };
            let kept = match args.get(6).map(String::as_str) {
                None => false,
                Some("kept") => true,
                Some(_) => die(USAGE),
            };
            let max_length = number(&args[5]) as usize;
            if max_length == 0 {
                die(USAGE);
            }
            let stdout = io::stdout();
            let mut out = BufWriter::new(stdout.lock());
            bidi_line_cases(
                &mut out,
                number(&args[3]),
                number(&args[4]),
                max_length,
                kept,
            )?;
            out.flush()
        }
        #[cfg(feature = "have-regex-syntax")]
        ("ages", 3) => {
            let stdout = io::stdout();
            let mut out = BufWriter::new(stdout.lock());
            ages(&mut out, version)?;
            out.flush()
        }
        _ => die(USAGE),
    }
}
