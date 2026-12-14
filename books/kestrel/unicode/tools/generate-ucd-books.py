#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Generate the data books of [books]/kestrel/unicode from the UCD.

This script reads the files of ONE explicitly named version of the
Unicode Character Database (UCD) and writes the ACL2 books in

    ../data/v<VERSION>/

Each generated book corresponds to one UCD file and records, in its
header, the URL of that file and the SHA-256 of the bytes that were read.

Usage:

    generate-ucd-books.py VERSION UCD_DIR [--fetch] [--base-url URL]
                                          [--pin] [--check]

    VERSION    A Unicode version, written out in full, e.g. 16.0.0.
               There is no default and nothing means "latest".
    UCD_DIR    A directory laid out like
               https://www.unicode.org/Public/<VERSION>/ucd/
               (so the extracted/ files are in UCD_DIR/extracted/ and
               emoji-data.txt is in UCD_DIR/emoji/), with the data
               files of UTS #39 that are read in UCD_DIR/security/,
               the two data files of UTS #51 that are read in
               UCD_DIR/uts51/, the two data files of UTS #46 that are
               read in UCD_DIR/idna/, and the two data files of UTS #10
               that are read in UCD_DIR/uca/.
    --fetch    Download into UCD_DIR the needed files that are not
               already there.  The files of the UCD come from --base-url,
               which defaults to
               https://www.unicode.org/Public/<VERSION>/ucd/;
               the files of UTS #39, UTS #51, UTS #46 and UTS #10 come
               from where the Unicode Consortium publishes them for that
               version (see canonical_url below).
    --pin      Record the SHA-256 of each file read for this version in
               ucd-sources.json (next to this script).  This is how a new
               Unicode version is added.  Without --pin, the version must
               already be in ucd-sources.json and every file read must
               have the SHA-256 recorded there.  The file is written
               last: a run that stops with an error leaves it, and the
               books, as they were.
    --check    Do not write anything; exit with status 1 if any generated
               book differs from the one in the tree, or any generated
               archive has other files or other bytes in its files.

The UCD files are not checked into the repository.

What is read, and how:

  * Derived properties are read from the UCD's derived files
    (DerivedCoreProperties.txt, DerivedNormalizationProps.txt, and the
    files in extracted/); they are not recomputed here.  Where the same
    information can also be computed from UnicodeData.txt and
    CompositionExclusions.txt, this script computes it too, but only to
    cross-check the files against each other; it stops on any difference.

  * Code points that a file does not list take the default value given
    by the file's "# @missing:" lines (UAX #44, Section 4.2.10); a later
    @missing line overrides an earlier one for the range it names.
    Binary properties have no @missing lines; their default is "no".

  * Every property of PropList.txt and of DerivedCoreProperties.txt is
    written.  The script stops on a property of either file that it does not
    know, which a later version of Unicode can add.

  * In UnicodeData.txt, a pair of lines whose names end in ", First>" and
    ", Last>" stands for a whole range of code points (UAX #44,
    Section 4.2.3).

  * The surrogates U+D800..U+DFFF are code points and have property
    values like any others; nothing here removes them.

  * The properties with many values (General_Category, Bidi_Class,
    Script, Script_Extensions, Block, Identifier_Type,
    Grapheme_Cluster_Break, Word_Break, Hangul_Syllable_Type,
    Indic_Syllabic_Category) are written as lists of runs that cover
    every code point, the defaults included.  The data lines of
    HangulSyllableType.txt give the short names of the values, and its
    @missing line the long name Not_Applicable of the default, which is
    written NA like the others.  Indic_Conjunct_Break is written
    as the lists of ranges of its three values other than None.
    The default of Script_Extensions is written "<script>" in its file:
    it is the set of the one script that the Script property gives.

  * The tables of the lowest version in ucd-sources.json are written
    in full.  A table of a later version is written as the table of
    the version before it if the two are the same, as the changes to
    that table if fewer than half of its items change, and in full
    otherwise.  The changes to a list of ranges are the maximal ranges
    of the code points that lose the property and of those that gain
    it, which the ACL2 function ranges-change applies; those to a list
    of runs are its runs that are not runs of the table before, which
    the function ...-run-list-change of the property applies; and
    those to a tree map are its entries that are not entries of the
    map before, if no entry of that map is removed.  The changes are
    written with DEFCONSTS and the table with DEFCONST, so that the
    certificate of the book records the changes and not the table.
    A list of sequences of a later version is written as the list of
    the version before it if the two are the same, and in full
    otherwise.
    This script reads the tables of the version before back from the
    generated books, and checks that the changes give the table; so
    the books of the versions are generated from the lowest version
    up.

  * IdentifierStatus.txt, IdentifierType.txt and confusables.txt are
    data files of UTS #39, not of the UCD.  They have a version of
    Unicode in their headers, which is checked like those of the UCD
    files.

  * emoji-sequences.txt and emoji-zwj-sequences.txt are data files of
    UTS #51, not of the UCD either; they are read in UCD_DIR/uts51/,
    because UCD_DIR/emoji/ is the emoji/ directory of the UCD.  Each
    set of sequences that they list is written as a list of lists of
    code points, in the order of the file.  A range X..Y of
    Basic_Emoji stands for the code points X to Y, each one alone;
    those are written as a list of ranges.  The "# Total elements:"
    line at the end of each section is checked.

  * Of StandardizedVariants.txt and emoji/emoji-variation-sequences.txt
    only the sequences are written, not the descriptions of the
    appearance that they ask for.  The script checks that each "text
    style" line ends with U+FE0E and each "emoji style" line with
    U+FE0F.

  * The names of the characters are read from extracted/DerivedName.txt
    and cross-checked with UnicodeData.txt and Jamo.txt.  The table of
    the names that no rule gives is written in full for the lowest
    version only; the book of a later version has the names that the
    version adds, and this script reads the table of the version before
    it back from the generated books.  So the books of the versions are
    generated from the lowest version up, and this script stops if a
    version changes or removes a name.

  * The aliases of the names are read from NameAliases.txt.  A code
    point can have several; they are kept in the order of the file.

  * The simple case mappings are fields 12, 13 and 14 of
    UnicodeData.txt, written as maps of the code points whose field is
    not empty.  Of SpecialCasing.txt, the lines without a condition
    list are written as one map, and the lines whose condition list is
    Final_Sigma alone as another.  A condition is a casing context of
    the Unicode Standard, possibly preceded by Not_, or a language ID.
    The lines with a language ID are written as a list, each with its
    code point, its language, its other conditions and its mappings.
    The script stops on a line whose conditions are casing contexts
    other than Final_Sigma alone, on a line with two language IDs or
    with one that is not lt, tr or az, and on a second line for the
    same code point and language.

  * Of CaseFolding.txt, the lines with the status C or S are written
    as one map, of the simple case folding, and those with the status
    F as another, of the full case foldings that differ from it; the
    lines with the status T, for Turkic languages, are written as a
    third map.  The script stops if a code point has two lines of the
    same status, lines of the statuses C and S or C and F, or an S
    line and no F line, or if a mapping of the status C, S or T has
    more than one code point, or one of the status F fewer than two.

  * Of DerivedNormalizationProps.txt, the mappings NFKC_Casefold and
    NFKC_Simple_Casefold are written, in a book of their own, as maps
    of the code points that the file lists to their mappings, which may
    be empty; a code point that the file does not list maps to itself,
    as its @missing lines say.  The book also has the property
    Changes_When_NFKC_Casefolded, of the same file.

  * GraphemeBreakTest.txt, WordBreakTest.txt and SentenceBreakTest.txt
    are written with, for each line, the rules that its comment gives
    for the positions inside its string; the script checks that they
    agree with the breaks of the line.  LineBreakTest.txt is written
    with the rules and also with the breaks, because two rules of UAX
    #14 can break or not; the script checks that the other rules agree
    with the breaks.  Its first lines test the pairs of a list of
    samples in four forms: the book writes the samples and the rules
    and the breaks of those lines, and the other lines in full.  The
    book of a later version writes each of these three tables as the
    table of the version before it, as edits of it (lines kept, lines
    dropped, lines added) if they change few lines, or in full.

  * The lines of NormalizationTest.txt are written in full for the
    lowest version only.  The book of a later version writes each part
    as edits of the lines of the same part of the version before it
    (lines kept, lines dropped, lines added), and this script reads
    those lines back from the generated books.

  * IdnaMappingTable.txt and IdnaTestV2.txt are data files of UTS #46,
    read in UCD_DIR/idna/.  Of the mapping table, the Status of every
    code point is written as runs; the fourth field, the IDNA2008
    Status, which is not normative, is left out.  The Mapping of the
    code points whose Status is mapped or deviation is not written: the
    script checks that it is their base mapping of UTS #46, Section 6,
    Step 1, which the library computes from NFKC_Casefold.  The script
    stops on a Status that it does not know, on a code point listed
    twice or not at all, on a Mapping where the file should have none,
    and on a Mapping that is not the base mapping.  The lines of
    IdnaTestV2.txt are written with their blank fields, as the file
    writes them.  The book of the lowest version writes "=" for a field
    that is the same as that field of the line before; the book of a
    later version writes the lines as the lines of the version before
    it, as edits of them if they change few lines, or in full.

  * allkeys.txt and CollationTest.zip are data files of UTS #10, the
    Unicode Collation Algorithm, read in UCD_DIR/uca/.  allkeys.txt is
    the Default Unicode Collation Element Table (DUCET); its
    @implicitweights lines and its entries are written in the order of
    the file.  The script stops on a line that it cannot read, on an
    entry listed twice, and if the @version line is not the version.
    From one version to the next, the DUCET moves most of its weights so
    that the new characters fit in; the book of a later version writes,
    for each level, the shifts that move the weights of the version
    before it, and the entries that the shifts do not give, and this
    script reads the entries of the version before it back from the
    generated books and checks that the changes give the entries of the
    file.  Of CollationTest.zip, the two SHORT files are written as they
    are in the archive data/v<VERSION>/collation-test.tar.xz, a tar file
    compressed with xz, which the tests unpack when they are certified.
    The script checks that the header of each names the version and that
    its other lines are lists of code points.  An archive whose files
    have the bytes and the times of the SHORT files is not written
    again.
"""

import argparse
import calendar
import hashlib
import io
import json
import lzma
import math
import re
import sys
import tarfile
import textwrap
import urllib.request
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parent
MANIFEST = HERE / "ucd-sources.json"

MAX_CP = 0x10FFFF
NUM_CP = MAX_CP + 1

# The UCD files this script reads, relative to the ucd/ directory of a
# version.  The ones marked True yield a generated book; the others are
# used only to interpret or cross-check those.
UCD_FILES = {
    "DerivedCoreProperties.txt": True,
    "PropList.txt": True,
    "UnicodeData.txt": True,
    "DerivedNormalizationProps.txt": True,
    "extracted/DerivedCombiningClass.txt": True,
    "extracted/DerivedBidiClass.txt": True,
    "extracted/DerivedGeneralCategory.txt": True,
    "NormalizationTest.txt": True,
    "Scripts.txt": True,
    "ScriptExtensions.txt": True,
    "Blocks.txt": True,
    "emoji/emoji-data.txt": True,
    "security/IdentifierStatus.txt": True,
    "security/IdentifierType.txt": True,
    "security/confusables.txt": True,
    "BidiBrackets.txt": True,
    "BidiMirroring.txt": True,
    "BidiTest.txt": True,
    "BidiCharacterTest.txt": True,
    "extracted/DerivedName.txt": True,
    "Jamo.txt": True,
    "NameAliases.txt": True,
    "auxiliary/GraphemeBreakProperty.txt": True,
    "auxiliary/GraphemeBreakTest.txt": True,
    "auxiliary/WordBreakProperty.txt": True,
    "auxiliary/WordBreakTest.txt": True,
    "auxiliary/SentenceBreakProperty.txt": True,
    "auxiliary/SentenceBreakTest.txt": True,
    "auxiliary/LineBreakTest.txt": True,
    "SpecialCasing.txt": True,
    "CaseFolding.txt": True,
    "HangulSyllableType.txt": True,
    "IndicSyllabicCategory.txt": True,
    "EastAsianWidth.txt": True,
    "LineBreak.txt": True,
    "extracted/DerivedJoiningType.txt": True,
    "ArabicShaping.txt": True,
    "VerticalOrientation.txt": True,
    "StandardizedVariants.txt": True,
    "emoji/emoji-variation-sequences.txt": True,
    "uts51/emoji-sequences.txt": True,
    "uts51/emoji-zwj-sequences.txt": True,
    "extracted/DerivedDecompositionType.txt": True,
    "extracted/DerivedNumericType.txt": True,
    "extracted/DerivedNumericValues.txt": True,
    "NamedSequences.txt": True,
    "CompositionExclusions.txt": False,
    "extracted/DerivedBinaryProperties.txt": False,
    "PropertyAliases.txt": True,
    "PropertyValueAliases.txt": True,
    "idna/IdnaMappingTable.txt": True,
    "idna/IdnaTestV2.txt": True,
    "uca/allkeys.txt": True,
    "uca/CollationTest.zip": True,
}

# Hangul syllables (Unicode Standard, Section 3.12).  Their canonical
# decompositions are algorithmic and are not listed in UnicodeData.txt.
HANGUL_S_BASE = 0xAC00
HANGUL_S_COUNT = 11172

# The Bidi_Class values of the explicit directional formatting characters
# (UAX #9, Sections 2.1 to 2.5), by their short aliases.
# The 23 values of Bidi_Class, in the order of UAX #9, Table 4.
BIDI_CLASSES = ["L", "R", "AL",
                "EN", "ES", "ET", "AN", "CS", "NSM", "BN",
                "B", "S", "WS", "ON",
                "LRE", "LRO", "RLE", "RLO", "PDF",
                "LRI", "RLI", "FSI", "PDI"]

# The 12 values of Identifier_Type, in the order of UTS #39, Table 1.
IDENTIFIER_TYPES = ["Not_Character", "Deprecated", "Default_Ignorable",
                    "Not_NFKC", "Not_XID", "Exclusion", "Obsolete",
                    "Technical", "Uncommon_Use", "Limited_Use",
                    "Inclusion", "Recommended"]

BIDI_EXPLICIT_FORMATTING = ["LRE", "RLE", "LRO", "RLO", "PDF",
                            "LRI", "RLI", "FSI", "PDI"]

# The values of General_Category, by their short aliases, in the order of
# UAX #44, Table 12.  This is also the order of the constructors of the
# ACL2 type general-category; the names of the constructors are the long
# aliases, which this script takes from PropertyValueAliases.txt.
# The values of Grapheme_Cluster_Break in the order of UAX #29, Table 2,
# without the four obsolete ones, which no code point has; Other is the
# default.
GRAPHEME_CLUSTER_BREAKS = ["CR", "LF", "Control", "Extend", "ZWJ",
                           "Regional_Indicator", "Prepend", "SpacingMark",
                           "L", "V", "T", "LV", "LVT", "Other"]

# The values of Word_Break in the order of UAX #29, Table 3, without the
# four obsolete ones, which no code point has; Other is the default.
WORD_BREAKS = ["CR", "LF", "Newline", "Extend", "ZWJ", "Regional_Indicator",
               "Format", "Katakana", "Hebrew_Letter", "ALetter",
               "Single_Quote", "Double_Quote", "MidNumLet", "MidLetter",
               "MidNum", "Numeric", "ExtendNumLet", "WSegSpace", "Other"]

# The values of Sentence_Break in the order of UAX #29, Table 4; Other is
# the default.
SENTENCE_BREAKS = ["CR", "LF", "Extend", "Sep", "Format", "Sp", "Lower",
                   "Upper", "OLetter", "Numeric", "ATerm", "SContinue",
                   "STerm", "Close", "Other"]

# The values of Hangul_Syllable_Type, with the short names that the data
# lines of HangulSyllableType.txt use; NA (Not_Applicable) is the default.
HANGUL_SYLLABLE_TYPES = ["L", "V", "T", "LV", "LVT", "NA"]

# The values of East_Asian_Width, with the short names that
# EastAsianWidth.txt uses, in the order of the definitions ED2 to ED7 of
# UAX #11; N (Neutral) is the default.
EAST_ASIAN_WIDTHS = ["F", "H", "W", "Na", "A", "N"]

# The long names of those values, in lower case, which name the
# constructors of the ACL2 type east-asian-width.
EAST_ASIAN_WIDTH_NAMES = {"F": "fullwidth", "H": "halfwidth", "W": "wide",
                          "Na": "narrow", "A": "ambiguous", "N": "neutral"}

# The values of Vertical_Orientation, with the short names that
# VerticalOrientation.txt uses, in the order of the header of that file;
# R (Rotated) is the default.
VERTICAL_ORIENTATIONS = ["U", "R", "Tu", "Tr"]

# The long names of those values, in lower case and with hyphens, which name
# the constructors of the ACL2 type vertical-orientation.
VERTICAL_ORIENTATION_NAMES = {"U": "upright", "R": "rotated",
                              "Tu": "transformed-upright",
                              "Tr": "transformed-rotated"}

# The values of Joining_Type, with the short names that the data lines of
# extracted/DerivedJoiningType.txt use, in the order of ArabicShaping.txt;
# U (Non_Joining) is the default.
JOINING_TYPES = ["R", "L", "D", "C", "U", "T"]

# The long names of those values, in lower case and with hyphens, which name
# the constructors of the ACL2 type joining-type.
JOINING_TYPE_NAMES = {"R": "right-joining", "L": "left-joining",
                      "D": "dual-joining", "C": "join-causing",
                      "U": "non-joining", "T": "transparent"}

# The values of Indic_Syllabic_Category, in the order of
# IndicSyllabicCategory.txt; Other is the default.
# The values of Numeric_Type, by their long names, in the order of
# PropertyValueAliases.txt with None first.
NUMERIC_TYPES = ["None", "Decimal", "Digit", "Numeric"]

# The values of Decomposition_Type, by their long names: None, Canonical,
# and the sixteen kinds of compatibility mapping in the order of
# PropertyValueAliases.txt.  The tag of a kind in field 5 of
# UnicodeData.txt is its long name, with a capital B in noBreak.
DECOMPOSITION_TYPES = ["None", "Canonical", "Compat", "Circle", "Final",
                       "Font", "Fraction", "Initial", "Isolated", "Medial",
                       "Narrow", "Nobreak", "Small", "Square", "Sub",
                       "Super", "Vertical", "Wide"]

INDIC_SYLLABIC_CATEGORIES = [
    "Bindu", "Visarga", "Avagraha", "Nukta", "Virama", "Pure_Killer",
    "Reordering_Killer", "Invisible_Stacker", "Vowel_Independent",
    "Vowel_Dependent", "Vowel", "Consonant_Placeholder", "Consonant",
    "Consonant_Dead", "Consonant_With_Stacker", "Consonant_Prefixed",
    "Consonant_Preceding_Repha", "Consonant_Initial_Postfixed",
    "Consonant_Succeeding_Repha", "Consonant_Subjoined", "Consonant_Medial",
    "Consonant_Final", "Consonant_Head_Letter", "Modifying_Letter",
    "Tone_Letter", "Tone_Mark", "Gemination_Mark", "Cantillation_Mark",
    "Register_Shifter", "Syllable_Modifier", "Consonant_Killer",
    "Non_Joiner", "Joiner", "Number_Joiner", "Number",
    "Brahmi_Joining_Number", "Other"]

# The rules of UAX #29, Section 3.1.1, as numbered in the comments of
# GraphemeBreakTest.txt, for the positions inside a string.
GRAPHEME_BREAK_RULES = {"3.0": "gb3", "4.0": "gb4", "5.0": "gb5",
                        "6.0": "gb6", "7.0": "gb7", "8.0": "gb8",
                        "9.0": "gb9", "9.1": "gb9a", "9.2": "gb9b",
                        "9.3": "gb9c", "11.0": "gb11", "12.0": "gb12",
                        "13.0": "gb13", "999.0": "gb999"}

# The rules that break.
GRAPHEME_BREAKING_RULES = {"gb4", "gb5", "gb999"}

# The rules of UAX #29, Section 4.1.1, as numbered in the comments of
# WordBreakTest.txt, for the positions inside a string.
WORD_BREAK_RULES = {"3.0": "wb3", "3.1": "wb3a", "3.2": "wb3b",
                    "3.3": "wb3c", "3.4": "wb3d", "4.0": "wb4",
                    "5.0": "wb5", "6.0": "wb6", "7.0": "wb7",
                    "7.1": "wb7a", "7.2": "wb7b", "7.3": "wb7c",
                    "8.0": "wb8", "9.0": "wb9", "10.0": "wb10",
                    "11.0": "wb11", "12.0": "wb12", "13.0": "wb13",
                    "13.1": "wb13a", "13.2": "wb13b", "15.0": "wb15",
                    "16.0": "wb16", "999.0": "wb999"}

# The rules that break.
WORD_BREAKING_RULES = {"wb3a", "wb3b", "wb999"}

# The rules of UAX #29, Section 5.1.1, as numbered in the comments of
# SentenceBreakTest.txt, for the positions inside a string.
SENTENCE_BREAK_RULES = {"3.0": "sb3", "4.0": "sb4", "5.0": "sb5",
                        "6.0": "sb6", "7.0": "sb7", "8.0": "sb8",
                        "8.1": "sb8a", "9.0": "sb9", "10.0": "sb10",
                        "11.0": "sb11", "998.0": "sb998"}

# The rules that break.
SENTENCE_BREAKING_RULES = {"sb4", "sb11"}

# The rules of UAX #14, Section 6, as numbered in the comments of
# LineBreakTest.txt, for the positions inside a string: the tenths give
# the letter of a rule, so that 21.1 is LB21a, and the hundredths the
# lines of a rule, so that 21.01 to 21.05 are lines of LB21.  The lines
# of LB25 go up to 25.15.  In 16.0.0, LB12a has three lines, numbered
# 12.1, 12.2 and 12.3; 30.13 is the line of LB30a that allows a break;
# and the last rule, LB31, is 999.0 up to 17.0.0 and 31.01 or 31.02 from
# 18.0.0 on.
LINE_BREAK_RULES = {
    "4.0": "lb4",
    "5.01": "lb5", "5.02": "lb5", "5.03": "lb5", "5.04": "lb5",
    "6.0": "lb6",
    "7.01": "lb7", "7.02": "lb7",
    "8.0": "lb8", "8.1": "lb8a",
    "9.0": "lb9",
    "11.01": "lb11", "11.02": "lb11",
    "12.0": "lb12", "12.1": "lb12a", "12.2": "lb12a", "12.3": "lb12a",
    "13.01": "lb13", "13.02": "lb13", "13.03": "lb13", "13.04": "lb13",
    "14.0": "lb14",
    "15.11": "lb15a", "15.21": "lb15b", "15.3": "lb15c", "15.4": "lb15d",
    "16.0": "lb16",
    "17.0": "lb17",
    "18.0": "lb18",
    "19.01": "lb19", "19.02": "lb19",
    "19.1": "lb19a", "19.11": "lb19a", "19.12": "lb19a", "19.13": "lb19a",
    "20.01": "lb20", "20.02": "lb20", "20.1": "lb20a",
    "21.01": "lb21", "21.02": "lb21", "21.03": "lb21", "21.04": "lb21",
    "21.05": "lb21", "21.1": "lb21a", "21.2": "lb21b",
    "22.0": "lb22",
    "23.02": "lb23", "23.03": "lb23", "23.12": "lb23a", "23.13": "lb23a",
    "24.02": "lb24", "24.03": "lb24",
    "25.01": "lb25", "25.02": "lb25", "25.03": "lb25", "25.04": "lb25",
    "25.05": "lb25", "25.06": "lb25", "25.07": "lb25", "25.08": "lb25",
    "25.09": "lb25", "25.1": "lb25", "25.11": "lb25", "25.12": "lb25",
    "25.13": "lb25", "25.14": "lb25", "25.15": "lb25",
    "26.01": "lb26", "26.02": "lb26", "26.03": "lb26",
    "27.01": "lb27", "27.02": "lb27",
    "28.0": "lb28",
    "28.11": "lb28a", "28.12": "lb28a", "28.13": "lb28a", "28.14": "lb28a",
    "29.0": "lb29",
    "30.01": "lb30", "30.02": "lb30",
    "30.11": "lb30a", "30.12": "lb30a", "30.13": "lb30a",
    "30.21": "lb30b", "30.22": "lb30b",
    "999.0": "lb31", "31.01": "lb31", "31.02": "lb31"}

# The rules that always allow a break or make a mandatory one, and those
# that may or may not: LB5 makes a mandatory break, except between CR and
# LF, and LB30a allows a break after an even number of RI.  The other
# rules never break.
LINE_BREAKING_RULES = {"lb4", "lb8", "lb15c", "lb18", "lb20", "lb31"}
LINE_BREAKING_OR_NOT_RULES = {"lb5", "lb30a"}

GENERAL_CATEGORIES = ["Lu", "Ll", "Lt", "Lm", "Lo",
                      "Mn", "Mc", "Me",
                      "Nd", "Nl", "No",
                      "Pc", "Pd", "Ps", "Pe", "Pi", "Pf", "Po",
                      "Sm", "Sc", "Sk", "So",
                      "Zs", "Zl", "Zp",
                      "Cc", "Cf", "Cs", "Co", "Cn"]


def die(message):
    sys.exit("generate-ucd-books.py: error: " + message)


###############################################################################
# Reading the UCD.

class Source:
    """A UCD file that has been read: its bytes, text, URL and SHA-256."""

    def __init__(self, version, ucd_dir, relpath):
        self.relpath = relpath
        self.url = canonical_url(version, relpath)
        self.data = (ucd_dir / relpath).read_bytes()
        self.sha256 = hashlib.sha256(self.data).hexdigest()
        if relpath.endswith(".zip"):
            self.text = None
            self.lines = []
            return
        self.text = self.data.decode("utf-8")
        self.lines = self.text.split("\n")
        check_header_version(version, relpath, self.lines)


def canonical_url(version, relpath):
    """Where the Unicode Consortium publishes a file of a version.

    The data files of UTS #39 are outside the ucd/ directory, and they
    moved: up to Unicode 16.0.0 they are in Public/security/<version>/,
    and from 17.0.0 on in Public/<version>/security/.  The data files of
    UTS #51 that are read in uts51/ moved in the same way: up to Unicode
    16.0.0 they are in Public/emoji/<major>.<minor>/, and from 17.0.0 on
    in Public/<version>/emoji/.  The data files of UTS #46, read in
    idna/, are in Public/idna/<version>/ up to Unicode 16.0.0, and from
    17.0.0 on in Public/<version>/idna/.  The data files of UTS #10,
    read in uca/, are in Public/UCA/<version>/ up to Unicode 16.0.0, and
    from 17.0.0 on in Public/<version>/uca/.
    """
    major = int(version.split(".")[0])
    if relpath.startswith("security/"):
        name = relpath[len("security/"):]
        if major <= 16:
            return ("https://www.unicode.org/Public/security/%s/%s"
                    % (version, name))
        return ("https://www.unicode.org/Public/%s/security/%s"
                % (version, name))
    if relpath.startswith("uts51/"):
        name = relpath[len("uts51/"):]
        if major <= 16:
            return ("https://www.unicode.org/Public/emoji/%s/%s"
                    % (".".join(version.split(".")[:2]), name))
        return ("https://www.unicode.org/Public/%s/emoji/%s"
                % (version, name))
    if relpath.startswith("idna/"):
        name = relpath[len("idna/"):]
        if major <= 16:
            return ("https://www.unicode.org/Public/idna/%s/%s"
                    % (version, name))
        return ("https://www.unicode.org/Public/%s/idna/%s"
                % (version, name))
    if relpath.startswith("uca/"):
        name = relpath[len("uca/"):]
        if major <= 16:
            return ("https://www.unicode.org/Public/UCA/%s/%s"
                    % (version, name))
        return ("https://www.unicode.org/Public/%s/uca/%s"
                % (version, name))
    return "https://www.unicode.org/Public/%s/ucd/%s" % (version, relpath)


def check_header_version(version, relpath, lines):
    """Most UCD files start with '# <Name>-<version>.txt'; check it.

    emoji-data.txt and the files of UTS #39 start with '# <Name>.txt'
    and give the version a few lines down, as 'Version: 17.0.0',
    'Version: 17.0' or 'Emoji Version 16.0'; check that instead.
    """
    stem = Path(relpath).stem
    m = re.match(r"^# %s-(\d+\.\d+\.\d+)\.txt\s*$" % re.escape(stem),
                 lines[0] if lines else "")
    if m:
        if m.group(1) != version:
            die("%s is for Unicode %s, not %s"
                % (relpath, m.group(1), version))
    elif stem == "UnicodeData":
        # UnicodeData.txt has no header; every other file we read does.
        pass
    elif lines and re.match(r"^# %s\.txt\s*$" % re.escape(stem), lines[0]):
        found = None
        for line in lines[1:15]:
            m = re.match(r"^#.*\bVersion:? (\d+\.\d+(?:\.\d+)?)\b", line)
            if m:
                found = m.group(1)
                break
        if found is None:
            die("%s: no version in the header" % relpath)
        if found != version and found + ".0" != version:
            die("%s is for Unicode %s, not %s" % (relpath, found, version))
    else:
        die("%s: no version in the first line: %r" % (relpath, lines[:1]))


CP_RANGE_RE = re.compile(r"^([0-9A-F]{4,6})(?:\.\.([0-9A-F]{4,6}))?$")


def parse_cp_range(field, where):
    m = CP_RANGE_RE.match(field)
    if not m:
        die("%s: bad code point or range: %r" % (where, field))
    lo = int(m.group(1), 16)
    hi = int(m.group(2), 16) if m.group(2) else lo
    if not (0 <= lo <= hi <= MAX_CP):
        die("%s: bad range: %r" % (where, field))
    return lo, hi


def parse_property_file(source):
    """Parse a UCD file in the usual 'range ; field ; field # comment' form.

    Return (entries, missing): two lists of (lo, hi, fields), in file
    order, the first for the data lines and the second for the
    '# @missing:' lines.  The fields are stripped strings.
    """
    entries, missing = [], []
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        m = re.match(r"^#\s*@missing:\s*(.*)$", line)
        if m:
            fields = [f.strip() for f in m.group(1).split(";")]
            lo, hi = parse_cp_range(fields[0], where)
            missing.append((lo, hi, fields[1:]))
            continue
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        lo, hi = parse_cp_range(fields[0], where)
        entries.append((lo, hi, fields[1:]))
    return entries, missing


def check_properties(source, parsed, written, skipped):
    """Stop if a property file has a property that is neither among
    those that the generator writes nor among those that it leaves out
    on purpose: a new version of Unicode can add one."""
    entries, missing = parsed
    known = set(written) | set(skipped)
    for _, _, fields in entries + missing:
        if fields and fields[0] not in known:
            die("%s: the property %s is new to the generator; write it,"
                " or add it to the properties that are left out"
                % (source.relpath, fields[0]))


def binary_property(source, parsed, name):
    """The set of code points with a binary property, as a bool list.

    Binary properties are listed as 'range ; Name'.  Code points not
    listed do not have the property (there are no @missing lines for
    binary properties).
    """
    entries, missing = parsed
    for _, _, fields in missing:
        if fields and fields[0] == name:
            die("%s: unexpected @missing line for binary property %s"
                % (source.relpath, name))
    has = [False] * NUM_CP
    found = False
    for lo, hi, fields in entries:
        if fields[0] != name:
            continue
        if len(fields) != 1:
            die("%s: %s has a value; it is not binary"
                % (source.relpath, name))
        found = True
        for cp in range(lo, hi + 1):
            if has[cp]:
                die("%s: U+%04X listed twice for %s"
                    % (source.relpath, cp, name))
            has[cp] = True
    if not found:
        die("%s: property %s not found" % (source.relpath, name))
    return has


def enumerated_property(source, parsed, name=None):
    """The value of an enumerated property for every code point, as a list.

    If NAME is None the file is for a single property and its lines are
    'range ; value'; otherwise the lines of interest are
    'range ; NAME ; value'.  Defaults come from the @missing lines, which
    are applied in file order (later lines override earlier ones), and
    then the data lines are applied.  Every code point must end up with a
    value, and no code point may be listed twice.
    """
    entries, missing = parsed
    skip = 0 if name is None else 1
    value = [None] * NUM_CP
    for lo, hi, fields in missing:
        if name is not None and (not fields or fields[0] != name):
            continue
        if len(fields) != skip + 1:
            die("%s: bad @missing line for %s" % (source.relpath, name))
        for cp in range(lo, hi + 1):
            value[cp] = fields[skip]
    listed = [False] * NUM_CP
    for lo, hi, fields in entries:
        if name is not None and fields[0] != name:
            continue
        if len(fields) != skip + 1:
            die("%s: bad line for %s at U+%04X"
                % (source.relpath, name, lo))
        for cp in range(lo, hi + 1):
            if listed[cp]:
                die("%s: U+%04X listed twice for %s"
                    % (source.relpath, cp, name))
            listed[cp] = True
            value[cp] = fields[skip]
    for cp in range(NUM_CP):
        if value[cp] is None:
            die("%s: no value and no @missing default for U+%04X (%s)"
                % (source.relpath, cp, name))
    return value


def parse_value_aliases(source):
    """Parse PropertyValueAliases.txt.

    Return a dict from (property short name, any alias of a value) to the
    list of all the aliases of that value, in file order.  For ccc the
    first alias is the number.
    """
    aliases = {}
    for line in source.lines:
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        prop, names = fields[0], fields[1:]
        for alias in names:
            aliases[(prop, alias)] = names
    return aliases


def parse_alias_lines(source):
    """The lines of PropertyAliases.txt or PropertyValueAliases.txt, each
    a list of its fields.  A field has letters, digits, underscores,
    hyphens and full stops only: the generated book writes it as a
    string of ACL2."""
    result = []
    for number, line in enumerate(source.lines, start=1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) < 2:
            die("%s:%d: fewer than two fields" % (source.relpath, number))
        for field in fields:
            if not re.match(r"^[A-Za-z0-9_.-]+$", field):
                die("%s:%d: unexpected field %r"
                    % (source.relpath, number, field))
        result.append(fields)
    return result


def parse_unicode_data(source):
    """Parse UnicodeData.txt.

    Return (ccc, decomposition, listed, category): ccc[cp] is the
    Canonical_Combining_Class (field 3) as an int; decomposition[cp] is
    None or (tag, mapping) for field 5, where tag is None for a canonical
    mapping and the '<...>' tag otherwise, and mapping is a list of code
    points; listed[cp] says whether the file covers cp; category[cp] is
    the General_Category (field 2), by its short alias.  Code points that
    are not covered get ccc 0, no decomposition and the category Cn,
    which are the defaults that UAX #44 gives for unlisted code points.
    """
    ccc = [0] * NUM_CP
    category = ["Cn"] * NUM_CP
    decomposition = [None] * NUM_CP
    listed = [False] * NUM_CP
    previous = -1
    first = None  # (code point, range name) of a pending ', First>' line
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        if not line:
            continue
        fields = line.split(";")
        if len(fields) != 15:
            die("%s: expected 15 fields" % where)
        cp = int(fields[0], 16)
        if not (previous < cp <= MAX_CP):
            die("%s: code points out of order" % where)
        name = fields[1]
        lo = cp
        range_line = True
        if first is not None:
            if name != "<%s, Last>" % first[1]:
                die("%s: expected the Last line of range %s"
                    % (where, first[1]))
            if fields[2:] != first_fields:
                die("%s: First and Last lines differ" % where)
            lo = first[0] + 1  # the First line was already recorded
            first = None
        elif name.endswith(", First>"):
            first = (cp, name[1:-len(", First>")])
            first_fields = fields[2:]
        elif name.endswith(", Last>"):
            die("%s: Last without First" % where)
        else:
            range_line = False
        this_ccc = int(fields[3])
        if not (0 <= this_ccc <= 254):
            die("%s: bad combining class" % where)
        if fields[2] not in GENERAL_CATEGORIES or fields[2] == "Cn":
            die("%s: bad general category" % where)
        this_decomposition = None
        if fields[5]:
            if range_line:
                die("%s: decomposition in a First/Last range" % where)
            parts = fields[5].split(" ")
            tag = None
            if parts[0].startswith("<"):
                if not re.match(r"^<[A-Za-z]+>$", parts[0]):
                    die("%s: bad decomposition tag" % where)
                tag, parts = parts[0], parts[1:]
            if not parts or not all(re.match(r"^[0-9A-F]{4,6}$", p)
                                    for p in parts):
                die("%s: bad decomposition mapping" % where)
            this_decomposition = (tag, [int(p, 16) for p in parts])
        for c in range(lo, cp + 1):
            listed[c] = True
            ccc[c] = this_ccc
            category[c] = fields[2]
            decomposition[c] = this_decomposition
        previous = cp
    if first is not None:
        die("%s: First without Last at the end" % source.relpath)
    return ccc, decomposition, listed, category


def parse_normalization_test(source):
    """Parse NormalizationTest.txt into a list of (part number, tests).

    Each test is a list of the five columns, each a list of code points.
    """
    parts = []
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        m = re.match(r"^@Part(\d+)$", line)
        if m:
            if int(m.group(1)) != len(parts):
                die("%s: parts out of order" % where)
            parts.append((len(parts), []))
            continue
        fields = line.split(";")
        # each line ends with a semicolon, so there is an empty sixth field
        if len(fields) != 6 or fields[5].strip() or not parts:
            die("%s: bad test line" % where)
        columns = []
        for field in fields[:5]:
            cps = [int(x, 16) for x in field.split()]
            if not cps or not all(0 <= cp <= MAX_CP for cp in cps):
                die("%s: bad column" % where)
            columns.append(cps)
        parts[-1][1].append(columns)
    if not parts:
        die("%s: no tests" % source.relpath)
    return parts


###############################################################################
# From per-code-point values to sorted tables.

def to_ranges(has):
    """The maximal ranges (lo, hi) of code points cp with has[cp] true."""
    ranges = []
    cp = 0
    while cp < NUM_CP:
        if has[cp]:
            lo = cp
            while cp + 1 < NUM_CP and has[cp + 1]:
                cp += 1
            ranges.append((lo, cp))
        cp += 1
    return ranges


def to_runs(value):
    """The maximal runs (lo, hi, v) of code points with the same value v,
    in order: together they cover every code point exactly once."""
    runs = []
    lo = 0
    for cp in range(1, NUM_CP + 1):
        if cp == NUM_CP or value[cp] != value[lo]:
            runs.append((lo, cp - 1, value[lo]))
            lo = cp
    return runs


def check_ranges(ranges):
    """Sorted, disjoint and not adjacent: the maximal ranges of a set."""
    previous_hi = -2
    for lo, hi in ranges:
        assert 0 <= lo <= hi <= MAX_CP
        assert previous_hi + 1 < lo
        previous_hi = hi


def ranges_minus(ranges, minus):
    """The maximal ranges of the code points that are in the ranges
    RANGES and not in the ranges MINUS; both lists are the maximal
    ranges of their code points, in order."""
    result = []
    at = 0
    for lo, hi in ranges:
        while at < len(minus) and minus[at][1] < lo:
            at += 1
        cp = lo
        next_minus = at
        while (next_minus < len(minus) and minus[next_minus][0] <= hi
               and cp <= hi):
            minus_lo, minus_hi = minus[next_minus]
            if cp < minus_lo:
                result.append((cp, minus_lo - 1))
            cp = max(cp, minus_hi + 1)
            next_minus += 1
        if cp <= hi:
            result.append((cp, hi))
    return result


###############################################################################
# The tables of a later version, as changes to those of the version before.
#
# A table of a version that is not the lowest one is written in one of
# three ways: as the table of the version before it, if it is the same;
# as changes to that table, if fewer than half of its items change; or
# in full.  The functions below read the tables of the version before
# back from its generated books, and do what the ACL2 functions that
# apply the changes do, to check that the changes give the table.

def few_changes(changes, items):
    """Whether CHANGES items of a table of ITEMS items are few enough
    for the table to be written as changes."""
    return 2 * changes < items


def count_of(count, noun):
    """COUNT and NOUN, in the plural unless COUNT is 1."""
    return "%d %s%s" % (count, noun, "" if count == 1 else "s")


def entries_of(count):
    """COUNT entries, in the singular if COUNT is 1."""
    return "%d %s" % (count, "entry" if count == 1 else "entries")


def sexp_end(text, start):
    """The index just after the balanced s-expression of TEXT that starts
    with the open parenthesis at START; strings are skipped."""
    depth = 0
    at = start
    in_string = False
    while at < len(text):
        char = text[at]
        if in_string:
            if char == "\\":
                at += 1
            elif char == '"':
                in_string = False
        elif char == '"':
            in_string = True
        elif char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return at + 1
        at += 1
    die("unbalanced parentheses in a generated book")


def constant_form(text, const):
    """The text of the DEFCONST or DEFCONSTS form of CONST in TEXT,
    or None if there is none."""
    match = re.search(r"^\(defconsts? %s(?=\s)" % re.escape(const), text,
                      re.M)
    if not match:
        return None
    return text[match.start():sexp_end(text, match.start())]


TABLE_ITEM_RE = re.compile(r"\(range #x|\(cons #x|\(#x")


def table_items(form):
    """The items of a table as this script writes it: the s-expressions
    of FORM that start with "(range #x", "(cons #x" or "(#x", and that
    are not inside each other."""
    items = []
    at = 0
    while True:
        match = TABLE_ITEM_RE.search(form, at)
        if not match:
            return items
        end = sexp_end(form, match.start())
        items.append(form[match.start():end])
        at = end


def entry_key(entry):
    """The code point that an entry of a tree map is for: the first
    one in its text."""
    return int(re.search(r"#x([0-9A-F]+)", entry).group(1), 16)


def normalized(text):
    return " ".join(text.split())


def parse_table(form, kind):
    """The items of the table that FORM writes in full: ranges (lo, hi)
    if KIND is "ranges", runs (lo, hi, strings) if it is "runs", and a
    dict from the key of each entry to its text if it is "map"."""
    items = table_items(form)
    if kind == "ranges":
        return [tuple(int(cp[2:], 16) for cp in item[7:-1].split())
                for item in items]
    if kind == "sequences":
        return [tuple(int(cp, 16) for cp in re.findall(r"#x([0-9A-F]+)", item))
                for item in items]
    if kind == "runs":
        runs = []
        for item in items:
            lo, hi = re.match(r"\(#x([0-9A-F]+) #x([0-9A-F]+)",
                              item).groups()
            runs.append((int(lo, 16), int(hi, 16),
                         tuple(re.findall(r'"([^"]*)"', item))))
        return runs
    return {entry_key(item): normalized(item) for item in items}


def ranges_minus_range(ranges, minus):
    """What the ACL2 function ranges-minus-range does."""
    minus_lo, minus_hi = minus
    result = []
    for lo, hi in ranges:
        if hi < lo:
            continue
        if minus_hi < minus_lo or minus_hi < lo or hi < minus_lo:
            result.append((lo, hi))
            continue
        if lo < minus_lo:
            result.append((lo, minus_lo - 1))
        if minus_hi < hi:
            result.append((minus_hi + 1, hi))
    return result


def ranges_plus_range(ranges, plus):
    """What the ACL2 function ranges-plus-range does."""
    plus_lo, plus_hi = plus
    if plus_hi < plus_lo:
        return list(ranges)
    result = []
    for at, (lo, hi) in enumerate(ranges):
        if plus_hi + 1 < lo:
            return result + [(plus_lo, plus_hi)] + list(ranges[at:])
        if hi + 1 < plus_lo:
            result.append((lo, hi))
        else:
            plus_lo, plus_hi = min(lo, plus_lo), max(hi, plus_hi)
    return result + [(plus_lo, plus_hi)]


def ranges_change(ranges, lost, gained):
    """What the ACL2 function ranges-change does."""
    for minus in lost:
        ranges = ranges_minus_range(ranges, minus)
    for plus in gained:
        ranges = ranges_plus_range(ranges, plus)
    return ranges


def run_list_set(runs, update):
    """What the ACL2 functions ...-run-list-set do."""
    update_lo, update_hi, _ = update
    if update_hi < update_lo:
        return list(runs)
    result = []
    for at, (lo, hi, value) in enumerate(runs):
        if hi < update_lo:
            result.append((lo, hi, value))
            continue
        if update_hi < lo:
            return result + [update] + list(runs[at:])
        if lo < update_lo:
            result.append((lo, update_lo - 1, value))
        if update_hi < hi:
            return (result + [update, (update_hi + 1, hi, value)]
                    + list(runs[at + 1:]))
    return result + [update]


def run_list_change(runs, updates):
    """What the ACL2 functions ...-run-list-change do: the updates are
    applied from the last one to the first one."""
    for update in reversed(updates):
        runs = run_list_set(runs, update)
    return runs


GENERATED_BOOK_TEXTS = {}


def generated_book_text(version, name):
    """The text of the generated book NAME of VERSION, or None."""
    key = (version, name)
    if key not in GENERATED_BOOK_TEXTS:
        path = LIBRARY / "data" / ("v" + version) / (name + ".lisp")
        GENERATED_BOOK_TEXTS[key] = (path.read_text() if path.exists()
                                     else None)
    return GENERATED_BOOK_TEXTS[key]


def read_table(version, name, base, kind):
    """The table BASE of VERSION, in the form that parse_table gives,
    read back from the generated book NAME of VERSION and, if it is not
    written in full, from those of the versions before it.  None if
    the book or the table is not there."""
    text = generated_book_text(version, name)
    const = "*%s-v%s*" % (base, version)
    form = constant_form(text, const) if text is not None else None
    if form is None:
        return None
    if form.startswith("(defconsts "):
        return parse_table(form, kind)

    def earlier(word):
        match = re.fullmatch(r"\*%s-v([0-9.]+)\*" % re.escape(base), word)
        if not match:
            die("%s of Unicode %s is not as this script writes it"
                % (const, version))
        return read_table(match.group(1), name, base, kind)

    def changes(word):
        if word == "nil":
            return [] if kind != "map" else {}
        changes_form = constant_form(text, word)
        if changes_form is None or not changes_form.startswith(
                "(defconsts "):
            die("%s of Unicode %s is not as this script writes it"
                % (const, version))
        return parse_table(changes_form, kind)

    words = normalized(form[len("(defconst " + const):-1]).split()
    if kind == "sequences" and words == ["nil"]:
        return []
    if len(words) == 1:
        return earlier(words[0])
    if kind == "sequences":
        return parse_table(form, kind)
    if kind == "ranges" and len(words) == 4 and words[0] == "(ranges-change":
        return ranges_change(earlier(words[1]), changes(words[2]),
                             changes(words[3][:-1]))
    if (kind == "runs" and len(words) == 3
            and words[0].endswith("-run-list-change")):
        return run_list_change(earlier(words[1]), changes(words[2][:-1]))
    if (kind == "map" and len(words) == 3
            and words[0] == "(tmap::update-from-alist"):
        table = dict(earlier(words[2][:-1]))
        table.update(changes(words[1]))
        return table
    die("%s of Unicode %s is not as this script writes it"
        % (const, version))


def read_form_list(version, name, base):
    """The list BASE of VERSION that Book.form_list wrote, as the list
    of the normalized texts of its forms, read back from the generated
    book NAME of VERSION and, if it is not written in full there, from
    those of the versions before it.  None if the book or the list is
    not there."""
    text = generated_book_text(version, name)
    const = "*%s-v%s*" % (base, version)
    form = constant_form(text, const) if text is not None else None
    if form is None:
        return None
    if not form.startswith("(defconsts "):
        word = normalized(form[len("(defconst " + const):-1])
        match = re.fullmatch(r"\*%s-v([0-9.]+)\*" % re.escape(base), word)
        if not match:
            die("%s of Unicode %s is not as this script writes it"
                % (const, version))
        return read_form_list(match.group(1), name, base)
    body = form[len("(defconsts " + const):-1].strip()
    if body == "nil":
        return []
    if not body.startswith("(list "):
        die("%s of Unicode %s is not as this script writes it"
            % (const, version))
    items = []
    at = body.find("(", 1)
    while at != -1:
        end = sexp_end(body, at)
        items.append(normalized(body[at:end]))
        at = body.find("(", end)
    return items


###############################################################################
# Writing ACL2.

def hexcp(cp):
    return "#x%04X" % cp


def wrapped_entry(cp, cps):
    """The text of the entry of a tree map from CP to the list of code
    points CPS, on several lines if it is long."""
    lines = ["(" + hexcp(cp)]
    for c in cps:
        if len(lines[-1]) + 1 + len(hexcp(c)) > 72:
            lines.append(" " + hexcp(c))
        else:
            lines[-1] += " " + hexcp(c)
    return "\n     ".join(lines) + ")"


class Book:
    """The text of one generated book."""

    def __init__(self, version, name, title, sources, includes,
                 system_includes=(), derived_from=None):
        self.version = version
        self.name = name
        self.lines = []
        out = self.lines.append
        out("; Unicode Library")
        out(";")
        out("; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)")
        out(";")
        out("; License: A 3-clause BSD license."
            " See the LICENSE file distributed with ACL2.")
        out(";")
        out("; Author: Eric McCarthy (bendyarm on GitHub)")
        out("")
        out(";" * 80)
        out("")
        out("; " + title)
        out(";")
        out("; This file is GENERATED by ../../tools/generate-ucd-books.py"
            " -- do not edit it.")
        out("; To regenerate it, see the README.md file"
            " in the directory two levels up.")
        out(";")
        out("; Unicode version: " + version)
        for source in sources:
            out("; Source: " + source.url)
            out("; SHA-256: " + source.sha256)
        out(";")
        if derived_from is None:
            out("; The tables in this file are derived from"
                " the Unicode Character Database,")
            out("; which is Copyright (C) Unicode, Inc."
                " and is distributed under the")
        else:
            out("; The tables in this file are derived from"
                " the data files of %s," % derived_from)
            out("; which are Copyright (C) Unicode, Inc."
                " and are distributed under the")
        out("; Unicode License V3;"
            " see the file LICENSE-UNICODE two directories up.")
        out("")
        out(";" * 80)
        out("")
        out('(in-package "UNICODE")')
        out("")
        for include in includes:
            out('(include-book "../../%s")' % include)
        if includes:
            out("")
        for include in system_includes:
            out('(include-book "%s" :dir :system)' % include)
        if system_includes:
            out("")

    def comment(self, text=""):
        for line in text.split("\n"):
            self.lines.append(("; " + line).rstrip())

    def blank(self):
        self.lines.append("")

    def rule(self):
        self.lines.append(";" * 80)
        self.lines.append("")

    def constant(self, name):
        return "*%s-v%s*" % (name, self.version)

    def add_include(self, include):
        """Include the library book INCLUDE, after the books of the
        library that are included already, if it is not one of them."""
        line = '(include-book "../../%s")' % include
        if line in self.lines:
            return
        last = max(at for at, text in enumerate(self.lines)
                   if text.startswith('(include-book "../../'))
        self.lines.insert(last + 1, line)

    def previous_table(self, base, kind):
        """The version before this one and its table BASE, as read_table
        gives it; or (None, None) for the lowest version."""
        before = previous_version(self.version)
        if before is None:
            return None, None
        return before, read_table(before, self.name, base, kind)

    def same_as(self, const, base, before):
        """Emit CONST as the table BASE of the version BEFORE."""
        self.add_include("data/v%s/%s" % (before, self.name))
        self.lines.append("(defconst %s" % const)
        self.lines.append("  *%s-v%s*)" % (base, before))

    def write_ranges(self, const, ranges):
        """Emit CONST as the list of the ranges RANGES."""
        # With defconsts the list is built when the book is certified and
        # its value is stored in the certificate, so loading the compiled
        # book never calls LIST with a separate argument for each range.
        self.lines.append("(defconsts %s" % const)
        if not ranges:
            self.lines.append("  nil)")
            return
        items = ["(range %s %s)" % (hexcp(lo), hexcp(hi))
                 for lo, hi in ranges]
        self.lines.append("  (list %s" % items[0])
        for item in items[1:]:
            self.lines.append("        %s" % item)
        self.lines[-1] += "))"

    def range_list(self, name, has, what):
        """Emit a constant whose value is the list of the maximal ranges
        of the code points cp with has[cp] true."""
        ranges = to_ranges(has)
        check_ranges(ranges)
        self.comment("%s: %d ranges, %d code points."
                     % (what, len(ranges), sum(has)))
        const = self.constant(name)
        before, old = self.previous_table(name, "ranges")
        lost = gained = None
        if old is not None and old != ranges:
            lost = ranges_minus(old, ranges)
            gained = ranges_minus(ranges, old)
            if not few_changes(len(lost) + len(gained), len(ranges)):
                lost = gained = None
            elif ranges_change(old, lost, gained) != ranges:
                die("the changes of %s do not give its table" % const)
        if old is not None and old == ranges:
            self.comment("They are the ranges of Unicode %s." % before)
            self.blank()
            self.same_as(const, name, before)
        elif lost is not None:
            self.comment(
                "They are the code points that have it in Unicode %s,\n"
                "without those that lose it (%s) and with those that"
                " gain it\n(%s)."
                % (before, count_of(len(lost), "range"),
                   count_of(len(gained), "range")))
            self.blank()
            words = []
            for word, changes in (("lost", lost), ("gained", gained)):
                if not changes:
                    words.append("nil")
                    continue
                changes_const = self.constant("%s-%s" % (name, word))
                self.write_ranges(changes_const, changes)
                self.blank()
                words.append(changes_const)
            self.add_include("range-operations")
            self.add_include("data/v%s/%s" % (before, self.name))
            self.lines.append("(defconst %s" % const)
            self.lines.append("  (ranges-change *%s-v%s*" % (name, before))
            self.lines.append("                 %s" % words[0])
            self.lines.append("                 %s))" % words[1])
        else:
            self.blank()
            self.write_ranges(const, ranges)
        self.blank()
        self.assert_equal("(len %s)" % const, len(ranges))
        self.assert_equal("(range-list-size %s)" % const, sum(has))
        if lost is not None:
            self.assert_holds("(ranges-normalized-p %s)" % const)
        self.blank()

    def write_runs(self, const, macro, runs, strings):
        """Emit CONST as the list of the runs RUNS, written with the
        macro MACRO; STRINGS gives, for the value of a run, the list of
        the strings to write after its two code points."""
        # With defconsts the list is built when the book is certified and
        # its value is stored in the certificate; a defconst of this size
        # takes the Lisp compiler much longer.
        self.lines.append("(defconsts %s" % const)
        self.lines.append("  (%s" % macro)
        for lo, hi, value in runs:
            line = "   (%s %s" % (hexcp(lo), hexcp(hi))
            for string in strings(value):
                assert '"' not in string and "\\" not in string
                word = ' "%s"' % string
                if len(line) + len(word) > 78:
                    self.lines.append(line)
                    line = "   " + word
                else:
                    line += word
            self.lines.append(line + ")")
        self.lines[-1] += "))"

    def run_table(self, name, macro, covers, runs, strings):
        """Emit a constant whose value is a list of runs, written with
        the macro MACRO; STRINGS gives, for the value of a run, the list
        of the strings to write after its two code points.  The runs
        must cover every code point, which the predicate COVERS checks
        when the book is certified."""
        assert runs and runs[0][0] == 0 and runs[-1][1] == MAX_CP
        assert all(runs[i][1] + 1 == runs[i + 1][0]
                   for i in range(len(runs) - 1))
        const = self.constant(name)
        rows = [(lo, hi, tuple(strings(value))) for lo, hi, value in runs]
        before, old = self.previous_table(name, "runs")
        changes = None
        if old is not None and old != rows:
            old_rows = set(old)
            changes = [at for at, row in enumerate(rows)
                       if row not in old_rows]
            if not few_changes(len(changes), len(rows)):
                changes = None
            elif run_list_change(old, [rows[at] for at in changes]) != rows:
                die("the changes of %s do not give its table" % const)
        if old is not None and old == rows:
            self.comment("The runs are those of Unicode %s." % before)
            self.blank()
            self.same_as(const, name, before)
        elif changes is not None:
            self.comment(
                "The runs of this version that are not runs of Unicode %s:"
                "\n%d of the %d runs.  The table is the table of %s,"
                " where\nthese runs give their values to their code points."
                % (before, len(changes), len(rows), before))
            self.blank()
            changes_const = self.constant(name + "-changes")
            self.write_runs(changes_const, macro,
                            [runs[at] for at in changes], strings)
            self.blank()
            prefix = covers[:-len("-run-list-covers-p")]
            self.add_include("data/v%s/%s" % (before, self.name))
            self.lines.append("(defconst %s" % const)
            self.lines.append("  (%s-run-list-change" % prefix)
            self.lines.append("   *%s-v%s*" % (name, before))
            self.lines.append("   %s))" % changes_const)
        else:
            self.write_runs(const, macro, runs, strings)
        self.blank()
        self.assert_equal("(len %s)" % const, len(runs))
        form = "(%s 0 #x10FFFF %s)" % (covers, const)
        if len(" " + form + ")") <= 80:
            self.assert_holds(form)
        else:
            self.lines.append("(assert-event")
            self.lines.append(" (%s" % covers)
            self.lines.append("  0 #x10FFFF %s))" % const)
        self.blank()
        return const

    def assert_range_list_size(self, ranges_form, size):
        """Emit an assertion on the number of code points of a list of
        ranges, given as lines of ACL2."""
        self.lines.append("(assert-event")
        self.lines.append(" (equal (range-list-size")
        for line in ranges_form[:-1]:
            self.lines.append("         " + line)
        self.lines.append("         %s)" % ranges_form[-1])
        self.lines.append("        %d))" % size)

    def map_changes(self, name, entries):
        """For the table NAME of a tree map whose entries have the texts
        ENTRIES: the version before this one, its table as read_table
        gives it, and the indexes of the entries that are not entries
        of that table if they are few enough and no entry of it is
        removed, or else None."""
        new = {entry_key(entry): normalized(entry) for entry in entries}
        before, old = self.previous_table(name, "map")
        changes = None
        if old is not None and old != new and not set(old) - set(new):
            changes = [at for at, entry in enumerate(entries)
                       if old.get(entry_key(entry)) != normalized(entry)]
            if not few_changes(len(changes), len(entries)):
                changes = None
        same = old is not None and old == new
        return before, same, changes

    def map_from_changes(self, const, name, before, changes_const):
        """Emit CONST as the tree map NAME of the version BEFORE updated
        with the entries of the alist CHANGES_CONST."""
        self.add_include("data/v%s/%s" % (before, self.name))
        self.lines.append("(defconst %s" % const)
        self.lines.append("  (tmap::update-from-alist")
        self.lines.append("   %s" % changes_const)
        self.lines.append("   *%s-v%s*))" % (name, before))

    def tree_map(self, name, entries, quoted, recognizer):
        """Emit a constant whose value is the tree map with the given
        entries, which are the texts of the pairs of an alist: either
        the elements of a quoted list, or forms to evaluate."""
        const = self.constant(name)
        before, same, changes = self.map_changes(name, entries)
        if same:
            self.comment("The entries are those of Unicode %s." % before)
            self.blank()
            self.same_as(const, name, before)
        elif changes is not None:
            self.comment(
                "The entries of this version that are not entries of"
                " Unicode %s:\n%d of the %d entries; no entry of %s"
                " is removed."
                % (before, len(changes), len(entries), before))
            self.blank()
            changes_const = self.constant(name + "-changes")
            items = [entries[at] for at in changes]
            self.lines.append("(defconsts %s" % changes_const)
            if quoted:
                self.lines.append("  '(%s" % items[0])
                for item in items[1:]:
                    self.lines.append("    %s" % item)
            else:
                self.lines.append("  (list %s" % items[0])
                for item in items[1:]:
                    self.lines.append("        %s" % item)
            self.lines[-1] += "))"
            self.blank()
            self.map_from_changes(const, name, before, changes_const)
        else:
            self.lines.append("(defconsts %s" % const)
            self.lines.append("  (tmap::update-from-alist")
            if not entries:
                self.lines.append("   nil")
            elif quoted:
                self.lines.append("   '(%s" % entries[0])
                for entry in entries[1:]:
                    self.lines.append("     %s" % entry)
                self.lines[-1] += ")"
            else:
                self.lines.append("   (list %s" % entries[0])
                for entry in entries[1:]:
                    self.lines.append("         %s" % entry)
                self.lines[-1] += ")"
            self.lines.append("   (tmap::empty)))")
        self.blank()
        self.assert_holds("(%s %s)" % (recognizer, const))
        self.assert_equal("(tmap::size %s)" % const, len(entries))
        return const

    def form_list(self, name, items, recognizer):
        """Emit a constant whose value is the list of the values of the
        forms ITEMS: the constant of the version before this one if
        that has the same forms, and otherwise the list in full."""
        const = self.constant(name)
        before = previous_version(self.version)
        old = read_form_list(before, self.name, name) if before else None
        if old is not None and old == [normalized(item) for item in items]:
            self.comment("The entries are those of Unicode %s." % before)
            self.blank()
            self.same_as(const, name, before)
        else:
            self.lines.append("(defconsts %s" % const)
            if not items:
                self.lines.append("  nil)")
            else:
                self.lines.append("  (list %s" % items[0])
                for item in items[1:]:
                    self.lines.append("        %s" % item)
                self.lines[-1] += "))"
        self.blank()
        self.assert_holds("(%s %s)" % (recognizer, const))
        self.assert_equal("(len %s)" % const, len(items))
        return const

    def assert_holds(self, form):
        """Emit an assertion that FORM is true."""
        line = "(assert-event %s)" % form
        if len(line) <= 79:
            self.lines.append(line)
        else:
            self.lines.append("(assert-event")
            self.lines.append(" %s)" % form)

    def assert_equal(self, left, right):
        """Emit an assertion that LEFT is equal to RIGHT."""
        line = "(assert-event (equal %s %s))" % (left, right)
        if len(line) <= 79:
            self.lines.append(line)
        else:
            self.lines.append("(assert-event")
            self.lines.append(" (equal %s" % left)
            self.lines.append("        %s))" % right)

    def text(self):
        return "\n".join(self.lines).rstrip("\n") + "\n"


def book_derived_core_properties(version, sources):
    source = sources["DerivedCoreProperties.txt"]
    parsed = parse_property_file(source)
    book = Book(version, "derived-core-properties",
                "Properties from DerivedCoreProperties.txt.",
                [source], ["ranges"], ["std/util/defconsts"])
    xid_start = binary_property(source, parsed, "XID_Start")
    xid_continue = binary_property(source, parsed, "XID_Continue")
    book.range_list("xid-start", xid_start, "XID_Start")
    book.rule()
    book.range_list("xid-continue", xid_continue, "XID_Continue")
    book.rule()
    book.range_list("default-ignorable-code-point",
                    binary_property(source, parsed,
                                    "Default_Ignorable_Code_Point"),
                    "Default_Ignorable_Code_Point")
    names = ["ID_Start", "ID_Continue", "Grapheme_Extend",
             "Alphabetic", "Lowercase", "Uppercase", "Cased",
             "Case_Ignorable", "Changes_When_Lowercased",
             "Changes_When_Uppercased", "Changes_When_Titlecased",
             "Changes_When_Casemapped", "Changes_When_Casefolded",
             "Math", "Grapheme_Base", "Grapheme_Link"]
    for name in names:
        book.rule()
        book.range_list(name.lower().replace("_", "-"),
                        binary_property(source, parsed, name), name)
    check_properties(source, parsed,
                     ["XID_Start", "XID_Continue",
                      "Default_Ignorable_Code_Point", "InCB"] + names,
                     [])
    incb = enumerated_property(source, parsed, "InCB")
    if set(incb) != {"None", "Linker", "Consonant", "Extend"}:
        die("%s: the values of InCB are not None, Linker, Consonant"
            " and Extend" % source.relpath)
    for value in ["Linker", "Consonant", "Extend"]:
        book.rule()
        book.range_list("indic-conjunct-break-" + value.lower(),
                        [v == value for v in incb],
                        "Indic_Conjunct_Break=" + value)
    return book


def book_prop_list(version, sources):
    source = sources["PropList.txt"]
    parsed = parse_property_file(source)
    book = Book(version, "prop-list",
                "Properties from PropList.txt.",
                [source], ["ranges"], ["std/util/defconsts"])
    book.range_list("pattern-white-space",
                   binary_property(source, parsed, "Pattern_White_Space"),
                   "Pattern_White_Space")
    book.rule()
    book.range_list("bidi-control",
                   binary_property(source, parsed, "Bidi_Control"),
                   "Bidi_Control")
    names = ["Join_Control", "Variation_Selector",
             "Noncharacter_Code_Point", "Deprecated",
             "Prepended_Concatenation_Mark", "Pattern_Syntax",
             "Other_ID_Start", "Other_ID_Continue",
             "ID_Compat_Math_Start", "ID_Compat_Math_Continue",
             "Regional_Indicator", "White_Space",
             "Other_Grapheme_Extend", "Other_Alphabetic",
             "Other_Lowercase", "Other_Uppercase",
             "Soft_Dotted", "Ideographic",
             "ASCII_Hex_Digit", "Hex_Digit",
             "Dash", "Hyphen", "Quotation_Mark",
             "Terminal_Punctuation", "Sentence_Terminal",
             "Diacritic", "Extender",
             "Other_Math", "Other_Default_Ignorable_Code_Point",
             "Unified_Ideograph", "Radical",
             "IDS_Unary_Operator", "IDS_Binary_Operator",
             "IDS_Trinary_Operator",
             "Logical_Order_Exception", "Modifier_Combining_Mark"]
    for name in names:
        book.rule()
        book.range_list(name.lower().replace("_", "-"),
                        binary_property(source, parsed, name), name)
    check_properties(source, parsed,
                     ["Pattern_White_Space", "Bidi_Control"] + names, [])
    return book


def combining_classes(sources):
    """Canonical_Combining_Class of every code point, as ints,
    from extracted/DerivedCombiningClass.txt."""
    source = sources["extracted/DerivedCombiningClass.txt"]
    aliases = parse_value_aliases(sources["PropertyValueAliases.txt"])
    value = enumerated_property(source, parse_property_file(source))

    def number(v):
        # The data lines give numbers; the @missing line gives a name.
        if re.match(r"^\d+$", v):
            n = int(v)
        elif ("ccc", v) in aliases:
            n = int(aliases[("ccc", v)][0])
        else:
            die("%s: unknown combining class %r" % (source.relpath, v))
        if not (0 <= n <= 254):
            die("%s: bad combining class %r" % (source.relpath, v))
        return n

    cache = {}
    result = []
    for v in value:
        if v not in cache:
            cache[v] = number(v)
        result.append(cache[v])
    return result


def book_derived_combining_class(version, sources):
    source = sources["extracted/DerivedCombiningClass.txt"]
    book = Book(version, "derived-combining-class",
                "Canonical_Combining_Class,"
                " from extracted/DerivedCombiningClass.txt.",
                [source], ["maps"], ["std/util/defconsts"])
    ccc = combining_classes(sources)
    entries = [(cp, c) for cp, c in enumerate(ccc) if c != 0]
    book.comment(
        "The map from the code points whose Canonical_Combining_Class\n"
        "is not 0 (Not_Reordered) to their classes.\n"
        "All the code points that are not in the map have class 0:\n"
        "that is the file's @missing default, and the generator checks\n"
        "that the code points the file lists with class 0 are not here.\n"
        "%d code points, %d distinct classes."
        % (len(entries), len(set(c for _, c in entries))))
    book.blank()
    book.tree_map("canonical-combining-class",
                  ["(%s . %d)" % (hexcp(cp), c) for cp, c in entries],
                  True, "combining-class-mapp")
    return book


def parse_decimal_digits(source):
    """The decimal digit values of UnicodeData.txt, as a dict.

    Field 6 is the value of a decimal digit, from 0 to 9; a character
    that has it has Numeric_Type=Decimal, and then fields 7 and 8 have
    the same value (UAX #44, Table 9).  The ranges that are given by a
    First and a Last line have no values.
    """
    digits = {}
    for number, line in enumerate(source.lines, start=1):
        if not line:
            continue
        fields = line.split(";")
        if fields[6] == "":
            continue
        where = "%s:%d" % (source.relpath, number)
        if not re.match(r"^[0-9]$", fields[6]):
            die("%s: bad decimal digit value" % where)
        if fields[7] != fields[6] or fields[8] != fields[6]:
            die("%s: fields 6, 7 and 8 differ for a decimal digit" % where)
        if fields[1].endswith(", First>") or fields[1].endswith(", Last>"):
            die("%s: decimal digit value in a First/Last range" % where)
        digits[int(fields[0], 16)] = int(fields[6])
    return digits


def parse_bidi_classes(source):
    """The Bidi_Class of the code points that UnicodeData.txt lists.

    Field 4 is the Bidi_Class, by its abbreviation.  Return a dict from
    the listed code points to it; a First and a Last line give it to the
    code points between them too.  Used only to cross-check
    extracted/DerivedBidiClass.txt, which also has the default values of
    the code points that UnicodeData.txt does not list.
    """
    classes = {}
    first = None
    for number, line in enumerate(source.lines, start=1):
        if not line:
            continue
        fields = line.split(";")
        where = "%s:%d" % (source.relpath, number)
        if fields[4] not in BIDI_CLASSES:
            die("%s: bad bidirectional class" % where)
        cp = int(fields[0], 16)
        lo = cp
        if fields[1].endswith(", Last>"):
            if first is None or fields[4] != classes[first]:
                die("%s: First and Last lines differ" % where)
            lo = first + 1
        first = cp if fields[1].endswith(", First>") else None
        for c in range(lo, cp + 1):
            classes[c] = fields[4]
    return classes


def book_unicode_data(version, sources):
    source = sources["UnicodeData.txt"]
    book = Book(version, "unicode-data",
                "Decomposition mappings and decimal digit values,"
                " from UnicodeData.txt.",
                [source], ["maps"], ["std/util/defconsts"])
    ccc, decomposition, listed, _ = parse_unicode_data(source)

    # Cross-check: field 3 against extracted/DerivedCombiningClass.txt.
    derived_ccc = combining_classes(sources)
    for cp in range(NUM_CP):
        if ccc[cp] != derived_ccc[cp]:
            die("combining class of U+%04X: UnicodeData.txt has %d,"
                " DerivedCombiningClass.txt has %d"
                % (cp, ccc[cp], derived_ccc[cp]))

    # Cross-check: field 5 against extracted/DerivedDecompositionType.txt.
    # The Hangul syllables have type Canonical there although their
    # decompositions are not listed in UnicodeData.txt.
    dt_source = sources["extracted/DerivedDecompositionType.txt"]
    dt = enumerated_property(dt_source, parse_property_file(dt_source))
    for cp in range(NUM_CP):
        if HANGUL_S_BASE <= cp < HANGUL_S_BASE + HANGUL_S_COUNT:
            expected = "Canonical"
            if decomposition[cp] is not None:
                die("U+%04X: Hangul syllable with a listed decomposition"
                    % cp)
        elif decomposition[cp] is None:
            expected = "None"
        elif decomposition[cp][0] is None:
            expected = "Canonical"
        else:
            expected = "a compatibility type"
        actual = dt[cp]
        if actual not in ("None", "Canonical"):
            actual = "a compatibility type"
        if actual != expected:
            die("decomposition type of U+%04X: UnicodeData.txt implies %s,"
                " DerivedDecompositionType.txt has %s"
                % (cp, expected, dt[cp]))

    canonical = [(cp, d[1]) for cp, d in enumerate(decomposition)
                 if d is not None and d[0] is None]
    compatibility = [(cp, d[1]) for cp, d in enumerate(decomposition)
                     if d is not None and d[0] is not None]

    def items(table):
        return ["(%s)" % " ".join(hexcp(c) for c in [cp] + mapping)
                for cp, mapping in table]

    book.comment(
        "This file has the Decomposition_Mapping property (field 5 of\n"
        "UnicodeData.txt), in two maps: one for the canonical mappings\n"
        "(the ones without a <tag>) and one for the compatibility\n"
        "mappings (the ones with a <tag>; the tag is not recorded here).\n"
        "Each map is built from an alist whose entries are lists:\n"
        "a code point, then the code points of its mapping.\n"
        "The mappings are as in the file: they are not expanded\n"
        "recursively.  A code point that is in neither map has no\n"
        "decomposition mapping (that is, it maps to itself), with the\n"
        "exception of the Hangul syllables U+AC00..U+D7A3, whose canonical\n"
        "decompositions are given by an algorithm, not by the file.\n"
        "(The code points of the First/Last ranges of the file, and the\n"
        "code points that the file does not list, have no mappings.)")
    book.blank()
    book.comment("Canonical decomposition mappings: %d entries."
                 % len(canonical))
    book.blank()
    book.tree_map("canonical-decomposition-mapping", items(canonical),
                  True, "decomposition-mapp")
    book.blank()
    book.rule()
    book.comment("Compatibility decomposition mappings: %d entries."
                 % len(compatibility))
    book.blank()
    book.tree_map("compatibility-decomposition-mapping",
                  items(compatibility), True, "decomposition-mapp")
    digits = parse_decimal_digits(source)
    book.blank()
    book.rule()
    book.comment(
        "The values of the decimal digits (field 6 of UnicodeData.txt):\n"
        "a map from the code points that have Numeric_Type=Decimal\n"
        "to their values, which are numbers from 0 to 9.\n"
        "%d entries." % len(digits))
    book.blank()
    book.tree_map("decimal-digit",
                  ["(%s . %d)" % (hexcp(cp), v)
                   for cp, v in sorted(digits.items())],
                  True, "decimal-digit-mapp")
    return book


def parse_simple_case_mappings(source):
    """The simple case mappings of UnicodeData.txt: three dicts from the
    code points that have a mapping to the code point of the mapping,
    for fields 12, 13 and 14 (Simple_Uppercase_Mapping,
    Simple_Lowercase_Mapping and Simple_Titlecase_Mapping).  A code point
    whose field is empty is not in the dict."""
    upper, lower, title = {}, {}, {}
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        if not line:
            continue
        fields = line.split(";")
        cp = int(fields[0], 16)
        for table, field in ((upper, 12), (lower, 13), (title, 14)):
            if not fields[field]:
                continue
            if not re.match(r"^[0-9A-F]{4,6}$", fields[field]):
                die("%s: bad case mapping in field %d" % (where, field))
            if fields[1].endswith((", First>", ", Last>")):
                die("%s: case mapping in a First/Last range" % where)
            table[cp] = int(fields[field], 16)
    return upper, lower, title


# The languages of the lines of SpecialCasing.txt, with the names of the
# values of the type casing-language of ../special-casing-tables.lisp.
LANGUAGES = {"lt": "lithuanian", "tr": "turkish", "az": "azerbaijani"}


def parse_special_casing(source):
    """SpecialCasing.txt: (unconditional, final_sigma, others), where
    unconditional is a dict from the code points of the lines without a
    condition list to their (lower, title, upper) mappings, each a list
    of code points; final_sigma is the same for the lines whose condition
    list is Final_Sigma alone; and others is the list of the other
    lines, whose condition lists have a language ID, in the order of the
    file: each is (code point, language, contexts, mappings), where
    language is one of LANGUAGES and contexts is the list of the other
    conditions, each a pair of a casing context and whether it is
    preceded by Not_.  A condition is a casing context of the Unicode
    Standard (Section 3.13, Table 3-17), possibly preceded by Not_, or
    else a language ID; case distinctions in the condition list are not
    significant (as the file says)."""
    contexts = {"final_sigma", "after_soft_dotted", "more_above",
                "before_dot", "after_i"}
    unconditional, final_sigma, others, seen = {}, {}, [], set()
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#")[0].strip()
        if not line:
            continue
        fields = [" ".join(field.split()) for field in line.split(";")]
        if fields[-1] != "" or len(fields) not in (5, 6):
            die("%s: expected 4 or 5 fields, each followed by ';'" % where)
        fields = fields[:-1]
        if not re.match(r"^[0-9A-F]{4,6}$", fields[0]):
            die("%s: bad code point" % where)
        if not all(re.match(r"^([0-9A-F]{4,6}( [0-9A-F]{4,6})*)?$", field)
                   for field in fields[1:4]):
            die("%s: bad mapping" % where)
        cp = int(fields[0], 16)
        mapping = tuple([int(word, 16) for word in field.split()]
                        for field in fields[1:4])
        if len(fields) == 4:
            if cp in unconditional:
                die("%s: second unconditional mapping of U+%04X"
                    % (where, cp))
            unconditional[cp] = mapping
            continue
        conditions = fields[4].lower().split()
        languages, line_contexts = [], []
        for condition in conditions:
            negated = condition.startswith("not_")
            context = condition[4:] if negated else condition
            if context in contexts:
                line_contexts.append((context, negated))
                continue
            if not re.match(r"^[a-z]{2,3}([-_][a-z0-9]+)*$", condition):
                die("%s: %s is neither a casing context nor a language ID"
                    % (where, condition))
            languages.append(condition)
        if languages:
            if len(languages) != 1:
                die("%s: a condition list with two language IDs" % where)
            if languages[0] not in LANGUAGES:
                die("%s: the language %s is not one of %s"
                    % (where, languages[0], ", ".join(sorted(LANGUAGES))))
            if (cp, languages[0]) in seen:
                die("%s: second mapping of U+%04X for the language %s"
                    % (where, cp, languages[0]))
            seen.add((cp, languages[0]))
            others.append((cp, languages[0], line_contexts, mapping))
        elif conditions == ["final_sigma"]:
            if cp in final_sigma:
                die("%s: second Final_Sigma mapping of U+%04X" % (where, cp))
            final_sigma[cp] = mapping
        else:
            die("%s: a condition list without a language ID that is not"
                " Final_Sigma alone" % where)
    return unconditional, final_sigma, others


def book_case_mappings(version, sources):
    unicode_data = sources["UnicodeData.txt"]
    special = sources["SpecialCasing.txt"]
    book = Book(version, "case-mappings",
                "Case mappings, from UnicodeData.txt and SpecialCasing.txt.",
                [unicode_data, special], ["maps", "special-casing-tables"],
                ["std/util/defconsts"])
    upper, lower, title = parse_simple_case_mappings(unicode_data)
    unconditional, final_sigma, others = parse_special_casing(special)
    book.comment(
        "The simple case mappings are fields 12, 13 and 14 of\n"
        "UnicodeData.txt: each table maps the code points whose field is\n"
        "not empty to the code point in the field.  The special casings\n"
        "are the lines of SpecialCasing.txt: each table maps a code point\n"
        "to its lowercase, titlecase and uppercase mappings, each a list\n"
        "of code points.  One table has the lines without a condition\n"
        "list, and another the lines whose condition list is\n"
        "Final_Sigma.  The other %d lines have a condition list with a\n"
        "language ID; they are a list, in the order of the file, each\n"
        "with its code point, its language, its other conditions, which\n"
        "are casing contexts, and its three mappings." % len(others))
    for name, table, field, what in (
            ("simple-uppercase-mapping", upper, 12,
             "Simple_Uppercase_Mapping"),
            ("simple-lowercase-mapping", lower, 13,
             "Simple_Lowercase_Mapping"),
            ("simple-titlecase-mapping", title, 14,
             "Simple_Titlecase_Mapping")):
        book.blank()
        book.rule()
        book.comment("%s (field %d of UnicodeData.txt): %s."
                     % (what, field, entries_of(len(table))))
        book.blank()
        book.tree_map(name,
                      ["(%s . %s)" % (hexcp(cp), hexcp(mapping))
                       for cp, mapping in sorted(table.items())],
                      True, "simple-case-mapping-mapp")

    def entries(table):
        return ["(cons %s (special-casing %s))"
                % (hexcp(cp), " ".join("'(%s)" % " ".join(map(hexcp, cps))
                                        for cps in mapping))
                for cp, mapping in sorted(table.items())]

    book.blank()
    book.rule()
    book.comment("The lines of SpecialCasing.txt without a condition list:"
                 " %s." % entries_of(len(unconditional)))
    book.blank()
    book.tree_map("special-casing", entries(unconditional), False,
                  "special-casing-mapp")
    book.blank()
    book.rule()
    book.comment("The lines of SpecialCasing.txt whose condition list is"
                 " Final_Sigma:\n%s." % entries_of(len(final_sigma)))
    book.blank()
    book.tree_map("final-sigma-special-casing", entries(final_sigma), False,
                  "special-casing-mapp")
    book.blank()
    book.rule()
    book.comment("The lines of SpecialCasing.txt whose condition list has a"
                 " language ID:\n%s." % entries_of(len(others)))
    book.blank()

    def line_form(line):
        cp, language, line_contexts, mapping = line
        conditions = " ".join(
            "(casing-condition (casing-context-%s) %s)"
            % (context.replace("_", "-"), "t" if negated else "nil")
            for context, negated in line_contexts)
        return ("(language-special-casing\n"
                "         %s (casing-language-%s)\n"
                "         %s\n"
                "         (special-casing %s))"
                % (hexcp(cp), LANGUAGES[language],
                   "(list %s)" % conditions if conditions else "nil",
                   " ".join("'(%s)" % " ".join(map(hexcp, cps))
                            for cps in mapping)))

    book.form_list("language-special-casing", list(map(line_form, others)),
                   "language-special-casing-listp")
    return book


def parse_case_folding(source):
    """CaseFolding.txt: (simple, full, turkic), where simple is a dict
    from the code points of the lines with the status C or S to their
    mappings, each a code point; full is a dict from the code points of
    the lines with the status F to their mappings, each a list of two or
    more code points; and turkic is a dict from the code points of the
    lines with the status T to their mappings, each a code point.
    The checks are those that make the simple case folding
    the mappings C and S, and the full case folding the mappings C and
    F (Unicode Standard, Section 3.13.3): a code point has at most one
    line of each status, a code point with a C line has no S or F line,
    and one with an S line has an F line."""
    simple, full, statuses, turkic = {}, {}, {}, {}
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#")[0].strip()
        if not line:
            continue
        fields = [" ".join(field.split()) for field in line.split(";")]
        if len(fields) != 4 or fields[3] != "":
            die("%s: expected 3 fields, each followed by ';'" % where)
        code, status, mapping = fields[:3]
        if not re.match(r"^[0-9A-F]{4,6}$", code):
            die("%s: bad code point" % where)
        if not re.match(r"^[0-9A-F]{4,6}( [0-9A-F]{4,6})*$", mapping):
            die("%s: bad mapping" % where)
        if status not in ("C", "S", "F", "T"):
            die("%s: unknown status %s" % (where, status))
        cp = int(code, 16)
        cps = [int(word, 16) for word in mapping.split()]
        if status in statuses.setdefault(cp, set()):
            die("%s: second line of status %s for U+%04X"
                % (where, status, cp))
        statuses[cp].add(status)
        if status == "T":
            if len(cps) != 1:
                die("%s: a mapping of status T with more than one code"
                    " point" % where)
            turkic[cp] = cps[0]
        elif status == "F":
            if len(cps) < 2:
                die("%s: a mapping of status F with one code point" % where)
            full[cp] = cps
        else:
            if len(cps) != 1:
                die("%s: a mapping of status %s with more than one code"
                    " point" % (where, status))
            simple[cp] = cps[0]
    for cp, have in sorted(statuses.items()):
        if "C" in have and ("S" in have or "F" in have):
            die("%s: U+%04X has a line of status C and one of status S"
                " or F" % (source.relpath, cp))
        if "S" in have and "F" not in have:
            die("%s: U+%04X has a line of status S and none of status F"
                % (source.relpath, cp))
    return simple, full, turkic


def book_case_folding(version, sources):
    source = sources["CaseFolding.txt"]
    book = Book(version, "case-folding",
                "Case folding, from CaseFolding.txt.",
                [source], ["maps"], ["std/util/defconsts"])
    simple, full, turkic = parse_case_folding(source)
    book.comment(
        "The lines of CaseFolding.txt with the status C or S give the\n"
        "simple case folding of their code point, a code point; those with\n"
        "the status F give its full case folding, which has two or three\n"
        "code points.  A code point without a line of status C or S folds\n"
        "to itself in the simple case folding, and one without a line of\n"
        "status F has its simple case folding as its full case folding.\n"
        "The %d lines with the status T are the foldings for Turkic\n"
        "languages, each a code point; a folding for those languages\n"
        "uses them in place of the other lines of their code points."
        % len(turkic))
    book.blank()
    book.rule()
    book.comment("Simple_Case_Folding (the lines with the status C or S):"
                 " %s." % entries_of(len(simple)))
    book.blank()
    book.tree_map("simple-case-folding",
                  ["(%s . %s)" % (hexcp(cp), hexcp(mapping))
                   for cp, mapping in sorted(simple.items())],
                  True, "simple-case-mapping-mapp")
    book.blank()
    book.rule()
    book.comment("The full case foldings of the lines with the status F:"
                 " %s." % entries_of(len(full)))
    book.blank()
    book.tree_map("full-case-folding",
                  ["(%s %s)" % (hexcp(cp), " ".join(map(hexcp, mapping)))
                   for cp, mapping in sorted(full.items())],
                  True, "case-folding-mapp")
    book.blank()
    book.rule()
    book.comment("The case foldings for Turkic languages (the lines with"
                 " the status T):\n%s." % entries_of(len(turkic)))
    book.blank()
    book.tree_map("turkic-case-folding",
                  ["(%s . %s)" % (hexcp(cp), hexcp(mapping))
                   for cp, mapping in sorted(turkic.items())],
                  True, "simple-case-mapping-mapp")
    return book


def full_composition_exclusion_from_primary_data(sources):
    """Full_Composition_Exclusion computed from CompositionExclusions.txt
    and UnicodeData.txt, as UAX #15 defines it.  Used only to cross-check
    DerivedNormalizationProps.txt."""
    ccc, decomposition, _, _ = parse_unicode_data(sources["UnicodeData.txt"])
    source = sources["CompositionExclusions.txt"]
    entries, _ = parse_property_file(source)
    excluded = [False] * NUM_CP
    for lo, hi, fields in entries:
        if fields:
            die("%s: unexpected fields" % source.relpath)
        for cp in range(lo, hi + 1):
            excluded[cp] = True
    for cp in range(NUM_CP):
        d = decomposition[cp]
        if d is None or d[0] is not None:
            continue
        mapping = d[1]
        if len(mapping) == 1:
            excluded[cp] = True  # singleton
        elif ccc[cp] != 0 or ccc[mapping[0]] != 0:
            excluded[cp] = True  # non-starter decomposition
    return excluded


def book_derived_normalization_props(version, sources):
    source = sources["DerivedNormalizationProps.txt"]
    parsed = parse_property_file(source)
    book = Book(version, "derived-normalization-props",
                "Properties from DerivedNormalizationProps.txt.",
                [source], ["ranges"], ["std/util/defconsts"])

    fce = binary_property(source, parsed, "Full_Composition_Exclusion")
    if fce != full_composition_exclusion_from_primary_data(sources):
        die("Full_Composition_Exclusion in DerivedNormalizationProps.txt"
            " differs from the one computed from CompositionExclusions.txt"
            " and UnicodeData.txt")
    book.range_list("full-composition-exclusion", fce,
                   "Full_Composition_Exclusion")

    # The quick check properties.  Their default, from the @missing
    # lines, is Yes; we emit the code points with the other values.
    for prop, name, values in [("NFD_QC", "nfd-quick-check", "N"),
                               ("NFC_QC", "nfc-quick-check", "NM"),
                               ("NFKD_QC", "nfkd-quick-check", "N"),
                               ("NFKC_QC", "nfkc-quick-check", "NM")]:
        value = enumerated_property(source, parsed, prop)
        seen = set(value)
        if not seen <= set(["Yes", "Y"] + list(values)):
            die("%s: unexpected values %r" % (prop, seen))
        if value[0] != "Yes":
            die("%s: the default is not Yes" % prop)
        for v, word in [("N", "no"), ("M", "maybe")]:
            if v in values:
                book.rule()
                book.range_list("%s-%s" % (name, word),
                               [x == v for x in value],
                               "%s=%s" % (prop, word.capitalize()))
    return book


def mapping_property(source, parsed, name):
    """A mapping property of a file whose lines are 'range ; NAME ;
    mapping', where the mapping is a sequence of code points, possibly
    empty: a dict from each code point that the file lists to its
    mapping, a list of code points.  The @missing line of the property
    must give the code point itself as the default."""
    entries, missing = parsed
    defaults = [(lo, hi, fields) for lo, hi, fields in missing
                if fields and fields[0] == name]
    if defaults != [(0, MAX_CP, [name, "<code point>"])]:
        die("%s: the @missing line of %s is not 0000..10FFFF with the"
            " value <code point>" % (source.relpath, name))
    mapping = {}
    for lo, hi, fields in entries:
        if fields[0] != name:
            continue
        if len(fields) != 2:
            die("%s: bad line for %s at U+%04X"
                % (source.relpath, name, lo))
        if not re.match(r"^([0-9A-F]{4,6}( [0-9A-F]{4,6})*)?$", fields[1]):
            die("%s: bad mapping for %s at U+%04X"
                % (source.relpath, name, lo))
        cps = [int(word, 16) for word in fields[1].split()]
        if any(cp > MAX_CP for cp in cps):
            die("%s: bad mapping for %s at U+%04X"
                % (source.relpath, name, lo))
        for cp in range(lo, hi + 1):
            if cp in mapping:
                die("%s: U+%04X listed twice for %s"
                    % (source.relpath, cp, name))
            mapping[cp] = cps
    if not mapping:
        die("%s: property %s not found" % (source.relpath, name))
    return mapping


def book_nfkc_casefold(version, sources):
    source = sources["DerivedNormalizationProps.txt"]
    parsed = parse_property_file(source)
    book = Book(version, "nfkc-casefold",
                "The NFKC_Casefold mappings, from"
                " DerivedNormalizationProps.txt.",
                [source], ["maps", "ranges"], ["std/util/defconsts"])
    book.comment(
        "The mappings NFKC_Casefold and NFKC_Simple_Casefold map a code\n"
        "point to a sequence of code points, which may be empty.  The\n"
        "maps here have the code points that the file lists; a code point\n"
        "that it does not list maps to itself, as its @missing lines say.")
    for prop, name in [("NFKC_CF", "nfkc-casefold"),
                       ("NFKC_SCF", "nfkc-simple-casefold")]:
        mapping = mapping_property(source, parsed, prop)
        book.blank()
        book.rule()
        book.comment("%s: %s, %d of them empty."
                     % (prop, entries_of(len(mapping)),
                        sum(1 for cps in mapping.values() if not cps)))
        book.blank()
        book.tree_map(name,
                      [wrapped_entry(cp, cps)
                       for cp, cps in sorted(mapping.items())],
                      True, "nfkc-casefold-mapp")
    book.blank()
    book.rule()
    book.range_list("changes-when-nfkc-casefolded",
                    binary_property(source, parsed,
                                    "Changes_When_NFKC_Casefolded"),
                    "Changes_When_NFKC_Casefolded")
    return book


def book_derived_bidi_class(version, sources):
    source = sources["extracted/DerivedBidiClass.txt"]
    aliases = parse_value_aliases(sources["PropertyValueAliases.txt"])
    book = Book(version, "derived-bidi-class",
                "Bidi_Class, from extracted/DerivedBidiClass.txt.",
                [source], ["maps", "bidi-class-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    short = {}
    for v in set(value):
        if ("bc", v) not in aliases:
            die("%s: unknown Bidi_Class %r" % (source.relpath, v))
        short[v] = aliases[("bc", v)][0]
    # Cross-check with field 4 of UnicodeData.txt, for the code points
    # that it lists (the others have default values, which only the
    # derived file gives).
    listed = parse_bidi_classes(sources["UnicodeData.txt"])
    for cp, v in sorted(listed.items()):
        if short[value[cp]] != v:
            die("%s: U+%04X is %s here but %s in UnicodeData.txt"
                % (source.relpath, cp, short[value[cp]], v))
    # For the first table we keep only the nine classes of interest.
    entries = [(cp, short[v]) for cp, v in enumerate(value)
               if short[v] in BIDI_EXPLICIT_FORMATTING]
    if set(v for _, v in entries) != set(BIDI_EXPLICIT_FORMATTING):
        die("%s: some explicit formatting class has no code points"
            % source.relpath)
    book.comment(
        "The map from the code points whose Bidi_Class is one of the\n"
        "classes of the explicit directional formatting characters\n"
        "(UAX #9, Sections 2.1 to 2.5) to their classes:\n"
        "LRE, RLE, LRO, RLO, PDF, LRI, RLI, FSI, PDI.\n"
        "The table after this one has all the values of Bidi_Class.\n"
        "The classes are read from the derived file, honoring its\n"
        "@missing lines.\n"
        "%d code points." % len(entries))
    book.blank()
    book.tree_map("bidi-formatting-class",
                  ["(cons %s (bidi-formatting-class-%s))"
                   % (hexcp(cp), v.lower()) for cp, v in entries],
                  False, "bidi-formatting-class-mapp")
    # The whole property.
    value = [short[v] for v in value]
    if set(value) != set(BIDI_CLASSES):
        die("%s: the values are not the 23 of UAX #9, Table 4"
            % source.relpath)
    long_name = {v: aliases[("bc", v)][1] for v in BIDI_CLASSES}
    runs = to_runs(value)
    count = {v: 0 for v in BIDI_CLASSES}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.blank()
    book.rule()
    book.comment(
        "The Bidi_Class of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the abbreviation of the value;\n"
        "the macro bidi-class-run-table makes the list of runs"
        " from the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The values are read from the derived file, honoring its @missing"
        " lines,\n"
        "which give the defaults of the code points that are not assigned.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in BIDI_CLASSES:
        book.comment("  %-3s  %-23s %7d" % (v, long_name[v], count[v]))
    book.blank()
    const = book.run_table("bidi-class", "bidi-class-run-table",
                           "bidi-class-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in BIDI_CLASSES:
        book.assert_range_list_size(
            ["(bidi-class-run-list-ranges",
             " (bidi-class-%s)" % long_name[v].lower().replace("_", "-"),
             " %s)" % const],
            count[v])
    return book


def book_derived_general_category(version, sources):
    source = sources["extracted/DerivedGeneralCategory.txt"]
    aliases = parse_value_aliases(sources["PropertyValueAliases.txt"])
    book = Book(version, "derived-general-category",
                "General_Category,"
                " from extracted/DerivedGeneralCategory.txt.",
                [source], ["general-category-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    short = {}
    for v in set(value):
        if ("gc", v) not in aliases:
            die("%s: unknown General_Category %r" % (source.relpath, v))
        short[v] = aliases[("gc", v)][0]
    value = [short[v] for v in value]
    if set(value) != set(GENERAL_CATEGORIES):
        die("%s: the values are not the thirty of UAX #44, Table 12"
            % source.relpath)
    # Cross-check with field 2 of UnicodeData.txt, whose default is Cn.
    _, _, _, category = parse_unicode_data(sources["UnicodeData.txt"])
    for cp in range(NUM_CP):
        if value[cp] != category[cp]:
            die("%s: U+%04X is %s here but %s in UnicodeData.txt"
                % (source.relpath, cp, value[cp], category[cp]))
    long_name = {v: aliases[("gc", v)][1] for v in GENERAL_CATEGORIES}

    def constructor(v):
        return "(general-category-%s)" % long_name[v].lower().replace("_",
                                                                      "-")

    runs = to_runs(value)
    count = {v: 0 for v in GENERAL_CATEGORIES}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The General_Category of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the abbreviation of the value;\n"
        "the macro general-category-run-table makes the list of runs"
        " from the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The values are read from the derived file, which lists every"
        " code point,\n"
        "and are checked against field 2 of UnicodeData.txt.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in GENERAL_CATEGORIES:
        book.comment("  %s  %-21s %7d" % (v, long_name[v], count[v]))
    book.blank()
    const = book.run_table("general-category",
                           "general-category-run-table",
                           "general-category-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in GENERAL_CATEGORIES:
        book.lines.append("(assert-event")
        book.lines.append(" (equal (range-list-size")
        book.lines.append("         (general-category-run-list-ranges")
        book.lines.append("          %s" % constructor(v))
        book.lines.append("          %s))" % const)
        book.lines.append("        %d))" % count[v])
    return book


def script_aliases(sources):
    """The scripts of PropertyValueAliases.txt: a list of (code, long
    name) in file order, and a dict from every alias to the code."""
    aliases = parse_value_aliases(sources["PropertyValueAliases.txt"])
    scripts, code = [], {}
    for (prop, alias), names in aliases.items():
        if prop != "sc":
            continue
        if not re.match(r"^[A-Z][a-z]{3}$", names[0]):
            die("PropertyValueAliases.txt: bad script code %r" % names[0])
        if (names[0], names[1]) not in scripts:
            scripts.append((names[0], names[1]))
        code[alias] = names[0]
    return scripts, code


def script_constructor(long_name):
    return "(script-%s)" % long_name.lower().replace("_", "-")


def script_values(sources):
    """The Script of every code point, as its four-letter code."""
    source = sources["Scripts.txt"]
    scripts, code = script_aliases(sources)
    value = enumerated_property(source, parse_property_file(source))
    for v in set(value):
        if v not in code:
            die("%s: unknown script %r" % (source.relpath, v))
    return scripts, code, [code[v] for v in value]


def book_scripts(version, sources):
    source = sources["Scripts.txt"]
    aliases_source = sources["PropertyValueAliases.txt"]
    book = Book(version, "scripts",
                "Script, from Scripts.txt.",
                [source, aliases_source], ["script-tables"],
                ["std/util/defconsts"])
    scripts, _, value = script_values(sources)
    long_name = dict(scripts)
    book.comment(
        "The scripts of this version of Unicode: the four-letter code and\n"
        "the long name of each value of the Script property, from\n"
        "PropertyValueAliases.txt.  Each must be an entry of the table\n"
        "from which the type of the scripts is defined.\n"
        "%d scripts." % len(scripts))
    book.blank()
    book.lines.append("(assert-event")
    book.lines.append(" (script-table-agrees-p")
    book.lines.append("  '((\"%s\" \"%s\")" % scripts[0])
    for entry in scripts[1:]:
        book.lines.append("    (\"%s\" \"%s\")" % entry)
    book.lines[-1] += ")))"
    book.blank()
    book.rule()
    runs = to_runs(value)
    count = {}
    for lo, hi, v in runs:
        count[v] = count.get(v, 0) + hi - lo + 1
    book.comment(
        "The Script of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the four-letter code of the"
        " script;\n"
        "the macro script-run-table makes the list of runs"
        " from the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value Zzzz\n"
        "(Unknown), as its @missing line says.\n"
        "%d runs; %d scripts have code points." % (len(runs), len(count)))
    book.blank()
    const = book.run_table("script", "script-run-table",
                           "script-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for code, name in scripts:
        book.assert_range_list_size(
            ["(script-run-list-ranges",
             " %s" % script_constructor(name),
             " %s)" % const],
            count.get(code, 0))
    return book


def book_script_extensions(version, sources):
    source = sources["ScriptExtensions.txt"]
    scripts_source = sources["Scripts.txt"]
    book = Book(version, "script-extensions",
                "Script_Extensions, from ScriptExtensions.txt.",
                [source, scripts_source], ["script-tables"],
                ["std/util/defconsts"])
    scripts, code, script = script_values(sources)
    entries, missing = parse_property_file(source)
    if [fields for _, _, fields in missing] != [["<script>"]]:
        die("%s: the default is not <script>" % source.relpath)
    value = [None] * NUM_CP
    explicit = 0
    for lo, hi, fields in entries:
        if len(fields) != 1:
            die("%s: bad line at U+%04X" % (source.relpath, lo))
        codes = tuple(fields[0].split())
        if not codes or len(set(codes)) != len(codes):
            die("%s: bad set at U+%04X" % (source.relpath, lo))
        for c in codes:
            if code.get(c) != c:
                die("%s: %r is not the code of a script"
                    % (source.relpath, c))
        for cp in range(lo, hi + 1):
            if value[cp] is not None:
                die("%s: U+%04X listed twice" % (source.relpath, cp))
            value[cp] = codes
            explicit += 1
    for cp in range(NUM_CP):
        if value[cp] is None:
            value[cp] = (script[cp],)
    runs = to_runs(value)
    count = {}
    for lo, hi, codes in runs:
        for c in codes:
            count[c] = count.get(c, 0) + hi - lo + 1
    book.comment(
        "The Script_Extensions of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the set of scripts that all the code points from the first\n"
        "to the last have.\n"
        "A run is written as its two code points followed by the"
        " four-letter codes\n"
        "of the scripts, in the order of the file;\n"
        "the macro script-extensions-run-table makes the list of runs.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The file lists %d code points.  The others have the default,\n"
        "which the file writes <script>: the set of the one script that\n"
        "Scripts.txt gives to the code point.\n"
        "%d runs." % (explicit, len(runs)))
    book.blank()
    const = book.run_table("script-extensions",
                           "script-extensions-run-table",
                           "script-extensions-run-list-covers-p", runs,
                           lambda codes: list(codes))
    book.comment("The number of code points whose set has each script.")
    book.blank()
    for c, name in scripts:
        book.assert_range_list_size(
            ["(script-extensions-run-list-member-ranges",
             " %s" % script_constructor(name),
             " %s)" % const],
            count.get(c, 0))
    return book


def book_blocks(version, sources):
    source = sources["Blocks.txt"]
    book = Book(version, "blocks",
                "Block, from Blocks.txt.",
                [source], ["block-tables"], ["std/util/defconsts"])
    entries, missing = parse_property_file(source)
    if [fields for _, _, fields in missing] != [["No_Block"]]:
        die("%s: the default is not No_Block" % source.relpath)
    names = [fields[0] for _, _, fields in entries]
    if len(set(names)) != len(names) or "No_Block" in names:
        die("%s: a block is listed twice" % source.relpath)
    for name in names:
        if not re.match(r"^[A-Za-z0-9][A-Za-z0-9 -]*[A-Za-z0-9]$", name):
            die("%s: unexpected block name %r" % (source.relpath, name))
    value = enumerated_property(source, (entries, missing))
    runs = to_runs(value)
    for lo, hi, fields in entries:
        if (lo, hi, fields[0]) not in runs:
            die("%s: block %r is not one run" % (source.relpath, fields[0]))
    book.comment(
        "The Block of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the name of the block that all the code points from the first\n"
        "to the last are in.\n"
        "The names are written as in the file, with spaces.\n"
        "The macro block-run-table makes the list of runs from the"
        " triples.\n"
        "The runs are in order and cover every code point:\n"
        "each block is one run, and the code points between blocks\n"
        "are in runs with the value No_Block, as the @missing line of the"
        " file says.\n"
        "%d blocks; %d runs; %d code points are in no block."
        % (len(entries), len(runs), value.count("No_Block")))
    book.blank()
    const = book.run_table("block", "block-run-table",
                           "block-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of blocks, and each block is one run.")
    book.blank()
    book.assert_equal("(len (block-run-list-names %s))" % const,
                      len(entries))
    book.assert_holds("(no-duplicatesp-equal (block-run-list-names %s))"
                      % const)
    return book


def book_emoji_data(version, sources):
    source = sources["emoji/emoji-data.txt"]
    parsed = parse_property_file(source)
    book = Book(version, "emoji-data",
                "Emoji properties, from emoji/emoji-data.txt.",
                [source], ["ranges"], ["std/util/defconsts"])
    names = ["Emoji", "Emoji_Presentation", "Emoji_Modifier",
             "Emoji_Modifier_Base", "Emoji_Component",
             "Extended_Pictographic"]
    if set(fields[0] for _, _, fields in parsed[0]) != set(names):
        die("%s: the properties are not the six expected ones"
            % source.relpath)
    for i, name in enumerate(names):
        if i:
            book.rule()
        book.range_list(name.lower().replace("_", "-"),
                        binary_property(source, parsed, name), name)
    return book


def book_identifier_status(version, sources):
    source = sources["security/IdentifierStatus.txt"]
    book = Book(version, "identifier-status",
                "Identifier_Status, from the file IdentifierStatus.txt"
                " of UTS #39.",
                [source], ["ranges"], ["std/util/defconsts"],
                derived_from="UTS #39")
    parsed = parse_property_file(source)
    value = enumerated_property(source, parsed)
    if set(value) != {"Allowed", "Restricted"}:
        die("%s: the values are not Allowed and Restricted"
            % source.relpath)
    book.comment(
        "The code points whose Identifier_Status is Allowed.\n"
        "The other code points have the value Restricted,\n"
        "as the @missing line of the file says.")
    book.blank()
    book.range_list("identifier-status-allowed",
                    [v == "Allowed" for v in value],
                    "Identifier_Status=Allowed")
    return book


def book_identifier_type(version, sources):
    source = sources["security/IdentifierType.txt"]
    book = Book(version, "identifier-type",
                "Identifier_Type, from the file IdentifierType.txt"
                " of UTS #39.",
                [source], ["identifier-type-tables"],
                ["std/util/defconsts"], derived_from="UTS #39")
    entries, missing = parse_property_file(source)
    if [fields for _, _, fields in missing] != [["Not_Character"]]:
        die("%s: the default is not Not_Character" % source.relpath)
    value = [("Not_Character",)] * NUM_CP
    listed = [False] * NUM_CP
    for lo, hi, fields in entries:
        if len(fields) != 1:
            die("%s: bad line at U+%04X" % (source.relpath, lo))
        types = tuple(fields[0].split())
        if not types or len(set(types)) != len(types):
            die("%s: bad set at U+%04X" % (source.relpath, lo))
        for t in types:
            if t not in IDENTIFIER_TYPES:
                die("%s: unknown type %r" % (source.relpath, t))
        for cp in range(lo, hi + 1):
            if listed[cp]:
                die("%s: U+%04X listed twice" % (source.relpath, cp))
            listed[cp] = True
            value[cp] = types
    runs = to_runs(value)
    count = {t: 0 for t in IDENTIFIER_TYPES}
    for lo, hi, types in runs:
        for t in types:
            count[t] += hi - lo + 1
    book.comment(
        "The Identifier_Type of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the set of types that all the code points from the first\n"
        "to the last have.\n"
        "A run is written as its two code points followed by the names"
        " of the types,\n"
        "in the order of the file;\n"
        "the macro identifier-type-run-table makes the list of runs.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the one type\n"
        "Not_Character, as its @missing line says.\n"
        "%d runs.  Code points per type:" % len(runs))
    for t in IDENTIFIER_TYPES:
        book.comment("  %-17s %7d" % (t, count[t]))
    book.blank()
    const = book.run_table("identifier-type", "identifier-type-run-table",
                           "identifier-type-run-list-covers-p", runs,
                           lambda types: list(types))
    book.comment("The number of code points whose set has each type.")
    book.blank()
    for t in IDENTIFIER_TYPES:
        book.assert_range_list_size(
            ["(identifier-type-run-list-member-ranges",
             " (identifier-type-%s)" % t.lower().replace("_", "-"),
             " %s)" % const],
            count[t])
    return book


def book_grapheme_break_property(version, sources):
    source = sources["auxiliary/GraphemeBreakProperty.txt"]
    book = Book(version, "grapheme-break-property",
                "Grapheme_Cluster_Break, from"
                " auxiliary/GraphemeBreakProperty.txt.",
                [source], ["grapheme-cluster-break-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    if set(value) != set(GRAPHEME_CLUSTER_BREAKS):
        die("%s: the values are not the fourteen of UAX #29, Table 2"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in GRAPHEME_CLUSTER_BREAKS}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Grapheme_Cluster_Break of every code point, as a list of"
        " runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the name of the value;\n"
        "the macro grapheme-cluster-break-run-table makes the list of runs"
        " from\nthe triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value"
        " Other,\nas its @missing line says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in GRAPHEME_CLUSTER_BREAKS:
        book.comment("  %-18s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("grapheme-cluster-break",
                           "grapheme-cluster-break-run-table",
                           "grapheme-cluster-break-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in GRAPHEME_CLUSTER_BREAKS:
        name = re.sub(r"(?<=[a-z])(?=[A-Z])", "-", v).lower()
        book.assert_range_list_size(
            ["(grapheme-cluster-break-run-list-ranges",
             " (grapheme-cluster-break-%s)" % name.replace("_", "-"),
             " %s)" % const],
            count[v])
    return book


def book_word_break_property(version, sources):
    source = sources["auxiliary/WordBreakProperty.txt"]
    book = Book(version, "word-break-property",
                "Word_Break, from auxiliary/WordBreakProperty.txt.",
                [source], ["word-break-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    if set(value) != set(WORD_BREAKS):
        die("%s: the values are not the nineteen of UAX #29, Table 3"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in WORD_BREAKS}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Word_Break of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the name of the value;\n"
        "the macro word-break-run-table makes the list of runs from\n"
        "the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value"
        " Other,\nas its @missing line says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in WORD_BREAKS:
        book.comment("  %-18s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("word-break",
                           "word-break-run-table",
                           "word-break-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in WORD_BREAKS:
        name = re.sub(r"(?<=[a-z])(?=[A-Z])", "-", v).lower()
        book.assert_range_list_size(
            ["(word-break-run-list-ranges",
             " (word-break-%s)" % name.replace("_", "-"),
             " %s)" % const],
            count[v])
    return book


def book_sentence_break_property(version, sources):
    source = sources["auxiliary/SentenceBreakProperty.txt"]
    book = Book(version, "sentence-break-property",
                "Sentence_Break, from auxiliary/SentenceBreakProperty.txt.",
                [source], ["sentence-break-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    if set(value) != set(SENTENCE_BREAKS):
        die("%s: the values are not the fifteen of UAX #29, Table 4"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in SENTENCE_BREAKS}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Sentence_Break of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the name of the value;\n"
        "the macro sentence-break-run-table makes the list of runs from\n"
        "the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value"
        " Other,\nas its @missing line says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in SENTENCE_BREAKS:
        book.comment("  %-18s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("sentence-break",
                           "sentence-break-run-table",
                           "sentence-break-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in SENTENCE_BREAKS:
        book.assert_range_list_size(
            ["(sentence-break-run-list-ranges",
             " (sentence-break-%s)" % v.lower(),
             " %s)" % const],
            count[v])
    return book


def book_hangul_syllable_type(version, sources):
    source = sources["HangulSyllableType.txt"]
    book = Book(version, "hangul-syllable-type",
                "Hangul_Syllable_Type, from HangulSyllableType.txt.",
                [source], ["hangul-syllable-type-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    # The @missing line gives the long name of the default value,
    # and the data lines give short names.
    value = ["NA" if v == "Not_Applicable" else v for v in value]
    if not set(value) <= set(HANGUL_SYLLABLE_TYPES):
        die("%s: a value is not one of the six of Hangul_Syllable_Type"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in HANGUL_SYLLABLE_TYPES}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Hangul_Syllable_Type of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the short name of the value;\n"
        "the macro hangul-syllable-type-run-table makes the list of runs"
        " from\nthe triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value"
        " NA\n(Not_Applicable), as its @missing line says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in HANGUL_SYLLABLE_TYPES:
        book.comment("  %-4s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("hangul-syllable-type",
                           "hangul-syllable-type-run-table",
                           "hangul-syllable-type-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in HANGUL_SYLLABLE_TYPES:
        book.assert_range_list_size(
            ["(hangul-syllable-type-run-list-ranges",
             " (hangul-syllable-type-%s)" % v.lower(),
             " %s)" % const],
            count[v])
    return book


def book_east_asian_width(version, sources):
    source = sources["EastAsianWidth.txt"]
    book = Book(version, "east-asian-width",
                "East_Asian_Width, from EastAsianWidth.txt.",
                [source], ["east-asian-width-tables"],
                ["std/util/defconsts"])
    parsed = parse_property_file(source)
    if [(lo, hi, fields) for lo, hi, fields in parsed[1]] != \
       [(0, NUM_CP - 1, ["N"])]:
        die("%s: the @missing lines are not the one line that gives N"
            " to every code point" % source.relpath)
    value = enumerated_property(source, parsed)
    if not set(value) <= set(EAST_ASIAN_WIDTHS):
        die("%s: a value is not one of the six of East_Asian_Width"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in EAST_ASIAN_WIDTHS}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The East_Asian_Width of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the short name of the value;\n"
        "the macro east-asian-width-run-table makes the list of runs from\n"
        "the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value N\n"
        "(Neutral), as its @missing line says; the file lists the\n"
        "unassigned code points whose value is W.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in EAST_ASIAN_WIDTHS:
        book.comment("  %-2s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("east-asian-width",
                           "east-asian-width-run-table",
                           "east-asian-width-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in EAST_ASIAN_WIDTHS:
        book.assert_range_list_size(
            ["(east-asian-width-run-list-ranges",
             " (east-asian-width-%s)" % EAST_ASIAN_WIDTH_NAMES[v],
             " %s)" % const],
            count[v])
    return book


def book_joining_type(version, sources):
    source = sources["extracted/DerivedJoiningType.txt"]
    aliases = parse_value_aliases(sources["PropertyValueAliases.txt"])
    book = Book(version, "joining-type",
                "Joining_Type, from extracted/DerivedJoiningType.txt.",
                [source], ["joining-type-tables"],
                ["std/util/defconsts"])
    parsed = parse_property_file(source)
    if [(lo, hi, fields) for lo, hi, fields in parsed[1]] != \
       [(0, NUM_CP - 1, ["Non_Joining"])]:
        die("%s: the @missing lines are not the one line that gives"
            " Non_Joining to every code point" % source.relpath)
    value = enumerated_property(source, parsed)
    # The data lines give short names; the @missing line gives a long name.
    short = {}
    for v in set(value):
        if ("jt", v) not in aliases:
            die("%s: unknown joining type %r" % (source.relpath, v))
        short[v] = aliases[("jt", v)][0]
    value = [short[v] for v in value]
    if not set(value) <= set(JOINING_TYPES):
        die("%s: a value is not one of the six of Joining_Type"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in JOINING_TYPES}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Joining_Type of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the short name of the value;\n"
        "the macro joining-type-run-table makes the list of runs from\n"
        "the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value U\n"
        "(Non_Joining), as its @missing line says.  Besides the values\n"
        "of ArabicShaping.txt, the file gives the value T (Transparent)\n"
        "to the code points that ArabicShaping.txt does not list and\n"
        "whose General_Category is Mn, Me or Cf, as ArabicShaping.txt\n"
        "says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in JOINING_TYPES:
        book.comment("  %-2s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("joining-type",
                           "joining-type-run-table",
                           "joining-type-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in JOINING_TYPES:
        book.assert_range_list_size(
            ["(joining-type-run-list-ranges",
             " (joining-type-%s)" % JOINING_TYPE_NAMES[v],
             " %s)" % const],
            count[v])
    return book


def value_names(sources, prop):
    """The values of an enumerated property in PropertyValueAliases.txt:
    a list of (short name, long name), in file order."""
    aliases = parse_value_aliases(sources["PropertyValueAliases.txt"])
    values = []
    for (p, _), names in aliases.items():
        if p == prop and (names[0], names[1]) not in values:
            values.append((names[0], names[1]))
    if not values:
        die("PropertyValueAliases.txt: no values of %s" % prop)
    return values


def write_table_agreement(book, predicate, entries):
    """Emit the check that every entry, a tuple of strings, is in the
    table from which a type of values is defined."""
    def row(entry):
        return "(%s)" % " ".join('"%s"' % s for s in entry)
    book.lines.append("(assert-event")
    book.lines.append(" (%s" % predicate)
    book.lines.append("  '(%s" % row(entries[0]))
    for entry in entries[1:]:
        book.lines.append("    %s" % row(entry))
    book.lines[-1] += ")))"
    book.blank()


def book_line_break(version, sources):
    source = sources["LineBreak.txt"]
    aliases_source = sources["PropertyValueAliases.txt"]
    book = Book(version, "line-break",
                "Line_Break, from LineBreak.txt.",
                [source, aliases_source], ["line-break-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    classes = value_names(sources, "lb")
    long_name = dict(classes)
    for v in set(value):
        if v not in long_name:
            die("%s: unknown line breaking class %r" % (source.relpath, v))
    for wanted in ("AI", "NU", "QU"):
        if wanted not in value:
            die("%s: no code point has the value %s"
                % (source.relpath, wanted))
    book.comment(
        "The line breaking classes of this version of Unicode: the short\n"
        "name and the long name of each value of the Line_Break property,\n"
        "from PropertyValueAliases.txt.  Each must be an entry of the"
        " table\n"
        "from which the type of the line breaking classes is defined.\n"
        "%d classes." % len(classes))
    book.blank()
    write_table_agreement(book, "line-break-table-agrees-p", classes)
    book.rule()
    runs = to_runs(value)
    count = {}
    for lo, hi, v in runs:
        count[v] = count.get(v, 0) + hi - lo + 1
    book.comment(
        "The Line_Break of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the short name of the class;\n"
        "the macro line-break-run-table makes the list of runs from\n"
        "the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value XX\n"
        "(Unknown), as its @missing line says.\n"
        "%d runs; %d classes have code points." % (len(runs), len(count)))
    book.blank()
    const = book.run_table("line-break", "line-break-run-table",
                           "line-break-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for short, name in classes:
        book.assert_range_list_size(
            ["(line-break-run-list-ranges",
             " (line-break-%s)" % short.lower(),
             " %s)" % const],
            count.get(short, 0))
    book.rule()
    book.comment(
        "The code points whose Line_Break is AI, Ambiguous (Alphabetic or\n"
        "Ideographic), NU, Numeric, or QU, Quotation, in the terms of"
        " UAX #14,\n"
        "as lists of ranges.  Each is checked to be the list of the ranges"
        "\nof its value in the runs above.")
    book.blank()
    for short in ("AI", "NU", "QU"):
        book.range_list("line-break-" + short.lower(),
                        [v == short for v in value],
                        "Line_Break=" + short)
        book.lines.append("(assert-event")
        book.lines.append(" (equal (line-break-run-list-ranges")
        book.lines.append("         (line-break-%s)" % short.lower())
        book.lines.append("         %s)" % const)
        book.lines.append("        %s))"
                          % book.constant("line-break-" + short.lower()))
        book.blank()
    del book.lines[-1]
    return book


def book_joining_group(version, sources):
    source = sources["ArabicShaping.txt"]
    aliases_source = sources["PropertyValueAliases.txt"]
    book = Book(version, "joining-group",
                "Joining_Group, from ArabicShaping.txt.",
                [source, aliases_source], ["joining-group-tables"],
                ["std/util/defconsts"])
    groups = [name for _, name in value_names(sources, "jg")]
    if "No_Joining_Group" not in groups:
        die("PropertyValueAliases.txt: no value No_Joining_Group of jg")
    # The file writes the names in upper case, with spaces, except
    # No_Joining_Group.
    by_file_name = {name.upper().replace("_", " "): name for name in groups}
    by_file_name["No_Joining_Group"] = "No_Joining_Group"
    entries, _ = parse_property_file(source)
    group = [None] * NUM_CP
    for lo, hi, fields in entries:
        if len(fields) != 3:
            die("%s: a line for %04X does not have four fields"
                % (source.relpath, lo))
        if fields[2] not in by_file_name:
            die("%s: unknown joining group %r at %04X"
                % (source.relpath, fields[2], lo))
        for cp in range(lo, hi + 1):
            if group[cp] is not None:
                die("%s: %04X is listed twice" % (source.relpath, cp))
            group[cp] = by_file_name[fields[2]]
    group = ["No_Joining_Group" if v is None else v for v in group]
    for wanted in ("Alef", "Lam"):
        if wanted not in group:
            die("%s: no code point has the joining group %s"
                % (source.relpath, wanted))
    book.comment(
        "The joining groups of this version of Unicode: the names of the\n"
        "values of the Joining_Group property, from"
        " PropertyValueAliases.txt.\n"
        "Each must be an entry of the table from which the type of the\n"
        "joining groups is defined.\n"
        "%d joining groups." % len(groups))
    book.blank()
    write_table_agreement(book, "joining-group-table-agrees-p",
                          [(name,) for name in groups])
    book.rule()
    runs = to_runs(group)
    count = {}
    for lo, hi, v in runs:
        count[v] = count.get(v, 0) + hi - lo + 1
    book.comment(
        "The Joining_Group of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the name of the joining group\n"
        "as in PropertyValueAliases.txt; the file writes the names in\n"
        "upper case and with spaces, in its fourth field.\n"
        "The macro joining-group-run-table makes the list of runs from\n"
        "the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value\n"
        "No_Joining_Group, as the @missing line of"
        " PropertyValueAliases.txt says.\n"
        "%d runs; %d joining groups have code points."
        % (len(runs), len(count)))
    book.blank()
    const = book.run_table("joining-group", "joining-group-run-table",
                           "joining-group-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for name in groups:
        book.assert_range_list_size(
            ["(joining-group-run-list-ranges",
             " (joining-group-%s)" % name.lower().replace("_", "-"),
             " %s)" % const],
            count.get(name, 0))
    book.rule()
    book.comment(
        "The code points whose Joining_Group is Alef, and those where it"
        " is Lam,\n"
        "as lists of ranges.  Each is checked to be the list of the ranges"
        "\nof its value in the runs above.")
    book.blank()
    for name in ("Alef", "Lam"):
        book.range_list("joining-group-" + name.lower(),
                        [v == name for v in group],
                        "Joining_Group=" + name)
        book.lines.append("(assert-event")
        book.lines.append(" (equal (joining-group-run-list-ranges")
        book.lines.append("         (joining-group-%s)" % name.lower())
        book.lines.append("         %s)" % const)
        book.lines.append("        %s))"
                          % book.constant("joining-group-" + name.lower()))
        book.blank()
    del book.lines[-1]
    return book


def book_vertical_orientation(version, sources):
    source = sources["VerticalOrientation.txt"]
    book = Book(version, "vertical-orientation",
                "Vertical_Orientation, from VerticalOrientation.txt.",
                [source], ["vertical-orientation-tables"],
                ["std/util/defconsts"])
    parsed = parse_property_file(source)
    if [(lo, hi, fields) for lo, hi, fields in parsed[1]] != \
       [(0, NUM_CP - 1, ["R"])]:
        die("%s: the @missing lines are not the one line that gives"
            " R to every code point" % source.relpath)
    value = enumerated_property(source, parsed)
    if set(value) != set(VERTICAL_ORIENTATIONS):
        die("%s: the values are not the four of UAX #50"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in VERTICAL_ORIENTATIONS}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Vertical_Orientation of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the short name of the value;\n"
        "the macro vertical-orientation-run-table makes the list of runs"
        " from\nthe triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value R\n"
        "(Rotated), as its @missing line says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in VERTICAL_ORIENTATIONS:
        book.comment("  %-2s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("vertical-orientation",
                           "vertical-orientation-run-table",
                           "vertical-orientation-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in VERTICAL_ORIENTATIONS:
        book.assert_range_list_size(
            ["(vertical-orientation-run-list-ranges",
             " (vertical-orientation-%s)" % VERTICAL_ORIENTATION_NAMES[v],
             " %s)" % const],
            count[v])
    return book


def book_indic_syllabic_category(version, sources):
    source = sources["IndicSyllabicCategory.txt"]
    book = Book(version, "indic-syllabic-category",
                "Indic_Syllabic_Category, from IndicSyllabicCategory.txt.",
                [source], ["indic-syllabic-category-tables"],
                ["std/util/defconsts"])
    value = enumerated_property(source, parse_property_file(source))
    if not set(value) <= set(INDIC_SYLLABIC_CATEGORIES):
        die("%s: a value is not one of Indic_Syllabic_Category"
            % source.relpath)
    runs = to_runs(value)
    count = {v: 0 for v in INDIC_SYLLABIC_CATEGORIES}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Indic_Syllabic_Category of every code point, as a list of"
        " runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the name of the value;\n"
        "the macro indic-syllabic-category-run-table makes the list of runs"
        " from\nthe triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value"
        " Other,\nas its @missing line says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in INDIC_SYLLABIC_CATEGORIES:
        book.comment("  %-27s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("indic-syllabic-category",
                           "indic-syllabic-category-run-table",
                           "indic-syllabic-category-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in INDIC_SYLLABIC_CATEGORIES:
        book.assert_range_list_size(
            ["(indic-syllabic-category-run-list-ranges",
             " (indic-syllabic-category-%s)" % v.lower().replace("_", "-"),
             " %s)" % const],
            count[v])
    return book


def book_break_test(version, source, name, title, section, rules_map,
                    breaking, breaking_names, sot_eot):
    """The book of a test file of UAX #29, such as GraphemeBreakTest.txt:
    for each line, the code points of its string and the rules that its
    comment gives for the positions inside the string."""
    book = Book(version, name, title, [source], [], [])
    tests = []
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        if not line.strip() or line.startswith("#"):
            continue
        if "#" not in line:
            die("%s: no comment with the rules" % where)
        data, comment = line.split("#", 1)
        tokens = data.split()
        if len(tokens) < 3 or len(tokens) % 2 == 0 \
           or tokens[0] != "\u00f7" or tokens[-1] != "\u00f7":
            die("%s: not a string between two breaks" % where)
        cps = [int(t, 16) for t in tokens[1::2]]
        marks = tokens[2:-1:2]
        numbers = re.findall(r"\[([0-9.]+)\]", comment)
        # The start and the end of the string are [0.2] and [0.3] up to
        # Unicode 17.0.0, and [1.0] and [2.0] from 18.0.0 on.
        if len(numbers) != len(cps) + 1 \
           or numbers[0] not in ("0.2", "1.0") \
           or numbers[-1] not in ("0.3", "2.0"):
            die("%s: the rules in the comment do not fit the string"
                % where)
        rules = []
        for mark, n in zip(marks, numbers[1:-1]):
            if n not in rules_map or mark not in "\u00f7\u00d7":
                die("%s: unknown rule %s or mark %s" % (where, n, mark))
            rule = rules_map[n]
            if (mark == "\u00f7") != (rule in breaking):
                die("%s: the mark does not fit rule %s" % (where, n))
            rules.append(rule)
        tests.append((cps, rules))
    book.comment(
        "The lines of the file, in order: for each line,\n"
        "the code points of the string, and the rules of UAX #29,"
        " Section %s,\nthat the comment of the line gives"
        " for the positions inside the string,\n"
        "from left to right; the rules %s break,"
        " the others do not.\n"
        "The breaks of the line are where these rules break;"
        " this script checks it.\n"
        "The string of a line is never empty, and it always has a break"
        " at its start\nand at its end (rules %s).\n"
        "%d lines." % (section, breaking_names, sot_eot, len(tests)))
    book.blank()
    const = book.constant(name)
    book.lines.append("(defconst %s" % const)
    first = True
    for cps, rules in tests:
        head = "  '(" if first else "    "
        first = False
        text = "(%s)" % " ".join(hexcp(cp) for cp in cps)
        rule_text = "(%s)" % " ".join(":" + r for r in rules)
        line = head + "(" + text + " " + rule_text + ")"
        if len(line) <= 79:
            book.lines.append(line)
            continue
        # The code points, then the rules, each on as many lines as they
        # take.
        for words, indent, close in [
                ([hexcp(cp) for cp in cps], head + "((", ")"),
                ([":" + r for r in rules], "     (", "))")]:
            current = indent + words[0]
            for word in words[1:]:
                if len(current) + 1 + len(word) > 77:
                    book.lines.append(current)
                    current = " " * len(indent) + word
                else:
                    current += " " + word
            book.lines.append(current + close)
    book.lines[-1] += "))"
    book.blank()
    book.assert_equal("(len %s)" % const, len(tests))
    return book


def book_grapheme_break_test(version, sources):
    return book_break_test(
        version, sources["auxiliary/GraphemeBreakTest.txt"],
        "grapheme-break-test",
        "The test of the extended grapheme clusters,"
        " auxiliary/GraphemeBreakTest.txt.",
        "3.1.1", GRAPHEME_BREAK_RULES, GRAPHEME_BREAKING_RULES,
        "GB4, GB5 and GB999", "GB1 and GB2")


def book_word_break_test(version, sources):
    return book_break_test(
        version, sources["auxiliary/WordBreakTest.txt"],
        "word-break-test",
        "The test of the word boundaries, auxiliary/WordBreakTest.txt.",
        "4.1.1", WORD_BREAK_RULES, WORD_BREAKING_RULES,
        "WB3a, WB3b and WB999", "WB1 and WB2")


def book_sentence_break_test(version, sources):
    return book_break_test(
        version, sources["auxiliary/SentenceBreakTest.txt"],
        "sentence-break-test",
        "The test of the sentence boundaries,"
        " auxiliary/SentenceBreakTest.txt.",
        "5.1.1", SENTENCE_BREAK_RULES, SENTENCE_BREAKING_RULES,
        "SB4 and SB11", "SB1 and SB2")


def parse_line_break_test(source):
    """The lines of LineBreakTest.txt, in order: for each line, the code
    points of its string, the rules that its comment gives for the
    positions inside the string, the positions inside the string where
    the line breaks, and what the comment gives for its first code point:
    its name and, in parentheses, its properties."""
    tests = []
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        if not line.strip() or line.startswith("#"):
            continue
        if "#" not in line:
            die("%s: no comment with the rules" % where)
        data, comment = line.split("#", 1)
        tokens = data.split()
        if len(tokens) < 3 or len(tokens) % 2 == 0 \
           or tokens[0] != "\u00d7" or tokens[-1] != "\u00f7":
            die("%s: not a string between no break and a break" % where)
        cps = tuple(int(t, 16) for t in tokens[1::2])
        marks = tokens[2:-1:2]
        numbers = re.findall(r"\[([0-9.]+)\]", comment)
        # The start and the end of the string are [0.3] and [0.3] up to
        # Unicode 17.0.0, and [2.0] and [3.0] from 18.0.0 on.
        if len(numbers) != len(cps) + 1 \
           or numbers[0] not in ("0.2", "0.3", "2.0") \
           or numbers[-1] not in ("0.3", "3.0"):
            die("%s: the rules in the comment do not fit the string"
                % where)
        rules = []
        breaks = []
        for position, (mark, n) in enumerate(zip(marks, numbers[1:-1]),
                                             start=1):
            if n not in LINE_BREAK_RULES or mark not in "\u00f7\u00d7":
                die("%s: unknown rule %s or mark %s" % (where, n, mark))
            rule = LINE_BREAK_RULES[n]
            if rule not in LINE_BREAKING_OR_NOT_RULES \
               and (mark == "\u00f7") != (rule in LINE_BREAKING_RULES):
                die("%s: the mark does not fit rule %s" % (where, n))
            rules.append(rule)
            if mark == "\u00f7":
                breaks.append(position)
        first = re.match(r"\s*\u00d7 \[[0-9.]+\] ([^\u00d7\u00f7]+?)"
                         r" [\u00d7\u00f7] \[", comment)
        if not first or not first.group(1).isascii():
            die("%s: the comment does not name the first code point"
                % where)
        tests.append((cps, tuple(rules), tuple(breaks), first.group(1)))
    return tests


def line_break_test_pair_strings(samples):
    """The strings of the lines of LineBreakTest.txt that test the pairs
    of SAMPLES, in file order: for each sample X and each sample Y, in the
    order of SAMPLES, X Y, X SP Y, X U+0308 Y and X U+0308 SP Y."""
    return [string for x in samples for y in samples
            for string in ((x, y), (x, 0x20, y), (x, 0x308, y),
                           (x, 0x308, 0x20, y))]


def line_break_test_samples(tests, where):
    """The samples whose pairs the first lines of LineBreakTest.txt
    test, as line_break_test_pair_strings says."""
    count = 0
    while count < len(tests) and tests[count][0][0] == tests[0][0][0]:
        count += 1
    samples = tuple(tests[at][0][1] for at in range(0, count, 4))
    n = len(samples)
    if (count != 4 * n or len(set(samples)) != n or 4 * n * n > len(tests)
            or line_break_test_pair_strings(samples)
            != [test[0] for test in tests[:4 * n * n]]):
        die("%s: the first lines do not test the pairs of samples" % where)
    return samples


def positional_edits(old, new):
    """The edits, as list_edits gives them, that turn the list OLD into
    the list NEW of the same length: each run of items that differ is
    dropped, and the items of NEW are added in its place."""
    edits = []
    at = 0
    while at < len(new):
        end = at
        while end < len(new) and old[end] == new[end]:
            end += 1
        if end > at and end < len(new):
            edits.append(("keep", end - at))
        at = end
        while end < len(new) and old[end] != new[end]:
            end += 1
        if end > at:
            edits.append(("drop", end - at))
            edits.append(("add", list(new[at:end])))
        at = end
    return edits


def edits_changes(edits):
    """How many items the edits EDITS drop and add."""
    return sum(value if kind == "drop" else len(value)
               for kind, value in edits if kind != "keep")


SEXP_TOKEN_RE = re.compile(r'\s+|;[^\n]*|"[^"\\]*"|[()\']|[^\s()\';"]+')


class SexpString(str):
    """A string literal read by parse_sexp, told apart from a symbol."""


def parse_sexp(text):
    """The s-expression TEXT, as this script writes it in the books of
    test data, as Python values: a list for a list, a number for a number
    in hex (#x) or in decimal, ["quote", x] for 'x, a SexpString for a
    string literal without escapes, and a string for any other atom."""
    tokens = [token for token in SEXP_TOKEN_RE.findall(text)
              if not token.isspace() and not token.startswith(";")]
    at = 0

    def read():
        nonlocal at
        if at == len(tokens):
            die("unbalanced parentheses in a generated book")
        token = tokens[at]
        at += 1
        if token == "(":
            items = []
            while at < len(tokens) and tokens[at] != ")":
                items.append(read())
            at += 1
            return items
        if token == "'":
            return ["quote", read()]
        if token == ")":
            die("unbalanced parentheses in a generated book")
        if token.startswith('"'):
            return SexpString(token[1:-1])
        if re.fullmatch(r"#x[0-9A-F]+", token):
            return int(token[2:], 16)
        if re.fullmatch(r"[0-9]+", token):
            return int(token)
        return token

    value = read()
    if at != len(tokens):
        die("unbalanced parentheses in a generated book")
    return value


LINE_BREAK_TEST_TABLES = ("samples", "pair-lines", "other-lines")


def line_break_test_item(value):
    """An item of a table of the line breaking test, read back: a tuple
    for a list, and a rule without its colon."""
    if isinstance(value, list):
        return tuple(line_break_test_item(item) for item in value)
    if isinstance(value, str):
        if not re.fullmatch(r":lb[0-9]+[a-d]?", value):
            die("%s is not a rule of the line breaking test" % value)
        return value[1:]
    return value


def mark_repeats(items, first):
    """The items of a table of test data, each a tuple of fields, with
    each field from the index FIRST on that is not blank ("-") and is the
    same as that field of the item before written "=", which the ACL2
    function test-data-fill-repeats puts back."""
    marked = []
    before = ()
    for item in items:
        marked.append(tuple(
            "=" if (at >= first and field != "-" and at < len(before)
                    and field == before[at]) else field
            for at, field in enumerate(item)))
        before = item
    return marked


def fill_repeats(items):
    """The items of a table of test data with the fields written "="
    put back, as the ACL2 function test-data-fill-repeats does."""
    filled = []
    before = ()
    for item in items:
        if any(field == "=" and at >= len(before)
               for at, field in enumerate(item)):
            die("a repeated field of test data has no field before it")
        item = tuple(before[at] if field == "=" else field
                     for at, field in enumerate(item))
        filled.append(item)
        before = item
    return filled


def read_test_data_table(version, name, base, item):
    """The table *BASE-vVERSION* of the generated book NAME of VERSION,
    as this script writes the tables of test data: in full, as the table
    of the version before, or as edits of it (see test_data_edits_lines).
    It is read back from the book and from those of the versions before
    it; ITEM turns each item, as parse_sexp gives it, into its Python
    value."""
    text = generated_book_text(version, name)
    const = "*%s-v%s*" % (base, version)
    form = constant_form(text, const) if text is not None else None
    if form is None:
        die("%s is missing: generate the books of Unicode %s first"
            % (const, version))

    def wrong():
        die("%s of Unicode %s is not as this script writes it"
            % (const, version))

    def earlier(word):
        match = (re.fullmatch(r"\*%s-v([0-9.]+)\*" % re.escape(base), word)
                 if isinstance(word, str) else None)
        if not match:
            wrong()
        return read_test_data_table(match.group(1), name, base, item)

    sexp = parse_sexp(form)
    if len(sexp) != 3:
        wrong()
    value = sexp[2]
    if isinstance(value, str):
        return earlier(value)
    if value[0] == "quote":
        return [item(x) for x in value[1]]
    if value[0] == "test-data-fill-repeats":
        if (len(value) != 3 or value[2] != "nil"
                or not isinstance(value[1], list) or value[1][0] != "quote"):
            wrong()
        return fill_repeats([item(x) for x in value[1][1]])
    if (value[0] != "test-data-apply-edits" or len(value) != 3
            or not isinstance(value[1], list) or value[1][0] != "list"):
        wrong()
    edits = []
    for edit in value[1][1:]:
        if edit[0] in ("test-data-edit-keep", "test-data-edit-drop"):
            edits.append((edit[0][len("test-data-edit-"):], edit[1]))
        elif (edit[0] == "test-data-edit-add"
              and isinstance(edit[1], list) and edit[1][0] == "quote"):
            edits.append(("add", [item(x) for x in edit[1][1]]))
        else:
            wrong()
    return apply_list_edits(edits, earlier(value[2]))


def read_line_break_test_table(version, table):
    """The table TABLE (one of LINE_BREAK_TEST_TABLES) of the line
    breaking test of VERSION, as book_line_break_test makes it."""
    return read_test_data_table(version, "line-break-test",
                                "line-break-test-" + table,
                                line_break_test_item)


def test_data_edits_lines(const, before_const, edits, item_texts):
    """The lines of text of the constant CONST as the edits EDITS of the
    constant BEFORE_CONST, applied by the ACL2 function
    test-data-apply-edits.  ITEM_TEXTS(item, position, start, close)
    gives the lines of text of an item that an edit adds: POSITION is
    where it is in the new table, START begins its first line, and CLOSE
    ends its last line."""
    lines = ["(defconst %s" % const, "  (test-data-apply-edits"]
    position = 0  # in the new table
    for at, (kind, value) in enumerate(edits):
        head = "   (list " if at == 0 else "         "
        last = ")" if at == len(edits) - 1 else ""
        if kind != "add":
            lines.append("%s(test-data-edit-%s %d)%s"
                         % (head, kind, value, last))
            if kind == "keep":
                position += value
            continue
        lines.append(head + "(test-data-edit-add")
        for number, item in enumerate(value):
            start = "          '(" if number == 0 else "            "
            close = "))" + last if number == len(value) - 1 else ""
            lines.extend(item_texts(item, position, start, close))
            position += 1
    lines.append("   %s))" % before_const)
    return lines


def line_break_test_entry(rules, breaks):
    """The text of the rules and the breaks of a line."""
    return "((%s) (%s))" % (" ".join(":" + r for r in rules),
                             " ".join(str(b) for b in breaks))


def line_break_test_line_texts(line, head, indent, close=""):
    """The lines of text of a line of the test, followed by CLOSE, the
    first one starting with HEAD and the others with INDENT spaces: the
    code points, the rules and the breaks, each on as many lines as they
    take, unless the whole line fits on one."""
    cps, rules, breaks = line
    text = "(%s)" % " ".join(hexcp(cp) for cp in cps)
    whole = (head + "(" + text + " " + line_break_test_entry(rules, breaks)[1:]
             + close)
    if len(whole) <= 79:
        return [whole]
    texts = []
    for words, start, end in [
            ([hexcp(cp) for cp in cps], head + "((", ")"),
            ([":" + r for r in rules], " " * indent + " (", ")"),
            ([str(b) for b in breaks] or [""], " " * indent + " (",
             "))" + close)]:
        current = start + words[0]
        for word in words[1:]:
            if len(current) + 1 + len(word) + len(end) > 79:
                texts.append(current)
                current = " " * len(start) + word
            else:
                current += " " + word
        texts.append(current + end)
    return texts


def wrapped_words(indent, words):
    """WORDS separated by spaces on lines of at most 79 characters that
    start with INDENT."""
    texts = []
    current = indent + words[0]
    for word in words[1:]:
        if len(current) + 1 + len(word) > 79:
            texts.append(current)
            current = indent + word
        else:
            current += " " + word
    texts.append(current)
    return texts


def write_line_break_test_table(book, version, table, items, samples,
                                names):
    """Emit the table TABLE of the line breaking test of VERSION in full:
    the quoted list of ITEMS.  SAMPLES and NAMES are the samples of the
    version and what the file gives for them."""
    book.lines.append("(defconst *line-break-test-%s-v%s*" % (table, version))
    if table == "samples":
        for at, (cp, name) in enumerate(zip(samples, names)):
            head = "  '(" if at == 0 else "    "
            item = hexcp(cp) + ("))" if at == len(samples) - 1 else "")
            line = "%s%s ; %s" % (head, item, name)
            if len(line) > 79:
                if len(head + "; " + name) > 79:
                    die("the name of sample %s is too long" % hexcp(cp))
                book.lines.append(" " * len(head) + "; " + name)
                line = head + item
            book.lines.append(line)
    elif table == "pair-lines":
        n = len(samples)
        for i, x in enumerate(samples):
            book.lines.append(("  '(" if i == 0 else "    ")
                              + "; X = " + hexcp(x))
            for j in range(n):
                words = [line_break_test_entry(*items[4 * (n * i + j) + k])
                         for k in range(4)]
                if i == j == n - 1:
                    words[-1] += "))"
                book.lines.extend(wrapped_words("    ", words))
    else:
        for at, line in enumerate(items):
            book.lines.extend(line_break_test_line_texts(
                line, "  '(" if at == 0 else "    ", 4,
                "))" if at == len(items) - 1 else ""))


def write_line_break_test_edits(book, version, before, table, edits,
                                samples):
    """Emit the table TABLE of the line breaking test of VERSION as the
    edits EDITS of the same table of the version BEFORE.  For the lines
    that test pairs, SAMPLES are the samples of VERSION, and a comment
    gives the string of each line that the edits add."""
    strings = line_break_test_pair_strings(samples)

    def item_texts(item, position, start, close):
        if table == "pair-lines":
            return [start + "; " + " ".join(hexcp(cp)
                                            for cp in strings[position]),
                    "            " + line_break_test_entry(*item) + close]
        return line_break_test_line_texts(item, start, 12, close)

    book.lines.extend(test_data_edits_lines(
        "*line-break-test-%s-v%s*" % (table, version),
        "*line-break-test-%s-v%s*" % (table, before), edits, item_texts))


def book_line_break_test(version, sources):
    """The book of LineBreakTest.txt: the samples whose pairs its first
    lines test, the rules and the breaks of those lines, and its other
    lines in full."""
    source = sources["auxiliary/LineBreakTest.txt"]
    tests = parse_line_break_test(source)
    samples = line_break_test_samples(tests, source.relpath)
    n = len(samples)
    names = [tests[4 * n * i][3] for i in range(n)]
    new = {"samples": list(samples),
           "pair-lines": [(rules, breaks)
                          for _, rules, breaks, _ in tests[:4 * n * n]],
           "other-lines": [(cps, rules, breaks)
                           for cps, rules, breaks, _ in tests[4 * n * n:]]}
    before = previous_version(version)
    ways = {}  # for each table: "full", "same", or a list of edits
    for table in LINE_BREAK_TEST_TABLES:
        old = (read_line_break_test_table(before, table)
               if before is not None else None)
        if old is None:
            ways[table] = "full"
        elif old == new[table]:
            ways[table] = "same"
        elif table == "samples" or (
                table == "pair-lines"
                and len(read_line_break_test_table(before, "samples")) != n):
            ways[table] = "full"
        else:
            edits = (positional_edits(old, new[table])
                     if table == "pair-lines"
                     else list_edits(old, new[table]))
            if apply_list_edits(edits, old) != new[table]:
                die("the edits of the %s of Unicode %s do not give them"
                    % (table, version))
            ways[table] = (edits
                           if few_changes(edits_changes(edits),
                                          len(new[table]))
                           else "full")
    includes = []
    if any(isinstance(way, list) for way in ways.values()):
        includes.append("tests/test-data-edits")
    if any(way != "full" for way in ways.values()):
        includes.append("data/v%s/line-break-test" % before)
    book = Book(version, "line-break-test",
                "The test of the line breaking algorithm,"
                " auxiliary/LineBreakTest.txt.",
                [source], includes, [])
    paragraphs = [
        "The lines of the file, in order.  Each line has the code points of"
        " a string, the rules of UAX~#14, Section~6, that its comment gives"
        " for the positions inside the string, from left to right, and the"
        " positions inside the string where the line breaks, each given by"
        " the number of code points before it.  The rules LB4, LB8, LB15c,"
        " LB18, LB20 and LB31 break, LB5 and LB30a break or not, and the"
        " others do not; this script checks it.  The string of a line is"
        " never empty; it has no break at its start and a break at its end"
        " (rules LB2 and LB3).  %d lines in all." % len(tests),
        "The first %d lines test the pairs of %d samples: for each sample X"
        " and each sample Y, in the order of the samples, the strings"
        " X~Y, X~SP~Y, X~U+0308~Y and X~U+0308~SP~Y, in this order, where SP"
        " is U+0020~SPACE.  The constants below give the samples, the rules"
        " and the breaks of these lines, in file order, and the %d lines after"
        " them in full.  The book ../../tests/line-break-test runs the test."
        % (4 * n * n, n, len(new["other-lines"]))]
    if ways["samples"] == "full":
        paragraphs.append(
            "In the list of the samples, the comment of each sample is what"
            " the file gives for it: its name and, in parentheses, its"
            " Line_Break value and other properties.")
    what = {"samples": "The samples",
            "pair-lines": "The rules and the breaks of the lines that test"
                          " the pairs",
            "other-lines": "The other lines"}
    for table in LINE_BREAK_TEST_TABLES:
        way = ways[table]
        if way == "same":
            paragraphs.append("%s are those of Unicode %s."
                              % (what[table], before))
        elif way != "full":
            dropped = sum(v for k, v in way if k == "drop")
            added = sum(len(v) for k, v in way if k == "add")
            counts = " and ".join(
                ["drop " + count_of(dropped, "line")] * (dropped > 0)
                + ["add " + count_of(added, "line")] * (added > 0))
            paragraphs.append(
                "%s are those of Unicode %s, which are in the book"
                " ../v%s/line-break-test, with edits that keep the next"
                " lines, that drop the next lines and that add lines,"
                " applied in order by the function"
                " test-data-apply-edits; the lines after the last edit"
                " are kept.  The edits %s."
                % (what[table], before, before, counts))
    for at, paragraph in enumerate(paragraphs):
        if at > 0:
            book.comment()
        # A tilde is a space at which a line does not end.
        book.comment(textwrap.fill(paragraph, width=75,
                                   break_long_words=False,
                                   break_on_hyphens=False).replace("~", " "))
    book.blank()
    for table in LINE_BREAK_TEST_TABLES:
        way = ways[table]
        if way == "same":
            book.same_as("*line-break-test-%s-v%s*" % (table, version),
                         "line-break-test-" + table, before)
        elif way == "full":
            write_line_break_test_table(book, version, table, new[table],
                                        samples, names)
        else:
            write_line_break_test_edits(book, version, before, table, way,
                                        samples)
        book.blank()
    for table in LINE_BREAK_TEST_TABLES:
        book.assert_equal("(len *line-break-test-%s-v%s*)" % (table, version),
                          len(new[table]))
    return book


def list_edits(old, new):
    """The edits that turn the list OLD into the list NEW, in the order
    in which they are applied: ("keep", n) and ("drop", n) for the next
    n items of OLD, and ("add", items).  The items of OLD that are left
    after the last edit are kept.

    The lists are walked together.  Where the next items are the same,
    the item is kept.  Otherwise the next item of OLD is dropped if it
    does not come later in NEW, or else the next item of NEW is added
    if it does not come later in OLD, or else the item of OLD is dropped.
    """
    left_old, left_new = {}, {}  # how many times an item is still to come
    for line in old:
        left_old[line] = left_old.get(line, 0) + 1
    for line in new:
        left_new[line] = left_new.get(line, 0) + 1
    steps = []  # "keep", "drop", or a line to add
    i = j = 0
    while i < len(old) or j < len(new):
        if i < len(old) and j < len(new) and old[i] == new[j]:
            step = "keep"
        elif i < len(old) and (j == len(new)
                               or not left_new.get(old[i], 0)
                               or left_old.get(new[j], 0)):
            step = "drop"
        else:
            step = new[j]
        if step in ("keep", "drop"):
            left_old[old[i]] -= 1
            i += 1
        if step != "drop":
            left_new[new[j]] -= 1
            j += 1
        steps.append(step)
    edits = []
    for step in steps:
        kind = step if step in ("keep", "drop") else "add"
        if not edits or edits[-1][0] != kind:
            edits.append((kind, [] if kind == "add" else 0))
        if kind == "add":
            edits[-1][1].append(step)
        else:
            edits[-1] = (kind, edits[-1][1] + 1)
    if edits and edits[-1][0] == "keep":
        edits.pop()
    return edits


def apply_list_edits(edits, old):
    """What the ACL2 functions normalization-test-apply-edits and
    test-data-apply-edits do."""
    new = []
    i = 0
    for kind, value in edits:
        if kind == "keep":
            new.extend(old[i:i + value])
            i += value
        elif kind == "drop":
            i += value
        else:
            new.extend(value)
    return new + old[i:]


NORMALIZATION_TEST_LINE_RE = re.compile(
    r"^ +\(normalization-test-line((?: '\((?:#x[0-9A-F]+ ?)+\)){5})\)+$")


def normalization_test_columns(test):
    """The columns of a line of the test, from a match of
    NORMALIZATION_TEST_LINE_RE."""
    return tuple(tuple(int(x[2:], 16) for x in column.split())
                 for column in re.findall(r"'\(([^()]*)\)", test.group(1)))


def normalization_test_edit_lists(form):
    """The lists of edits of the parts of the test, from the DEFCONSTS
    form of the edits of a version."""
    at = form.index("(list") + len("(list")
    edit_lists = []
    while True:
        while form[at].isspace():
            at += 1
        if form[at] == ")":
            return edit_lists
        if form.startswith("nil", at):
            edit_lists.append([])
            at += len("nil")
            continue
        end = sexp_end(form, at)
        edits = []
        for line in form[at:end].split("\n"):
            edit = re.match(
                r"^ +\(normalization-test-edit-(keep|drop) (\d+)\)+$", line)
            test = NORMALIZATION_TEST_LINE_RE.match(line)
            if re.match(r"^ +\(normalization-test-edit-add$", line):
                edits.append(("add", []))
            elif edit:
                edits.append((edit.group(1), int(edit.group(2))))
            elif test:
                edits[-1][1].append(normalization_test_columns(test))
        edit_lists.append(edits)
        at = end


def read_normalization_test(version):
    """The parts of the normalization test of an earlier version, as
    parse_normalization_test gives them but with each line a tuple of
    tuples, read back from its generated book and from those of the
    versions before it."""
    path = LIBRARY / "data" / ("v" + version) / "normalization-test.lisp"
    if not path.exists():
        die("%s is missing: generate the books of Unicode %s first"
            % (path, version))
    text = path.read_text()
    before = re.search(
        r'^\(include-book "\.\./\.\./data/v([0-9.]+)/normalization-test"\)$',
        text, re.M)
    edits_form = constant_form(
        text, "*normalization-test-edits-v%s*" % version)
    result = []
    if edits_form is None:
        # the parts are written in full
        lines = text.split("\n")
        for at, line in enumerate(lines):
            test = NORMALIZATION_TEST_LINE_RE.match(line)
            if re.match(r"^ +\(normalization-test-part$", line):
                result.append((int(lines[at + 1]), []))
            elif test and result:
                result[-1][1].append(normalization_test_columns(test))
    elif before:
        old = [tests for number, tests
               in read_normalization_test(before.group(1))]
        for number, edits in enumerate(
                normalization_test_edit_lists(edits_form)):
            result.append((number, apply_list_edits(
                edits, old[number] if number < len(old) else [])))
    # the book asserts the number of lines of each part
    counts = re.findall(
        r"\(nth (\d+) %s\)\)\)\n +(\d+)\)\)"
        % re.escape("*normalization-test-v%s*" % version), text)
    if (not result or [(str(number), str(len(tests)))
                       for number, tests in result] != counts):
        die("%s is not as this script writes it" % path)
    return result


def write_sequence_list(book, name, sequences, what):
    """Emit a constant whose value is a list of lists of code points, one
    list on each line, in the given order, and check its length when the
    book is certified."""
    const = book.constant(name)
    before, old = book.previous_table(name, "sequences")
    book.comment("%s: %d sequences." % (what, len(sequences)))
    book.blank()
    if old is not None and old == [tuple(cps) for cps in sequences]:
        book.comment("The sequences are those of Unicode %s." % before)
        book.blank()
        book.same_as(const, name, before)
        book.blank()
        book.assert_holds("(code-point-list-listp %s)" % const)
        book.assert_equal("(len %s)" % const, len(sequences))
        book.blank()
        return
    book.lines.append("(defconst %s" % const)
    if not sequences:
        book.lines.append("  nil)")
    else:
        for i, cps in enumerate(sequences):
            head = "  '(" if i == 0 else "    "
            words = [hexcp(cp) for cp in cps]
            current = head + "(" + words[0]
            for word in words[1:]:
                if len(current) + 1 + len(word) > 77:
                    book.lines.append(current)
                    current = " " * (len(head) + 1) + word
                else:
                    current += " " + word
            book.lines.append(current + ")")
        book.lines[-1] += "))"
    book.blank()
    book.assert_holds("(code-point-list-listp %s)" % const)
    book.assert_equal("(len %s)" % const, len(sequences))
    book.blank()


def parse_sequence_line(fields, where):
    """The code points of the first field of a line that lists a
    sequence: code points in hex, separated by spaces."""
    cps = []
    for field in fields[0].split():
        lo, hi = parse_cp_range(field, where)
        if lo != hi or 0xD800 <= lo <= 0xDFFF:
            die("%s: not a sequence of scalar values: %r"
                % (where, fields[0]))
        cps.append(lo)
    if not cps:
        die("%s: no code points" % where)
    return cps


def parse_emoji_sequences(source, types):
    """Parse a data file of UTS #51 whose lines are
    'code points ; type_field ; description # comment'.

    Return a dict from each of TYPES to the list of the sequences listed
    under it, in file order; each sequence is a list of code points.  A
    range X..Y, which only Basic_Emoji has, stands for the sequences of
    one code point X to Y.  Each section of the file ends with a line
    '# Total elements: N', and N must be the number of its sequences.
    """
    sequences = {t: [] for t in types}
    seen = set()
    count = 0
    sections = 0
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        m = re.match(r"^# Total elements: (\d+)\s*$", line)
        if m:
            if int(m.group(1)) != count:
                die("%s: %d elements in the section, not %s"
                    % (where, count, m.group(1)))
            count = 0
            sections += 1
            continue
        data = line.split("#", 1)[0].strip()
        if not data:
            continue
        fields = [f.strip() for f in data.split(";")]
        if len(fields) != 3 or fields[1] not in sequences:
            die("%s: not 'code points ; type_field ; description'"
                " with a known type_field" % where)
        if ".." in fields[0]:
            if fields[1] != "Basic_Emoji":
                die("%s: a range under %s" % (where, fields[1]))
            lo, hi = parse_cp_range(fields[0], where)
            if lo <= 0xDFFF and hi >= 0xD800:
                die("%s: surrogates in the range" % where)
            new = [[cp] for cp in range(lo, hi + 1)]
        else:
            new = [parse_sequence_line(fields, where)]
        for cps in new:
            if tuple(cps) in seen:
                die("%s: sequence listed twice" % where)
            seen.add(tuple(cps))
            sequences[fields[1]].append(cps)
        count += len(new)
    if count or not sections:
        die("%s: sequences after the last total" % source.relpath)
    for t in types:
        if not sequences[t]:
            die("%s: nothing under %s" % (source.relpath, t))
    return sequences


def book_property_aliases(version, sources):
    properties_source = sources["PropertyAliases.txt"]
    values_source = sources["PropertyValueAliases.txt"]
    book = Book(version, "property-aliases",
                "The aliases of the properties and of their values,"
                " from PropertyAliases.txt\n; and PropertyValueAliases.txt.",
                [properties_source, values_source],
                ["property-alias-tables"], ["std/util/defconsts"])
    properties = parse_alias_lines(properties_source)
    values = parse_alias_lines(values_source)
    shorts = set(line[0] for line in properties)
    if len(shorts) != len(properties):
        die("PropertyAliases.txt: two lines with the same first field")
    for line in values:
        if line[0] not in shorts:
            die("PropertyValueAliases.txt: %s is not the first field of"
                " a line of PropertyAliases.txt" % line[0])
        if len(line) < 3:
            die("PropertyValueAliases.txt: a line of %s with one alias"
                % line[0])

    def form(line):
        # A line of the file as a quoted list of strings, on as many
        # lines of the book as it needs.
        rows, row = [], "'("
        for field in line:
            piece = '"%s"' % field
            if row != "'(" and len(row) + 1 + len(piece) > 68:
                rows.append(row)
                row = "  " + piece
            else:
                row += ("" if row == "'(" else " ") + piece
        rows.append(row + ")")
        return ("\n" + " " * 8).join(rows)

    book.comment(
        "The lines of PropertyAliases.txt, in the order of the file:\n"
        "each is the list of the aliases of a property, its short name\n"
        "first and its long name second.  %d lines." % len(properties))
    book.blank()
    book.form_list("property-aliases", list(map(form, properties)),
                   "alias-line-listp")
    book.blank()
    book.comment(
        "The lines of PropertyValueAliases.txt, in the order of the\n"
        "file: each is the short name of a property and then the\n"
        "aliases of one of its values, the short name of the value\n"
        "first and its long name second; for ccc the number of the\n"
        "value comes before them.  The first field of each line is the\n"
        "first field of a line of PropertyAliases.txt.  %d lines."
        % len(values))
    book.blank()
    book.form_list("property-value-aliases", list(map(form, values)),
                   "alias-line-listp")
    return book


def book_emoji_sequences(version, sources):
    seq_source = sources["uts51/emoji-sequences.txt"]
    zwj_source = sources["uts51/emoji-zwj-sequences.txt"]
    book = Book(version, "emoji-sequences",
                "The RGI emoji, from emoji-sequences.txt"
                " and emoji-zwj-sequences.txt.",
                [seq_source, zwj_source], ["code-points", "ranges"],
                ["std/util/defconsts"], derived_from="UTS #51")
    # In the order of UTS #51, ED-20 to ED-24.
    types = ["Basic_Emoji", "Emoji_Keycap_Sequence",
             "RGI_Emoji_Modifier_Sequence", "RGI_Emoji_Flag_Sequence",
             "RGI_Emoji_Tag_Sequence"]
    sequences = parse_emoji_sequences(seq_source, types)
    zwj = parse_emoji_sequences(
        zwj_source, ["RGI_Emoji_ZWJ_Sequence"])["RGI_Emoji_ZWJ_Sequence"]
    book.comment(
        "Each list below is the set of sequences that one type_field\n"
        "of the files lists (UTS #51, ED-20 to ED-25), in the order of"
        " the file.\nThe Basic_Emoji of one code point are written as"
        " a list of ranges,\nand the others as a list of sequences.")
    book.blank()
    book.rule()
    has = [False] * NUM_CP
    longer = []
    for cps in sequences["Basic_Emoji"]:
        if len(cps) == 1:
            has[cps[0]] = True
        else:
            longer.append(cps)
    book.range_list("basic-emoji-characters", has,
                    "Basic_Emoji, the code points alone")
    write_sequence_list(book, "basic-emoji-sequences", longer,
                        "Basic_Emoji, the sequences of several"
                        " code points")
    for t, name in [("Emoji_Keycap_Sequence", "emoji-keycap-sequences"),
                    ("RGI_Emoji_Modifier_Sequence",
                     "rgi-emoji-modifier-sequences"),
                    ("RGI_Emoji_Flag_Sequence", "rgi-emoji-flag-sequences"),
                    ("RGI_Emoji_Tag_Sequence", "rgi-emoji-tag-sequences")]:
        book.rule()
        write_sequence_list(book, name, sequences[t], t)
    book.rule()
    write_sequence_list(book, "rgi-emoji-zwj-sequences", zwj,
                        "RGI_Emoji_ZWJ_Sequence")
    return book


def book_variation_sequences(version, sources):
    sv_source = sources["StandardizedVariants.txt"]
    ev_source = sources["emoji/emoji-variation-sequences.txt"]
    book = Book(version, "variation-sequences",
                "Standardized and emoji variation sequences,"
                " from two files of the UCD.",
                [sv_source, ev_source], ["code-points"], [])
    # StandardizedVariants.txt: 'sequence; description; environments',
    # where the environments are some of isolate, initial, medial and
    # final, or none.
    standardized = []
    seen = set()
    for number, line in enumerate(sv_source.lines, start=1):
        where = "%s:%d" % (sv_source.relpath, number)
        data = line.split("#", 1)[0].strip()
        if not data:
            continue
        fields = [f.strip() for f in data.split(";")]
        if len(fields) != 3 or not fields[1] \
           or not set(fields[2].split()) <= {"isolate", "initial",
                                             "medial", "final"}:
            die("%s: not 'sequence; description; environments'" % where)
        cps = parse_sequence_line(fields, where)
        if tuple(cps) in seen:
            die("%s: sequence listed twice" % where)
        seen.add(tuple(cps))
        standardized.append(cps)
    # emoji-variation-sequences.txt: 'sequence ; style;', where the
    # style is "text style" or "emoji style".
    emoji = []
    seen = set()
    for number, line in enumerate(ev_source.lines, start=1):
        where = "%s:%d" % (ev_source.relpath, number)
        data = line.split("#", 1)[0].strip()
        if not data:
            continue
        fields = [f.strip() for f in data.split(";")]
        if len(fields) != 3 or fields[2] \
           or fields[1] not in ("text style", "emoji style"):
            die("%s: not 'sequence ; style;'" % where)
        cps = parse_sequence_line(fields, where)
        selector = 0xFE0E if fields[1] == "text style" else 0xFE0F
        if cps[-1] != selector:
            die("%s: %s does not end with U+%04X"
                % (where, fields[1], selector))
        if tuple(cps) in seen:
            die("%s: sequence listed twice" % where)
        seen.add(tuple(cps))
        emoji.append(cps)
    book.comment(
        "The sequences that the two files list, in the order of the"
        " files.\nThe descriptions of the appearance are not written.")
    book.blank()
    book.rule()
    write_sequence_list(book, "standardized-variation-sequences",
                        standardized, "StandardizedVariants.txt")
    book.rule()
    write_sequence_list(book, "emoji-variation-sequences", emoji,
                        "emoji-variation-sequences.txt")
    return book


def book_normalization_test(version, sources):
    source = sources["NormalizationTest.txt"]
    parts = [(number, [tuple(map(tuple, columns)) for columns in tests])
             for number, tests in parse_normalization_test(source)]
    before = previous_version(version)
    includes = ["tests/normalization-test-types"]
    if before is not None:
        includes.append("data/v%s/normalization-test" % before)
        old_parts = read_normalization_test(before)
        if ([number for number, tests in parts] != list(range(len(parts)))
                or [number for number, tests in old_parts]
                != list(range(len(old_parts)))):
            die("the parts of NormalizationTest.txt are not numbered"
                " 0, 1, 2 and so on")
        old = dict(old_parts)
        edits = {number: list_edits(old.get(number, []), tests)
                 for number, tests in parts}
        for number, tests in parts:
            if apply_list_edits(
                    edits[number], old.get(number, [])) != tests:
                die("the edits of part %d do not give its lines" % number)
    book = Book(version, "normalization-test",
                "The normalization conformance test, NormalizationTest.txt.",
                [source], includes, ["std/util/defconsts"])
    book.comment(
        "The value of the constant below is the list of the parts of the\n"
        "test file, in file order.  Each part has its number and its\n"
        "lines, in file order.  Each line has the five columns of a line\n"
        "of the file (source, NFC, NFD, NFKC, NFKD), each column being a\n"
        "list of code points.\n"
        "The book ../../tests/normalization-test-v%s runs the tests."
        % version)
    if before is None:
        book.comment("\n".join("Part %d: %d lines." % (n, len(tests))
                               for n, tests in parts))
        book.comment()
        book.comment(
            "The constant is introduced with DEFCONSTS, which evaluates the\n"
            "form when this book is certified and records the value, so"
            " that\nthe thousands of calls below are not compiled.")
    else:
        book.comment()
        book.comment(
            "The lines of each part are written as edits of the lines of\n"
            "the same part of Unicode %s, which are in the book\n"
            "../v%s/normalization-test: edits that keep the next lines,\n"
            "that drop the next lines, and that add lines, applied in\n"
            "order by the function normalization-test-apply-edits.\n"
            "The lines after the last edit are kept.  The parts are\n"
            "numbered 0, 1, 2 and so on, in order, and the function\n"
            "normalization-test-apply-part-edits applies the edits of each\n"
            "part to the part of Unicode %s with the same number.\n"
            "For each part, the number of its lines, and how many lines\n"
            "of Unicode %s the edits drop and how many lines they add:"
            % (before, before, before, before))
        for number, tests in parts:
            dropped = sum(value for kind, value in edits[number]
                          if kind == "drop")
            added = sum(len(value) for kind, value in edits[number]
                        if kind == "add")
            book.comment("Part %d: %d lines (%d dropped, %d added)."
                         % (number, len(tests), dropped, added))
        book.comment()
        book.comment(
            "The edits are introduced with DEFCONSTS, which evaluates the\n"
            "form when this book is certified and records the value; the\n"
            "test is computed from them and from the test of Unicode %s\n"
            "when this book is included." % before)
    book.blank()
    const = book.constant("normalization-test")

    def line_form(columns):
        return "(normalization-test-line %s)" % " ".join(
            "'(%s)" % " ".join(hexcp(cp) for cp in column)
            for column in columns)

    lines = book.lines
    if before is None:
        lines.append("(defconsts %s" % const)
        lines.append("  (list")
        for number, tests in parts:
            lines.append("   (normalization-test-part")
            lines.append("    %d" % number)
            lines.append("    (normalization-test-lines")
            for columns in tests:
                lines.append("     " + line_form(columns))
            lines[-1] += "))"
        lines[-1] += "))"
    else:
        edits_const = book.constant("normalization-test-edits")
        lines.append("(defconsts %s" % edits_const)
        lines.append("  (list")
        for number, tests in parts:
            if not edits[number]:
                lines.append("   nil")
                continue
            lines.append("   (list")
            for kind, value in edits[number]:
                if kind == "add":
                    lines.append("    (normalization-test-edit-add")
                    lines.append("     (normalization-test-lines")
                    for columns in value:
                        lines.append("      " + line_form(columns))
                    lines[-1] += "))"
                else:
                    lines.append("    (normalization-test-edit-%s %d)"
                                 % (kind, value))
            lines[-1] += ")"
        lines[-1] += "))"
        lines.append("")
        lines.append("(defconst %s" % const)
        lines.append("  (normalization-test-apply-part-edits 0")
        lines.append("                                       %s"
                     % edits_const)
        lines.append("                                       "
                     "*normalization-test-v%s*))" % before)
    lines.append("")
    book.assert_equal("(len %s)" % const, len(parts))
    for number, tests in parts:
        lines.append("(assert-event")
        lines.append(" (equal (len (normalization-test-part->lines")
        lines.append("              (nth %d %s)))" % (number, const))
        lines.append("        %d))" % len(tests))
    return book


def book_confusables(version, sources):
    source = sources["security/confusables.txt"]
    book = Book(version, "confusables",
                "Prototypes of confusable characters,"
                " from the file confusables.txt of UTS #39.",
                [source], ["maps"], ["std/util/defconsts"],
                derived_from="UTS #39")
    prototype = {}
    total = None
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        m = re.match(r"^# total: (\d+)\s*$", line)
        if m:
            total = int(m.group(1))
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 3 or fields[2] != "MA":
            die("%s: not 'source ; target ; MA'" % where)
        cp, hi = parse_cp_range(fields[0], where)
        if hi != cp:
            die("%s: the source is a range" % where)
        target = []
        for field in fields[1].split():
            lo, hi = parse_cp_range(field, where)
            if hi != lo or 0xD800 <= lo <= 0xDFFF:
                die("%s: bad target" % where)
            target.append(lo)
        if not target:
            die("%s: empty target" % where)
        if cp in prototype:
            die("%s: U+%04X listed twice" % (where, cp))
        if target == [cp]:
            die("%s: U+%04X is its own prototype" % (where, cp))
        prototype[cp] = target
    if total != len(prototype):
        die("%s: %d entries, but the file says 'total: %s'"
            % (source.relpath, len(prototype), total))
    # No code point of a prototype has a prototype of its own.
    for cp, target in sorted(prototype.items()):
        for c in target:
            if c in prototype:
                die("%s: U+%04X, in the prototype of U+%04X,"
                    " has a prototype" % (source.relpath, c, cp))
    lengths = {}
    for target in prototype.values():
        lengths[len(target)] = lengths.get(len(target), 0) + 1
    book.comment(
        "The prototypes of the characters that can be confused with"
        " others\n"
        "(UTS #39, Section 4): a map from a code point to its prototype,\n"
        "which is a sequence of one or more code points.\n"
        "The map is built from an alist whose entries are lists:\n"
        "a code point, then the code points of its prototype.\n"
        "A code point that is not in the map is its own prototype.\n"
        "The third field of each line of the file, which is always MA,\n"
        "is not recorded.\n"
        "%d entries.  Entries per length of the prototype:"
        % len(prototype))
    for n in sorted(lengths):
        book.comment("  %2d  %5d" % (n, lengths[n]))
    book.blank()
    book.tree_map("prototype",
                  [wrapped_entry(cp, target)
                   for cp, target in sorted(prototype.items())],
                  True, "prototype-mapp")
    return book


def book_bidi_brackets(version, sources):
    source = sources["BidiBrackets.txt"]
    book = Book(version, "bidi-brackets",
                "Bidi_Paired_Bracket and Bidi_Paired_Bracket_Type,"
                " from BidiBrackets.txt.",
                [source], ["maps"], ["std/util/defconsts"])
    bracket = {}
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 3 or fields[2] not in ("o", "c"):
            die("%s: not 'code point; code point; o or c'" % where)
        cp, hi = parse_cp_range(fields[0], where)
        partner, hi2 = parse_cp_range(fields[1], where)
        if hi != cp or hi2 != partner:
            die("%s: a range" % where)
        if cp in bracket:
            die("%s: U+%04X listed twice" % (where, cp))
        bracket[cp] = (partner, fields[2])
    # Each bracket is the partner of its partner, which is of the other
    # type.
    for cp, (partner, kind) in sorted(bracket.items()):
        if partner not in bracket or bracket[partner][0] != cp \
           or bracket[partner][1] == kind:
            die("%s: U+%04X and U+%04X are not a pair"
                % (source.relpath, cp, partner))
    book.comment(
        "The paired brackets (UAX #9, Section 3.1.3): a map from a code\n"
        "point to its Bidi_Paired_Bracket_Type, which is Open or Close,\n"
        "with its Bidi_Paired_Bracket, which is the other bracket of the\n"
        "pair.  A code point that is not in the map has the type None.\n"
        "%d entries." % len(bracket))
    book.blank()
    book.tree_map("bidi-bracket",
                  ["(cons %s (bidi-bracket-%s %s))"
                   % (hexcp(cp), "open" if kind == "o" else "close",
                      hexcp(partner))
                   for cp, (partner, kind) in sorted(bracket.items())],
                  False, "bidi-bracket-mapp")
    return book


def book_bidi_mirroring(version, sources):
    source = sources["BidiMirroring.txt"]
    book = Book(version, "bidi-mirroring",
                "Bidi_Mirroring_Glyph and Bidi_Mirrored,"
                " from two files of the UCD.",
                [source, sources["UnicodeData.txt"]], ["maps", "ranges"],
                ["std/util/defconsts"])
    mirror = {}
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 2:
            die("%s: not 'code point; code point'" % where)
        cp, hi = parse_cp_range(fields[0], where)
        glyph, hi2 = parse_cp_range(fields[1], where)
        if hi != cp or hi2 != glyph:
            die("%s: a range" % where)
        if cp in mirror:
            die("%s: U+%04X listed twice" % (where, cp))
        mirror[cp] = glyph
    # Cross-check with field 9 of UnicodeData.txt: a character with a
    # Bidi_Mirroring_Glyph has Bidi_Mirrored=Y.
    mirrored = set()
    for number, line in enumerate(sources["UnicodeData.txt"].lines,
                                  start=1):
        fields = line.split(";")
        if len(fields) > 9 and fields[9] == "Y":
            if fields[1].endswith((", First>", ", Last>")):
                die("%s:%d: Bidi_Mirrored=Y in a First/Last range"
                    % (sources["UnicodeData.txt"].relpath, number))
            mirrored.add(int(fields[0], 16))
        elif len(fields) > 9 and fields[9] != "N":
            die("%s:%d: field 9 is neither Y nor N"
                % (sources["UnicodeData.txt"].relpath, number))
    # Cross-check with extracted/DerivedBinaryProperties.txt, which lists
    # the code points of Bidi_Mirrored.
    binary = sources["extracted/DerivedBinaryProperties.txt"]
    derived = binary_property(binary, parse_property_file(binary),
                              "Bidi_Mirrored")
    if {cp for cp in range(NUM_CP) if derived[cp]} != mirrored:
        die("%s: Bidi_Mirrored is not field 9 of UnicodeData.txt"
            % binary.relpath)
    for cp in sorted(mirror):
        if cp not in mirrored:
            die("%s: U+%04X has a mirroring glyph"
                " but not Bidi_Mirrored=Y" % (source.relpath, cp))
    book.comment(
        "The mirroring glyphs (UAX #9, Section 7): a map from a code\n"
        "point to its Bidi_Mirroring_Glyph, which is the code point of a\n"
        "character whose glyph is the mirror image of its own.\n"
        "A code point that is not in the map has no Bidi_Mirroring_Glyph.\n"
        "The comments of the file, which point out the pairs that are\n"
        "only a best fit, are not recorded.\n"
        "%d entries.  %d characters have Bidi_Mirrored=Y in\n"
        "UnicodeData.txt; those not in the map have no character with\n"
        "the mirrored glyph."
        % (len(mirror), len(mirrored)))
    book.blank()
    book.tree_map("bidi-mirroring",
                  ["(%s . %s)" % (hexcp(cp), hexcp(glyph))
                   for cp, glyph in sorted(mirror.items())],
                  True, "mirroring-mapp")
    book.rule()
    book.comment(
        "The code points that have Bidi_Mirrored=Y in field 9 of\n"
        "UnicodeData.txt; extracted/DerivedBinaryProperties.txt lists\n"
        "the same code points.")
    book.range_list("bidi-mirrored",
                    [cp in mirrored for cp in range(NUM_CP)],
                    "Bidi_Mirrored")
    return book


###############################################################################
# Numeric_Type and Numeric_Value.

def parse_numeric_values(source):
    """The Numeric_Value of the code points that have one, as a dict from
    the code point to (numerator, denominator), from
    extracted/DerivedNumericValues.txt.  A data line is
    'range ; decimal ; ; rational'; the rational is a whole number or a
    fraction in lowest terms, and the decimal is its approximation."""
    values = {}
    entries, missing = parse_property_file(source)
    if missing:
        die("%s: an @missing line" % source.relpath)
    for lo, hi, fields in entries:
        where = "%s: U+%04X" % (source.relpath, lo)
        if len(fields) != 3 or fields[1] != "":
            die("%s: not 'range ; decimal ; ; rational'" % where)
        m = re.match(r"^(-?[0-9]+)(?:/([1-9][0-9]*))?$", fields[2])
        if not m:
            die("%s: bad rational %r" % (where, fields[2]))
        num, den = int(m.group(1)), int(m.group(2) or 1)
        if math.gcd(num, den) != 1 or (den == 1 and m.group(2)):
            die("%s: %r is not in lowest terms" % (where, fields[2]))
        try:
            approximation = float(fields[0])
        except ValueError:
            die("%s: bad decimal %r" % (where, fields[0]))
        if abs(approximation - num / den) > 1e-6 * max(1.0, abs(num / den)):
            die("%s: %r is not close to %r" % (where, fields[0], fields[2]))
        for cp in range(lo, hi + 1):
            if cp in values:
                die("%s: listed twice" % where)
            values[cp] = (num, den)
    return values


def book_numeric(version, sources):
    type_source = sources["extracted/DerivedNumericType.txt"]
    value_source = sources["extracted/DerivedNumericValues.txt"]
    book = Book(version, "numeric",
                "Numeric_Type and Numeric_Value,"
                " from two derived files of the UCD.",
                [type_source, value_source],
                ["numeric-type-tables", "maps"], ["std/util/defconsts"])
    parsed = parse_property_file(type_source)
    if [(lo, hi, fields) for lo, hi, fields in parsed[1]] != \
       [(0, NUM_CP - 1, ["None"])]:
        die("%s: the @missing lines are not the one line that gives"
            " None to every code point" % type_source.relpath)
    value = enumerated_property(type_source, parsed)
    if not set(value) <= set(NUMERIC_TYPES):
        die("%s: a value is not one of the four of Numeric_Type"
            % type_source.relpath)
    values = parse_numeric_values(value_source)
    # A code point has a Numeric_Value exactly when its Numeric_Type is
    # not None.
    for cp in range(NUM_CP):
        if (value[cp] != "None") != (cp in values):
            die("U+%04X: Numeric_Type %s, but %s Numeric_Value"
                % (cp, value[cp], "a" if cp in values else "no"))
    # Cross-check with fields 6, 7 and 8 of UnicodeData.txt: a field that
    # is not empty gives the Numeric_Value, and the fields that are not
    # empty give the Numeric_Type (UAX #44, Table 9).  The derived files
    # also have the ideographs with a numeric value in the Unihan
    # database, which UnicodeData.txt does not have.
    for number, line in enumerate(sources["UnicodeData.txt"].lines,
                                  start=1):
        if not line:
            continue
        fields = line.split(";")
        cp = int(fields[0], 16)
        where = "%s:%d" % (sources["UnicodeData.txt"].relpath, number)
        if fields[1].endswith((", First>", ", Last>")):
            if fields[6] or fields[7] or fields[8]:
                die("%s: numeric fields in a First/Last range" % where)
            continue
        if fields[6]:
            expected = "Decimal"
        elif fields[7]:
            expected = "Digit"
        elif fields[8]:
            expected = "Numeric"
        else:
            continue
        if value[cp] != expected:
            die("%s: the fields imply Numeric_Type %s, but %s has %s"
                % (where, expected, type_source.relpath, value[cp]))
        # Field 8 is a whole number or a fraction, which need not be in
        # lowest terms (2/12 for one sixth).
        m = re.match(r"^(-?[0-9]+)(?:/([1-9][0-9]*))?$", fields[8])
        num, den = values[cp]
        if not m or int(m.group(1)) * den != num * int(m.group(2) or 1):
            die("%s: field 8 is %s, but %s has %d/%d"
                % (where, fields[8], value_source.relpath, num, den))
    runs = to_runs(value)
    count = {v: 0 for v in NUMERIC_TYPES}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Numeric_Type of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the long name of the value;\n"
        "the macro numeric-type-run-table makes the list of runs from\n"
        "the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value None,\n"
        "as its @missing line says.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in NUMERIC_TYPES:
        book.comment("  %-7s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("numeric-type",
                           "numeric-type-run-table",
                           "numeric-type-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in NUMERIC_TYPES:
        book.assert_range_list_size(
            ["(numeric-type-run-list-ranges",
             " (numeric-type-%s)" % v.lower(),
             " %s)" % const],
            count[v])
    book.rule()
    book.comment(
        "The Numeric_Value of the code points whose Numeric_Type is not\n"
        "None: a map from the code point to the value, which is a\n"
        "rational number.  A code point that is not in the map has no\n"
        "numeric value (the file calls that NaN).\n"
        "The values are those of field 8 of UnicodeData.txt and, for\n"
        "ideographs, of the Unihan database; the file has them all.\n"
        "%d entries; %d of the values are not whole numbers, and %d %s"
        " negative."
        % (len(values),
           sum(1 for num, den in values.values() if den != 1),
           sum(1 for num, den in values.values() if num < 0),
           "is" if sum(1 for num, den in values.values() if num < 0) == 1
           else "are"))
    book.blank()
    book.tree_map("numeric-value",
                  ["(%s . %s)" % (hexcp(cp),
                                  str(num) if den == 1
                                  else "%d/%d" % (num, den))
                   for cp, (num, den) in sorted(values.items())],
                  True, "numeric-value-mapp")
    return book


###############################################################################
# Decomposition_Type.

def book_decomposition_type(version, sources):
    source = sources["extracted/DerivedDecompositionType.txt"]
    book = Book(version, "decomposition-type",
                "Decomposition_Type,"
                " from extracted/DerivedDecompositionType.txt.",
                [source], ["decomposition-type-tables"],
                ["std/util/defconsts"])
    parsed = parse_property_file(source)
    if [(lo, hi, fields) for lo, hi, fields in parsed[1]] != \
       [(0, NUM_CP - 1, ["None"])]:
        die("%s: the @missing lines are not the one line that gives"
            " None to every code point" % source.relpath)
    value = enumerated_property(source, parsed)
    if not set(value) <= set(DECOMPOSITION_TYPES):
        die("%s: a value is not one of the eighteen of Decomposition_Type"
            % source.relpath)
    # Cross-check with field 5 of UnicodeData.txt: the tag of a
    # compatibility mapping is the long name of its type, and a mapping
    # without a tag is canonical.  The precomposed Hangul syllables,
    # whose mappings are not listed, are canonical.
    ccc, decomposition, listed, category = parse_unicode_data(
        sources["UnicodeData.txt"])
    for cp in range(NUM_CP):
        if HANGUL_S_BASE <= cp < HANGUL_S_BASE + HANGUL_S_COUNT:
            expected = "canonical"
        elif decomposition[cp] is None:
            expected = "none"
        elif decomposition[cp][0] is None:
            expected = "canonical"
        else:
            expected = decomposition[cp][0].strip("<>").lower()
        if value[cp].lower() != expected:
            die("decomposition type of U+%04X: UnicodeData.txt implies %s,"
                " %s has %s" % (cp, expected, source.relpath, value[cp]))
    runs = to_runs(value)
    count = {v: 0 for v in DECOMPOSITION_TYPES}
    for lo, hi, v in runs:
        count[v] += hi - lo + 1
    book.comment(
        "The Decomposition_Type of every code point, as a list of runs:\n"
        "each run is a first code point, a last code point,\n"
        "and the value that all the code points from the first to the last"
        " have.\n"
        "A run is written as a triple, with the long name of the value;\n"
        "the macro decomposition-type-run-table makes the list of runs\n"
        "from the triples.\n"
        "The runs are maximal and in order, and cover every code point.\n"
        "The code points that the file does not list have the value None,\n"
        "as its @missing line says.  The values are those of the tags of\n"
        "field 5 of UnicodeData.txt, with Canonical for a mapping without\n"
        "a tag and for the precomposed Hangul syllables.\n"
        "%d runs.  Code points per value:" % len(runs))
    for v in DECOMPOSITION_TYPES:
        book.comment("  %-9s %7d" % (v, count[v]))
    book.blank()
    const = book.run_table("decomposition-type",
                           "decomposition-type-run-table",
                           "decomposition-type-run-list-covers-p", runs,
                           lambda v: [v])
    book.comment("The number of code points that have each value.")
    book.blank()
    for v in DECOMPOSITION_TYPES:
        book.assert_range_list_size(
            ["(decomposition-type-run-list-ranges",
             " (decomposition-type-%s)" % v.lower(),
             " %s)" % const],
            count[v])
    return book


###############################################################################
# The named sequences.

def named_sequence_table_lines(version):
    """The lines of the table of the named sequences in the generated
    book of VERSION, read from that book or, if the book says that its
    table is that of an earlier version, from the book of that version;
    None if there is no such book."""
    text = generated_book_text(version, "named-sequences")
    if text is None:
        return None
    form = constant_form(text, "*named-sequences-v%s*" % version)
    if form is None:
        return None
    lines = form.split("\n")
    if len(lines) > 1 and lines[1] == "  (list":
        return lines[1:]
    match = re.fullmatch(r"\(defconst \*named-sequences-v[0-9.]+\*\s+"
                         r"\*named-sequences-v([0-9.]+)\*\)", form)
    if not match:
        die("*named-sequences-v%s* is not as this script writes it"
            % version)
    return named_sequence_table_lines(match.group(1))


def book_named_sequences(version, sources):
    source = sources["NamedSequences.txt"]
    book = Book(version, "named-sequences",
                "The named sequences, from NamedSequences.txt.",
                [source], ["name-tables"], ["std/util/defconsts"])
    sequences = []
    names, seen = set(), set()
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 2:
            die("%s: not 'name;code points'" % where)
        name = fields[0]
        check_name(name, where)
        cps = tuple(parse_cp_range(f, where)[0] for f in fields[1].split())
        if len(cps) < 2:
            die("%s: fewer than two code points" % where)
        if name in names:
            die("%s: the name is listed twice" % where)
        if cps in seen:
            die("%s: the sequence is listed twice" % where)
        names.add(name)
        seen.add(cps)
        sequences.append((name, cps))
    const = book.constant("named-sequences")
    book.comment(
        "The named sequences (Unicode Standard, Section 4.8): each entry\n"
        "has the name of a sequence of code points and the code points,\n"
        "in the order of the file.\n"
        "%d entries, of %d to %d code points."
        % (len(sequences), min(len(cps) for name, cps in sequences),
           max(len(cps) for name, cps in sequences)))
    book.blank()
    table = ["  (list"]
    for name, cps in sequences:
        head = '   (named-sequence "%s"' % name
        tail = "'(%s))" % " ".join(hexcp(cp) for cp in cps)
        if len(head) + 1 + len(tail) <= 79:
            table.append(head + " " + tail)
        else:
            table.append(head)
            table.append(" " * 19 + tail)
    table[-1] += "))"
    before = previous_version(version)
    old_table = named_sequence_table_lines(before) if before else None
    if old_table is not None and old_table == table:
        book.comment("The entries are those of Unicode %s." % before)
        book.blank()
        book.same_as(const, "named-sequences", before)
    else:
        # With defconsts the list is built when the book is certified
        # and its value is stored in the certificate.
        book.lines.append("(defconsts %s" % const)
        book.lines.extend(table)
    book.blank()
    book.assert_equal("(len %s)" % const, len(sequences))
    book.assert_holds("(named-sequence-listp %s)" % const)
    return book


###############################################################################
# The names of the characters.

# The conjoining jamo with a Jamo_Short_Name: the leading consonants,
# the vowels and the trailing consonants of the Hangul syllables
# (Unicode Standard, Section 3.12).
JAMO_RANGES = [(0x1100, 0x1112), (0x1161, 0x1175), (0x11A8, 0x11C2)]

NAME_ENTRY_RE = re.compile(r'^ +\'?\(*\((#x[0-9A-F]{4,6}) \. "([^"]*)"\)')
NAME_PATTERN_RE = re.compile(
    r'\(name-pattern \(range (#x[0-9A-F]{4,6}) (#x[0-9A-F]{4,6})\)'
    r' "([^"]*)"\)')


def version_key(version):
    return tuple(int(part) for part in version.split("."))


def previous_version(version):
    """The greatest version in ucd-sources.json below VERSION, or None."""
    manifest = json.loads(MANIFEST.read_text()) if MANIFEST.exists() else {}
    below = [v for v in manifest if version_key(v) < version_key(version)]
    return max(below, key=version_key) if below else None


def check_name(name, where):
    """A name has capital letters, digits, spaces and hyphens only
    (Unicode Standard, Section 4.8), and this script expects no space
    at either end and no two spaces in a row."""
    if (not re.match(r"^[A-Z0-9 -]+$", name) or name[0] in " -"
            or name[-1] in " -" or "  " in name):
        die("%s: unexpected name %r" % (where, name))


def parse_jamo(source):
    """Parse Jamo.txt: return short[cp], the Jamo_Short_Name of the
    conjoining jamo that have one.  It is the empty string for U+110B."""
    short = {}
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 2:
            die("%s: not 'code point; short name'" % where)
        cp, hi = parse_cp_range(fields[0], where)
        if hi != cp or cp in short:
            die("%s: a range, or a code point listed twice" % where)
        if not re.match(r"^[A-Z]{0,3}$", fields[1]):
            die("%s: unexpected short name %r" % (where, fields[1]))
        short[cp] = fields[1]
    expected = [cp for lo, hi in JAMO_RANGES for cp in range(lo, hi + 1)]
    if sorted(short) != expected:
        die("%s: not the %d conjoining jamo of the Hangul syllables"
            % (source.relpath, len(expected)))
    return short


def hangul_syllable_name(short, cp):
    """The name of a Hangul syllable (Unicode Standard, Section 3.12,
    Hangul Syllable Name Generation)."""
    index = cp - HANGUL_S_BASE
    name = "HANGUL SYLLABLE " + short[0x1100 + index // 588]
    name += short[0x1161 + (index % 588) // 28]
    if index % 28:
        name += short[0x11A7 + index % 28]
    return name


def parse_derived_name(source):
    """Parse extracted/DerivedName.txt.

    Return (names, patterns): names[cp] is the name of a code point
    that the file lists by itself; patterns is the list of the
    (first, last, prefix) of the lines with a pattern 'PREFIX*', which
    give each code point from first to last the name made of the prefix
    and of the code point in hexadecimal.
    """
    names = {}
    patterns = []
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].rstrip()
        if not line.strip():
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 2:
            die("%s: not 'code points; name'" % where)
        lo, hi = parse_cp_range(fields[0], where)
        if fields[1].endswith("*"):
            prefix = fields[1][:-1]
            if not prefix.endswith("-"):
                die("%s: a pattern without a hyphen" % where)
            check_name(prefix + "0", where)
            patterns.append((lo, hi, prefix))
        else:
            if hi != lo:
                die("%s: a range without a pattern" % where)
            check_name(fields[1], where)
            if lo in names:
                die("%s: U+%04X listed twice" % (where, lo))
            names[lo] = fields[1]
    patterns.sort()
    for (lo, hi, prefix), (lo2, hi2, prefix2) in zip(patterns, patterns[1:]):
        if hi >= lo2:
            die("%s: overlapping patterns" % source.relpath)
    for lo, hi, prefix in patterns:
        if any(cp in names for cp in range(lo, hi + 1)):
            die("%s: a code point with a name and a pattern"
                % source.relpath)
    return names, patterns


def name_tables(sources):
    """The names of a version, cross-checked with the other files.

    Return (table, patterns, hangul, short): table[cp] is the name of
    a code point whose name no rule gives; patterns is as in
    parse_derived_name; hangul is the list of the names of the Hangul
    syllables, in order; short is as in parse_jamo.
    """
    source = sources["extracted/DerivedName.txt"]
    names, patterns = parse_derived_name(source)
    short = parse_jamo(sources["Jamo.txt"])
    # The Hangul syllables: the file lists the names that the rule gives.
    hangul = []
    for cp in range(HANGUL_S_BASE, HANGUL_S_BASE + HANGUL_S_COUNT):
        name = hangul_syllable_name(short, cp)
        if names.get(cp) != name:
            die("%s: U+%04X is not %s" % (source.relpath, cp, name))
        hangul.append(name)
    table = {cp: name for cp, name in names.items()
             if not HANGUL_S_BASE <= cp < HANGUL_S_BASE + HANGUL_S_COUNT}

    def derived(cp):
        if cp in names:
            return names[cp]
        for lo, hi, prefix in patterns:
            if lo <= cp <= hi:
                return prefix + hexcp(cp)[2:]
        return ""

    # Field 1 of UnicodeData.txt (Unicode Standard, Section 4.8): a name,
    # or a label in angle brackets.  A pair of labels ", First>" and
    # ", Last>" stands for a range; the ranges of private use and of
    # surrogate code points have no names.
    listed = 0
    first = None
    data = sources["UnicodeData.txt"]
    for number, line in enumerate(data.lines, start=1):
        if not line:
            continue
        where = "%s:%d" % (data.relpath, number)
        fields = line.split(";")
        cp = int(fields[0], 16)
        label = fields[1]
        if label.endswith(", First>"):
            first = (cp, label[1:-len(", First>")])
        elif label.endswith(", Last>"):
            if first is None or first[1] != label[1:-len(", Last>")]:
                die("%s: a last line without its first line" % where)
            named = not ("Private Use" in first[1]
                         or "Surrogate" in first[1])
            for point in range(first[0], cp + 1):
                if (derived(point) != "") != named:
                    die("%s: U+%04X: name %r in a range %s"
                        % (where, point, derived(point), first[1]))
            listed += (cp + 1 - first[0]) if named else 0
            first = None
        elif label.startswith("<"):
            if derived(cp) != "":
                die("%s: U+%04X is %s and has a name" % (where, cp, label))
        else:
            if derived(cp) != label:
                die("%s: U+%04X is %r in %s"
                    % (where, cp, derived(cp), source.relpath))
            listed += 1
    total = len(names) + sum(hi - lo + 1 for lo, hi, prefix in patterns)
    if listed != total:
        die("%s has %d names, UnicodeData.txt %d"
            % (source.relpath, total, listed))
    return table, patterns, hangul, short


def read_name_table(version):
    """The table of names of an earlier version, read back from its
    generated book and from those of the versions before it."""
    path = LIBRARY / "data" / ("v" + version) / "derived-name.lisp"
    if not path.exists():
        die("%s is missing: generate the books of Unicode %s first"
            % (path, version))
    text = path.read_text()
    before = re.search(
        r'^\(include-book "\.\./\.\./data/v([0-9.]+)/derived-name"\)$',
        text, re.M)
    table = read_name_table(before.group(1))[0] if before else {}
    for line in text.split("\n"):
        entry = NAME_ENTRY_RE.match(line)
        if entry:
            table[int(entry.group(1)[2:], 16)] = entry.group(2)
    patterns = [(int(lo[2:], 16), int(hi[2:], 16), prefix)
                for lo, hi, prefix in NAME_PATTERN_RE.findall(text)]
    return table, patterns


def book_jamo(version, sources):
    source = sources["Jamo.txt"]
    book = Book(version, "jamo",
                "Jamo_Short_Name, from Jamo.txt.",
                [source], ["name-tables"], ["std/util/defconsts"])
    short = parse_jamo(source)
    book.comment(
        "The short names of the conjoining jamo, from which the names\n"
        "of the Hangul syllables are made (Unicode Standard,\n"
        "Section 3.12): a map from the code point of a jamo to its\n"
        "Jamo_Short_Name.  The short name of U+110B is the empty string.\n"
        "%d entries." % len(short))
    book.blank()
    book.tree_map("jamo-short-names",
                  ['(%s . "%s")' % (hexcp(cp), name)
                   for cp, name in sorted(short.items())],
                  True, "name-mapp")
    return book


def book_derived_name(version, sources):
    source = sources["extracted/DerivedName.txt"]
    table, patterns, hangul, short = name_tables(sources)
    before = previous_version(version)
    includes = ["name-tables"]
    if before is not None:
        includes.append("data/v%s/derived-name" % before)
    book = Book(version, "derived-name",
                "Name, from extracted/DerivedName.txt.",
                [source, sources["UnicodeData.txt"], sources["Jamo.txt"]],
                includes, ["std/util/defconsts"])
    book.comment(
        "The names of the characters (Unicode Standard, Section 4.8).\n"
        "The file gives a name to %d code points.  This book does not\n"
        "have the names of the %d Hangul syllables, which are made from\n"
        "the short names of their jamo; the file lists them, and the\n"
        "tool that generates this book checks that they are the ones\n"
        "that the rule gives.  The tool also checks the names against\n"
        "field 1 of UnicodeData.txt."
        % (len(table) + len(hangul)
           + sum(hi - lo + 1 for lo, hi, prefix in patterns),
           len(hangul)))
    book.blank()
    book.comment(
        "The patterns of the file: each code point of the range has the\n"
        "name made of the prefix and of the code point in hexadecimal.\n"
        "%d patterns, %d code points."
        % (len(patterns), sum(hi - lo + 1 for lo, hi, prefix in patterns)))
    book.blank()
    const = book.constant("name-patterns")
    book.lines.append("(defconst %s" % const)
    items = ['(name-pattern (range %s %s) "%s")' % (hexcp(lo), hexcp(hi),
                                                    prefix)
             for lo, hi, prefix in patterns]
    book.lines.append("  (list %s" % items[0])
    for item in items[1:]:
        book.lines.append("        %s" % item)
    book.lines[-1] += "))"
    book.blank()
    book.assert_holds("(name-pattern-listp %s)" % const)
    book.assert_equal("(len %s)" % const, len(patterns))
    book.assert_holds("(name-patterns-ordered-p %s)" % const)
    book.blank()
    if before is None:
        added = table
        book.comment(
            "The names that no rule gives: a map from the code point\n"
            "to the name.  %d entries." % len(table))
    else:
        old_table, old_patterns = read_name_table(before)
        for cp, name in sorted(old_table.items()):
            if table.get(cp) != name:
                die("U+%04X is %s in Unicode %s and %r in %s"
                    % (cp, name, before, table.get(cp), version))
        for lo, hi, prefix in old_patterns:
            if not any(lo2 <= lo and hi <= hi2 and prefix == prefix2
                       for lo2, hi2, prefix2 in patterns):
                die("the pattern %s of U+%04X..U+%04X of Unicode %s"
                    " is not in %s" % (prefix, lo, hi, before, version))
        added = {cp: name for cp, name in table.items()
                 if cp not in old_table}
        book.comment(
            "The names that no rule gives: a map from the code point\n"
            "to the name.  It is the map of Unicode %s with the %d names\n"
            "that this version adds; no name of that version is changed\n"
            "or removed.  %d entries."
            % (before, len(added), len(table)))
    book.blank()
    const = book.constant("names")
    entries = ['(%s . "%s")' % (hexcp(cp), name)
               for cp, name in sorted(added.items())]
    if before is None:
        book.lines.append("(defconsts %s" % const)
        book.lines.append("  (tmap::update-from-alist")
        if entries:
            book.lines.append("   '(%s" % entries[0])
            for entry in entries[1:]:
                book.lines.append("     %s" % entry)
            book.lines[-1] += ")"
        else:
            book.lines.append("   nil")
        book.lines.append("   (tmap::empty)))")
    elif not entries:
        book.same_as(const, "names", before)
    else:
        added_const = book.constant("names-added")
        book.lines.append("(defconsts %s" % added_const)
        book.lines.append("  '(%s" % entries[0])
        for entry in entries[1:]:
            book.lines.append("    %s" % entry)
        book.lines[-1] += "))"
        book.blank()
        book.map_from_changes(const, "names", before, added_const)
    book.blank()
    book.assert_holds("(name-mapp %s)" % const)
    book.assert_equal("(tmap::size %s)" % const, len(table))
    return book


# The types of the aliases of names (Unicode Standard, Section 4.8,
# Table 4-7).  These are also the names of the constructors of the ACL2
# type name-alias-type.
NAME_ALIAS_TYPES = ["correction", "control", "alternate", "figment",
                    "abbreviation"]


def parse_name_aliases(source):
    """Parse NameAliases.txt.

    Return the list of the (code point, alias, type) of its lines, in
    the order of the file.
    """
    aliases = []
    seen = set()
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].rstrip()
        if not line.strip():
            continue
        fields = line.split(";")
        if len(fields) != 3:
            die("%s: not 'code point;alias;type'" % where)
        cp, hi = parse_cp_range(fields[0], where)
        if hi != cp:
            die("%s: a range" % where)
        check_name(fields[1], where)
        if fields[2] not in NAME_ALIAS_TYPES:
            die("%s: unexpected type %r" % (where, fields[2]))
        if fields[1] in seen:
            die("%s: %r listed twice" % (where, fields[1]))
        seen.add(fields[1])
        aliases.append((cp, fields[1], fields[2]))
    return aliases


def book_name_aliases(version, sources):
    source = sources["NameAliases.txt"]
    book = Book(version, "name-aliases",
                "Name_Alias, from NameAliases.txt.",
                [source], ["name-tables"], ["std/util/defconsts"])
    aliases = parse_name_aliases(source)
    names, patterns = parse_derived_name(sources["extracted/DerivedName.txt"])
    all_names = set(names.values())
    by_cp = {}
    for cp, alias, kind in aliases:
        if alias in all_names:
            die("%s: %r is also a name" % (source.relpath, alias))
        by_cp.setdefault(cp, []).append((alias, kind))
    book.comment(
        "The aliases of the names of the characters (Unicode Standard,\n"
        "Section 4.8): a map from a code point to the list of its\n"
        "aliases, in the order of the file.  Each alias has a type:\n"
        "correction, control, alternate, figment or abbreviation.\n"
        "%d aliases of %d code points." % (len(aliases), len(by_cp)))
    book.blank()
    const = book.constant("name-aliases")
    out = book.lines.append
    texts = []
    for cp, entries in sorted(by_cp.items()):
        lines = ["    (cons %s" % hexcp(cp)]
        for i, (alias, kind) in enumerate(entries):
            head = "          (list " if i == 0 else "                "
            first = '%s(name-alias "%s"' % (head, alias)
            second = "(name-alias-type-%s))" % kind
            if len(first) + 1 + len(second) <= 77:
                lines.append("%s %s" % (first, second))
            else:
                lines.append(first)
                lines.append("%s%s" % (" " * 28, second))
        lines[-1] += "))"
        texts.append("\n".join(lines))
    before, same, changes = book.map_changes("name-aliases", texts)
    if same:
        book.comment("The entries are those of Unicode %s." % before)
        book.blank()
        book.same_as(const, "name-aliases", before)
    elif changes is not None:
        book.comment(
            "The entries of this version that are not entries of"
            " Unicode %s:\n%d of the %d entries; no entry of %s"
            " is removed." % (before, len(changes), len(texts), before))
        book.blank()
        changes_const = book.constant("name-aliases-changes")
        out("(defconsts %s" % changes_const)
        out("  (list")
        for at in changes:
            book.lines.extend(texts[at].split("\n"))
        book.lines[-1] += "))"
        book.blank()
        book.map_from_changes(const, "name-aliases", before, changes_const)
    else:
        out("(defconsts %s" % const)
        out("  (tmap::update-from-alist")
        out("   (list")
        for text in texts:
            book.lines.extend(text.split("\n"))
        book.lines[-1] += ")"
        out("   (tmap::empty)))")
    book.blank()
    book.assert_holds("(name-alias-mapp %s)" % const)
    book.assert_equal("(tmap::size %s)" % const, len(by_cp))
    return book


###############################################################################
# The data files of UTS #46, Unicode IDNA Compatibility Processing.

# The values of the Status field of IdnaMappingTable.txt, in the order of
# UTS #46, Section 5.
IDNA_STATUSES = ["valid", "ignored", "mapped", "deviation", "disallowed"]

IDNA_MAPPING_RE = re.compile(r"^([0-9A-F]{4,6}( [0-9A-F]{4,6})*)?$")


def idna_base_mapping(sources):
    """The base mapping of UTS #46, Section 6, Step 1, as a function from
    a code point to a list of code points: the label separators U+FF0E,
    U+3002 and U+FF61 map to U+002E, the code points with Bidi_Control to
    themselves, U+1E9E to U+00DF, and the other code points to their
    NFKC_Casefold mapping."""
    source = sources["DerivedNormalizationProps.txt"]
    nfkc_cf = mapping_property(source, parse_property_file(source), "NFKC_CF")
    source = sources["PropList.txt"]
    bidi_control = binary_property(source, parse_property_file(source),
                                   "Bidi_Control")

    def base(cp):
        if cp in (0xFF0E, 0x3002, 0xFF61):
            return [0x2E]
        if bidi_control[cp]:
            return [cp]
        if cp == 0x1E9E:
            return [0xDF]
        return nfkc_cf.get(cp, [cp])
    return base


def book_idna_mapping_table(version, sources):
    """The book of IdnaMappingTable.txt: the Status of every code point,
    as runs.  The Mapping of the code points whose Status is mapped or
    deviation is checked to be their base mapping (idna_base_mapping),
    which the library computes."""
    source = sources["idna/IdnaMappingTable.txt"]
    entries, missing = parse_property_file(source)
    if missing:
        die("%s: the file has @missing lines" % source.relpath)
    status = [None] * NUM_CP
    mapping = {}
    for lo, hi, fields in entries:
        where = "%s at U+%04X" % (source.relpath, lo)
        if not fields or fields[0] not in IDNA_STATUSES:
            die("%s: unknown status %r" % (where, fields[:1]))
        value = fields[0]
        rest = fields[1:]
        if value in ("mapped", "deviation"):
            if not rest or not IDNA_MAPPING_RE.match(rest[0]) \
               or (value == "mapped" and not rest[0]) or any(rest[1:]):
                die("%s: bad mapping of a code point that is %s"
                    % (where, value))
            cps = [int(word, 16) for word in rest[0].split()]
            if any(cp > MAX_CP for cp in cps):
                die("%s: the mapping is not a list of code points" % where)
        elif value == "valid":
            # The fourth field, the IDNA2008 Status, is not normative.
            if len(rest) > 2 or (rest and rest[0]) \
               or (len(rest) == 2 and rest[1] not in ("NV8", "XV8")):
                die("%s: bad fields after valid" % where)
        elif rest:
            die("%s: fields after %s" % (where, value))
        for cp in range(lo, hi + 1):
            if status[cp] is not None:
                die("%s: U+%04X listed twice" % (source.relpath, cp))
            status[cp] = value
            if value in ("mapped", "deviation"):
                mapping[cp] = cps
    if None in status:
        die("%s: U+%04X is not listed" % (source.relpath,
                                          status.index(None)))
    base = idna_base_mapping(sources)
    for cp, cps in sorted(mapping.items()):
        if cps != base(cp):
            die("%s: the Mapping of U+%04X is not its base mapping of UTS"
                " #46, Section 6, Step 1" % (source.relpath, cp))
    runs = to_runs(status)
    count = {value: status.count(value) for value in IDNA_STATUSES}
    book = Book(version, "idna-mapping-table",
                "The IDNA Mapping Table of UTS #46,"
                " idna/IdnaMappingTable.txt.",
                [source], ["idna-status-tables"],
                ["std/util/defconsts"], derived_from="UTS #46")
    book.comment(
        "The Status of every code point, as a list of runs: each run is a\n"
        "first code point, a last code point, and the Status that all the\n"
        "code points from the first to the last have: valid, ignored,\n"
        "mapped, deviation or disallowed.  A run is written as a triple,\n"
        "with the Status as the file writes it; the macro\n"
        "idna-status-run-table makes the list of runs from the triples.\n"
        "The runs are maximal and in order, and cover every code point; the\n"
        "file lists every code point.  The fourth field of the file, the\n"
        "IDNA2008 Status (NV8 or XV8), is not normative and is left out.\n"
        "The file also gives the Mapping of the %d code points whose Status\n"
        "is mapped or deviation, %d of them empty.  It is not written here:\n"
        "the Mapping of each of them is its base mapping of UTS #46,\n"
        "Section 6, Step 1, which the generator checks and the book\n"
        "../../idna-mapping-table computes from NFKC_Casefold.\n"
        "%d runs.  Code points per Status:"
        % (len(mapping), sum(1 for cps in mapping.values() if not cps),
           len(runs)))
    for value in IDNA_STATUSES:
        book.comment("  %-10s %7d" % (value, count[value]))
    book.blank()
    const = book.run_table("idna-status", "idna-status-run-table",
                           "idna-status-run-list-covers-p", runs,
                           lambda value: [value])
    book.comment("The number of code points that have each Status.")
    book.blank()
    for value in IDNA_STATUSES:
        book.assert_range_list_size(
            ["(idna-status-run-list-ranges",
             " (idna-status-%s)" % value,
             " %s)" % const],
            count[value])
    return book


# The status codes of IdnaTestV2.txt, as its header lists their forms.
IDNA_TEST_CODE_RE = re.compile(r"^[PVUABCX][0-9](_[0-9])?$")

IDNA_TEST_ESCAPE_RE = re.compile(
    r"\\u([0-9A-F]{4})|\\x\{([0-9A-F]{1,6})\}")


def idna_test_string(field, where):
    """The code points of a string field of IdnaTestV2.txt, which is not
    blank: "" is the empty string, and the escapes \\uXXXX and \\x{XXXX}
    are code points."""
    if field == '""':
        return ()
    cps = []
    at = 0
    while at < len(field):
        match = IDNA_TEST_ESCAPE_RE.match(field, at)
        if match:
            cps.append(int(match.group(1) or match.group(2), 16))
            at = match.end()
        elif field[at] in '\\"':
            die("%s: unknown escape or quote in %r" % (where, field))
        else:
            cps.append(ord(field[at]))
            at += 1
    if any(cp > MAX_CP for cp in cps):
        die("%s: a code point is out of range in %r" % (where, field))
    return tuple(cps)


def idna_test_status(field, where):
    """The status codes of a status field of IdnaTestV2.txt, which is not
    blank, as keywords: [] is no code."""
    if not (field.startswith("[") and field.endswith("]")):
        die("%s: bad status %r" % (where, field))
    codes = [code.strip() for code in field[1:-1].split(",")
             if code.strip()]
    if not all(IDNA_TEST_CODE_RE.match(code) for code in codes) \
       or len(set(codes)) != len(codes):
        die("%s: bad status %r" % (where, field))
    return tuple(":" + code.lower() for code in codes)


def parse_idna_test(source):
    """The lines of IdnaTestV2.txt, in order: for each line, its seven
    fields, a blank field being "-": the source and the three results as
    tuples of code points, and the three statuses as tuples of keywords.
    The source is never blank."""
    tests = []
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        if not line.strip() or line.startswith("#"):
            continue
        fields = [f.strip() for f in line.split("#", 1)[0].split(";")]
        if len(fields) != 7 or not fields[0]:
            die("%s: not seven fields with a source" % where)
        test = []
        for at, field in enumerate(fields):
            if not field:
                test.append("-")
            elif at in (2, 4, 6):
                test.append(idna_test_status(field, where))
            else:
                test.append(idna_test_string(field, where))
        tests.append(tuple(test))
    return tests


def idna_test_item(value):
    """A line of the test of UTS #46, read back from a generated book:
    the seven fields, with the blank fields that the book leaves out at
    the end."""
    def field(at, x):
        if x in ("-", "="):
            return x
        if at in (2, 4, 6):
            if not all(isinstance(code, str) and code.startswith(":")
                       for code in x):
                die("a status of the test of UTS #46 is not keywords")
            return tuple(x)
        cps = []
        for chunk in x:
            if isinstance(chunk, SexpString):
                cps.extend(ord(c) for c in chunk)
            elif isinstance(chunk, int):
                cps.append(chunk)
            else:
                die("a string of the test of UTS #46 is not chunks")
        return tuple(cps)
    fields = [field(at, x) for at, x in enumerate(value)]
    return tuple(fields + ["-"] * (7 - len(fields)))


def idna_test_string_words(cps):
    """The words of the text of a string: the printable ASCII characters
    other than the double quote and the backslash, in string literals of
    at most 40 characters, and the other code points in hex."""
    words = []
    run = ""
    for cp in cps:
        if 0x20 <= cp <= 0x7E and cp not in (0x22, 0x5C):
            run += chr(cp)
            if len(run) == 40:
                words.append('"%s"' % run)
                run = ""
        else:
            if run:
                words.append('"%s"' % run)
                run = ""
            words.append(hexcp(cp))
    if run:
        words.append('"%s"' % run)
    return words


def idna_test_line_texts(test, start, indent, close=""):
    """The lines of text of a line of the test, followed by CLOSE: the
    first starts with START, the others with INDENT spaces."""
    fields = list(test)
    while fields and fields[-1] == "-":
        fields.pop()
    words = []
    for at, field in enumerate(fields):
        if field in ("-", "="):
            words.append(field)
        elif at in (2, 4, 6):
            words.append("(%s)" % " ".join(field))
        else:
            chunk = idna_test_string_words(field)
            if not chunk:
                words.append("()")
            else:
                chunk[0] = "(" + chunk[0]
                chunk[-1] += ")"
                words.extend(chunk)
    words[0] = "(" + words[0]
    words[-1] += ")" + close
    texts = []
    current = start + words[0]
    for word in words[1:]:
        if len(current) + 1 + len(word) > 79:
            texts.append(current)
            current = " " * indent + word
        else:
            current += " " + word
    texts.append(current)
    return texts


def book_idna_test(version, sources):
    """The book of IdnaTestV2.txt: its lines, with its blank fields."""
    source = sources["idna/IdnaTestV2.txt"]
    tests = parse_idna_test(source)
    before = previous_version(version)
    old = (read_test_data_table(before, "idna-test", "idna-test",
                                idna_test_item)
           if before is not None else None)
    if old is None:
        way = "full"
    elif old == tests:
        way = "same"
    else:
        edits = list_edits(old, tests)
        if apply_list_edits(edits, old) != tests:
            die("the edits of the test of UTS #46 of Unicode %s do not give"
                " its lines" % version)
        way = edits if few_changes(edits_changes(edits), len(tests)) \
            else "full"
    includes = []
    if way != "same":
        includes.append("tests/test-data-edits")
    if way != "full":
        includes.append("data/v%s/idna-test" % before)
    book = Book(version, "idna-test",
                "The conformance test of UTS #46, idna/IdnaTestV2.txt.",
                [source], includes, [], derived_from="UTS #46")
    paragraphs = [
        "The lines of the file, in order, with their seven fields: the"
        " source, the result of toUnicode and its status, the result of"
        " toASCII without Transitional_Processing and its status, and the"
        " result of toASCII with Transitional_Processing and its status."
        "  A blank field is written -, as the file writes it, and means"
        " what the header of the file says; the blank fields at the end"
        " of a line are left out.  A string is a list of its code points"
        " in order, where a run of printable ASCII characters other than"
        " the double quote and the backslash is written as a string"
        " literal, and any other code point in hex: () is the empty"
        " string, which the file writes \"\".  A status is the list of"
        " its codes, as keywords: () is [].  %d lines.  The book"
        " ../../tests/idna-test runs the test." % len(tests)]
    if way == "full":
        paragraphs.append(
            "A field other than the source that is the same as that field"
            " of the line before, and is not blank, is written =; the"
            " function test-data-fill-repeats puts it back.")
    if way == "same":
        paragraphs.append("The lines are those of Unicode %s." % before)
    elif way != "full":
        dropped = sum(v for k, v in way if k == "drop")
        added = sum(len(v) for k, v in way if k == "add")
        counts = " and ".join(
            ["drop " + count_of(dropped, "line")] * (dropped > 0)
            + ["add " + count_of(added, "line")] * (added > 0))
        paragraphs.append(
            "The lines are those of Unicode %s, which are in the book"
            " ../v%s/idna-test, with edits that keep the next lines, that"
            " drop the next lines and that add lines, applied in order by"
            " the function test-data-apply-edits; the lines after the last"
            " edit are kept.  The edits %s." % (before, before, counts))
    for at, paragraph in enumerate(paragraphs):
        if at > 0:
            book.comment()
        book.comment(textwrap.fill(paragraph, width=75,
                                   break_long_words=False,
                                   break_on_hyphens=False))
    book.blank()
    const = "*idna-test-v%s*" % version
    if way == "same":
        book.same_as(const, "idna-test", before)
    elif way == "full":
        book.lines.append("(defconst %s" % const)
        book.lines.append("  (test-data-fill-repeats")
        marked = mark_repeats(tests, 1)
        if fill_repeats(marked) != tests:
            die("the repeats of the test of UTS #46 of Unicode %s do not"
                " give its lines" % version)
        for at, test in enumerate(marked):
            book.lines.extend(idna_test_line_texts(
                test, "   '(" if at == 0 else "     ", 6,
                ")" if at == len(tests) - 1 else ""))
        book.lines.append("   nil))")
    else:
        book.lines.extend(test_data_edits_lines(
            const, "*idna-test-v%s*" % before, way,
            lambda test, position, start, close:
            idna_test_line_texts(test, start, 13, close)))
    book.blank()
    book.assert_equal("(len %s)" % const, len(tests))
    return book


###############################################################################
# The data files of UTS #10, the Unicode Collation Algorithm.
#
# allkeys.txt is the Default Unicode Collation Element Table (DUCET); the
# book allkeys has its @implicitweights lines and its entries.  From one
# version to the next, the DUCET gives new weights to almost all of its
# collation elements, so that the new characters fit in; but the new
# weights of each level are the old ones moved up or down by amounts that
# change at a few weights only.  So the book of a later version writes
# those moves, as lists of shifts, and the entries that the moves do not
# give.
#
# CollationTest.zip has the conformance tests; its two SHORT files are
# written, compressed, in data/v<version>/collation-test.tar.xz, which the
# tests unpack when they are certified.

ALLKEYS_CE_RE = re.compile(
    r"\[([.*])([0-9A-F]{4})\.([0-9A-F]{4})\.([0-9A-F]{4})\]")
ALLKEYS_CP_RE = re.compile(r"^[0-9A-F]{4,6}$")


def parse_allkeys(source, version):
    """The @implicitweights lines of allkeys.txt, as triples (first, last,
    lead), and its entries in the order of the file, as pairs (key, ces):
    the tuple of the code points and the tuple of the collation elements,
    each a tuple (variable, primary, secondary, tertiary)."""
    seen_version = False
    implicit = []
    entries = []
    keys = set()
    for number, line in enumerate(source.lines, 1):
        text = re.split(r"[#%]", line, maxsplit=1)[0].strip()
        if not text:
            continue
        where = "%s, line %d" % (source.relpath, number)
        if text.startswith("@version"):
            match = re.fullmatch(r"@version\s+(\d+\.\d+\.\d+)", text)
            if not match or seen_version or entries or implicit:
                die("%s: unexpected @version line" % where)
            if match.group(1) != version:
                die("%s: the version is %s, not %s"
                    % (where, match.group(1), version))
            seen_version = True
            continue
        if text.startswith("@implicitweights"):
            match = re.fullmatch(r"@implicitweights\s+([0-9A-F]{4,6})\.\."
                                 r"([0-9A-F]{4,6})\s*;\s*([0-9A-F]{4})", text)
            if not match or not seen_version or entries:
                die("%s: unexpected @implicitweights line" % where)
            first, last, lead = (int(x, 16) for x in match.groups())
            if not first <= last <= MAX_CP:
                die("%s: not a range of code points" % where)
            implicit.append((first, last, lead))
            continue
        if not seen_version:
            die("%s: an entry before the @version line" % where)
        left, semicolon, right = text.partition(";")
        words = left.split()
        if (not semicolon or not words
                or not all(ALLKEYS_CP_RE.match(w) for w in words)):
            die("%s: not an entry: %r" % (where, line))
        key = tuple(int(w, 16) for w in words)
        if max(key) > MAX_CP:
            die("%s: not a code point" % where)
        if ALLKEYS_CE_RE.sub("", right).strip():
            die("%s: not a list of collation elements: %r" % (where, line))
        ces = tuple((v == "*", int(p, 16), int(s, 16), int(t, 16))
                    for v, p, s, t in ALLKEYS_CE_RE.findall(right))
        if not ces:
            die("%s: no collation element" % where)
        if key in keys:
            die("%s: the entry of %s is listed twice"
                % (where, " ".join(words)))
        keys.add(key)
        entries.append((key, ces))
    if not seen_version:
        die("%s: no @version line" % source.relpath)
    return implicit, entries


def allkeys_ce_text(ce):
    """A collation element as a row of a generated table writes it."""
    variable, primary, secondary, tertiary = ce
    if (secondary, tertiary) == (0x20, 2):
        return "(* %s)" % hexcp(primary) if variable else hexcp(primary)
    return "(%s%s %s %s)" % ("* " if variable else "", hexcp(primary),
                             hexcp(secondary), hexcp(tertiary))


def allkeys_row_lines(key, ces, indent):
    """The lines of the row of an entry, the first one without the
    indentation, which is INDENT spaces."""
    head = "(" + (hexcp(key[0]) if len(key) == 1
                  else "(" + " ".join(hexcp(c) for c in key) + ")")
    lines = [head]
    texts = [allkeys_ce_text(ce) for ce in ces]
    for at, text in enumerate(texts):
        text += ")" if at == len(texts) - 1 else ""
        if indent + len(lines[-1]) + 1 + len(text) + 2 > 79:
            lines.append(" " + text)
        else:
            lines[-1] += " " + text
    return [lines[0]] + [" " * indent + line for line in lines[1:]]


def allkeys_rows_form(lines, function, entries, indent=3):
    """Append to LINES the call of FUNCTION on the quoted rows of
    ENTRIES, indented by INDENT spaces."""
    lines.append(" " * (indent - 1) + "(" + function)
    if not entries:
        lines[-1] += " nil)"
        return
    for at, (key, ces) in enumerate(entries):
        row = allkeys_row_lines(key, ces, indent + 3)
        start = " " * indent + "'(" if at == 0 else " " * (indent + 2)
        row[0] = start + row[0]
        lines.extend(row)
    lines[-1] += "))"


def allkeys_row(value):
    """An entry from a row of a generated table, as parse_sexp gives it."""
    def ce(item):
        if isinstance(item, int):
            return (False, item, 0x20, 2)
        variable = item[0] == "*"
        weights = item[1:] if variable else item
        if len(weights) == 1:
            return (variable, weights[0], 0x20, 2)
        return (variable,) + tuple(weights)
    key = value[0]
    key = tuple(key) if isinstance(key, list) else (key,)
    return key, tuple(ce(item) for item in value[1:])


def lisp_integer(token):
    """An integer that parse_sexp read, possibly as a string."""
    if isinstance(token, int):
        return token
    if isinstance(token, str) and re.fullmatch(r"-?[0-9]+", token):
        return int(token)
    die("%r is not an integer in a generated book" % (token,))


def read_allkeys(version):
    """The entries of the DUCET of VERSION, as a dict, read back from the
    generated book allkeys of VERSION and from those of the versions
    before it."""
    text = generated_book_text(version, "allkeys")
    const = "*allkeys-v%s*" % version
    form = constant_form(text, const) if text is not None else None
    if form is None:
        die("%s is missing: generate the books of Unicode %s first"
            % (const, version))

    def wrong():
        die("%s of Unicode %s is not as this script writes it"
            % (const, version))

    def constant(name):
        form = constant_form(text, name)
        if form is None:
            wrong()
        return parse_sexp(form)[2]

    def rows(value):
        if value == "nil":
            return []
        if (not isinstance(value, list) or len(value) != 2
                or value[0] != "collation-element-mappings-from-rows"):
            wrong()
        if value[1] == "nil":
            return []
        if not isinstance(value[1], list) or value[1][0] != "quote":
            wrong()
        return [allkeys_row(row) for row in value[1][1]]

    def shifts(value):
        if value == "nil":
            return []
        if not isinstance(value, list) or value[0] != "list":
            wrong()
        return [(item[1], lisp_integer(item[2])) for item in value[1:]]

    value = parse_sexp(form)[2]
    if isinstance(value, str):
        match = re.fullmatch(r"\*allkeys-v([0-9.]+)\*", value)
        if not match:
            wrong()
        return read_allkeys(match.group(1))
    if value[0] == "collation-element-mappings-from-rows":
        return dict(rows(value))
    if value[0] != "collation-element-mappings-change" or len(value) != 7:
        wrong()
    removed = constant(value[1])
    removed = [] if removed == "nil" else [
        tuple(key) for key in removed[1]]
    match = re.fullmatch(r"\*allkeys-v([0-9.]+)\*", value[6])
    if not match:
        wrong()
    return allkeys_change(read_allkeys(match.group(1)), removed,
                          rows(constant(value[2])),
                          [shifts(constant(name)) for name in value[3:6]])


def renumber_weight(weight, shifts):
    """WEIGHT moved by the last shift of SHIFTS whose first weight is at
    most WEIGHT; 0 stays 0."""
    if weight == 0:
        return 0
    move = 0
    for first, shift in shifts:
        if first > weight:
            break
        move = shift
    return weight + move


def renumber_ces(ces, level_shifts):
    return tuple((v,) + tuple(renumber_weight(w, s)
                              for w, s in zip((p, q, r), level_shifts))
                 for v, p, q, r in ces)


def allkeys_change(old, removed, rows, level_shifts):
    """The entries that the changes give: those of OLD, but those whose
    keys are REMOVED or are keys of ROWS, with their weights moved by
    LEVEL_SHIFTS; and ROWS.  As the ACL2 function
    collation-element-mappings-change computes them."""
    new = {}
    replaced = set(removed) | set(key for key, ces in rows)
    for key, ces in old.items():
        if key not in replaced:
            new[key] = renumber_ces(ces, level_shifts)
    for key, ces in rows:
        new[key] = ces
    return new


def level_shifts_of(old, new):
    """For each level, the shifts that move the weights of OLD to those
    of NEW, as most entries that are in both move them."""
    level_shifts = []
    for level in (1, 2, 3):
        moves = {}
        for key, ces in old.items():
            if key not in new or len(new[key]) != len(ces):
                continue
            for a, b in zip(ces, new[key]):
                if a[0] == b[0] and a[level] != 0 and b[level] != 0:
                    moves.setdefault(a[level], {}).setdefault(b[level], 0)
                    moves[a[level]][b[level]] += 1
        shifts = []
        current = 0
        for weight in sorted(moves):
            counts = moves[weight]
            target = max(sorted(counts), key=lambda w: counts[w])
            if target - weight != current:
                current = target - weight
                shifts.append((weight, current))
        level_shifts.append(shifts)
    return level_shifts


def write_shifts(book, const, shifts):
    book.lines.append("(defconsts %s" % const)
    if not shifts:
        book.lines.append("  nil)")
        return
    items = ["(collation-weight-shift %s %d)" % (hexcp(w), s)
             for w, s in shifts]
    book.lines.append("  (list %s" % items[0])
    for item in items[1:]:
        book.lines.append("        %s" % item)
    book.lines[-1] += "))"


def book_allkeys(version, sources):
    """The book of allkeys.txt: the DUCET."""
    source = sources["uca/allkeys.txt"]
    implicit, entries = parse_allkeys(source, version)
    table = dict(entries)
    before = previous_version(version)
    old = read_allkeys(before) if before is not None else None
    includes = ["collation-element-tables"]
    if old is not None:
        includes.append("data/v%s/allkeys" % before)
    book = Book(version, "allkeys",
                "The Default Unicode Collation Element Table of UTS #10,"
                " uca/allkeys.txt.",
                [source], includes,
                ["std/util/defconsts"] if old is not None and old != table
                else [], derived_from="UTS #10")
    lengths = [len(key) for key, ces in entries]
    contractions = len(entries) - lengths.count(1)
    by_length = ", ".join("%d of %d code points" % (lengths.count(n), n)
                          for n in sorted(set(lengths)) if n > 1)
    book.comment(textwrap.fill(
        "The file has the line @version %s, %s and %s:"
        " %d of one code point and %d contractions (%s)."
        % (version, "%d lines @implicitweights" % len(implicit),
           entries_of(len(entries)), lengths.count(1), contractions,
           by_length), width=75))
    book.blank()
    book.rule()
    book.comment(textwrap.fill(
        "The lines @implicitweights, in the order of the file: each gives"
        " a range of code points and the lead weight of their implicit"
        " weights.", width=75))
    book.blank()
    const = "*allkeys-implicit-weights-v%s*" % version
    items = ["(implicit-weights-range %s %s %s)"
             % (hexcp(a), hexcp(b), hexcp(c)) for a, b, c in implicit]
    book.lines.append("(defconst %s" % const)
    book.lines.append("  (list %s" % items[0])
    for item in items[1:]:
        book.lines.append("        %s" % item)
    book.lines[-1] += "))"
    book.blank()
    book.rule()
    const = "*allkeys-v%s*" % version
    if old == table:
        book.comment("The entries are those of Unicode %s." % before)
        book.blank()
        book.same_as(const, "allkeys", before)
    elif old is None:
        book.comment(textwrap.fill(
            "The entries, in the order of the file.  Each is written as a"
            " row: its code point, or the list of the code points of a"
            " contraction, then its collation elements, of which #xP"
            " stands for [.P.0020.0002], (* #xP) for [*P.0020.0002],"
            " (#xP #xS #xT) for [.P.S.T] and (* #xP #xS #xT) for"
            " [*P.S.T].  The function collation-element-mappings-from-rows"
            " checks the rows, with its guard, and turns them into a list"
            " of collation element mappings when the book is included.",
            width=75))
        book.blank()
        book.lines.append("(defconst %s" % const)
        allkeys_rows_form(book.lines, "collation-element-mappings-from-rows",
                          entries)
        book.lines[-1] += ")"
    else:
        level_shifts = level_shifts_of(old, table)
        renumbered = allkeys_change(old, [], [], level_shifts)
        removed = sorted(key for key in old if key not in table)
        rows = [(key, ces) for key, ces in entries
                if renumbered.get(key) != ces]
        if allkeys_change(old, removed, rows, level_shifts) != table:
            die("the changes of the DUCET of Unicode %s do not give its"
                " entries" % version)
        added = sum(1 for key, ces in rows if key not in old)
        counts = [count_of(len(shifts), "shift")
                  for shifts in level_shifts]
        book.comment(textwrap.fill(
            "The entries are those of Unicode %s, which are in the book"
            " ../v%s/allkeys, with their weights moved, with %s added and"
            " %s changed, and with %s removed.  A weight other than 0"
            " moves by the last shift of its level whose first weight is"
            " at most the weight, if there is one: there are %s of the"
            " primary weights, %s of the secondary weights and %s of the"
            " tertiary weights.  The added and the changed entries are"
            " written as rows, in the order of the file: the code point,"
            " or the list of the code points of a contraction, then the"
            " collation elements, of which #xP stands for [.P.0020.0002],"
            " (* #xP) for [*P.0020.0002], (#xP #xS #xT) for [.P.S.T] and"
            " (* #xP #xS #xT) for [*P.S.T].  The function"
            " collation-element-mappings-change applies the changes when the"
            " book is included."
            % (before, before, entries_of(added),
               entries_of(len(rows) - added), entries_of(len(removed)),
               counts[0], counts[1], counts[2]), width=75))
        book.blank()
        for name, shifts in zip(("primary", "secondary", "tertiary"),
                                level_shifts):
            write_shifts(book, "*allkeys-%s-shifts-v%s*" % (name, version),
                         shifts)
            book.blank()
        book.lines.append("(defconsts *allkeys-removed-v%s*" % version)
        if removed:
            book.lines.append("  '(" + " ".join(
                "(" + " ".join(hexcp(c) for c in key) + ")"
                for key in removed) + "))")
        else:
            book.lines.append("  nil)")
        book.blank()
        book.lines.append("(defconsts *allkeys-changes-v%s*" % version)
        allkeys_rows_form(book.lines, "collation-element-mappings-from-rows",
                          rows)
        book.lines[-1] += ")"
        book.blank()
        book.lines.append("(defconst %s" % const)
        head = "  (collation-element-mappings-change "
        book.lines.append(head + "*allkeys-removed-v%s*" % version)
        for name in ("changes", "primary-shifts", "secondary-shifts",
                     "tertiary-shifts"):
            book.lines.append(" " * len(head)
                              + "*allkeys-%s-v%s*" % (name, version))
        book.lines.append(" " * len(head) + "*allkeys-v%s*))" % before)
    book.blank()
    book.assert_equal("(len %s)" % const, len(entries))
    return book


COLLATION_TEST_FILES = ("CollationTest_NON_IGNORABLE_SHORT.txt",
                        "CollationTest_SHIFTED_SHORT.txt")
COLLATION_TEST_LINE_RE = re.compile(r"^[0-9A-F]{4,6}( [0-9A-F]{4,6})*$")


class Archive:
    """A generated archive: files in a tar file compressed with xz, each
    with the time that the zip file it comes from gives it."""

    def __init__(self, name, members):
        self.name = name
        self.members = members

    def data(self):
        """The bytes of the archive.  They depend only on the members,
        and on the version of the xz library of Python."""
        out = io.BytesIO()
        with tarfile.open(fileobj=out, mode="w",
                          format=tarfile.USTAR_FORMAT) as tar:
            for name, data, date_time in self.members:
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mode = 0o644
                info.mtime = calendar.timegm(date_time + (0, 0, 0))
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                tar.addfile(info, io.BytesIO(data))
        return lzma.compress(out.getvalue(), format=lzma.FORMAT_XZ,
                             check=lzma.CHECK_CRC64,
                             preset=9 | lzma.PRESET_EXTREME)

    def same_as(self, path):
        """Whether the archive at PATH has the same members, with the same
        bytes and times, in the same order."""
        if not path.exists():
            return False
        try:
            data = lzma.decompress(path.read_bytes())
            with tarfile.open(fileobj=io.BytesIO(data), mode="r") as tar:
                members = [(m.name, tar.extractfile(m).read(), m.mtime)
                           for m in tar.getmembers()]
        except (lzma.LZMAError, tarfile.TarError, AttributeError):
            return False
        return members == [(name, data,
                            calendar.timegm(date_time + (0, 0, 0)))
                           for name, data, date_time in self.members]


def archive_collation_test(version, sources):
    """The archive of the two SHORT files of CollationTest.zip."""
    source = sources["uca/CollationTest.zip"]
    with zipfile.ZipFile(io.BytesIO(source.data)) as archive:
        names = archive.namelist()
        members = []
        for name in COLLATION_TEST_FILES:
            path = "CollationTest/" + name
            if path not in names:
                die("%s has no %s" % (source.relpath, path))
            data = archive.read(path)
            lines = data.decode("utf-8").split("\n")
            if lines[0] != "# " + name:
                die("%s: %s does not start with its name" % (
                    source.relpath, name))
            for header in ("# UCA Version: " + version,
                           "# UCD Version: " + version):
                if header not in lines[:12]:
                    die("%s: %s does not have the line %r"
                        % (source.relpath, name, header))
            for number, line in enumerate(lines, 1):
                if line and not line.startswith("#") and \
                        not COLLATION_TEST_LINE_RE.match(line):
                    die("%s: %s, line %d: not a list of code points"
                        % (source.relpath, name, number))
            members.append((name, data, archive.getinfo(path).date_time))
    return Archive("collation-test.tar.xz", members)


ARCHIVES = [archive_collation_test]


BOOKS = [book_derived_core_properties,
         book_prop_list,
         book_derived_combining_class,
         book_unicode_data,
         book_case_mappings,
         book_case_folding,
         book_derived_normalization_props,
         book_nfkc_casefold,
         book_derived_bidi_class,
         book_derived_general_category,
         book_scripts,
         book_script_extensions,
         book_blocks,
         book_emoji_data,
         book_identifier_status,
         book_identifier_type,
         book_confusables,
         book_bidi_brackets,
         book_bidi_mirroring,
         book_numeric,
         book_decomposition_type,
         book_named_sequences,
         book_jamo,
         book_derived_name,
         book_name_aliases,
         book_normalization_test,
         book_grapheme_break_property,
         book_grapheme_break_test,
         book_word_break_property,
         book_word_break_test,
         book_sentence_break_property,
         book_sentence_break_test,
         book_line_break_test,
         book_hangul_syllable_type,
         book_indic_syllabic_category,
         book_east_asian_width,
         book_line_break,
         book_joining_type,
         book_joining_group,
         book_vertical_orientation,
         book_property_aliases,
         book_emoji_sequences,
         book_variation_sequences,
         book_idna_mapping_table,
         book_idna_test,
         book_allkeys]


###############################################################################
# The conformance tests of the Unicode Bidirectional Algorithm.
#
# BidiTest.txt and BidiCharacterTest.txt have the same test cases in all
# the versions that this script has been run for; only their comments
# differ.  So their books are written once, in data/bidi/, and not once
# per version.  The script writes them from the files of the version it
# is run for: if a version changes a test case, --check fails for the
# other versions, and the two books have to be made per version.

# One character for each value of Bidi_Class, in the test books.
BIDI_CLASS_LETTERS = {
    "L": "L", "R": "R", "AL": "A", "EN": "E", "ES": "s", "ET": "t",
    "AN": "N", "CS": "c", "NSM": "M", "BN": "b", "B": "B", "S": "S",
    "WS": "W", "ON": "O", "LRE": "e", "LRO": "o", "RLE": "f", "RLO": "p",
    "PDF": "d", "LRI": "i", "RLI": "j", "FSI": "k", "PDI": "q"}

# The characters that stand for the code points of BidiCharacterTest.txt
# in its test book, in the order of the code points.
BIDI_TEST_ALPHABET = ("0123456789"
                      "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
                      "abcdefghijklmnopqrstuvwxyz"
                      "!#$%&()*+,-./:;<=>?@[]^_{}~")


def shared_book(name, title, relpath, manifest, includes,
                same=("; The file has the same test cases in each of them;",
                      "; its comments differ.")):
    """A book for a file that is the same in every version, or that has
    a part that is; SAME has the comment lines that say so."""
    versions = sorted(v for v in manifest if relpath in manifest[v])
    book = Book(", ".join(versions), name, title, [], includes,
                ["std/util/defconsts"])
    index = book.lines.index("; Unicode version: " + ", ".join(versions))
    lines = ["; Unicode versions: " + ", ".join(versions) + "."]
    lines.extend(same)
    for v in versions:
        lines.append("; Source: " + manifest[v][relpath]["url"])
        lines.append("; SHA-256: " + manifest[v][relpath]["sha256"])
    book.lines[index:index + 1] = lines
    return book


def wrap_strings(text, indent, width=68):
    """TEXT as Lisp strings of at most WIDTH characters, one per line."""
    pieces = [text[i:i + width] for i in range(0, len(text), width)]
    return ("\n" + " " * indent).join('"%s"' % p for p in pieces)


def lisp_list(items, indent=4):
    """A quoted list of ITEMS, on several lines if it is long; the
    lines after the first are indented by INDENT and two more."""
    rows = ["'("]
    for item in items:
        if len(rows[-1]) + len(item) + indent + 2 > 78:
            rows[-1] = rows[-1].rstrip()
            rows.append(" " * (indent + 2))
        rows[-1] += item + " "
    return "\n".join(rows).rstrip() + ")"


def emit_group(lines, head, inputs):
    """Emit one group of test cases: HEAD, then the inputs as strings."""
    lines.append("   (%s" % head)
    text = "'(" + wrap_strings("".join(inputs), 6) + "))"
    for piece in text.split("\n"):
        lines.append("    " + piece.lstrip(" ") if piece.startswith("'")
                     else piece)


def book_bidi_test(version, sources, manifest):
    source = sources["BidiTest.txt"]
    book = shared_book("bidi-test",
                       "The conformance test of the Unicode Bidirectional"
                       " Algorithm on\n; bidirectional classes,"
                       " BidiTest.txt.",
                       "BidiTest.txt", manifest, ["tests/bidi-test-types"])
    groups = {}
    levels = order = None
    count = runs = 0
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("@Levels:"):
            levels = tuple(line[len("@Levels:"):].split())
            continue
        if line.startswith("@Reorder:"):
            order = tuple(line[len("@Reorder:"):].split())
            continue
        if line.startswith("@"):
            die("%s: unknown line" % where)
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 2 or levels is None or order is None:
            die("%s: not 'classes; bitset'" % where)
        classes = fields[0].split()
        bitset = int(fields[1])
        if not classes or len(classes) != len(levels) \
           or not 1 <= bitset <= 7:
            die("%s: bad test case" % where)
        for c in classes:
            if c not in BIDI_CLASS_LETTERS:
                die("%s: unknown class %s" % (where, c))
        for x in levels:
            if x != "x" and not x.isdigit():
                die("%s: bad level" % where)
        if sorted(int(x) for x in order) != \
           [i for i, x in enumerate(levels) if x != "x"]:
            die("%s: the order is not that of the characters with levels"
                % where)
        groups.setdefault((levels, order, bitset), []).append(
            "".join(BIDI_CLASS_LETTERS[c] for c in classes))
        count += 1
        runs += bin(bitset).count("1")
    book.comment(
        "Each line of the file is a list of bidirectional classes and a\n"
        "set of paragraph directions, under two lines that give the\n"
        "expected levels and the expected order of display.  Here the\n"
        "lines with the same expected levels, the same expected order and\n"
        "the same set of directions are put together in a group:\n"
        "\n"
        "  (bidi-test-group LEVELS ORDER DIRECTIONS INPUTS)\n"
        "\n"
        "LEVELS has a level, or nil for a character that rule X9 removes,\n"
        "for each character.  ORDER is the list of the positions of the\n"
        "characters from left to right.  DIRECTIONS is the number of the\n"
        "file: 1 for the direction found by rules P2 and P3, plus 2 for\n"
        "left to right, plus 4 for right to left.  INPUTS is a list of\n"
        "strings which, put end to end, are the inputs of the group, one\n"
        "after the other; each input has as many characters as LEVELS\n"
        "has elements, one for each class:")
    for name, letter in BIDI_CLASS_LETTERS.items():
        book.comment("  %s  %s" % (letter, name))
    book.comment(
        "The book ../../tests/bidi-test runs the tests.\n"
        "%d lines of the file, in %d groups; %d tests, counting each\n"
        "direction of each line."
        % (count, len(groups), runs))
    book.blank()
    lines = book.lines
    lines.append("(defconsts *bidi-test*")
    lines.append("  (list")
    for (levels, order, bitset), inputs in groups.items():
        emit_group(lines,
                   "bidi-test-group\n    %s\n    %s\n    %d"
                   % (lisp_list("nil" if x == "x" else x for x in levels),
                      lisp_list(order), bitset),
                   inputs)
    lines[-1] += "))"
    lines.append("")
    book.assert_equal("(len *bidi-test*)", len(groups))
    return book


def book_bidi_character_test(version, sources, manifest):
    source = sources["BidiCharacterTest.txt"]
    book = shared_book("bidi-character-test",
                       "The conformance test of the Unicode Bidirectional"
                       " Algorithm on\n; characters,"
                       " BidiCharacterTest.txt.",
                       "BidiCharacterTest.txt", manifest,
                       ["tests/bidi-test-types"])
    cases = []
    used = set()
    for number, line in enumerate(source.lines, start=1):
        where = "%s:%d" % (source.relpath, number)
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = [f.strip() for f in line.split(";")]
        if len(fields) != 5:
            die("%s: not five fields" % where)
        cps = [parse_cp_range(f, where)[0] for f in fields[0].split()]
        direction = int(fields[1])
        level = int(fields[2])
        levels = tuple(fields[3].split())
        order = tuple(fields[4].split())
        if not cps or len(cps) != len(levels) \
           or direction not in (0, 1, 2) or level not in (0, 1):
            die("%s: bad test case" % where)
        for x in levels:
            if x != "x" and not x.isdigit():
                die("%s: bad level" % where)
        if sorted(int(x) for x in order) != \
           [i for i, x in enumerate(levels) if x != "x"]:
            die("%s: the order is not that of the characters with levels"
                % where)
        used.update(cps)
        cases.append((cps, direction, level, levels, order))
    alphabet = sorted(used)
    if len(alphabet) > len(BIDI_TEST_ALPHABET):
        die("%s: %d different code points, more than this script has"
            " characters for" % (source.relpath, len(alphabet)))
    letter = {cp: BIDI_TEST_ALPHABET[i] for i, cp in enumerate(alphabet)}
    groups = {}
    for cps, direction, level, levels, order in cases:
        groups.setdefault((direction, level, levels, order), []).append(
            "".join(letter[cp] for cp in cps))
    book.comment(
        "Each line of the file is a list of code points, a paragraph\n"
        "direction, and the expected paragraph embedding level, levels\n"
        "and order of display.  Here the lines with the same direction\n"
        "and the same expected results are put together in a group:\n"
        "\n"
        "  (bidi-character-test-group DIRECTION PARAGRAPH-LEVEL LEVELS\n"
        "                             ORDER INPUTS)\n"
        "\n"
        "DIRECTION is the number of the file: 0 for left to right, 1 for\n"
        "right to left, 2 for the direction found by rules P2 and P3.\n"
        "LEVELS has a level, or nil for a character that rule X9 removes,\n"
        "for each character.  ORDER is the list of the positions of the\n"
        "characters from left to right.  INPUTS is a list of strings\n"
        "which, put end to end, are the inputs of the group, one after\n"
        "the other; each input has as many characters as LEVELS has\n"
        "elements.  A character of an input stands for a code point: the\n"
        "first constant below has the characters, and the second has\n"
        "their code points, in the same order.\n"
        "The book ../../tests/bidi-character-test runs the tests.\n"
        "%d lines of the file, in %d groups, with %d different code\n"
        "points."
        % (len(cases), len(groups), len(alphabet)))
    book.blank()
    lines = book.lines
    lines.append("(defconst *bidi-character-test-characters*")
    lines.append("  (concatenate")
    lines.append("   'string")
    lines.append("   " + wrap_strings(BIDI_TEST_ALPHABET[:len(alphabet)],
                                     3, 62)
                 + "))")
    lines.append("")
    lines.append("(defconst *bidi-character-test-code-points*")
    row = "  '("
    for i, cp in enumerate(alphabet):
        item = hexcp(cp)
        if len(row) + len(item) + 1 > 76:
            lines.append(row.rstrip())
            row = "    "
        row += item + " "
    lines.append(row.rstrip() + "))")
    lines.append("")
    lines.append("(defconsts *bidi-character-test*")
    lines.append("  (list")
    for (direction, level, levels, order), inputs in groups.items():
        emit_group(lines,
                   "bidi-character-test-group %d %d\n    %s\n    %s"
                   % (direction, level,
                      lisp_list("nil" if x == "x" else x for x in levels),
                      lisp_list(order)),
                   inputs)
    lines[-1] += "))"
    lines.append("")
    book.assert_equal("(len *bidi-character-test*)", len(groups))
    return book


def book_hangul_syllable_names(version, sources, manifest):
    table, patterns, hangul, short = name_tables(sources)
    book = shared_book(
        "hangul-syllable-names",
        "The names of the Hangul syllables, from extracted/DerivedName.txt.",
        "extracted/DerivedName.txt", manifest, [],
        ("; The file has the same names for the Hangul syllables",
         "; in each of them."))
    book.comment(
        "The names that the file gives to the %d Hangul syllables,\n"
        "U+AC00 to U+D7A3, in the order of the code points.  The library\n"
        "makes these names by rule, from the short names of the jamo\n"
        "(Unicode Standard, Section 3.12); this list is for the test\n"
        "that the rule gives the names of the file." % len(hangul))
    book.blank()
    book.lines.append("(defconst *hangul-syllable-names*")
    for row in lisp_list(['"%s"' % name for name in hangul],
                         indent=2).split("\n"):
        book.lines.append("  " + row.lstrip(" ") if row.startswith("'")
                          else row)
    book.lines[-1] += ")"
    book.blank()
    book.assert_holds("(string-listp *hangul-syllable-names*)")
    book.assert_equal("(len *hangul-syllable-names*)", len(hangul))
    return book


# The shared books, each with its directory under data/.
SHARED_BOOKS = [("bidi", book_bidi_test),
                ("bidi", book_bidi_character_test),
                ("names", book_hangul_syllable_names)]


CERT_ACL2 = """\
; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is GENERATED by ../../tools/generate-ucd-books.py.

(include-book "../../portcullis")

; cert-flags: ? t
"""


###############################################################################
# Main.

def fetch(version, ucd_dir, base_url):
    for relpath in UCD_FILES:
        path = ucd_dir / relpath
        if path.exists():
            continue
        if base_url is None or relpath.startswith(("security/", "uts51/",
                                                    "idna/", "uca/")):
            url = canonical_url(version, relpath)
        else:
            url = base_url.rstrip("/") + "/" + relpath
        print("fetching " + url)
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as response:
            path.write_bytes(response.read())


def main():
    parser = argparse.ArgumentParser(
        description="Generate the data books of [books]/kestrel/unicode"
                    " from one version of the Unicode Character Database.",
        epilog="See the comment at the top of this script.")
    parser.add_argument("version", help="a Unicode version, e.g. 16.0.0")
    parser.add_argument("ucd_dir", type=Path,
                        help="directory with the UCD files of that version")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--base-url")
    parser.add_argument("--pin", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    version = args.version
    if not re.match(r"^[1-9]\d*\.\d+\.\d+$", version):
        die("the version must be written in full, like 16.0.0")
    if args.fetch:
        fetch(version, args.ucd_dir, args.base_url)
    elif args.base_url:
        die("--base-url is only for --fetch")

    sources = {}
    for relpath in UCD_FILES:
        if not (args.ucd_dir / relpath).is_file():
            die("missing %s (use --fetch to download it)"
                % (args.ucd_dir / relpath))
        sources[relpath] = Source(version, args.ucd_dir, relpath)

    # The pinned SHA-256 values.
    manifest = json.loads(MANIFEST.read_text()) if MANIFEST.exists() else {}
    read = {relpath: {"url": s.url, "sha256": s.sha256}
            for relpath, s in sorted(sources.items())}
    if args.pin:
        if args.check:
            die("--pin and --check do not go together")
        # The file is written at the end, when the books have been
        # written: a run that stops with an error leaves it as it was.
        manifest[version] = read
    elif version not in manifest:
        die("Unicode %s is not in %s; use --pin to add it"
            % (version, MANIFEST.name))
    elif manifest[version] != read:
        for relpath in UCD_FILES:
            if manifest[version].get(relpath) != read[relpath]:
                print("  %s: SHA-256 %s, but %s has %s"
                      % (relpath, read[relpath]["sha256"], MANIFEST.name,
                         manifest[version].get(relpath, {}).get("sha256")))
        die("the UCD files differ from the ones recorded in %s"
            % MANIFEST.name)

    out_dir = LIBRARY / "data" / ("v" + version)
    outputs = {out_dir / "cert.acl2": CERT_ACL2}
    for make in BOOKS:
        book = make(version, sources)
        outputs[out_dir / (book.name + ".lisp")] = book.text()
    for directory, make in SHARED_BOOKS:
        shared_dir = LIBRARY / "data" / directory
        outputs[shared_dir / "cert.acl2"] = CERT_ACL2
        book = make(version, sources, manifest)
        outputs[shared_dir / (book.name + ".lisp")] = book.text()
    for make in ARCHIVES:
        archive = make(version, sources)
        outputs[out_dir / archive.name] = archive

    different = 0
    for path, text in outputs.items():
        if isinstance(text, Archive):
            if text.same_as(path):
                continue
        else:
            old = path.read_text() if path.exists() else None
            if old == text:
                continue
        different += 1
        if args.check:
            print("differs: %s" % path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(text, Archive):
                path.write_bytes(text.data())
            else:
                path.write_text(text)
            print("wrote %s" % path)
    if args.pin:
        MANIFEST.write_text(json.dumps(manifest, indent=2, sort_keys=True)
                            + "\n")
        print("recorded the SHA-256 of %d files of Unicode %s in %s"
              % (len(read), version, MANIFEST.name))
    if args.check:
        if different:
            sys.exit(1)
        print("the %d generated files of Unicode %s are up to date"
              % (len(outputs), version))
    elif not different:
        print("the %d generated files of Unicode %s were already up to date"
              % (len(outputs), version))


if __name__ == "__main__":
    main()
