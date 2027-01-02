# Unicode Library

An ACL2 model of the parts of the Unicode Standard that programming
languages rely on, in three places: their lexical rules, their operations
on characters and strings (the conversion of a string to upper case is
one), and the libraries for Unicode that they give to programs.  It is a
specification against which an implementation of those can be verified.
It has: code points, the identifier and white space
properties, normalization, scripts, the bidirectional classes and controls,
the bidirectional algorithm, the properties that say which characters are
safe in identifiers, the detection of strings that look alike or that
mix scripts, the restriction levels of identifiers and two optional
checks for unlikely sequences of combining marks (UTS #39), the
characters that the Rust crate `unicode-security` calls
potential mixed-script confusables, the names of the characters with
their aliases, the
encoding forms UTF-16 and UTF-32 and the decoding of UTF-8, the grapheme
clusters, the word boundaries, the sentence boundaries, the line break
opportunities of UAX #14, the properties of letters and of case,
the case mappings and conversions, with those that the Unicode Character
Database tailors for Lithuanian, Turkish and Azerbaijani, the detection
of the case of a string, case folding with caseless matching,
`NFKC_Casefold` with the identifier caseless match, `East_Asian_Width`,
the widths of characters and of strings on a display as the Rust crate
`unicode-width` computes them, `Joining_Type` with the contexts in which an
identifier may have the joining controls (UTS #39) and the rules CONTEXTJ
of domain names (RFC 5892), `Numeric_Type` and `Numeric_Value`,
`Decomposition_Type`, `Bidi_Mirrored`, `Soft_Dotted`, `Ideographic`,
the other binary properties of `PropList.txt` (the hexadecimal digits,
the dashes and the quotation marks are three), `Math` and
`Grapheme_Base`, `Joining_Group`, `Line_Break`, `Vertical_Orientation`,
`Grapheme_Link`, six properties that the ICU library defines and Unicode
does not (the case sensitive code points, the segment starters and the
code points that are inert under each normalization form), the
named sequences, Unicode IDNA Compatibility Processing (UTS #46) with
Punycode, the Unicode Collation Algorithm (UTS #10) with its Default
Unicode Collation Element Table, and proofs
of what the stability policies of Unicode promise of all these; and, of
the regular expressions of UTS #18, the classes of characters, the
matching without regard to case and the lines of a text, with an
abstract syntax of regular expressions over code points and their
matching.  It is a
shared library: nothing in it is specific to one language.

The documentation is in XDOC (topic `unicode::unicode`); this file covers
what a maintainer needs: where things are, where the data comes from, how to
regenerate it, how to add a Unicode version, and how the library was
validated.

## Abbreviations

- NFD, NFC, NFKD, NFKC: Normalization Forms D, C, KD and KC (UAX #15,
  Table 1).  D is for the two decomposed forms and C for the two composed
  forms; K stands for compatibility, because C already stands for
  composition.
- `NFKC_CF` and `NFKC_SCF` are the short names of `NFKC_Casefold` and
  `NFKC_Simple_Casefold`, the case foldings with NFKC of
  `DerivedNormalizationProps.txt`, and `CWKCF` is that of
  `Changes_When_NFKC_Casefolded`.  toNFKC_Casefold is the operation on
  strings with `NFKC_Casefold` (the Unicode Standard, Section 3.13.3,
  R5).
- `XID_Start`, `XID_Continue`: `ID` is short for identifier.  UAX #31
  derives these two properties from `ID_Start` and `ID_Continue` with the
  modifications of its Section 5.1, which are there so that normalizing an
  identifier gives an identifier.  The letter X marks the properties that
  have those modifications; the Unicode documents do not say what it stands
  for.  An XID identifier is a code point with `XID_Start` followed by code
  points with `XID_Continue`.
- The values of `General_Category` have long names and two-letter
  abbreviations (UAX #44, Table 12): `Lu` is `Uppercase_Letter`, `Mn` is
  `Nonspacing_Mark`, `Cn` is `Unassigned`, and so on.  The constructors of
  the type `general-category` use the long names; the documentation of the
  type lists all thirty with their abbreviations, and
  `general-category-abbreviation` returns the abbreviation.
- `ID_Start`, `ID_Continue`: the properties of the code points that can
  start, and continue, an identifier in the default syntax of UAX #31.
  `Other_ID_Start` and `Other_ID_Continue` are the short lists of code
  points that have them although their `General_Category` would not give
  them.  `ID_Compat_Math_Start` and `ID_Compat_Math_Continue` (`Compat` is
  short for compatibility) are the characters that the mathematical
  notation profile of UAX #31 adds.
- A script has a long name and a four-letter code, which is its code in
  ISO 15924: `Latn` is `Latin`, `Zyyy` is `Common`, `Zinh` is `Inherited`,
  `Zzzz` is `Unknown`.  The constructors of the type `script` use the long
  names; `script-code` returns the code.
- The values of `Bidi_Class` have long names and abbreviations of one to
  three letters (UAX #9, Table 4): `L` is `Left_To_Right`, `R` is
  `Right_To_Left`, `AL` is `Arabic_Letter`, `NSM` is `Nonspacing_Mark`, and
  so on.  The documentation of the type `bidi-class` lists all
  twenty-three.
- A prototype is the sequence of characters that stands for what a
  character looks like, in the data of UTS #39; a skeleton is what a
  string becomes when its characters are replaced by their prototypes.
  Two strings are confusable when they have the same skeleton.  The
  specification writes `internalSkeleton` for the skeleton that does not
  look at the order of display, and `bidiSkeleton` for the one that does.
- UTF is short for Unicode Transformation Format: UTF-8, UTF-16 and
  UTF-32 are the three encoding forms of the Unicode Standard, which
  write a scalar value as one or more code units of 8, 16 or 32 bits.
  In the names of the encoding schemes UTF-16BE, UTF-16LE, UTF-32BE and
  UTF-32LE, BE is short for big-endian (the most significant byte of a
  code unit first) and LE for little-endian (the least significant byte
  first).  BOM is short for byte order mark, the character U+FEFF at the
  start of the bytes of the UTF-16 or UTF-32 encoding scheme, which says
  which byte order they are in.
- `Hanb`, `Hntl`, `Jpan` and `Kore` are the codes, in ISO 15924, of four
  writing systems that use several scripts: Han with Bopomofo,
  traditional Han with Latin, Japanese and Korean.  They are not values
  of the `Script` property; UTS #39 adds them to the sets of scripts that
  it compares.
- SOSS: set of script sets, the set of the augmented script sets of the
  characters of a string, from which the logical process of UTS #39,
  Section 5.2, computes the restriction level of the string.
- An embedding level, or level, is the number that the Unicode
  Bidirectional Algorithm gives to each character: text at an even level
  is displayed from left to right, text at an odd level from right to
  left.  The rules of the algorithm have short names in UAX #9: `P1` to
  `P3` (paragraphs), `X1` to `X10` (explicit formatting characters), `W1`
  to `W7` (weak types, that is, numbers), `N0` to `N2` (neutral types,
  that is, brackets, spaces and punctuation), `I1` and `I2` (implicit
  levels), `L1` to `L4` (lines and reordering).  `sos` and `eos` are the
  directions assumed before the start and after the end of a sequence of
  characters.  An isolate is a stretch of text that the characters
  `LRI`, `RLI` or `FSI` open and `PDI` closes, and that the text around
  it treats as one neutral character.
- UAX: Unicode Standard Annex.  UAX #9 is the Unicode Bidirectional
  Algorithm, UAX #15 is Unicode Normalization Forms, UAX #24 is Unicode
  Script Property, UAX #29 is Unicode Text Segmentation, UAX #31 is
  Unicode Identifiers and Syntax, UAX #44 is the Unicode Character
  Database.  UTS: Unicode Technical Standard.
  UTS #10 is the Unicode Collation Algorithm,
  UTS #18 is Unicode Regular Expressions,
  UTS #39 is Unicode Security Mechanisms, UTS #46 is Unicode IDNA
  Compatibility Processing, UTS #51 is Unicode Emoji, and UTS #55 is
  Unicode Source Code Handling.
- POSIX: the Portable Operating System Interface, a standard for
  operating systems (IEEE Std 1003.1).  Its regular expressions have
  classes of characters with names such as `alpha`, `digit` and
  `space`, and its locales say which characters each class has.  The
  compatibility properties of UTS #18, Annex C, are those classes for
  Unicode, in two variants: the Standard one, and the POSIX Compatible
  one, which keeps to what POSIX requires of the classes.  The names
  are short forms: `alnum` is alphanumeric, `punct` punctuation,
  `cntrl` control, `xdigit` hexadecimal digit, `graph` graphic.
  A simple loose match (UTS #18, RL1.5) is a match without regard to
  case by the simple case folding, which maps a code point to one code
  point.  A newline sequence (UTS #18, Section 1.6) is what ends a line:
  one of seven code points, or a carriage return followed by a line
  feed.
- A chunk of an identifier is one of the words that its letter case and
  its punctuation make visible: `dromedaryCamel` has the chunks
  `dromedary` and `Camel`, and `snake_case` has `snake`, `_` and `case`
  (UTS #55, Section 5.1.2.1).
- An atom of source code is a piece of a line whose place among the
  other pieces is fixed by the syntax of the computer language: an
  identifier, a number, an operator, a run of white space, a delimiter of
  a comment or of a string literal, or the text between such delimiters
  on one line (UTS #55, Section 4.1.1).  The basic ordering is the
  display in which the atoms of every line go the same way, left to
  right or right to left, and the Unicode Bidirectional Algorithm orders
  the characters inside each atom (UTS #55, Section 4.1.2).
- Literal text with interspersed syntax is what a regular expression,
  a text with markup, or a string literal with escape sequences or
  placeholders is: text to be read as text, with syntactic elements
  among it, such as `\s+` in a regular expression or a tag of HTML.
  Its ordering displays each syntactic element at its place in the
  text, isolated from it (UTS #55, Section 4.1.4).
- A Hangul syllable is a character of the Korean alphabet, Hangul, that
  stands for a whole syllable.  It is made of two or three letters, which
  are called jamo: a leading consonant, a vowel and, in some syllables, a
  trailing consonant.  The Unicode Standard writes L, V and T for the
  three.  `Jamo_Short_Name` is the property that gives each of those
  letters a short name in Latin letters, such as `G` or `WI`.
- NR1 to NR4 are the numbers of the four rules of the Unicode Standard,
  Section 4.8, that say what the name of a code point is.  UAX44-LM2 is
  the number of the rule of UAX #44, Section 5.9.2, for the loose matching
  of names: the rule that says which differences between two strings do
  not count when the strings are compared as names.  UAX44-LM3 is the
  rule of Section 5.9.3 for the loose matching of symbolic values, such
  as the aliases of the properties and of their values.
- A grapheme cluster is what a reader takes as one character, such as a
  letter with its accents or a flag made of two regional indicators.
  UAX #29 defines two kinds, the extended grapheme clusters, which it
  recommends, and the legacy ones; this library has both.
  Its rules for the boundaries between clusters are numbered GB1 to
  GB999.  `InCB` is short for the property `Indic_Conjunct_Break`, and
  `InSC` for `Indic_Syllabic_Category`.
- UAX #29 calls words the pieces into which the word boundaries cut a
  text, also the pieces that are only spaces or punctuation.  Its rules
  for the word boundaries are numbered WB1 to WB999.
- UAX #29 calls sentences the pieces into which the sentence boundaries
  cut a text.  Its rules for the sentence boundaries are numbered SB1 to
  SB998.  In them, `ParaSep` stands for the values `Sep`, `CR` and `LF`
  of `Sentence_Break`, the paragraph separators, and `SATerm` for `STerm`
  and `ATerm`, the sentence terminators: `ATerm` is the value of the full
  stop and of three characters like it, which can also be inside an
  abbreviation or a number, and `STerm` that of the other terminators.
  `OLetter` is the value of the letters that are neither `Lower` nor
  `Upper`, `SContinue` that of punctuation that does not end a sentence,
  such as a comma, `Sp` that of the spaces, and `Close` that of the
  opening and closing punctuation and of the quotation marks.  A
  sentence ender is this library's own name for a code point whose
  `Sentence_Break` is one of the values of `ParaSep` and `SATerm`.
- The Hangul script writes a syllable as a block of jamo: a leading
  consonant, a vowel and possibly a trailing consonant, whose values of
  `Hangul_Syllable_Type` are `L`, `V` and `T`.  A precomposed Hangul
  syllable is one character for a block, `LV` without a trailing
  consonant and `LVT` with one.  The choseong and jungseong fillers stand
  for a missing leading consonant and a missing vowel.
- An emoji sequence is an emoji made of several code points (UTS #51,
  Section 1.4.5), such as a flag, a keycap, an emoji with a skin tone or a
  family.  UTS #51 numbers its definitions ED-1 to ED-28.  RGI stands for
  "recommended for general interchange": the emoji that UTS #51 lists as
  meant to be shown as one emoji.  ZWJ is U+200D ZERO WIDTH JOINER, which
  joins the parts of an emoji ZWJ sequence.
- A variation selector asks for a particular form of the character
  before it, and the two make a variation sequence (the Unicode Standard,
  Section 3.6.2, D57a to D57h, in 18.0.0, and Section 23.4 in 16.0.0 and
  17.0.0).  The standardized variation sequences are those that
  `StandardizedVariants.txt` lists, and the emoji variation sequences
  those of `emoji/emoji-variation-sequences.txt`.
- IDNA: Internationalized Domain Names for Applications, which let the
  labels of a domain name have characters other than those of ASCII;
  IDNA2008 is the version of IDNA of RFC 5892 and RFC 5893.  DNS: the
  Domain Name System.  A label is a part of a domain name between full
  stops, and the root label is the empty label at the end of a domain
  name with more than one label.  Punycode (RFC 3492) writes a label with
  the letters, digits and hyphen of ASCII; the DNS has it after the
  prefix `xn--`.  ToUnicode and ToASCII are the operations of UTS #46
  that give a domain name in Unicode and in ASCII.  Transitional
  Processing maps the characters whose Status in the IDNA Mapping Table
  is `deviation`, such as U+00DF LATIN SMALL LETTER SHARP S, and
  Nontransitional Processing keeps them.  The name of the option
  `UseSTD3ASCIIRules` refers to Internet Standard 3 (STD3).
- UCA: the Unicode Collation Algorithm of UTS #10, which orders strings.
  DUCET: its Default Unicode Collation Element Table, the file
  `allkeys.txt`.  A collation element has a weight for each level:
  primary, which tells the base characters apart, secondary, for the
  accents, tertiary, for case and variants, and, with the option
  Shifted, quaternary.  A sort key is the list of the weights of a
  string, level by level, and the identical level adds the code points of
  its NFD.  A contraction is a mapping of the table from more than one
  code point.  The options Non-ignorable, Blanked and Shifted treat the
  variable collation elements in different ways; in the DUCET, these are
  those of the spaces, the punctuation and most symbols, but not the
  currency signs.  CLDR: the Common Locale Data
  Repository, whose root collation is a tailoring of the DUCET.
- ICU: International Components for Unicode, an implementation of
  Unicode in C, C++ and Java.  ICU4X is another implementation by the
  same project, in Rust; its crate `icu_properties` has the properties
  of characters, and its crate `icu_casemap` the case conversions.
- UCD: Unicode Character Database.

## Definitions that are not from the specifications

Nearly all the definitions of this library formalize the Unicode
specifications.  They are meant as the target of the formal
verification of an implementation that follows the specifications.

An implementation does not always follow them, and they do not address
everything.  The library has a few definitions of what implementations
do otherwise, and keeps them apart, in two categories:

- **Nonconforming behavior**: a behavior that is not what a specification
  asks for.  Documentation topic `nonconforming-behavior`.
- **Unspecified behavior**: a behavior that the specifications do not
  address, so that implementations have to choose, and two
  implementations that both follow the specifications can differ.
  Documentation topic `unspecified-behavior`.

The two terms are the ones that standards use: an implementation
conforms to a specification or does not, and what a specification
leaves open is unspecified.

Each such definition says which of the two it is, and what the
specification says or does not say.  An implementation that has such a
behavior cannot be verified against the definitions of the
specifications alone.  These definitions are stated with the Unicode
data and the other definitions of the library, not with the way an
implementation works, and they are not, by themselves, a model of an
implementation.

| Category | Topic | Book | What it defines |
|----------|-------|------|-----------------|
| Nonconforming | `regular-expression-line-variants` | `regular-expression-line-variants` | The line boundaries of regular expression engines that have fewer line terminators than UTS #18, Section 1.6, asks for. |
| Nonconforming | `case-folding-by-case-mappings` | `case-folding-by-case-mappings` | The comparison of strings by the simple uppercase mapping followed by the simple lowercase mapping, where the Unicode Standard defines the comparison without regard to case by the case folding. |
| Unspecified | `regular-expression-match-order` | `regular-expressions` | The order in which a matcher tries the matches of a regular expression, and with it the match that a search finds, the lazy repetitions and the way the repetitions with numbers are built.  UTS #18 does not say which match an engine finds. |
| Unspecified | `regular-expression-match-orders` | `regular-expression-match-orders` | Two more orders of the matches, and a name for each of the three: `:passing`, the order of the row above, `:ending` and `:rejecting`.  They differ in what a match of the empty stretch by the repeated part does to a repetition, and they are proved to be the same order for a regular expression in which no repetition repeats a part that can match the empty stretch (`regular-expression-repeated-parts-nonempty-p`).  The rule of `:rejecting` for a repetition is that of the specification of JavaScript (ECMA-262); see "Validation" for the engines that have each order. |
| Unspecified | `regular-expression-captures` | `regular-expression-captures` | The stretches that the groups of a regular expression match.  UTS #18 says nothing about groups. |
| Unspecified | `regular-expression-ordered-captures` | `regular-expression-ordered-captures` | The stretches of the groups in each of the three named orders of the matches.  In the `:passing` order and in the `:ending` order a capture stays until the group matches again; in the `:rejecting` order each repetition starts without the captures of the groups of the repeated part, which is the rule of ECMA-262.  See "Validation" for the engines that were compared with each. |
| Unspecified | `regular-expression-match-iterations` | `regular-expression-match-iterations` | The list of the matches of a regular expression in a text, one after the other, in three iterations with a name for each: `:retrying`, `:advancing` and `:skipping`.  UTS #18 does not say how a matcher goes from a match to the next one.  The three differ in what follows a match of the empty stretch, and in whether such a match can come right after another match; they are proved to give the same list for a regular expression that cannot match the empty stretch.  See "Validation" for the engines that have each. |
| Unspecified | `numeric-value-matching` | `property-aliases` | The strings that are numerals for the values of the numeric properties, such as the number of a combining class in `\p{ccc=230}`, and the number that each stands for.  Rule UAX44-LM1 of UAX #44 has two examples and no syntax for the numerals. |
| Unspecified | `display-width`, `display-width-of-strings` | `display-width`, `string-display-width` | The number of columns of a character and of a string, by the rules of the Rust crate `unicode-width`.  Unicode does not define this number. |
| Unspecified | `escaped-code-points` | `escaped-code-points` | The code points that `char::escape_debug` of Rust writes as escapes. |
| Unspecified | `potential-mixed-script-confusables` | `potential-mixed-script-confusables` | The characters that the Rust crate `unicode-security` calls potential mixed-script confusables.  Unicode does not define them. |
| Unspecified | `icu-case-conversions` | `icu-case-conversions` | The case conversions of ICU4X that the Unicode Standard leaves to tailorings: the uppercase for Greek, the titlecase of the Dutch IJ, the Armenian ligature, the titlecase of a segment, and the case closure. |
| Unspecified | `case-sensitive`, `inert-under-normalization-forms`, `segment-starters` | `case-sensitive`, `normalization-form-inert`, `segment-starter` | Six properties of characters that the ICU library has and Unicode does not define. |

One more definition is of neither category: the conversion of source
code to plain text with four changes
(`corrected-plain-text-conversion`, in
`source-code-plain-text-corrected`) is an algorithm of a specification,
UTS #55, changed by this library so that what the specification says
of it holds on the lines of a check.  The functions of the published
algorithm are kept as they are, next to it
(`source-code-plain-text`).

The table has what a search of the topics of the library found on
2026-12-23: the topics that cite a library, a crate or a programming
language where the others cite a specification, and the topics that
say that the specifications do not define or do not say something.
The row of the numerals was added on 2026-12-24, with its definitions.

### What is in this library and what is not

This library does not depend on a model of a programming language, and
it has no specification of one implementation.  A model of a
programming language, or of a library of one, needs things from
Unicode and builds on this library; if this library also built on such
a model, neither could be used without the other.

So a definition is in this library when it can be stated without naming
an implementation, with the Unicode data and the other definitions of
the library, and it is of use beyond one implementation, actual or
future: a language that is designed later can choose a facility that is
general enough.  Such a definition stays here also when only one
implementation is known to have it, as for the display width, the
escaped code points and the potential mixed-script confusables.  Its
topic says that the specifications do not define it, and a comment in
its book, or the topic `unicode-coverage`, names the implementations
that are known to have it.  The behaviors that implementations choose
among have a name each here, as the orders of the matches and the
iterations over them do, so that a model of an implementation says
which one it has.

A definition that can only be stated in terms of how one implementation
works (the automaton that it builds, its syntax, its interface) is not
here.  Its place is with the model of the programming language of that
implementation, which includes books of this library.  For the Rust
crate `regex` that place is `kestrel/rust/crates/regex` in the
community books.  The crate has a nonconforming behavior (its line
boundaries) and unspecified ones (its order of matches, its captures
and its iteration over the matches); the definitions of this library
for these agree with the crate on part of the regular expressions and
not on all, and the section "Validation" says how far.

The comparisons of the section "Validation" are not models of
implementations: each runs an implementation as it is, from outside,
to check a definition of this library, and its books include books of
this library only.

## What is here

| Book | Contents |
|------|----------|
| `code-points` | Code points and scalar values, as natural numbers (never ACL2 characters). Surrogates are code points but not scalar values.  The types of their lists, and of lists of lists of code points. |
| `versions` | The supported versions of Unicode, as a type, and the order in which they were released (`version<=`). |
| `general-category` | `General_Category`: `code-point-general-category`, the ranges of the code points that have a value (`general-category-ranges`), and `assigned-p`. |
| `general-category-changes` | The code points whose `General_Category` is not the same in two versions (`general-category-changes`), and those of them that are assigned in the first version (`general-category-changes-of-assigned`), as lists of ranges; the proof that in the supported versions the `General_Category` of an assigned code point is the same in every later version, with one exception, U+0295. |
| `xid` | `XID_Start` and `XID_Continue`, and the XID identifiers (the default identifiers of UAX #31); the two optional characters for the start of an identifier, `$` and `_`. |
| `id` | `ID_Start`, `ID_Continue`, `Other_ID_Start` and `Other_ID_Continue`; the exact difference between the `ID` and the `XID` properties (23 and 19 code points); a code point that has `ID_Start` or `ID_Continue` has it in every later version. The lists of code points that all have `ID_Continue` (`id-continue-listp`), and the identifiers of the two properties (`id-identifier-p`), which are identifiers in every later version. |
| `id-compat-math` | `ID_Compat_Math_Start` and `ID_Compat_Math_Continue`, the characters of the mathematical notation profile of UAX #31. |
| `identifier-syntax` | The identifier syntax of UAX #31 (UAX31-D1) for any three lexical classes `Start`, `Continue` and `Medial`, given as lists of ranges (`identifier-classes`, `identifier-syntax-p`); the proof that the recognizer accepts exactly what the grammar derives (`identifier-continuation-p-is-the-grammar`); and the proof that classes within others have fewer identifiers.  It loads no table. |
| `identifier-profiles` | The default classes and those of `ID_Start` and `ID_Continue` (`default-identifier-classes`, `id-identifier-classes`), with the proofs that their identifiers are those of `xid-identifier-p` and `id-identifier-p`; profiles as additions to the classes and removals from them (`identifier-classes-add`, `identifier-classes-remove`); the optional characters of UAX #31, Tables 3, 3a and 3b (`optional-characters-profile`); the Mathematical Compatibility Notation Profile and the Default Ignorable Exclusion Profile (Sections 7.1 and 7.3); and the proof that an identifier of each of these three profiles is one in every later version. |
| `immutable-identifiers` | Immutable identifiers (UAX31-R2-1: `immutable-identifier-p`), with the ranges of their code points; the proofs that they are the same in every supported version and that every `ID` identifier is one; and the numbers of the table of UAX #31, Section 3, which compares them with the default identifiers and with the names of XML (`xml-name-char-ranges`). |
| `whitespace-and-syntax` | The three classes of the characters of `Pattern_White_Space` (UAX31-R3a-1: `pattern-white-space-class`); the check that the characters of identifiers, of white space and of syntax are disjoint (UAX31-R3b-1: `lexical-sets-disjoint-p`), proved for the default, the `ID` and the immutable identifiers, and for the mathematical profile with its profile for the syntax; and operators as identifiers (UAX31-R3c-1: `operator-identifier-p`).  The seven end-of-line characters are the code points that are a newline sequence by themselves in UTS #18 (`end-of-line-character-p-in-terms-of-newline-character-p`). |
| `scripts` | `Script` (`code-point-script`) and `Script_Extensions` (`code-point-script-extensions`), with the ranges of the code points of a script and of those whose script extensions contain it; the proof that the script extensions contain the script, unless it is `Common` or `Inherited`. |
| `identifier-status` | `Identifier_Status` (`identifier-allowed-p`) and `Identifier_Type` (`code-point-identifier-types`) of UTS #39, with the proof that a code point is allowed exactly when all its types are `Inclusion` or `Recommended`. |
| `identifier-status-normalization` | The proof that NFKC changes no allowed code point, and changes every code point that has the type `Not_NFKC`. |
| `confusables` | The prototypes of confusable characters (`prototype`), from the data of UTS #39, with the proof that each code point of a prototype is its own prototype. |
| `skeleton` | The internal skeleton of a string (`internal-skeleton`): NFD, removal of the default ignorable code points, prototypes, NFD.  The proof that taking it twice is the same as taking it once in 18.0.0, and in 16.0.0 and 17.0.0 except for thirteen code points.  The skeleton (`skeleton`) and the confusable strings (`confusable-p`), for the lists that have no code point that starts right-to-left text; this book does not load the bidirectional algorithm. |
| `bidi-skeleton` | The bidirectional skeleton of a string, for every list of code points and each direction of the paragraph (`bidi-skeleton`), and the strings that are confusable for a direction (`bidi-confusable-p`).  The proof that `skeleton` and `confusable-p` agree with them on the lists that satisfy their guard. |
| `confusable-kinds` | The three classes of confusable strings: single-script, mixed-script and whole-script confusables, for the lists that have no code point that starts right-to-left text. |
| `bidi-confusable-kinds` | The three classes of confusable strings for every list of code points and each direction of the paragraph, defined with `bidi-confusable-p`.  The proof that they agree with those of `confusable-kinds` on the lists that satisfy their guard. |
| `mixed-scripts` | Mixed-script detection: the augmented script set of a code point, the resolved script set of a list (`resolved-script-set`), and whether a list is single-script (`single-script-p`). |
| `mixed-numbers` | Mixed-number detection: whether a list has decimal digits of more than one system (`mixed-number-systems-p`). |
| `unlikely-mark-sequences` | Two of the three optional checks of UTS #39, Section 5.4, for unlikely sequences of combining marks, on a list of code points as it is given: the same nonspacing mark twice, which is read in two ways, as a mark directly followed by itself (`doubled-nonspacing-mark-p`) and as a mark that is there again among the nonspacing marks that directly follow it (`repeated-nonspacing-mark-p`), and more than four nonspacing marks in a row (`long-nonspacing-mark-run-p`), where a nonspacing mark has the `General_Category` `Mn` or `Me` (`nonspacing-mark-p`); with the proofs that the second reading finds whatever the first one finds, and that a check that finds something in a list finds it in every list that starts or ends with that list. |
| `restriction-levels` | The restriction levels of UTS #39, from ASCII-Only to Unrestricted, with the identifier profile as a parameter (`detect-restriction-level`); the sets of scripts that cover a list (`scripts-cover-p`) and the Recommended scripts of UAX #31 (`recommended-scripts`), which they use; and the proof that the logical process of UTS #39 computes them (`detect-restriction-level-by-process-correct`). |
| `potential-mixed-script-confusables` | The characters that the Rust crate `unicode-security` calls potential mixed-script confusables (`potential-mixed-script-confusable-p`), which the crate derives from the prototypes, `Identifier_Status` and `Script` by rules of its own.  The set of each version is computed from the rules when the book is certified, with the proof that it is the set that the rules give. |
| `identifier-chunks` | The identifier word boundaries of UTS #55 (`identifier-word-boundary-p`) and the chunks of an identifier (`identifier-chunks`), with the proofs that the chunks put together are the identifier and that no chunk is empty. |
| `confusing-chunks` | The confusing and the visibly mixed-script identifier chunks of UTS #55, Section 5.1.2.2 (`confusing-chunk-p`, `visibly-mixed-script-chunk-p`, `identifier-has-confusing-chunk-p`), and the General Security Profile of UTS #39 for a string, in which canonical equivalence applies (`general-security-profile-p`).  These predicates have a quantifier and are not executable.  The conditions on a string that are executable (`chunk-script-witness-p`), with the proofs that a string that satisfies them and is in the profile makes a chunk confusing, that such a string has only scripts in its resolved script set, and so, from 18.0.0 on, not Latin; and that the three chunks that UTS #55 gives as confusing are confusing, one of them in 16.0.0 and 17.0.0 only.  No function decides these predicates. |
| `visibly-mixed-script-chunks` | A condition on an identifier chunk that is executable (`chunk-scripts-blocked-p`) and that is proved to be enough for no string to satisfy the conditions of UTS #55, Section 5.1.2.2, for the chunk, so that the chunk is visibly mixed-script if its restriction level is above Highly Restrictive.  For each script of the chunk, either the script comes with a writing system that uses several scripts, or a check on every code point shows that some code point of the skeleton of the chunk is in the skeleton of no string that is in the General Security Profile and whose resolved script set has the script.  With it, the three chunks that UTS #55 gives as visibly mixed-script are proved to be so in each version, and `micro` followed by U+15AF, which UTS #55 gives as confusing, is proved to be visibly mixed-script from 18.0.0 on.  A condition that every string in the General Security Profile satisfies (`allowed-decomposition-listp` of its NFD form), and the proof that a code point is in the internal skeleton of two lists put together exactly when it is in that of one of them. |
| `source-code-security-profile` | The General Security Profile for the identifiers of source code of UTS #55, Section 5.1.3 (`source-code-security-profile-p`): the General Security Profile with U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER allowed (`source-code-allowed-p`, `security-profile-with-join-controls-p`), and the conditions of UTS #39, Section 3.1.1, on their contexts in the NFC form.  The first part has a quantifier and is not executable.  The proofs of two conditions that can be evaluated and are enough (`source-code-security-profile-p-when-allowed`, `source-code-security-profile-p-when-nfc-is-allowed`), that two canonically equivalent strings are both in the profile or both out of it, that every string in the General Security Profile is in this profile, and that a string whose NFD form has no join control is in the General Security Profile exactly when it is in that profile with the join controls allowed; and the examples of UTS #55: a Persian word with a ZWNJ that is in the profile, two strings with a ZWNJ where it has no effect, and U+01C3 LATIN LETTER RETROFLEX CLICK, which are not. |
| `block-comments` | The check of the extent of block comments of UTS #55, Section 5.1.5 (`block-comment-warning-p`): whether, for some comment content atom of the text of a comment, the skeleton of the end delimiter of the comment is a contiguous part of the bidirectional skeleton of the atom, in the direction of its first strong character.  The atoms are the parts of the text between its hard line breaks, which are the code points whose `Line_Break` is `BK`, `CR`, `LF` or `NL`; the proof that these are the code points that are a newline sequence by themselves in UTS #18 (`newline-character-p-in-terms-of-line-break`), so that the atoms are the lines of `logical-lines`; and the two examples of UTS #55. |
| `multiple-visual-forms` | The check of UTS #55, Section 5.1.4, for an entity that is referred to by identifiers of several visual forms (`multiple-visual-forms-p`): whether the identifiers by which a code base refers to one entity, which are given, do not all have the same form under Normalization Form C. |
| `source-code-ordering` | The order in which a line of source code is displayed, of UTS #55, Section 4.1, for a line given as a list of atoms (`source-atom`), each with its code points and its kind (`source-atom-kind`: whitespace, comment content, numeric, other); how a computer language cuts its text into atoms is not in the library.  The basic ordering of Section 4.1.2 (`basic-ordering-display`, `basic-ordering-order`, `basic-ordering-levels`): the atoms from left to right or from right to left (`atom-order`), each displayed by the Unicode Bidirectional Algorithm as a paragraph of its own, whose direction is that of the atoms, left to right for a numeric atom, and that of the first strong character for a comment content atom (`source-atom-direction`).  The equivalent isolate insertion of Section 4.1.2.1 (`basic-ordering-with-isolates`) and the order in which the algorithm displays the line with the isolates (`basic-ordering-with-isolates-order`), with the levels that it gives (`basic-ordering-with-isolates-levels`) and the check that two lists of levels give each character the same direction (`source-levels-same-directions-p`).  The two lines that UTS #55 gives as examples, for which the two orders are the same (`basic-ordering-examples`), and seven lines for which they differ (`basic-ordering-with-isolates-differences`).  Nested languages (Section 4.1.3) and literal text with interspersed syntax (Section 4.1.4) are not modeled. |
| `source-code-ordering-theorem` | The proofs that the Unicode Bidirectional Algorithm, after the equivalent isolate insertion of UTS #55, Section 4.1.2.1, displays the characters of a line in the order of the basic ordering, and each character in the same direction, for every line that meets three conditions (`isolate-insertion-conditions-p`, `basic-ordering-with-isolates-order-when-conditions`, `basic-ordering-with-isolates-levels-when-conditions`).  The first two are on each atom displayed alone, as a paragraph (`isolate-insertion-closed-atoms-p`).  The embeddings, the overrides and the isolates of the atom end in it (`bidi-closed-code-points-p`): an embedding or an override may end with the atom, an isolate has its `PDI` in the atom, each `PDI` of the atom closes an isolate of the atom, the atom has no character of the class `B`, and no character that starts an embedding, an override or an isolate is at an embedding level above 119.  And the white space and the isolate formatting characters at the end of the atom have its paragraph embedding level as their explicit level: they are in no embedding, override or isolate of the atom (`bidi-white-end-at-paragraph-level-p`).  The third condition: for each atom in which rule L1 gives the paragraph embedding level of the line to a character (`bidi-reset-by-rule-l1-p`), that level is the paragraph embedding level of the atom displayed alone and the level of the order of the atoms.  An atom may have characters that rule X9 removes, such as U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER, of the class `BN`.  The second theorem says that each character has, in the two displays, levels that are both even or both odd, or no level in both (`source-levels-same-directions-p`): it is displayed in the same direction, and with a mirrored glyph in both or in neither.  The theorems hold for both orders of the atoms, for the three directions of the paragraph and in each version.  Another theorem gives the paragraph embedding level of the line with the isolates, for every line whose atoms meet the first two conditions (`isolate-insertion-paragraph-level`, `bidi-paragraph-embedding-level-of-basic-ordering-with-isolates`).  The two lines that UTS #55 gives as examples meet the conditions, and so do a line with U+200D in an identifier and two lines whose comment has two Hebrew letters in an embedding or in an isolate with its `PDI`; the seven lines of `basic-ordering-with-isolates-differences` do not; and a line whose comment has an isolate without its `PDI` does not meet them and has the same two orders (`isolate-insertion-conditions-of-examples`).  A check that is run by hand gives evidence on wider conditions (`tools/isolate-insertion-check`, see "Validation").  A line no atom of which has an explicit directional formatting character or a paragraph separator (`isolate-insertion-unformatted-atoms-p`) meets the first two conditions, so that for such a line the two theorems need only the third (`isolate-insertion-reset-condition-p`, `basic-ordering-with-isolates-order-when-unformatted`, `basic-ordering-with-isolates-levels-when-unformatted`); the paragraph separators are U+000A, U+000D, U+001C to U+001E, U+0085 and U+2029 in each version (`bidi-class-is-paragraph-separator`). |
| `source-code-nested-ordering` | The display of a line of source code with nested computer languages (UTS #55, Section 4.1.3) and the ordering for literal text with interspersed syntax (Section 4.1.4), for a line given with its structure, which the library does not compute.  The text of a line, or of a part of a line, in one computer language (`nested-text`) is a list of atoms, for a language in the basic ordering, or a list of runs (`nested-run`), each literal text or a syntactic element, with the direction of the text if the language gives one; an atom (`nested-atom`) is an atom of the basic ordering or has a text in a nested language; a syntactic element is a list of atoms.  The equivalent isolate insertion of Section 4.1.2.1 with its step for an atom in a nested language, and that of Section 4.1.4.1 (`nested-text-with-isolates`); the order and the levels that the Unicode Bidirectional Algorithm then gives the characters of the line (`nested-ordering-with-isolates-order`, `nested-ordering-with-isolates-levels`); and the order described without isolates where UTS #55 does so (`nested-ordering-order`): an atom with a nested text in the basic ordering is displayed as the atoms of that text, and literal text with interspersed syntax by its isolate insertion.  For a line of atoms of the basic ordering these are the functions of `source-code-ordering`, and the insertion inserts characters and changes nothing else; both are proved.  Nothing is proved about when the two orders are the same; the tests have the examples of the two sections, which are displayed in the order in which the HTML of the specification displays them. |
| `source-code-plain-text` | The conversion of source code to plain text of UTS #55, Section 5.2 (`plain-text-conversion-of-lines`, `plain-text-conversion-of-atoms`): the algorithm that takes U+200E LEFT-TO-RIGHT MARK and U+200F RIGHT-TO-LEFT MARK out of the whitespace atoms, puts a U+200E after an atom that ends with a character written from right to left, at the first place where it can be put, puts U+2068 FIRST STRONG ISOLATE at the start of a comment that starts with such a character, ends the isolates, the embeddings and the overrides that a comment leaves open, and reports the lines that it cannot convert.  A line is a list of atoms, each with whether a mark can be put before it without a change of the meaning of the program (`conversion-atom`), and the character that ends the line (`conversion-line`), since both depend on the computer language.  The tests of the algorithm on an atom are functions of their own (`atom-starts-right-to-left-p`, `atom-ends-right-to-left-p`, `unmatched-embedding-initiators`, `plain-text-conversion-of-comment`).  The diagnostic of Section 5.1.6 (`directional-formatting-warning-p`): whether some atom of a line that is followed by a character that is not a paragraph separator has an isolate initiator without a matching `PDI`, or an embedding initiator, in no isolate, without a matching `PDF`; this is the condition of two errors of the algorithm.  That the algorithm is idempotent is proved in `source-code-plain-text-theorem`.  What UTS #55 says of the display of the converted text is not proved; a check that is run by hand evaluates it on small lines (`tools/plain-text-conversion-check`, see "Validation"), and four kinds of lines are converted without an error and are not displayed in the basic ordering as plain text (see "Issues found in the specifications and in other software").  The text of a list of lines, with the characters that end them, is `conversion-line-list-code-points`. |
| `source-code-plain-text-theorem` | Three theorems about that conversion, for the lines each of whose atoms has a code point, has no paragraph separator, and, if it is a whitespace atom, can have a mark put before it (`conversion-atom-regular-p`, `conversion-atoms-regular-p`, `conversion-lines-regular-p`).  The conversion of a converted line gives the same atoms and the same value of the variable `Needs_LRM` after the line (`plain-text-conversion-of-atoms-idempotent`); the conversion of converted lines gives the same lines (`plain-text-conversion-of-lines-idempotent`); and a line that is converted without an error has, after the conversion, no atom for which the diagnostic of Section 5.1.6 warns (`no-directional-formatting-warning-after-conversion`).  The tests have, for each of the three conditions, a line that meets the two others and for which the first theorem does not hold. |
| `source-code-plain-text-brackets` | The check of UTS #55, Section 5.2.1, for a line of source code that is displayed as plain text (`plain-text-bracket-warning-p`): whether a bracket pair that rule N0 of the Unicode Bidirectional Algorithm sets to `R`, in the line as a paragraph from left to right, has its two brackets in two atoms (`plain-text-directed-bracket-pairs`, `directed-pairs-across-atoms`, `positions-in-one-atom-p`).  The section gives the check for the lines in which a delimiter with a closing bracket, before which no mark can be put, is paired with an opening bracket of the text before it: the conversion emits no error for them, and they are displayed in another order as plain text.  Nothing is proved about the check.  A check that is run by hand counts the lines of two small atoms with brackets that are displayed in another order as plain text and that the check passes (`tools/plain-text-conversion-check`, see "Validation" and "Issues found in the specifications and in other software"). |
| `source-code-plain-text-corrected` | A variant of that conversion with four changes, which is this library's own and is not in UTS #55 (`corrected-plain-text-conversion-of-lines`, `corrected-plain-text-conversion-of-line`, `corrected-plain-text-conversion-of-atoms`).  Each change is for a rule of the Unicode Bidirectional Algorithm that reaches from one atom into the next.  The test of the end of an atom, after which a mark is asked for, also stops at a character of the class `AN` (`atom-needs-mark-after-p`): for the characters between two numbers a number acts as a character from right to left (rule N1).  The test of the start of an atom before which no mark can be put also stops at an override (`atom-starts-other-direction-p`), which raises the level as an embedding does (rules X4 and X5).  Such an atom is also an error if it starts with a nonspacing mark or a European terminator (`atom-starts-attached-p`), which rules W1 and W5 join to the text before them.  And a converted line is an error if, as plain text, a bracket of an atom with a character from right to left is paired with a bracket of another atom, or if the search for the bracket pairs gives up (`plain-text-bracket-error-p`).  On the lines of the checks that are run by hand, a line that this conversion converts without an error is displayed as plain text in the order of the specification; the first three changes are each needed, and the check of the bracket pairs also reports lines that are displayed in that order (see "Validation").  The three functions take a flag, `marks-only`, with which a comment content atom stays as it is and a whitespace atom that has only marks becomes one U+200E (see `source-code-plain-text-marks-only`). |
| `source-code-plain-text-corrected-theorem` | Six theorems about the display of a line after that conversion, with and without its flag, for a line without explicit directional formatting (see "Theorems").  A plain line whose atoms are self-contained segments is displayed as plain text in the basic ordering (`plain-text-display-when-self-contained-atoms`).  The atoms that the loop over the atoms gives without an error are self-contained segments, under conditions (`corrected-plain-text-conversion-gives-self-contained-atoms`).  The two together (`plain-text-display-after-corrected-conversion`).  For a plain line, the check of the bracket pairs that the conversion makes is the negation of the condition on the bracket pairs of those theorems (`plain-text-bracket-error-p-when-plain`).  And so the theorem for the conversion of a line, whose error is that of the loop or that of the check (`plain-text-display-after-corrected-conversion-of-line`).  Its conditions: the atoms are regular, the converted line is plain (`bidi-plain-p`), each converted atom with a character from right to left asks for a mark after it (`conversion-atoms-end-right-to-left-p`), and each comment content atom is a paragraph from left to right alone (`comment-atoms-left-to-right-p`).  The first three theorems have the condition on the bracket pairs as a hypothesis (`conversion-atoms-brackets-apart-p`).  A line with a comment written from right to left is not plain after the conversion without the flag, and is outside the theorems.  The sixth theorem has no condition on the comments: a plain line whose atoms are self-contained segments is displayed as plain text in the basic ordering of its atoms with each comment content atom as an atom of the kind other, which is the basic ordering with each comment from left to right (`plain-text-display-when-self-contained-atoms-as-other`, `conversion-atom-list-comments-as-other`). |
| `source-code-plain-text-marks-only` | The conversion that puts nothing but marks into the text, which is this library's own and is not in UTS #55 (`marks-only-plain-text-conversion-of-lines`, `marks-only-plain-text-conversion-of-line`): the conversion of `source-code-plain-text-corrected` with its flag.  UTS #55 puts U+2068, U+2069 and U+202C into comments, which a compiler can reject there, and the text of a comment can be part of a token; this conversion leaves each comment as it is.  Besides the error, each line has a note, which says that a comment content atom of the line is a paragraph from right to left alone (`conversion-line-list-comment-notes`): the basic ordering displays that comment from right to left, and the converted line displays it from left to right.  Two theorems, under the conditions of the theorems of `source-code-plain-text-corrected-theorem` but for the one on the comments: a line that is converted without an error is displayed as plain text in the basic ordering with each comment from left to right (`plain-text-display-after-marks-only-conversion-of-line`); and without a note, in the basic ordering (`plain-text-display-after-marks-only-conversion-of-line-without-note`).  A whitespace atom that has only marks becomes one U+200E, where UTS #55 makes it empty: by UAX #31, Section 4.1, a mark is allowed only where two lexical elements have a boundary without it, and in a language in which a mark is white space that separates two tokens an empty atom would join them. The converted text is the text with three changes only, by a theorem without conditions (`code-points-of-marks-only-plain-text-conversion-of-lines`, and `code-points-of-corrected-plain-text-conversion-of-atoms` for a line): a whitespace atom loses its U+200E and its U+200F; a whitespace atom that had nothing else becomes one U+200E; and one U+200E is put before some of the atoms that allow a mark, which `marks-only-conversion-marks-of-lines` gives (`conversion-line-list-code-points-with-marks` makes the changes in the text, from the places of the marks).  So the converted text and the text are the same apart from U+200E and U+200F, whatever the lines are (`remove-implicit-marks-of-marks-only-plain-text-conversion-of-lines`).  For a computer language, this is the ground for a proof that the conversion changes nothing but white space.  The check by enumeration of `tools/plain-text-conversion-check` takes this conversion too (see "Validation"). |
| `bidi-trailing-classes`, `bidi-closed-explicit`, `bidi-sequence-levels`, `bidi-isolated-blocks`, `bidi-closed-blocks`, `source-code-ordering-segments`, `source-code-ordering-closed-blocks` | The steps of that proof, which `source-code-ordering-theorem` includes locally: white space and isolate formatting characters at the end of an isolating run sequence get the embedding level when eos has its direction; rules X1 to X8 give each character of a closed text inside an isolate its explicit level in the text alone plus an even number; the levels after rule X10 of the characters of a level that has only white space and isolate formatting characters, of a range of characters whose isolates are matched in it, between lower levels, and of the white space at the end of a paragraph; the definitions of a line made of an isolate initiator, blocks that are each in an isolate, and a `PDI`; the levels that the algorithm gives to such a line when the contents of the blocks are closed, in terms of the characters that rule X9 keeps; the comparison, on each pair of those characters, of the order of display of the line with the basic ordering of its blocks, and the same comparison for the levels; and the order and the levels of all the characters of the line, from those of the characters that rule X9 keeps. |
| `grapheme-clusters` | The rules of UAX #29, Section 3.1.1, for the boundaries of grapheme clusters (`grapheme-boundary-rule-at`, `grapheme-boundary-p`), with the form of rule GB9c of each version, and the extended grapheme clusters of a list of code points (`grapheme-clusters`), with the proofs that no cluster is empty, that the clusters put together are the list, and that the clusters are the pieces between the positions whose rules make a boundary (`grapheme-pieces`).  The legacy grapheme clusters (`legacy-grapheme-boundary-p`, `legacy-grapheme-clusters`), whose rules leave out GB9a, GB9b and GB9c, with the proof that every boundary of the extended clusters is a boundary of the legacy ones. |
| `grapheme-clusters-normalization` | The grapheme clusters of canonically equivalent lists (UAX #29, Section 3): the proof that for a list without U+21AE the clusters of its NFD form are the NFD forms of its clusters, for the extended clusters (`grapheme-clusters-of-nfd`) and the legacy ones (`legacy-grapheme-clusters-of-nfd`), so that canonical equivalents without U+21AE have clusters that are canonical equivalents one by one, and a list with U+21AE for which that fails.  The features of UAX #29, Section 6.1: no boundary between two nonspacing marks, nor between a base character and a nonspacing mark after it, in both variants. |
| `grapheme-cluster-regexes` | The regular expressions of the grapheme clusters of UAX #29, Tables 1b and 1c, for each version (`legacy-grapheme-cluster-regex`, `extended-grapheme-cluster-regex`), as values of a type of regular expressions over sets of code points (`regex`, `regex-set`), with their matches in the order in which a backtracking matcher tries them (`regex-match-lengths`), so that the first match is the first, and the clusters that a regular expression determines (`regex-clusters`).  That these are the clusters of the rules is proved in `grapheme-cluster-regex-equivalence`. |
| `grapheme-cluster-states` | The rules for the boundaries of grapheme clusters as a state machine: the class of a code point, which is its `Grapheme_Cluster_Break`, its `Indic_Conjunct_Break` and whether it has `Extended_Pictographic` (`code-point-grapheme-break-class`), with the list of the classes of each version (`grapheme-break-classes`) and the proof that every code point has one of them; the state at a position (`grapheme-break-state`, `grapheme-break-state-next`, `grapheme-break-state-at`), the boundaries from the state (`grapheme-break-state-breaks-p`), and the clusters in one pass (`grapheme-clusters-from-state`), with the proofs that these are the boundaries and the clusters of the rules, in both variants. |
| `grapheme-cluster-regex-equivalence` | The proof that the regular expressions of UAX #29, Table 1b, determine the grapheme clusters of the rules, for every list of code points, in both variants and each version (`regex-clusters-of-extended-grapheme-cluster-regex`, `regex-clusters-of-legacy-grapheme-cluster-regex`); the derivatives of a regular expression by a code point (`regex-derivatives`), with the proof that they give its matches (`regex-match-lengths-of-cons`). |
| `hangul-syllable-type` | `Hangul_Syllable_Type` (`code-point-hangul-syllable-type`), with the proofs that the values `L`, `V`, `T`, `LV` and `LVT` of `Grapheme_Cluster_Break` are what UAX #29, Table 2, describes with it. |
| `indic-syllabic-category` | `Indic_Syllabic_Category` (`code-point-indic-syllabic-category`), with the proof that the value `Prepend` of `Grapheme_Cluster_Break` is what UAX #29, Table 2, describes with it. |
| `indic-positional-category` | `Indic_Positional_Category` (`code-point-indic-positional-category`), which says on which side of a consonant a dependent vowel or another sign of an Indic script is placed, with the proofs that the code points of its value `Visual_Order_Left` are those of `Logical_Order_Exception`, and that every code point with a value other than `NA` is a mark or a letter (`Mn`, `Mc`, `Lo` or `Lm`). |
| `age` | `Age` (`code-point-age`), the version of Unicode in which a code point was first assigned, and the code points assigned in a version or before it (`age-at-most-p`, `age-at-most-ranges`), which is how UTS #18 reads `\p{Age=V}`.  The proofs that the code points without an age are the reserved ones, that an age does not change from a version to a later one, and that the code points whose age is 17.0 or 18.0 are those that the version assigns. |
| `indic-conjunct-break-derivation` | The derivation of `Indic_Conjunct_Break` of UAX #44 for each version, from `Indic_Syllabic_Category`, `Grapheme_Cluster_Break` and the scripts (`derived-linker-ranges`, `derived-consonant-ranges`, `derived-extend-ranges`), with the proof that the property is what it derives. |
| `hangul-syllable-boundaries` | The boundaries of the Hangul syllable blocks of UAX #29, Section 8 (`hangul-syllable-break-p`, `hangul-syllables`), with the proof that between two jamo or precomposed syllables they are the boundaries of the grapheme clusters; the standard Korean syllable blocks (`standard-korean-syllable-block-p`), with the proof that they are the lists of the form `(L+ V+ T*) \| (L* LV V* T*) \| (L* LVT T*)`, that the precomposed syllables are blocks, and that the modern blocks have one-character precomposed forms; and the fillers that make the syllables of a sequence of jamo into standard blocks (`hangul-standard-syllables`), with the proof that they do and the examples of UAX #29, Table 7. |
| `grapheme-cluster-break` | `Grapheme_Cluster_Break` (`code-point-grapheme-cluster-break`), with the proofs that its values are what UAX #29, Table 2, describes: `Extend` is `Grapheme_Extend` or `Emoji_Modifier`, `SpacingMark` and `Control` are as described (except that the tag characters are `Extend`, not `Control`), and `LV` and `LVT` are the Hangul syllables without and with a trailing consonant. |
| `grapheme-extend` | `Grapheme_Extend` and `Other_Grapheme_Extend`, with the proof that `Grapheme_Extend` is `Me`, `Mn` and `Other_Grapheme_Extend`. |
| `grapheme-base` | `Grapheme_Base` (`grapheme-base-p`), with the proofs that it is what `DerivedCoreProperties.txt` derives it from (every code point without `Cc`, `Cf`, `Cs`, `Co`, `Cn`, `Zl`, `Zp` and `Grapheme_Extend`; `grapheme-base-p-in-terms-of-other-properties`), and that a code point that is assigned in a version has the property in a later version exactly when it has it in that version (`grapheme-base-p-of-later-version`). |
| `indic-conjunct-break` | `Indic_Conjunct_Break` (`code-point-indic-conjunct-break`), with the proof that its three lists of ranges have no code point in common, and the ranges of the code points of a value (`indic-conjunct-break-ranges`).  Its derivation is in `indic-conjunct-break-derivation`. |
| `variation-sequences` | The variation sequences (`variation-sequence-p`), with their first code points (`variation-base-p`), and the standardized and emoji variation sequences that the UCD lists (`standardized-variation-sequence-p`, `emoji-variation-sequence-p`).  The proofs that each listed sequence is a variation sequence, that a standardized one uses a Mongolian free variation selector exactly when its first code point is Mongolian, that an emoji one is an emoji character with U+FE0E or U+FE0F and that the other of the two is listed with it, that no sequence is listed as both, and that every variation sequence is one extended grapheme cluster. |
| `emoji-sequences` | The emoji sequences of UTS #51 (`emoji-sequence-p`), with a predicate for each kind (presentation, modifier, flag, tag, keycap, core and ZWJ sequences), and the RGI emoji sets (`basic-emoji-p`, the lists of the keycap sequences, `rgi-emoji-modifier-sequence-p`, `rgi-emoji-flag-sequence-p`, `rgi-emoji-tag-sequence-p`, `rgi-emoji-zwj-sequence-p`, and their union `rgi-emoji-p`).  The proofs that the sets are what UTS #51 describes, that each RGI sequence is of its kind, that every RGI emoji, every emoji core sequence and every emoji tag sequence is one extended grapheme cluster, and that some emoji ZWJ sequences are two. |
| `emoji-qualification` | The emoji that are fully qualified, minimally qualified and unqualified, of UTS #51, ED-17a to ED-19 (`fully-qualified-emoji-p`, `minimally-qualified-emoji-p`, `unqualified-emoji-p`), with the qualified emoji characters (`qualified-emoji-character-p`).  The proofs that every emoji sequence is of exactly one of the three kinds (`emoji-sequence-of-one-kind`), that it is unqualified exactly when its first code point is not a qualified emoji character (`unqualified-emoji-p-alt-def`), and that every RGI emoji is fully qualified (`fully-qualified-emoji-p-when-rgi-emoji-p`); and examples of each kind. |
| `pattern-white-space` | `Pattern_White_Space`. |
| `white-space` | `White_Space` (`white-space-p`): the spaces and line separators of ordinary text, which is another set than `Pattern_White_Space`. |
| `pattern-syntax` | `Pattern_Syntax`. |
| `lowercase` | `Lowercase` (`lowercase-p`) and `Other_Lowercase`, with the proofs that `Lowercase` is `Ll` and `Other_Lowercase`, as `DerivedCoreProperties.txt` derives it, and that a code point that has it keeps it in a later version in which its `General_Category` is the same. |
| `uppercase` | `Uppercase` (`uppercase-p`) and `Other_Uppercase`, with the proofs that `Uppercase` is `Lu` and `Other_Uppercase`, that no code point is both uppercase and lowercase, and that a code point that has it keeps it in later versions. |
| `alphabetic` | `Alphabetic` (`alphabetic-p`) and `Other_Alphabetic`, with the proofs that `Alphabetic` is what `DerivedCoreProperties.txt` derives it from (`Uppercase`, `Lowercase`, `Lt`, `Lm`, `Lo`, `Nl` and `Other_Alphabetic`), that it is also `Lu`, `Ll`, `Lt`, `Lm`, `Lo`, `Nl` and `Other_Alphabetic`, and that a code point that has it keeps it in later versions. |
| `soft-dotted` | `Soft_Dotted` (`soft-dotted-p`), the letters such as i and j whose dot an accent above replaces, which the casing context `After_Soft_Dotted` uses; the proofs, checked on every code point for each version, that a code point that has it has the `Canonical_Combining_Class` 0 and has `Lowercase`. |
| `ideographic` | `Ideographic` (`ideographic-p`) and `Unified_Ideograph` (`unified-ideograph-p`), with the proofs that a code point that has the second has the first and the category `Lo`, and that a code point that is assigned in a version has each property in a later version exactly when it has it in that version (`ideographic-p-of-later-version`, `unified-ideograph-p-of-later-version`). |
| `ideographic-description` | `Radical`, `IDS_Unary_Operator`, `IDS_Binary_Operator` and `IDS_Trinary_Operator` (`radical-p`, `ids-unary-operator-p`, `ids-binary-operator-p`, `ids-trinary-operator-p`), the properties of the characters of the Ideographic Description Sequences, with the proofs that no code point has two of the four, that none of them is ideographic, and that the four are the same in all the supported versions.  The sequences are not modeled. |
| `hex-digits` | `ASCII_Hex_Digit` and `Hex_Digit` (`ascii-hex-digit-p`, `hex-digit-p`), with their ranges written out (`ascii-hex-digit-ranges-alt-def`, `hex-digit-ranges-alt-def`), the same in all the supported versions. |
| `punctuation-properties` | `Dash`, `Hyphen`, `Quotation_Mark`, `Terminal_Punctuation` and `Sentence_Terminal` (`dash-p`, `hyphen-p`, `quotation-mark-p`, `terminal-punctuation-p`, `sentence-terminal-p`), with the proofs that a sentence terminal is terminal punctuation, that a hyphen is a dash unless it is one of three code points, of the general categories of each, and of what stays the same from a version to a later one. |
| `diacritics-and-extenders` | `Diacritic` and `Extender` (`diacritic-p`, `extender-p`), with the proofs that a code point that has `Diacritic` keeps it in a later version (`diacritic-p-of-later-version`), and that a code point that is assigned in a version has `Extender` in a later version exactly when it has it in that version (`extender-p-of-later-version`).  Assigned code points do gain `Diacritic`: `diacritic-p-of-assigned-code-points-examples` has two. |
| `math` | `Math` (`math-p`) and `Other_Math`, with the proofs that `Math` is `Sm` and `Other_Math`, as `DerivedCoreProperties.txt` derives it (`math-p-in-terms-of-other-properties`), that the two parts do not overlap, and that a code point that is assigned in a version has each property in a later version exactly when it has it in that version. |
| `logical-order-exception` | `Logical_Order_Exception` (`logical-order-exception-p`), the vowels of four scripts that are stored before the consonant that begins their syllable, with the proofs that its code points have the category `Lo` and the script `Thai`, `Lao`, `New_Tai_Lue` or `Tai_Viet`, and that it is the same in all the supported versions. |
| `modifier-combining-marks` | `Modifier_Combining_Mark` (`modifier-combining-mark-p`), the Arabic combining marks that the algorithm of UAX #53 may reorder, with the proofs that its code points have the category `Mn`, the combining class 220 or 230 and the script `Arabic` or `Inherited`, and that a code point that is assigned in a version has the property in a later version exactly when it has it in that version.  The algorithm is not modeled. |
| `cased` | `Cased` (`cased-p`), with the proofs that it is the cased characters of the Standard, Section 3.13, D135 (`Lowercase`, `Uppercase` and `Lt`), that every cased character is alphabetic, and that a code point that has it keeps it in a later version in which its `General_Category` is the same. |
| `case-ignorable` | `Case_Ignorable` (`case-ignorable-p`), with the proofs that it is the case-ignorable characters of the Standard, Section 3.13, D136 (the values `MidLetter`, `MidNumLet` and `Single_Quote` of `Word_Break`, and `Mn`, `Me`, `Cf`, `Lm` and `Sk`), that U+0345 is both cased and case-ignorable, and that a code point that has it keeps it in later versions. |
| `case-mappings` | The simple case mappings, `Simple_Uppercase_Mapping`, `Simple_Lowercase_Mapping` and `Simple_Titlecase_Mapping` (`simple-uppercase-mapping` and the other two), and the full case mappings, `Uppercase_Mapping`, `Lowercase_Mapping` and `Titlecase_Mapping` (`uppercase-mapping` and the other two), which are the lines of `SpecialCasing.txt` without conditions and otherwise the simple ones (the Standard, Section 3.13.1), with the proof that a full mapping that is a single code point is the simple mapping. |
| `case-pairs` | The case pairs of the Unicode Character Encoding Stability Policies (`case-pair-p`): two different assigned code points of which the first is the `Uppercase_Mapping` of the second and the second is the `Lowercase_Mapping` of the first.  The proof of Case Pair Stability for the supported versions: two code points that are assigned in a version form a case pair in a later version exactly when they form one in that version (`case-pair-p-of-later-version`). |
| `case-conversions` | The default case conversions of the Standard, Section 3.13.2: `to-uppercase` (R1), `to-lowercase` (R2), with the casing context `Final_Sigma` of Table 3-17, and `to-titlecase` (R3), which titlecases the first cased character after each word boundary, with `to-titlecase-word` for a string that is one word; the proofs that only U+03A3 has a line of `SpecialCasing.txt` for `Final_Sigma` and that its uppercase and titlecase mappings there are the full ones, so that the context matters only for lowercasing, and that `to-titlecase` is `to-titlecase-word` on a string that is one word. |
| `case-conversion-properties` | The proofs, checked on every code point for each version, that the case mappings and the case foldings of a code point that is not cased are the code point itself (`case-mappings-when-not-cased-p`), and that every code point of a `Lowercase_Mapping` or of an `Uppercase_Mapping` is its own mapping of that kind, so that converting a string twice to lowercase, or twice to uppercase, is converting it once (`to-lowercase-of-to-lowercase`, `to-uppercase-of-to-uppercase`).  A string that `to-titlecase` changes twice (`to-titlecase-twice-example`). |
| `casing-contexts` | The casing contexts `After_Soft_Dotted`, `More_Above`, `Before_Dot` and `After_I` of the Standard, Section 3.13.1, Table 3-17 (`after-soft-dotted-p`, `more-above-p`, `before-dot-p`, `after-i-p`), defined as the table describes them, and the test that the conditions of a line of `SpecialCasing.txt` are true of a character in a string (`casing-conditions-hold-p`).  The proofs that U+0307 has the combining class 230 and U+0049 the class 0, as a character with `Soft_Dotted` has, so that no character that a context looks for is one that it goes past, and that a character in `Before_Dot` is in `More_Above`. |
| `tailored-case-conversions` | The case conversions tailored for Lithuanian, Turkish and Azerbaijani, which are R1, R2 and R3 of the Standard, Section 3.13.2, with the lines of `SpecialCasing.txt` that have a language: `to-uppercase-for-language`, `to-lowercase-for-language` and `to-titlecase-for-language`, and the mappings of a character in its context (`uppercase-mapping-for-language` and the other two).  The proofs that the code points with a line are seven for Lithuanian and the same four for Turkish and for Azerbaijani (`tailored-code-points-values`), each with one line for its language; that a character that is not one of them has the default mappings, so that a string without them is converted as by default (`to-lowercase-for-language-when-not-tailored` and the other two); and that the conversions for Azerbaijani are those for Turkish (`to-lowercase-for-language-when-azerbaijani` and the other two). |
| `case-folding` | `Simple_Case_Folding` and `Case_Folding` (`simple-case-folding` and `full-case-folding`), from `CaseFolding.txt`, and the case foldings of a string, `to-casefold` (toCasefold, the Standard, Section 3.13.3, R4) and `to-simple-casefold`.  The proofs, checked on every code point for each version, that the full case folding is the simple one when it is a single code point, that folding a folded string does not change it, that the case folding of the lowercase mapping of a code point is the case folding of the code point, and that so is that of its uppercase and titlecase mappings except for U+0131 LATIN SMALL LETTER DOTLESS I; so `to-lowercase` does not change the case folding of a string, and `to-uppercase` and `to-titlecase-word` do not change that of a string without U+0131. |
| `turkic-case-folding` | The case foldings for Turkic languages, with the two lines of `CaseFolding.txt` that have the status `T` (`turkic-full-case-folding`, `turkic-simple-case-folding`, `to-turkic-casefold`, `to-turkic-simple-casefold`).  The proofs, checked on every code point for each version, that they are the default foldings but for U+0049 and U+0130, and that folding a folded string does not change it.  U+0130 and its canonical decomposition fold to strings that are not canonically equivalent (`turkic-case-folding-of-u+0130-examples`). |
| `icu-case-conversions` | The case conversions of ICU4X (the crate `icu_casemap`, versions 2.3.0 and 2.4.0) that the Unicode Standard does not define.  The uppercase for Greek (`to-uppercase-greek`, `greek-uppercase-mapping`), which removes the accents, breathings and length marks of the Greek letters and keeps or adds a dialytika on an iota or an upsilon after a vowel whose accent is removed, with the classes of the Greek letters computed from `Script`, `General_Category` and the canonical decompositions (`code-point-greek-letter-class`).  The uppercase for Armenian (`to-uppercase-armenian`).  The conversions of a string for a language (`icu-to-uppercase`, `icu-to-lowercase`, with the type `icu-case-language`).  The titlecase of one segment of text (`icu-titlecase-segment`), with its two options: where the segment is taken to start (`icu-leading-adjustment`) and whether the rest is made lowercase; with the Dutch IJ (`dutch-ij-length`), the Armenian ligature (`icu-titlecase-mapping`), and U+0307 after a capital I that starts the segment, which ICU4X keeps in Turkish and Azerbaijani (`after-leading-capital-i-p`) and the conversion to titlecase of the Unicode Standard removes; on the two spellings of the Turkish name of Istanbul, which are canonically equivalent, the titlecases of ICU4X are canonically equivalent and those of the Unicode Standard are not (`turkish-titlecase-canonical-equivalence-examples`).  The case closure of a code point and of a string (`icu-case-closure-code-points`, `icu-case-closure-string`, `icu-string-case-closure`).  The proofs that the uppercase for Greek of a string without Greek letters is its default uppercase (`to-uppercase-greek-when-no-greek-letter-p`), that a code point is in the case closure of another exactly when the two are different and have the same `Simple_Case_Folding` (`member-equal-of-icu-case-closure-code-points`), and that the closures have no duplicates.  Examples from the documentation of ICU4X, in every version (`icu-case-conversion-examples`). |
| `case-folding-by-case-mappings` | The simple lowercase mapping of the simple uppercase mapping of a code point and of each code point of a string (`simple-lowercase-of-uppercase`, `to-simple-lowercase-of-uppercase`), by which some programming languages compare strings without regard to case.  The proofs, checked on every code point for each version, that this and `Simple_Case_Folding` make the same code points equal, and so the same strings, apart from five code points, and six in 18.0.0 (`simple-lowercase-of-uppercase-exceptions`), each of which is shown to be an exception. |
| `case-detection` | `Changes_When_Lowercased`, `Changes_When_Uppercased`, `Changes_When_Titlecased`, `Changes_When_Casemapped` and `Changes_When_Casefolded` (`changes-when-lowercased-p` and the other four), with the proofs that they are what the Standard, Section 3.13.4, defines with the case conversions and the case folding of the NFD of a code point (D139 to D143), with D141 for both `to-titlecase` and `to-titlecase-word`, and that the NFD of a code point is one word. |
| `string-case-detection` | The predicates of the Standard, Section 3.13.4, on a string: isLowercase, isUppercase, isTitlecase, isCasefolded and isCased, D139 to D143 (`lowercase-string-p`, `uppercase-string-p`, `titlecase-string-p`, `casefolded-string-p`, `cased-string-p`), with the examples of that section and of its Table 3-18.  The proofs that a string is lowercase exactly when no code point of its NFD has `Changes_When_Lowercased`, the same for uppercase and for case-folded, and that it is cased exactly when some code point of its NFD has `Changes_When_Casemapped`; and, checked on every code point for each version, that the full case mappings and the full case folding are not empty and that a code point that has `Changes_When_Titlecased` has `Changes_When_Lowercased` or `Changes_When_Uppercased`. |
| `nfkc-case-folding` | `NFKC_Casefold` and `NFKC_Simple_Casefold` (`nfkc-casefold` and `nfkc-simple-casefold`), from `DerivedNormalizationProps.txt`, `Changes_When_NFKC_Casefolded` (`changes-when-nfkc-casefolded-p`), and toNFKC_Casefold of a string (`to-nfkc-casefold`, the Standard, Section 3.13.3, R5), which maps each code point (`nfkc-casefold-each`) and puts the result in NFC.  The proofs, checked on every code point for each version, that each mapping is the result of one round of its derivation, which is NFKC, case folding, the removal of the default ignorable code points and NFC (`nfkc-casefold-round`, `nfkc-simple-casefold-round`), and that a second round leaves it unchanged; that the mappings are empty exactly for the default ignorable code points and are in NFKC; that `Changes_When_NFKC_Casefolded` is what `DerivedNormalizationProps.txt` defines; and that U+0345 COMBINING GREEK YPOGEGRAMMENI is the only non-starter whose `NFKC_Casefold` starts with a starter.  With U+01F0 as an example that the last NFC, which that file does not mention, is needed.  A string in NFC none of whose code points has `Changes_When_NFKC_Casefolded` is unchanged by toNFKC_Casefold. |
| `caseless-matching` | The caseless match, the canonical caseless match, the compatibility caseless match and the identifier caseless match of the Standard, Section 3.13.5, D144 to D147 (`caseless-match-p`, `canonical-caseless-match-p`, `compatibility-caseless-match-p`, `identifier-caseless-match-p`), with the examples of that section; a string is a caseless match for its `to-lowercase`, and for its `to-uppercase`, `to-titlecase` and `to-titlecase-word` when it has no U+0131.  Canonical equivalents are an identifier caseless match.  Two code points alone are an identifier caseless match exactly when their `NFKC_Casefold` mappings are equal, and, if neither is default ignorable, exactly when they are a compatibility caseless match; for strings the two matches differ, as U+037A U+064E and U+0020 U+064E U+0345 show.  Two identifiers that differ only by U+034F COMBINING GRAPHEME JOINER and are not an identifier caseless match, although UAX #31, Section 2.3, says that the match ignores the default ignorable code points. |
| `case-folding-across-versions` | The proofs that `Case_Folding`, `Simple_Case_Folding`, `NFKC_Casefold` and `NFKC_Simple_Casefold` of a code point that is assigned in a version consist of assigned code points and are the same in every later version, checked on every code point for each version and pair of versions; so the case foldings of a string of assigned code points, its toNFKC_Casefold and its four caseless matches are the same in every later version, which covers the two statements of the Case Folding Stability of the Unicode Standard (toCasefold of the NFKC form of a string of assigned characters, and toNFKC_Casefold of a string of characters with `XID_Continue`).  The mappings of a code point that is not assigned are itself, or nothing for `NFKC_Casefold` if it is default ignorable. |
| `word-break` | `Word_Break` (`code-point-word-break`), with the proof that its values `Single_Quote`, `MidLetter` and `MidNumLet` have the code points that UAX #29, Table 3, lists for them. |
| `word-boundaries` | The rules of UAX #29, Section 4.1.1, for the word boundaries (`word-boundary-rule-at`, `word-boundary-p`), where rule WB4 ignores the code points whose `Word_Break` is `Extend`, `Format` or `ZWJ` except after the start of the text, `CR`, `LF` and `Newline` (`wb4-skip-before`, `wb4-skip-after`), and the words of a list of code points (`words`), with the proofs that no word is empty, that the words put together are the list, and that the words are the pieces between the positions whose rules make a boundary; the sample sentence of UAX #29, Figure 1, as an example. |
| `word-boundaries-grapheme-clusters` | The proof that a word boundary is a boundary of the legacy grapheme clusters except where rule GB12 or GB13 applies, and of the extended grapheme clusters except where rule GB9a, GB9b, GB9c, GB12 or GB13 applies, with texts that have a word boundary inside a grapheme cluster of each variant, although UAX #29, Section 6.1, says that the word boundaries never fall inside grapheme clusters; and a text with U+21AE whose words are not those of its NFD. |
| `sentence-break` | `Sentence_Break` (`code-point-sentence-break`), with the ranges of the code points of each value (`sentence-break-ranges`). |
| `sentence-break-derivation` | The proofs that give the code points of each value of `Sentence_Break` but `Other` in terms of other properties: for eleven values, as UAX #29, Table 4, describes them; for `Format`, `OLetter` and `Numeric`, as the data file has them, which is not as the table describes them (`sentence-break-ranges-of-format` and the like, `sentence-break-and-table-4`). |
| `sentence-boundaries` | The rules of UAX #29, Section 5.1.1, for the sentence boundaries (`sentence-boundary-rule-at`, `sentence-boundary-p`), where rule SB5 ignores the code points whose `Sentence_Break` is `Extend` or `Format` except after the start of the text and after a paragraph separator (`sb5-skip-before`), and the sentences of a list of code points (`sentences`), with the proofs that no sentence is empty, that the sentences put together are the list, that the sentences are the pieces between the positions whose rules make a boundary, and that a text without paragraph separators and sentence terminators is one sentence (`has-sentence-ender-p`); the texts of UAX #29, Figures 3 and 4, as examples. |
| `sentence-boundaries-grapheme-clusters` | The proof that a sentence boundary is a boundary of the legacy grapheme clusters except where rule GB9 or GB11 applies, and of the extended grapheme clusters except where rule GB9, GB9a, GB9b or GB11 applies, or rule GB9c in Unicode 18.0.0, with the code points at which the first three exceptions happen and with texts that have a sentence boundary inside a grapheme cluster of each variant, although UAX #29, Section 6.1, says that the sentence boundaries never fall inside grapheme clusters; and a text with a sentence boundary inside a word. |
| `east-asian-width` | `East_Asian_Width` of UAX #11 (`code-point-east-asian-width`), with the proofs, checked on every code point for each version, that the characters with `Emoji_Presentation` other than the regional indicators are wide (ED4), that the regional indicators are neutral, that the private-use characters and U+FFFD are ambiguous, and that the unassigned code points are wide from U+F900 to U+FAFF, from U+20000 to U+2FFFD and from U+30000 to U+3FFFD, and neutral elsewhere (UAX #11, Sections 4.2 and 6.1). |
| `line-break-ambiguous` | The code points whose `Line_Break` is `AI` (`line-break-ambiguous-p`).  The whole property is in `line-break`. |
| `line-break-numeric-quotation` | The code points whose `Line_Break` is `NU` or `QU` (`line-break-numeric-p`, `line-break-quotation-p`), with which UAX #29, Table 4, describes two values of `Sentence_Break`. |
| `display-width` | The width of a character in the columns of a display (`code-point-display-width`), outside and in an East Asian context, by the rules for one character of the Rust crate `unicode-width`, in its versions 0.2.1, 0.2.2 and 0.2.3 for the three versions of Unicode (`display-width-zero-p` and `display-width-ambiguous-p` are two of the rules). |
| `string-display-width` | The width of a string in the columns of a display (`string-display-width`), outside and in an East Asian context, as the same versions of the crate compute it: the state machine of their source code, which reads the string from its end (`string-width-step`, with the states of `string-width-info`), and the sets of characters that the crate has as tables, defined from properties (`code-point-width-info`, `emoji-presentation-start-p`, `text-presentation-start-p`, `ligature-transparent-p`, `transparent-zero-width-p`, `solidus-transparent-p`).  The proofs that a string of one code point has the width of `code-point-width-in-string`, that a string without the code points that can end a special sequence has the sum of the widths of its code points, and that an emoji presentation sequence takes two columns; a string for each case of the documentation of the crate, as examples. |
| `joining-group-alef-lam` | The code points whose `Joining_Group` is `Alef` or `Lam` (`joining-group-alef-p`, `joining-group-lam-p`), which the widths of strings use.  The whole property is in `joining-group`. |
| `joining-type` | `Joining_Type` (`code-point-joining-type`), from `extracted/DerivedJoiningType.txt`. |
| `joining-group` | `Joining_Group` (`code-point-joining-group`), from `ArabicShaping.txt`, with all its groups.  The proofs that the predicates of `joining-group-alef-lam` agree with it, and that a code point that is join-causing or transparent is in no joining group. |
| `line-break` | `Line_Break` (`code-point-line-break`), from `LineBreak.txt`, with all the classes of UAX #14.  The proofs that the predicates of `line-break-ambiguous` and of `line-break-numeric-quotation` agree with it.  The algorithm of UAX #14 is in `line-breaking`. |
| `line-breaking` | The Unicode Line Breaking Algorithm of UAX #14, without tailoring: the classes as rule LB1 resolves them (`line-break-resolved-class`); the units of rules LB9 and LB10, which are a code point with the combining marks and zero width joiners after it, or such marks alone, treated as U+0041 (`line-break-units-before`, `line-break-units-after`); the rules LB4 to LB31, with one predicate for each rule after LB9 (`lb11-p` to `lb30b-p`), in the form of each supported version, where LB12a, LB20a, LB21 and LB21a change; the decision at a position, which is its rule and whether the rule makes a mandatory break, allows a break or allows none (`line-break-decision-at`); and the break opportunities and the mandatory breaks of a text (`line-break-opportunities`, `mandatory-line-breaks`).  The proofs that the mandatory breaks inside a text are after the hard line breaks (`mandatory-line-break-p-inside`), that the combining marks are treated as rules LB9 and LB10 say (`line-break-marks-theorems`), and that no break is allowed before `SP` and `ZW` except after a hard line break, before `WJ` except after a hard line break or after `ZW SP*`, and after `WJ`, `GL` and `ZWJ` (`line-break-required-theorems`).  Examples from UAX #14, and texts that are broken differently in different versions (`line-breaking-examples`). |
| `line-breaking-grapheme-clusters` | Texts of two code points that are one grapheme cluster and that the rules of UAX #14 allow to break: a space and a combining mark (UAX #14, Section 8.2, Example 6), an ideograph and U+0E33, and the letter `a` and an emoji modifier (`line-breaks-and-grapheme-clusters-examples`). |
| `vertical-orientation` | `Vertical_Orientation` of UAX #50 (`code-point-vertical-orientation`), and the orientation of a grapheme cluster (`vertical-orientation-of-cluster`, UAX #50, Section 3.2.1). |
| `grapheme-link` | `Grapheme_Link` (`grapheme-link-p`), which is deprecated, with the proof that its code points are those whose `Canonical_Combining_Class` is 9. |
| `case-sensitive` | The property `Case_Sensitive` of ICU (`case-sensitive-p`): the code points that a case mapping or a case folding changes, and those that are in the mappings of such code points (`case-mapping-changes`).  The set is computed when the book is certified, with a witness for each of its code points (`case-sensitive-witness`); the proofs that it has exactly those code points. |
| `joining-control-contexts` | The conditions A1, A2 and B of UTS #39, Section 3.1.1.1, on the joining controls ZWNJ and ZWJ in identifiers (`zwnj-rule-a1-p`, `zwnj-rule-a2-p`, `zwj-rule-b-p`, and `joining-controls-allowed-p` for a list of code points), with A1 as each revision for a supported version gives it; the rules CONTEXTJ of RFC 5892, Appendix A (`contextj-p`); the proofs that A1 implies them and that, under B, they hold exactly when the code point before the ZWJ has the class Virama; identifiers that satisfy A2 or B and not the rules CONTEXTJ; and the examples of the specification. |
| `bidi-controls` | `Bidi_Control`, and the explicit directional formatting characters with their `Bidi_Class`. |
| `bidi-class` | `Bidi_Class` in full (`code-point-bidi-class`), and the proof that it agrees with the table of the explicit formatting classes of `bidi-controls`. |
| `bidi-brackets` | `Bidi_Paired_Bracket_Type` and `Bidi_Paired_Bracket` (`code-point-bidi-bracket`), with the proof that each paired bracket is the partner of its partner.  `Bidi_Paired_Bracket_Type` alone, for every code point, as a type of three values (`code-point-bidi-paired-bracket-type`), and the ranges of the code points of a value (`bidi-paired-bracket-type-ranges`); `Bidi_Paired_Bracket` alone, the other bracket of the pair (`code-point-bidi-paired-bracket`). |
| `bidi-mirroring` | `Bidi_Mirrored` (`bidi-mirrored-p`) and `Bidi_Mirroring_Glyph` (`code-point-bidi-mirroring-glyph`), and the replacement of a code point by its mirroring glyph, if it has one, which is how `bidi-display` applies rule L4 of UAX #9 (`bidi-mirror-code-point`, `bidi-mirror-code-points`), with the proofs that the mirroring glyph of a mirroring glyph is the first code point, that the partner of a paired bracket is its mirroring glyph, that a mirroring glyph is a scalar value, that a code point with a mirroring glyph, its mirroring glyph and every paired bracket have `Bidi_Mirrored`, that a code point with `Bidi_Mirrored` has the bidirectional class `ON` and is assigned, and that an assigned code point has `Bidi_Mirrored` in a later version exactly when it has it in the earlier one. |
| `bidirectional-algorithm` | The Unicode Bidirectional Algorithm of UAX #9: the resolved levels of a list of code points (`bidi-levels`), the order in which it is displayed (`bidi-display-order`), and the whole text as it is displayed (`bidi-display`).  It loads the seven books of the rules and the five books of theorems, below. |
| `bidi-characters` | What the algorithm looks at in a character (the type `bidi-char`), the direction of a paragraph, and rules P2 and P3.  The proof that every paired bracket has the class `ON`. |
| `bidi-explicit-levels` | Rules X1 to X8: the levels and the overrides that the explicit formatting characters give. |
| `bidi-weak-types` | Rules W1 to W7. |
| `bidi-neutral-types` | The bracket pairs of UAX #9 (BD16) and rules N0 to N2. |
| `bidi-resolved-levels` | Rules X9 and X10 (the isolating run sequences), I1, I2 and L1: the resolved levels of a paragraph (`bidi-paragraph-levels`). |
| `bidi-reordering` | Rules P1 and L2, and the functions `bidi-levels` and `bidi-display-order` on lists of code points. |
| `bidi-lines` | A paragraph that is displayed on several lines: rules L1 and L2 on a line given by the positions at which it starts and ends in its paragraph (`bidi-line-levels`, `bidi-line-order`, and `bidi-levels-of-line` and `bidi-display-order-of-line` on code points).  The proofs that the line that is the whole paragraph gives the levels and the order of the paragraph on one line, and that on any line a character that is not a separator, white space or an isolate formatting character has the level that it has when the paragraph is on one line. |
| `bidi-display` | The whole text as it is displayed, with the characters that rule X9 removes (UAX #9, Section 5.2), rule L3 and rule L4: the characters in the order of display with their levels (`bidi-arrange`), and the code points after mirroring (`bidi-display`).  The proofs that the text is only rearranged before rule L4, and that it keeps its length. |
| `bidi-rearrangement` | The proof that the order of display is a permutation of the positions of the characters that have a level. |
| `bidi-reordering-pairs` | Rule L2 for two characters at a time: of two characters that have a level, the first one in the text is displayed before the other one exactly when the lowest level from the one to the other is even (`bidi-lowest-level-between`, `bidi-displayed-before-p`, `bidi-displayed-before-p-of-bidi-order-of-levels`). |
| `bidi-boundary-neutrals` | The characters of the bidirectional class `BN` (Boundary Neutral), such as U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER, do not change what the algorithm does with the other characters.  Rule X9 removes them, and the rules before it see them; the theorems say that the paragraph embedding level of a paragraph is that of the paragraph without them (`bidi-remove-boundary-neutrals`), that each other character has the same level in both (`bidi-restore-boundary-neutrals`), and that the order of display is the order of the shorter paragraph with each position replaced by the position of the same character (`bidi-positions-without-boundary-neutrals`, `bidi-original-positions`).  The same is proved for a text of several paragraphs, for a text that is a part of a longer one, and for a list of code points (`bidi-boundary-neutrals-theorems`). |
| `bidi-bracket-pair-directions` | The bracket pairs of a paragraph, each by the positions of its two brackets in the paragraph and with the direction that rule N0 gives it, `L`, `R` or none (`bidi-paragraph-directed-pairs`; the type `directed-bracket-pair`).  UAX #9 does not define these functions, which are this library's own.  They follow the functions of the algorithm step by step, up to rule N0: the direction of one pair (`bidi-n0-pair-direction`), with the theorem that `bidi-n0-pair` gives that direction to the two brackets or changes nothing (`bidi-n0-pair-in-terms-of-direction`); the pairs of one isolating run sequence (`bidi-sequence-directed-pairs`); and the positions of the characters that rule X9 keeps (`bidi-kept-positions`).  Another function says whether the search for the bracket pairs gives up in a sequence of the paragraph, which then has no pair (`bidi-paragraph-bracket-overflow-p`).  The pairs without their directions (`directed-bracket-pair-list-pairs`).  The tests compare the directions with the levels that the algorithm gives the brackets, on 111,111 small paragraphs.  UTS #55, Section 5.2.1, uses the pairs that the rule sets to `R` (`source-code-plain-text-brackets`), and the check of `source-code-plain-text-corrected` uses them all. |
| `bidi-plain-bracket-pairs` | Two theorems about those pairs in a plain paragraph, at any paragraph embedding level (topic `bidi-plain-bracket-pairs`).  A plain paragraph is one isolating run sequence, and a paired bracket has the class `ON`, which rules W1 to W7 do not change.  So the pairs, without their directions, are the bracket pairs of the characters of the paragraph taken as one sequence (`bracket-pairs-of-bidi-paragraph-directed-pairs-when-plain`), and the search gives up in the paragraph exactly when it gives up on those characters (`bidi-paragraph-bracket-overflow-p-when-plain`).  The theorem of `source-code-plain-text-corrected-theorem` about the check of the bracket pairs rests on these two. |
| `bidi-closed-classes` | The paragraphs whose embeddings, overrides and isolates end in the paragraph, given as lists of bidirectional classes (`bidi-closed-classes-p`): rules X1 to X8 find no character of the class `B`, find each character that starts an embedding, an override or an isolate at the embedding level 119 or lower, find for each `PDI` an isolate of the paragraph that it closes, and leave no isolate open at the end.  And the check that the white space and the isolate formatting characters at the end of a paragraph have a given level (`bidi-white-end-at-level-p`).  These are the first two conditions of the theorems of `source-code-ordering-theorem`. |
| `right-to-left-free` | The code points that can make text be displayed from right to left (`right-to-left-code-point-p`), and the lists that have none (`right-to-left-free-p`).  It loads only `bidi-class`. |
| `bidi-left-to-right` | The proofs that a list that satisfies `right-to-left-free-p`, in a paragraph that is not set from right to left, gets only even levels and is displayed as it is stored.  And the proof that a paragraph in which no level is odd is displayed as it is stored, whatever the levels are. |
| `bidi-confinement` | Confinement: a clean cut of a text (`bidi-clean-cut-p`), a text cut into segments whose cuts are all clean (`bidi-confined-p`), and the proofs that such a text is displayed segment by segment and that the two parts of a paragraph joined at a clean cut are each put in the order that they have with their own levels.  Conditions on the segments, on the bidirectional classes and the bracket pairs only, under which a plain text is confined (`bidi-guarded-segments-p`, `bidi-plain-p`). |
| `bidi-guarded-theorem` | The proof that those conditions are enough: a plain text whose segments are guarded is confined (`bidi-confined-p-when-bidi-guarded-segments-p`). |
| `bidi-self-contained` | Two more conditions, on the bracket pairs of the text, under which each segment of a plain text is displayed as it is alone (`bidi-self-contained-segments-p`), and the proof: in a paragraph from left to right, the levels are those of each segment alone, and the display is the display of each segment, one after the other. |
| `bidi-guarded-plain`, `bidi-guarded-weak`, `bidi-guarded-brackets`, `bidi-guarded-neutral` | The steps of those two proofs, which `bidi-guarded-theorem` and `bidi-self-contained` include locally: a plain text is one isolating run sequence, at any paragraph embedding level, and what rule L1 does in it; the invariant of the first proof and rules W1 to W7; facts about the bracket pairs; rules N0 to N2, I1 and I2; and, for the second proof, that each rule does in a stretch of a text what it does to the stretch alone.  Their definitions are for the proofs only; they have comments and no documentation topics, and `top` does not load them.  The books `bidi-plain-bracket-pairs` and `source-code-plain-text-corrected-theorem` include the first and the third locally too. |
| `bidi-insertion` | The functions of the statements of the theorems of `bidi-insertion-theorem`: the characters after which a nonspacing mark can be inserted, which are not paired brackets and have the class `L`, `R`, `AL`, `ON` or `NSM` (`bidi-char-mark-base-p`); the characters that can be inserted after one of those, which are not paired brackets and have the class `NSM` or the class of the character before (`bidi-char-insertable-p`); and a list with an element inserted or repeated (`insert-after-nth`, `dup-nth`). |
| `bidi-insertion-theorem` | The proof that such a character, inserted after such a character, gets the level of that character, and that the other characters keep their levels: the paragraph embedding level does not change, and the levels of the paragraph are the levels before the insertion, with the level of the character before the inserted one repeated (`bidi-paragraph-levels-of-mark-insertion`, `bidi-paragraph-all-levels-of-mark-insertion`). |
| `bidi-insertion-lists`, `bidi-insertion-sequence`, `bidi-insertion-runs`, `bidi-insertion-paragraph` | The steps of that proof, which `bidi-insertion-theorem` includes locally: facts about lists with an element inserted or repeated; rules W1 to I2 on an isolating run sequence; the isolating run sequences of a paragraph; and the other rules.  Their definitions are for the proofs only; they have comments and no documentation topics, and `top` does not load them. |
| `bidi-canonical-equivalence` | The algorithm on canonically equivalent texts.  A code point has the bidirectional class of the first code point of its canonical decomposition, and the other code points of the decomposition have the class `NSM` or that class: for every code point from 18.0.0 on, and for all but three Balinese vowel signs before (`code-point-bidi-class-of-car-of-canonical-decomposition`, `bidi-class-of-balinese-vowel-signs`).  A code point has `Bidi_Mirrored` exactly when the first code point of its canonical decomposition has it, but for six symbols, and no other code point of the decomposition has it (`bidi-mirrored-p-of-car-of-canonical-decomposition`, `bidi-mirrored-of-negated-symbols`).  Two canonically equivalent texts whose displayed texts are not canonically equivalent (`bidi-display-of-canonical-equivalents-example`), and two of which rule L4 changes one and not the other (`bidi-mirroring-of-canonical-equivalents-example`).  Replacing a code point by its mirroring glyph commutes with canonical decomposition for every code point but nine (`decomposition-of-bidi-mirror-code-point`): U+2224 and its mirroring glyph U+2AEE, and seven code points that have no mirroring glyph while the first code point of their canonical decomposition has one, such as U+2241 NOT TILDE (`code-point-bidi-mirroring-glyph-of-car-of-decomposition`, `bidi-mirror-code-points-of-not-tilde`).  Facts about the code points that `bidi-canonical-theorem` uses, each checked on every code point for each version: every non-starter is a combining mark and has no mirroring glyph (`bidi-combining-mark-p-when-not-starter-p`, `code-point-bidi-mirroring-glyph-when-bidi-combining-mark-p`); a paragraph separator is a starter and its own canonical decomposition, and no other canonical decomposition has one (`starter-p-when-paragraph-separator`, `decomposition-when-paragraph-separator`, `paragraph-separator-when-in-decomposition`); the canonical decomposition of a code point is, to the algorithm, a character like the code point followed by characters that can be inserted after it, for every code point from 18.0.0 on and for all but the three Balinese vowel signs before (`bidi-decomposition-insertable-p-when-not-balinese`, `bidi-decompositions-insertable-p-when-not-balinese`); and a code point at a right-to-left level is displayed as its canonical decomposition is, except for the precomposed Hangul syllables, three vowel signs of Kirat Rai, and the eight of the nine code points above that have a canonical decomposition (`bidi-right-to-left-decomposition-p-in-terms-of-exceptions`).  Two more examples: U+05D0 HEBREW LETTER ALEF followed by U+1B3B BALINESE VOWEL SIGN RA REPA TEDUNG or by its canonical decomposition, which a paragraph from right to left displays in canonically equivalent ways only from 18.0.0 on (`bidi-balinese-canonical-equivalents-example`); and U+202E RIGHT-TO-LEFT OVERRIDE followed by U+AC00 HANGUL SYLLABLE GA or by its two jamo, which rule L2 reverses (`bidi-hangul-canonical-equivalents-example`). |
| `bidi-canonical-theorem` | The proof that the algorithm displays canonically equivalent texts in canonically equivalent ways when both meet three conditions (`bidi-canonical-conditions-p`, `bidi-display-of-nfd`, `bidi-display-of-canonical-equivalents`): every non-starter of the text in NFD has the class `NSM` (`bidi-non-starters-nonspacing-p`); the canonical decomposition of each code point of the text is, to the algorithm, a character like the code point followed by characters that can be inserted after it (`bidi-decompositions-insertable-p`), which holds of every text from 18.0.0 on and, before, of every text without U+1B3B, U+1B3D and U+1B43; and every character that the algorithm displays at a right-to-left level is displayed as its canonical decomposition is (`bidi-right-to-left-decompositions-p`).  For each condition, two canonically equivalent texts that meet the other two and that are not displayed in canonically equivalent ways: the texts of the four examples of `bidi-canonical-equivalence` (`bidi-canonical-conditions-of-examples`). |
| `bidi-insertion-display`, `bidi-canonical-paragraph` | The steps of that proof, which `bidi-canonical-theorem` includes locally: rules L2 and L3 on the positions of a paragraph, with the proof that a character inserted right after another one, at its level, is displayed right after it when it is a combining mark or its level is even; and the theorem for one paragraph, in two steps: each code point replaced by its canonical decomposition, then the code points put in canonical order.  Their definitions are for the proofs only; they have comments and no documentation topics, and `top` does not load them. |
| `bidi-rule` | The Bidi Rule for a label of a domain name (RFC 5893, Section 2, which UTS #46 applies with its option `CheckBidi`), as it is written: `bidi-rule-p` for a label and `bidi-rule-domain-name-p` for a domain name.  And two rules derived from it, which are of this library and not of a specification: a strict one (`bidi-rule-strict-p`), and a wide one for names that may begin or end with punctuation (`bidi-rule-wide-p`).  The predicates look only at `Bidi_Class` and `Bidi_Paired_Bracket_Type`, and the book does not load the algorithm.  With the proofs that the two ways in which the RFC says what a right-to-left label is agree under the rule, that a left-to-right label or name has no right-to-left character, and that the wide rule extends the strict one.  That the wide rule keeps two names from being displayed alike in a paragraph from left to right, and that the strict rule does in paragraphs of any direction, are proved in the books of the next rows. |
| `bidi-rule-display` | How a name that satisfies the wide rule is displayed in a paragraph from left to right, computed without the rules of the algorithm (`bidi-name-display`): the name has three parts, the middle one goes from its first right-to-left letter to its last letter, digit or closing bracket of a pair with a letter or digit inside, and its clusters (a character with the marks after it) are displayed from right to left except that each number keeps its order.  And the way back from a display to the name (`bidi-name-read`), with the proof that it undoes the first function for every name that satisfies the wide rule, so that this display is different for different names.  The book also has the levels of such a name, computed in the same way (`bidi-name-levels`).  It loads the rules of the algorithm up to the bracket pairs, not the rest. |
| `bidi-rule-display-weak` | The classes that rules W1 to W7 give to the characters of a name that satisfies the wide rule and has a right-to-left letter or an Arabic digit, in a paragraph from left to right, computed cluster by cluster without those rules (`bidi-clusters-weak-classes`), and the proof that the rules give them.  They give the same classes in a paragraph from right to left when the name does not start with a mark; that is proved too. |
| `bidi-rule-display-levels` | The proof that the algorithm gives such a name the levels of `bidi-name-levels`: rule N0 on the bracket pairs, rules N1 and N2, the implicit levels and rule L1, after the weak rules of the row above.  It uses a theorem of `bidi-guarded-brackets`: no two bracket pairs cross.  And the proof that in a paragraph from right to left such a name, when it does not start with a mark, gets the levels of `bidi-middle-levels` for the whole name: no character has level 0. |
| `bidi-rule-display-order` | The proof that, with those levels, rules L2 to L4 give the display of `bidi-name-display`. |
| `bidi-mark-class` | A fact about the data for that proof, checked for each version by computing with lists of ranges: a code point whose class is not `L` is a combining mark for rule L3 exactly when its class is `NSM`. |
| `bidi-rule-left-to-right-label` | The proof that a left-to-right label that satisfies the strict rule gets level 2 for each of its characters in a paragraph from right to left. |
| `bidi-rule-display-theorem` | The theorems that the rows above lead to.  In a paragraph from left to right, the algorithm displays a name that satisfies the wide rule as `bidi-name-display` says, and no two such names are displayed alike.  In a paragraph of any direction, the algorithm displays a label that satisfies the strict rule as `bidi-name-display` says, and no two such labels are displayed alike. |
| `punycode` | Punycode, RFC 3492 (`punycode-encode`, `punycode-decode`), with integers of any size: decoding fails on a value that is not a scalar value, and encoding fails on a surrogate.  The samples (A), (B) and (L) of RFC 3492, Section 7.1, and the labels of the examples of UTS #46, Table 2 (`punycode-examples`). |
| `idna-mapping-table` | The IDNA Mapping Table of UTS #46, Section 5: the Status of a code point (`code-point-idna-status`), from `IdnaMappingTable.txt`, and its Mapping (`code-point-idna-mapping`), which is the base mapping of Section 6, Step 1, made from `NFKC_Casefold` (`idna-base-mapping`); the generator checks that the Mapping of the file is that.  The proof that only the code points whose Status is `disallowed` change Status or Mapping from one supported version to a later one (`idna-mapping-table-stability`), and the examples of Section 5. |
| `idna` | Unicode IDNA Compatibility Processing, UTS #46: the options (`idna-options`); the errors, as the status codes of `IdnaTestV2.txt` (`idna-error-p`); the processing of Section 4 (`idna-process`), with the steps Map, Normalize, Break and Convert/Validate and the validity criteria of Section 4.1 (`idna-label-errors`); ToUnicode and ToASCII (`idna-to-unicode`, `idna-to-ascii`).  The proofs that the errors of the rules CONTEXTJ and of the Bidi Rule are recorded exactly when `contextj-p` and `bidi-rule-p` fail, that ToASCII gives a string of ASCII unless it records the error `A3` of Punycode (`idna-theorems`), and that the option `IgnoreInvalidPunycode` changes neither the output nor whether there is an error (`idna-ignore-invalid-punycode`).  The examples of UTS #46, Table 2 (`idna-examples`). |
| `ducet` | The Default Unicode Collation Element Table of UTS #10, for each supported version: its mappings (`ducet-mappings`), as a table (`ducet-table`), and its lines `@implicitweights` (`ducet-implicit-weights`).  The well-formedness conditions WF1 to WF5 of UTS #10, Section 5, checked by evaluation (`ducet-wf1` to `ducet-wf5`): WF1 holds but for the exception of Section 9.2, and WF5 from 18.0.0 on (`ducet-well-formedness`). |
| `collation` | The Unicode Collation Algorithm, UTS #10: the options (`collation-options`); the collation elements of a string in NFD, with the longest contiguous and the discontiguous matches of the contractions (`collation-element-array`) and the implicit weights (`implicit-collation-elements`); the options for the variable collation elements (`collation-element-weights`); the sort keys, with a maximum level, the backward secondary weights and the identical level (`collation-sort-key`); and their comparison (`sort-key-compare`, `collation-compare`).  The proofs that the comparison of sort keys is a total order, that canonical equivalents compare as equal and that with the identical level only they do (`collation-theorems`), and the check that each mapping of the DUCET whose code points are not in NFD has the collation elements of their NFD (`ducet-consistent-with-nfd`).  The examples of UTS #10, Figure 3 and Tables 5 and 12, and the backward secondary weights of strings with U+FFFE, which UCA 18.0 changed (`collation-examples`). |
| `emoji` | `Emoji`, `Emoji_Presentation`, `Emoji_Modifier`, `Emoji_Modifier_Base`, `Emoji_Component`, `Extended_Pictographic` and `Regional_Indicator`, with how they contain each other. |
| `decimal-digits` | The decimal digits and their values (`decimal-digit-value`), with the proof that the digits of a system are ten consecutive code points with the values 0 to 9. |
| `numeric` | `Numeric_Type` (`code-point-numeric-type`) and `Numeric_Value` (`code-point-numeric-value`, a rational number or `nil`), from `extracted/DerivedNumericType.txt` and `extracted/DerivedNumericValues.txt`.  The proofs that a code point has a value exactly when its type is not `None`, that the type is `Decimal` exactly for the decimal digits, with the same value, that the value of a `Digit` is a whole number from 0 to 9, that a code point whose `General_Category` is `Nd`, `Nl` or `No` has a type other than `None`, that the code points of `Digit` are the same in every version, and that a code point whose type is not `None` keeps its type in later versions, and its value but for U+5146.  Also the ranges of the code points that have a given value, or that have none (`numeric-value-ranges`). |
| `blocks` | `Block` (`code-point-block`), with the proof that a block is one range and that a block of a version is the same block in every later version. |
| `jamo-short-names` | `Jamo_Short_Name` (`jamo-short-name`), from `Jamo.txt`: the short names of the 67 conjoining jamo, which are the same in the three versions, and the ranges of the code points that have a short name (`jamo-short-name-ranges`).  A book of its own, so that a book that needs this property does not load the tables of the names. |
| `names` | `Name` (`code-point-name`): the names that are listed one by one, the names of the Hangul syllables, which are made from `Jamo_Short_Name` (book `jamo-short-names`), and the names that end in the code point.  The code point with a given name (`name-code-point`).  The loose matching of names of UAX #44 (`name-loose-key`, `loose-name-code-point`).  The proofs that the two functions between code points and names undo each other, that no two names match loosely, that a name is made of capital letters, digits, spaces and hyphens, that the code points without a name are those whose `General_Category` is `Cc`, `Cs`, `Co` or `Cn`, and that a name is the same in every later version. |
| `name-aliases` | `Name_Alias` (`code-point-name-aliases`): the aliases of the names, each with its type, which is one of correction, control, alternate, figment and abbreviation.  The code point of which a string is an alias (`name-alias-code-point`), or the name or an alias (`name-or-alias-code-point`), and the same by loose matching (`loose-name-alias-code-point`, `loose-name-or-alias-code-point`).  The proofs that an alias gives its code point back, that no alias matches a name or another alias loosely, that an alias is written like a name, and that an alias of a version is an alias in every later version. |
| `property-alias-tables` | The types of the tables of the aliases of the properties and of their values: a line of a file of aliases is a list of strings (`alias-line`, `alias-line-list`). |
| `property-aliases` | The aliases of the properties and of the values of the enumerated, catalog and binary properties (UAX #44, Section 5.8): the lines of `PropertyAliases.txt` and `PropertyValueAliases.txt` for each version (`property-alias-lines`, `property-value-alias-lines`, `property-values`), with the short and the long name of a value (`property-value-short-name`, `property-value-long-name`).  The loose matching of symbolic values (UAX #44, Section 5.9.3, rule UAX44-LM3): the key of a string without regard to case, white space, underscores, hyphens and an initial `is` (`symbolic-value-loose-key`, `symbolic-values-match-loosely-p`), and the key without the rule for `is` (`symbolic-value-key`).  A property from one of its aliases, exactly or loosely (`property-with-alias`, `property-with-loose-alias`), and a value of a property from one of its aliases, exactly, loosely, or loosely without the rule for `is` (`property-value-with-alias`, `property-value-with-loose-alias`, `property-value-with-alias-key`).  The proofs, checked on every line for each version, that every alias of a property finds that property under the loose matching, and every alias of a value of a property finds that value (`property-with-loose-alias-of-alias`, `property-value-with-loose-alias-of-alias`), which is the uniqueness that UAX #44 states; and that five aliases of values start with `is` (`value-aliases-with-initial-is-of-property-value-alias-lines`).  The matching of numeric values (UAX #44, Section 5.9.1, rule UAX44-LM1): the number that a numeral stands for (`numeral-value`), where a numeral is decimal digits, alone, with a full stop and more digits, or with a slash and more digits for a fraction, each with or without a hyphen-minus before it, so that `01.00` is 1 and `10/6` is 5/3 as in the examples of the rule; and the numerals that stand for the same number (`numerals-match-p`). |
| `named-sequences` | The named sequences of `NamedSequences.txt` (`named-sequence-table`): the sequence with a given name (`named-sequence-code-points`), the same by loose matching (`loose-named-sequence-code-points`), and the name of a sequence (`named-sequence-name`).  The proofs that the functions undo each other, that no name of a sequence matches loosely the name or an alias of a character or the name of another sequence, that a named sequence has at least two code points, which are assigned scalar values, and that a name of a sequence in a version names the same sequence in every later version. |
| `code-point-types` | The seven basic types of code points of the Unicode Standard (`code-point-basic-type`): graphic, format, control, private-use, surrogate, noncharacter and reserved; and the code points of a type as a list of ranges (`basic-type-ranges`).  The proofs of which code points are the control codes, the private-use code points, the surrogates and the noncharacters, and that a code point that is not reserved has the same type in every later version. |
| `escaped-code-points` | The code points that a display for programmers writes as escapes (`escaped-code-point-p`, `escaped-code-point-ranges`): those that are not printable (`printable-code-point-p`: U+0020, and the graphic code points other than the space separators) and those with `Grapheme_Extend`.  The proofs that up to U+007F the printable code points are U+0020 to U+007E, and that no code point below U+0300 has `Grapheme_Extend`. |
| `code-point-labels` | The labels of the code points that have no name, such as `control-0009` (`code-point-label`); a name or a label for every code point (`code-point-name-or-label`); and the code point that has a label (`label-code-point`, `loose-label-code-point`).  The proofs that every code point has a name or a label and not both, that a label gives its code point back, that no label matches a name or an alias loosely, and that no two code points have the same name or label. |
| `default-ignorable` | `Default_Ignorable_Code_Point` and `Other_Default_Ignorable_Code_Point` (`default-ignorable-p`, `other-default-ignorable-p`), and the removal of the code points that have the first from a list (`remove-default-ignorable`). |
| `variation-selectors` | `Variation_Selector`. |
| `join-controls` | `Join_Control`: the zero width joiner and non-joiner. |
| `noncharacters` | `Noncharacter_Code_Point`, with the proof that the tables are the 66 code points that the standard describes. |
| `deprecated` | `Deprecated`. |
| `prepended-concatenation-marks` | `Prepended_Concatenation_Mark`. |
| `property-relations` | Theorems that relate properties to each other: a code point that is not a starter is a mark; variation selectors are nonspacing marks; bidirectional controls, join controls and variation selectors are default ignorable; noncharacters are unassigned; `Pattern_Syntax` is disjoint from `Pattern_White_Space`, and both are disjoint from `XID_Continue`; `ID_Start` and `ID_Continue` are what UAX #31 derives them from, and the exception of that derivation for `Pattern_Syntax` and `Pattern_White_Space` takes out U+2E2F alone; the script is `Unknown` exactly for the unassigned, private-use and surrogate code points; the decimal digits are the code points of category `Nd`; what the identifier types say about other properties; `Default_Ignorable_Code_Point` is what `DerivedCoreProperties.txt` derives it from (`default-ignorable-p-in-terms-of-other-properties`); `Hex_Digit` is `ASCII_Hex_Digit` and the code points whose `Decomposition_Type` is `Wide` and whose mapping is a code point of `ASCII_Hex_Digit` (`hex-digit-p-in-terms-of-decomposition`); a code point that has `Unified_Ideograph` has no decomposition mapping, and an ideographic code point that has a mapping is mapped to one code point that has `Unified_Ideograph`; the compatibility property `word` of UTS #18 and `ID_Continue` differ on 162 code points, the same in every supported version (`has-compatibility-property-p-of-word-in-terms-of-id-continue-p`), the standard `digit` is the decimal digits, and `blank` is the code points of `White_Space` that are not a newline sequence; and more. |
| `hangul` | The arithmetic decomposition and composition of Hangul syllables. |
| `combining-classes` | `Canonical_Combining_Class` (`canonical-combining-class`), with the proofs that a class is at most 254 and is 0 below U+0300, and the ranges of the code points of a class (`canonical-combining-class-ranges`). |
| `decompositions` | `Decomposition_Mapping`, and the full canonical and compatibility decompositions. |
| `decomposition-type` | `Decomposition_Type` (`code-point-decomposition-type`), from `extracted/DerivedDecompositionType.txt`, with the proofs that the type is `None` exactly when the code point has no decomposition mapping and `Canonical` exactly when the mapping is canonical, and that the type and the mapping of an assigned code point are the same in every later version. |
| `decomposition-constraints` | The proofs of four rows of the table of Property Value Stability: the decomposition mappings and the full decompositions are in canonical order; a canonical mapping has one or two code points; the second of two has no canonical mapping; the first of two is a starter, but for U+0344, U+0F73, U+0F75 and U+0F81; and a code point whose combining class is not 0 has the `General_Category` `Mn` or `Mc`. |
| `code-unit-offsets` | The number of code units of a code point and of a list in UTF-8 and in UTF-16 (`utf-8-length`, `utf-8-list-length`, `utf-16-length`, `utf-16-list-length`), proved to be the lengths of what the encoders give, and the same for an encoding form that is an argument (`code-unit-length`, `code-unit-count`, with the type `encoding-form`).  The offset, in code units, of a position of a text, which counts code points (`code-unit-offset`), and the position of an offset, if it is that of a position and not inside the code units of a code point (`code-unit-offset-position`), with the proofs that the offsets grow with the positions and that the two functions are inverses of each other.  The proof that, in the UTF-8 encoding of a list of scalar values, the code point boundaries of `utf-8-substitution`, which are defined on the bytes, are the offsets of the positions of the list (`utf-8-code-point-boundary-p-is-code-unit-offset-position`). |
| `expansion-factors` | The proof that case folding makes no list more than three times as long, in code points, in UTF-8 and in UTF-16.  The proof, for each code point alone, of how much longer each normalization form can make it: 3 times for NFC in the three encoding forms; for NFD, 4 code points, 3 times in UTF-8 and 4 times in UTF-16; for NFKC and NFKD, 18 code points, 11 times in UTF-8 and 18 times in UTF-16; with a code point that reaches each factor. |
| `nfc-text-expansion` | The proof that NFC makes no list more than three times as long, in code points, in UTF-8 and in UTF-16 (`len-of-nfc-upper-bound`, `utf-8-list-length-of-nfc-upper-bound`, `utf-16-list-length-of-nfc-upper-bound`): composition never makes two code points longer, the canonical decomposition of a code point is at most three times as long except for 36 Greek code points, and for those NFC always composes the vowel of the decomposition with the first mark. |
| `compositions` | `Full_Composition_Exclusion`, and the pairs that compose. |
| `composition-exclusions` | `Composition_Exclusion` (`composition-exclusion-p`), from `CompositionExclusions.txt`, and the proof that `Full_Composition_Exclusion` is what UAX #44, Section 5.1, derives it from: the code points of `Composition_Exclusion`, the singleton decompositions (`singleton-decomposition-p`) and the non-starter decompositions (`non-starter-decomposition-p`) (`full-composition-exclusion-p-in-terms-of-composition-exclusion-p`).  The non-starter decompositions are those of U+0344, U+0F73, U+0F75 and U+0F81, and a code point of `Composition_Exclusion` is a starter whose canonical decomposition mapping has two code points, the first of which is a starter.  Checked on every code point, for each version. |
| `normalization` | The canonical ordering and composition algorithms; `nfd`, `nfc`, `nfkd`, `nfkc`; `nfd-memberp`, `nfc-memberp`, `nfkd-memberp`, `nfkc-memberp`; `canonical-equivalent-p`, `compatibility-equivalent-p`.  The proof that canonical composition keeps a list in canonical order, so that text in any of the four forms is in canonical order. |
| `composing-pairs` | The code points that compose with a code point after them (`composes-with-following-p`) and those that compose with a code point before them (`composes-with-previous-p`); the type of sets of code points. |
| `normalization-inert` | `normalization-inert-p`: a starter with no decomposition that composes with nothing.  The proof that each of the four forms normalizes separately what is before and what is after such a code point, and leaves it as it is.  Which ASCII code points are inert; `Pattern_White_Space` code points are. |
| `segment-starter` | The property `Segment_Starter` of ICU (`segment-starter-p`): the starters that no canonical decomposition has after its first code point (`decomposition-trailer-p`, with a witness for each such code point, `decomposition-trailer-witness`).  The proofs that the set of those code points is exact, and that a segment starter does not compose with a code point before it. |
| `normalization-form-inert` | The properties `NFD_Inert`, `NFC_Inert`, `NFKD_Inert` and `NFKC_Inert` of ICU (`nfd-inert-p`, `nfc-inert-p`, `nfkd-inert-p`, `nfkc-inert-p`).  The proofs that NFD and NFKD normalize separately what is before and what is after a code point that is inert under them, and leave it as it is; that NFC and NFKC normalize separately what is before a code point that is inert under them; that NFC does the same as NFD around a code point that is inert under both; and that the code points that are inert under NFKD and NFKC are those of `normalization-inert-p`. |
| `normalization-stable` | The code points that are stable under each normalization form (UAX #15, Section 9.1: `nfd-stable-p`, `nfc-stable-p`, `nfkd-stable-p`, `nfkc-stable-p`), defined with quantifiers: the form leaves the code point as it is, and normalizes the text before it and the text after it apart.  The proofs that NFC and NFKC normalize separately what is after a code point that is inert under them and leave it as it is, and that the code points that are stable under a form are exactly those that are inert under it. |
| `normalization-members` | Which code points can occur in a normalization form of a list: for an inert ASCII code point, exactly when it occurs in NFD and in NFC; and the proof that NFC brings in no ASCII code point, with three exceptions. |
| `normalization-substrings` | The proof that every part of a list in one of the four forms is in that form (UAX #15, Section 1.4, calls this closed under substringing): for two lists one after the other, for the first code points of a list (`take`), and for the rest of it (`nthcdr`). |
| `stream-safe` | The Stream-Safe Text Format (`stream-safe-p`) and the Stream-Safe Text Process (`stream-safe-process`) of UAX #15, with the proof that the process gives text in the format, leaves text in the format unchanged, and keeps text in each of the four normalization forms in its form, and that normalizing does not change whether text is in the format. |
| `normalization-across-versions` | The proof that the four normalization forms of a list of code points that are assigned in a version are the same in every later version (the normalization stability of the Unicode Standard), and so are the combining class and the decompositions of an assigned code point, and what two assigned code points compose to.  The same for the Stream-Safe Text Format and Process, and for the quick check properties. |
| `identifier-closure` | The proof that the four normalization forms take identifiers to identifiers, also when the identifier starts with `$` or `_`; a canonical equivalent of an identifier is an identifier. The proof that `XID_Start` and `XID_Continue` are `ID_Start` and `ID_Continue` less the code points whose NFKC form is not made of code points that have those (`xid-derivation`). The examples of UAX #31, Table 8: code points that are in no identifier and whose forms in NFKC and NFKD are made of identifier characters (`reverse-normalization-closure`). |
| `identifier-comparison` | The comparison of identifiers of UAX #31, Section 5: equivalent identifiers under a normalization form and under simple or full case folding (UAX31-R4 and UAX31-R5: `equivalent-normalized-identifiers-p`, `equivalent-case-insensitive-identifiers-p`), and the identifiers that are allowed when the others are filtered out (UAX31-R6 and UAX31-R7: `filtered-normalized-identifier-p`, `filtered-case-insensitive-identifier-p`).  The proofs that the equivalent identifiers under NFC or NFD are the canonical equivalents, and under NFKC or NFKD the compatibility equivalents; that the form of a default identifier is allowed; and that full case folding leaves a list unchanged exactly when the list has no code point with `Changes_When_Casefolded` and none of 24 others (`changes-when-casefolded-exceptions`). |
| `identifier-case-closure` | The proof that the lowercase, the uppercase and the case folding, full or simple, of an XID identifier are XID identifiers (UAX #31, Section 5.1.3, Figure 6), and that U+0345 is the only code point without `XID_Start` whose uppercase or case folding is an identifier. |
| `hashtag-identifiers` | Hashtag identifiers (UAX31-D2 and UAX31-R8-1: `hashtag-identifier-p`) and their comparison by toNFKC_Casefold (`hashtag-identifiers-match-p`); the proof that the three code points that start one are those whose NFKD form is the number sign; and a hashtag identifier of 16.0.0 that is not one in 17.0.0. |
| `compatibility-properties` | The compatibility properties of regular expressions (UTS #18, Annex C): the thirteen classes `alpha`, `lower`, `upper`, `punct`, `digit`, `xdigit`, `alnum`, `space`, `blank`, `cntrl`, `graph`, `print` and `word`, in the Standard and in the POSIX Compatible variants, as a predicate (`has-compatibility-property-p`) and as ranges (`compatibility-property-ranges`), with the proof that the two agree.  The relations that POSIX requires among its classes (`compatibility-properties-exclusive-p`, `compatibility-property-included-p`), proved of both variants; the ASCII characters of each property (`compatibility-property-ascii-ranges`), which in the POSIX Compatible variant are the classes of the POSIX locale; the longer formulation of `blank`; and the class of the word characters of the simple word boundaries (UTS #18, RL1.4: `simple-word-character-p`). |
| `simple-loose-matches` | The simple loose matches of UTS #18, RL1.5: the code points that match a code point without regard to case (`simple-case-equivalent-p`, `simple-case-equivalents`), at most four in the supported versions; the strings that match (`simple-loose-match-p`); the closure of a set of code points under case (`ranges-simple-case-closure`, `simple-case-closed-p`); and the proofs that eleven of the thirteen compatibility properties are closed in both variants, that `lower` and `upper` are not, and that the example of UTS #18, Section 1.5, a set of 133 code points whose closure has 140, holds in the supported versions. |
| `line-boundaries` | The newline sequences and the logical lines of UTS #18, Section 1.6: the seven code points that are a newline sequence by themselves (`newline-character-p`), the newline sequence at the start of a text, in which a carriage return followed by a line feed is one sequence (`newline-sequence-length`), their number in a text (`newline-sequence-count`) and the lines between them (`logical-lines`).  It loads no table. |
| `property-classes` | The sets of code points that a character class of a regular expression gives by the name of a property (UTS #18, Section 1.2.4 and RL1.2): a value of `General_Category` or one of its groups (`general-category-value-ranges`), a value of `Script` or of `Script_Extensions` (`script-value-ranges`), the 67 binary properties of `PropertyAliases.txt` that the library has, and `Any`, `ASCII` and `Assigned` (`binary-property-ranges`), a value of `Age`, which stands for the code points of that version or of an older one (UTS #18, Section 1.2.7; `age-value-ranges`), a value of `Block` (UTS #18, Section 1.2.8; `block-value-ranges`), a value of one of twenty enumerated properties: `Bidi_Class`, `Bidi_Paired_Bracket_Type`, `Decomposition_Type`, `East_Asian_Width`, `Grapheme_Cluster_Break`, `Hangul_Syllable_Type`, `Indic_Conjunct_Break`, `Indic_Positional_Category`, `Indic_Syllabic_Category`, `Joining_Group`, `Joining_Type`, `Line_Break`, the four quick checks of normalization from `NFC_Quick_Check` to `NFKD_Quick_Check`, `Numeric_Type`, `Sentence_Break`, `Vertical_Orientation` and `Word_Break` (for example `line-break-value-ranges`; one macro, `def-property-value-names`, defines the functions and the theorems of each from the type of the values, without a table of its own, also when several properties have one type, as the quick checks have), a value of `Canonical_Combining_Class`, which is a number from 0 to 254 written as a numeral, such as `230`, `0230` and `230.0`, or a symbolic alias of the file, such as `Above` (`canonical-combining-class-value-ranges`), a value of `Jamo_Short_Name` (`jamo-short-name-value-ranges`), a value of `Numeric_Value`, which is a number written as a numeral, such as `1/2` and `0.5`, or `NaN` for the code points without a value (`numeric-value-value-ranges`), a name, an alias or a label of a code point for `Name`, as UTS #18, Section 2.5, has it, and an alias for `Name_Alias` (`name-value-ranges`, `name-alias-value-ranges`), and a value of `Identifier_Status` or of `Identifier_Type`, the two properties of UTS #39, which are not in the files of aliases (`identifier-status-value-ranges`, `identifier-type-value-ranges`); `\p{name}` (`property-name-ranges`) and `\p{name=value}` (`property-value-ranges`).  The names match loosely, by the aliases of `property-aliases`.  Theorems: the binary properties of the file are those 67 and six that the library does not have (`binary-properties-of-the-file`); the name of a version gives the code points of `age-at-most-p`; the name of a value of one of the twenty properties gives the code points that have the value (for the line breaking class `HH` and the joining group `Thin_Noon`, from 17.0.0 on; for the ten joining groups whose names start with `Crown`, in 18.0.0; and not for the value `Maybe` of the quick checks of the two decompositions, which the file does not have), and the four values of `Grapheme_Cluster_Break` and of `Word_Break` that are in the file and that no code point has give the empty set; a numeral for a number from 0 to 254 gives the code points of that combining class, and every symbolic alias of a line of the file for `ccc` stands for the number of the line (`canonical-combining-class-lines-have-classes`); the values of `Jamo_Short_Name` in the file are the short names of the jamo that are not empty, and each gives the code points that have it (`jamo-short-names-and-values`, `jamo-short-name-value-ranges-of-name`); the values of `Block` in the file are the blocks of `blocks` and `No_Block` (`blocks-and-values`); no alias of a property, of a value of `General_Category` or of a value of `Script` can be read in two ways when it is alone (`no-ambiguous-property-names`); and `property-value-ranges` knows the property and the value of every line of `PropertyValueAliases.txt` but thirteen, which are the value `Unassigned` of `Age` and the two values of each of the six binary properties that the library does not have (`property-value-lines-without-ranges`), so that every property with values in the file but those six has names in classes; a numeral gives the code points that have its number as their `Numeric_Value`; and the name of a code point, each of its aliases, and its label if it has no name and is not a reserved code point, give the set of that one code point (`name-value-ranges-of-code-point-name`, `name-value-ranges-of-name-alias`, `name-value-ranges-of-code-point-label`).  The properties whose values are strings are in `property-string-classes`. |
| `property-string-classes` | The sets of code points that have a given string, that is, a list of code points, as the value of a property (UTS #18, Sections 1.2.2 and 2.7), for twelve of the string properties of `PropertyAliases.txt`: the four simple case mappings and foldings and `Bidi_Mirroring_Glyph` and `Bidi_Paired_Bracket`, whose values are code points, and `Lowercase_Mapping`, `Titlecase_Mapping`, `Uppercase_Mapping`, `Case_Folding`, `NFKC_Casefold` and `NFKC_Simple_Casefold`, whose values are strings.  For example the code points whose `Simple_Case_Folding` is U+006B are U+004B, U+006B and U+212A KELVIN SIGN.  One macro, `def-property-string-ranges`, defines for each property the ranges of a value (for example `simple-lowercase-mapping-ranges`), from the maps of the property and its default value, which is the code point itself for ten properties and no value for the last two, with the theorem that a code point is in the ranges exactly when it has the value; `property-string-ranges` chooses by the name of the property, and a theorem says that the twelve short names are those of `PropertyAliases.txt`.  Every string is a value, and gives the empty set if no code point has it.  Not here: `Decomposition_Mapping`, `FC_NFKC_Closure`, `Equivalent_Unified_Ideograph` and `cjkCompatibilityVariant`. |
| `character-classes` | The character classes of regular expressions (UTS #18, Sections 0.1.1, 1.2.4 and 1.3): an abstract syntax (`character-class`) with lists of ranges, properties by name, with a value that is a name or a number or with a value that is a string, the compatibility properties of UTS #18, Annex C, in their two variants, the complement, the union, the intersection, the difference, the symmetric difference and the closure under case; the set of a class as ranges in normal form (`character-class-ranges`) and as a predicate (`character-class-contains-p`), with one theorem for each kind of class; and whether the names in a class are known (`character-class-valid-p`). |
| `regular-expressions` | Regular expressions over code points (UTS #18): an abstract syntax (`regular-expression`) with character classes, concatenation, choice, repetition one or more times, greedy or lazy, repetition with numbers, the start and the end of the text, and tests of the code point before a position and at a position; the stretches of a text that a regular expression matches (`regular-expression-match-p`); the ends of the matches that start at a position, in the order in which a backtracking matcher finds them (`regular-expression-match-ends`), with the proof that the two agree (`member-equal-of-regular-expression-match-ends`); `X*`, `X?`, the repetitions with numbers `X{n}`, `X{n,}` and `X{n,m}`, and the lazy form of each, as regular expressions made of `X+`, of the choice and of the concatenation (`regular-expression-star`, `regular-expression-optional`, `regular-expression-repeat-exactly`, `regular-expression-repeat-at-least`, `regular-expression-repeat-between`, `regular-expression-lazy-star`, `regular-expression-lazy-optional`), with the proofs that `X+?`, `X*?` and `X??` match the stretches that `X+`, `X*` and `X?` match; the regular expression of that kind that a repetition with numbers of the abstract syntax stands for (`regular-expression-repeat-expansion`), which is what it means for the matches, for this order and for the captures; literals (`regular-expression-literal`), with the proof that a literal matches the stretches that are its string; the boundaries of a class, which are the simple word boundaries when the class is that of the word characters (`regular-expression-class-boundary`), the positions where the code points of a class start and where they end (`regular-expression-class-start`, `regular-expression-class-end`), and the start and the end of a line of UTS #18, Section 1.6 (`regular-expression-start-of-line`, `regular-expression-end-of-line`), with the proofs of the positions at which each matches; groups, which are regular expressions with a number and match what the regular expression in them matches; the search for the first match (`regular-expression-search`), with the proofs that it finds a match and that no match starts before it; and three checks of the form of a regular expression: that it can match an empty stretch (`regular-expression-nullable-p`), that no `X+` repeats a part that can, when the repetitions with numbers are taken as what they stand for (`regular-expression-repetitions-nonempty-p`), and that no repetition, with numbers or not, repeats such a part (`regular-expression-repeated-parts-nonempty-p`), with the proofs that a regular expression that fails the first matches no empty stretch and that the third implies the second. |
| `case-insensitive-matching` | Matching of regular expressions without regard to case (UTS #18, RL1.5): the regular expression in which each list of ranges and each property of each class is under a closure under case (`regular-expression-case-insensitive`, `character-class-case-insensitive`); the proofs that such a class does not tell apart two code points that have the same simple case folding (`character-class-contains-p-when-case-closed-and-equivalent`), that such a regular expression matches the same stretches of two texts that have the same simple case folding (`regular-expression-match-p-when-case-closed-and-loose-match`), and that a literal matched without regard to case matches the stretches that have the same simple case folding as its string (`regular-expression-match-p-of-case-insensitive-literal`). |
| `string-classes` | The character classes with strings of regular expressions and the properties of strings (UTS #18, Sections 1.2.1 and 2.2.1 and Annexes D and E): an abstract syntax (`string-class`) with a class of code points, a list of strings (`\q{...}`), a property of strings by name, the complement in the set of the code points (`[^...]` and `\P{...}`), the full complement (`[!!...]`), the union, the intersection, the difference and the symmetric difference; sets of strings (`string-set`) and their operations; the seven properties of strings that are sets of emoji, such as `RGI_Emoji` (`string-property-set`); the strings of a class (`string-class-contains-p`); the enhanced sets of Annex D (`enhanced-string-set`) and the resolution of a class with them (`string-class-resolve`), with the proof that the result has the strings of the class; the classes that are valid, which are those that resolve to a finite set (`string-class-valid-p`, `string-class-outcome`); and the regular expression of a class, which tries the longer strings first as Section 2.2.1 describes (`string-class-expression`), with the proof that it matches the stretches of a text that are strings of the class. |
| `regular-expression-line-variants` | A nonconforming behavior (see "Definitions that are not from the specifications").  The line boundaries of regular expression engines that have fewer line terminators than UTS #18, Section 1.6: lines that end with U+000A only (`regular-expression-start-of-lf-line`, `regular-expression-end-of-lf-line`), and lines that end with U+000D U+000A, U+000D or U+000A (`regular-expression-start-of-crlf-line`, `regular-expression-end-of-crlf-line`), with the proofs of the positions at which each matches. |
| `regular-expression-captures` | An unspecified behavior (see "Definitions that are not from the specifications").  The stretches that the groups of a regular expression match: the matches that start at a position, each with its end and the captures of the groups, in the order of `regular-expression-match-ends` (`regular-expression-capture-matches`), with the proof that their ends are the ends that that function lists, in the same order; the first match of a search with its captures (`regular-expression-search-captures`), with the proof that it is the match of `regular-expression-search`; and the capture of a group in a list of captures (`group-capture-with-index`). |
| `regular-expression-match-orders` | An unspecified behavior (see "Definitions that are not from the specifications").  Three orders of the matches of a regular expression, each with a name (the type `match-order`): `:passing`, which is the order of `regular-expression-match-ends`; `:ending`, in which a match of the empty stretch by what a repetition repeats ends the repetition wherever it comes (`regular-expression-ending-match-ends`); and `:rejecting`, in which a repetition with numbers has a count of the repetitions that are still to be made and of those that can still be made, and a match of the empty stretch by what it repeats is taken while some are still to be made and rejected afterwards (`regular-expression-rejecting-match-ends`); the proofs that the ends of the second order and those of the third are the ends of the matches (`member-equal-of-regular-expression-ending-match-ends`, `member-equal-of-regular-expression-rejecting-match-ends`), so that the three orders list the same positions; the proof that the first two are the same order where what an `X+` repeats cannot match the empty stretch, with the repetitions with numbers taken as what they stand for (`regular-expression-ending-match-ends-when-repetitions-nonempty`); the proof that the three are the same order where no repetition, with numbers or not, repeats a part that can match the empty stretch (`regular-expression-rejecting-match-ends-when-repeated-parts-nonempty`); and the ends and the first match in the order that has a given name (`regular-expression-ordered-match-ends`, `regular-expression-ordered-search`), with the proofs that the search finds a match, that no match starts before it, that it is `regular-expression-search` for `:passing`, and that it is `regular-expression-search` for the three orders under the condition of the proof before (`regular-expression-ordered-search-when-repeated-parts-nonempty`). |
| `regular-expression-ordered-captures` | An unspecified behavior (see "Definitions that are not from the specifications").  The stretches that the groups of a regular expression match, in each of the three named orders: the matches that start at a position, each with its end and its captures, in the `:ending` order (`regular-expression-ending-capture-matches`), where a capture stays until the group matches again, as in the `:passing` order, and in the `:rejecting` order (`regular-expression-rejecting-capture-matches`), where each time the part that a repetition repeats is tried it starts without the captures of its groups (`regular-expression-group-indices`, `group-captures-without`), which is step 4 of the operation RepeatMatcher of ECMA-262; the proofs that the ends of those matches are the ends that `regular-expression-ending-match-ends` and `regular-expression-rejecting-match-ends` list, in the same order; and the functions that take the name of an order (`regular-expression-ordered-capture-matches`, `regular-expression-ordered-search-captures`), with the proof that the search with captures finds the match of `regular-expression-ordered-search`. |
| `regular-expression-match-iterations` | An unspecified behavior (see "Definitions that are not from the specifications").  The matches of a regular expression in a text, one after the other (`regular-expression-all-matches`; the types `match-iteration` and `match-stretch`), in an iteration and an order that have a name.  The first search is from the start of the text, and each of the others from the end of the match before; at that position the empty stretch can be barred, so that the next match is not that stretch.  In the `:retrying` iteration it is barred after an empty match, and the next match is the first match at that position that is not empty, if there is one (`first-position-other-than`).  In the `:advancing` iteration it is barred after an empty match, and the search goes on from the next position.  In the `:skipping` iteration it is barred after every match, and the next match is the first match at that position if it is not empty.  The function for one step (`regular-expression-next-match`), with its bounds.  Four theorems (see "Theorems"): each element of the list is a match; the matches are in order and do not overlap (`match-stretches-in-order-p`); the list of the `:skipping` iteration is that of the `:advancing` iteration without each empty match that starts where the match before it ends (`match-stretches-without-adjacent-empty`); and the three lists are the same for a regular expression that cannot match the empty stretch, as far as its form says. |
| `quick-check` | The `NF*_Quick_Check` properties (the normalization functions do not use them), with the names of their values (`quick-check-value-name`) and the ranges of the code points of a value of each (`nfc-quick-check-ranges` and the other three). |
| `quick-check-theorems` | The proof that the quick check is exact for NFD and NFKD, and that the code points that NFC and NFKC change are those whose quick check value is No. |
| `quick-check-algorithm` | The quick check of a list of code points, which is the algorithm `quickCheck` of UAX #15, Section 9: it goes through the list once and answers Yes, No or Maybe.  `nfd-quick-check-of-list`, `nfc-quick-check-of-list`, `nfkd-quick-check-of-list`, `nfkc-quick-check-of-list`.  It does not load the normalization functions. |
| `quick-check-algorithm-theorems` | The proof that the answers Yes and No of the quick check are right.  For NFD and NFKD the answer is Yes if the list is in the form and No if it is not.  For NFC and NFKC, a list for which the answer is Yes is in the form, and a list for which the answer is No is not.  What the values Yes and No of `NFC_Quick_Check` and `NFKC_Quick_Check` say about a code point. |
| `utf-8` | Theorems connecting scalar values to the verified UTF-8 codec of `[books]/unicode`. |
| `utf-8-substitution` | The decoding of UTF-8 with U+FFFD: `utf-8-decode`, with tail-recursive executable code, and `utf-8-well-formed-p`, which go through the bytes by the rows of Table 3-7 of the Standard (`utf-8-matched-length`, `utf-8-complete-p`) and take the scalar value of a whole row from the decoder of `[books]/unicode`.  The proofs that a byte sequence is well-formed exactly when it is the encoding of a list of scalar values by the encoder of `[books]/unicode` (`utf-8-encoded-p`, defined with a quantifier), that decoding undoes that encoding and that encoding undoes the decoding of a well-formed sequence, that the decoder of `[books]/unicode` gives what `utf-8-decode` gives on a well-formed sequence and fails on the others, and that `utf-8-decode` does the U+FFFD Substitution of Maximal Subparts of Section 3.9.6 of the Standard, whose definitions are formalized with quantifiers.  The offset of the first error (`utf-8-error-offset`), where a conversion that treats ill-formed bytes as an error stops, with the proofs that the bytes before it are the longest prefix that is well-formed and that it is an unconvertible offset.  The code point boundaries of a byte sequence (`utf-8-code-point-boundary-p`): the offsets before which the bytes are well-formed, with the proofs that in the encoding of a list of scalar values they are the offsets at which the encodings start and the length (`utf-8-code-point-offsets`), and that in a well-formed sequence an offset before the end is a boundary exactly when the byte there is not from `80` to `BF`. |
| `utf-16` | The encoding form UTF-16: the code units of a scalar value as Table 3-5 of the Standard gives their bits (`utf-16-encode-scalar-value`, with `utf-16-high-surrogate` and `utf-16-low-surrogate`), with faster executable code proved equal to it; `utf-16-encode`, `utf-16-decode` and `utf-16-well-formed-p`, with tail-recursive executable code.  The proofs that a sequence of code units is well-formed exactly when it is the encoding of a list of scalar values (`utf-16-encoded-p`, defined with a quantifier), that decoding undoes encoding and encoding undoes the decoding of a well-formed sequence, so that the encoding is one-to-one, and that the decoder, which puts U+FFFD for each isolated surrogate, does the U+FFFD Substitution of Maximal Subparts of Section 3.9.6 of the Standard, whose definitions are formalized with quantifiers. |
| `utf-32` | The encoding form UTF-32, with the same functions and theorems as `utf-16`; a code unit that is not a scalar value is ill-formed, and the decoder puts U+FFFD for it.  Both books have the offset of the first error, as `utf-8-substitution` does (`utf-16-error-offset`, `utf-32-error-offset`). |
| `encoding-schemes` | The encoding schemes UTF-16BE, UTF-16LE, UTF-32BE and UTF-32LE (`utf-16-serialize`, `utf-16-deserialize`, `utf-32-serialize`, `utf-32-deserialize`, with the type `byte-order`), and the UTF-16 and UTF-32 encoding schemes, which read a byte order mark (`utf-16-scheme-deserialize`, `utf-32-scheme-deserialize`).  The proofs that deserializing undoes serializing, also after a byte order mark of either order, and, without a byte order mark, exactly when the first code unit does not look like one. |
| `encoding-form-conversions` | The conversions between UTF-8, UTF-16 and UTF-32 of Section 3.9.4 of the Standard (D93): with U+FFFD for each maximal subpart (`utf-8-to-utf-16` and the five others), and treating an ill-formed sequence as an error (`utf-8-to-utf-16-strict` and the five others), which convert the code units before the first error.  Between UTF-8 and UTF-16, the code units of each character are computed from those of the other form with the bits of Tables 3-5 and 3-6 (`utf-8-minimal-subsequence-to-utf-16`, `utf-16-minimal-subsequence-to-utf-8`), proved right for every scalar value.  The proofs that each conversion gives what decoding and then encoding gives, and that a strict conversion gives what the other gives on a well-formed sequence. |
| `binary-order` | The binary order of strings of the Standard, Section 5.17, which is `lexorder` on their code units: the proofs that UTF-8 (`acl2::ustring=>utf8`) and UTF-32 put lists of scalar values in the order of the lists (`lexorder-of-ustring=>utf8`, `lexorder-of-utf-32-encode`), and that UTF-16 does for lists with no code point above U+FFFF (`lexorder-of-utf-16-encode-when-below-10000`), with two lists that it puts in the other order (`lexorder-of-utf-16-encode-example`).  It loads no table. |
| `cesu-8` | CESU-8 (UTR #26): each UTF-16 code unit written as UTF-8 writes a code point, so that a code point above U+FFFF takes six bytes (`cesu-8-encode`, `cesu-8-decode`, `cesu-8-well-formed-p`).  The proofs that decoding undoes encoding and that encoding undoes the decoding of a well-formed sequence, that the bytes are those of UTF-8 for a text with no code point above U+FFFF and more bytes for any other text, that no byte is `F0` or more, and that the bytes of two texts are in the order of their UTF-16 code units. |
| `ranges` | The fixtypes of ranges of code points and of lists of ranges, which represent the binary properties. |
| `range-operations` | Union, intersection, difference and complement of sets of code points given as lists of ranges, each with the theorem that says which code points are in the result; the normal form of a list of ranges; the list of the code points of a list of ranges; the change of a list of ranges by the code points that lose and gain a property (`ranges-change`), with which the tables of later versions are computed. |
| `maps` | The fixtypes of the tree maps from code points to values, which represent the properties with a default value: combining classes, decompositions, the classes of the explicit formatting characters, the values of the decimal digits, the numeric values, which are rational numbers, the prototypes of confusable characters, the simple case mappings and the simple case folding, the mappings of the lines of `SpecialCasing.txt`, the full case foldings, and the mappings `NFKC_Casefold` and `NFKC_Simple_Casefold`.  Also the fixtype of the maps of witnesses (`witness-map`), for a few sets of code points that are computed when a book is certified. |
| `map-value-ranges` | The code points to which a map gives a value, as a list of ranges in normal form (`map-value-ranges`): the keys of the map that have the value, and, for the default value, the code points that are not keys; with the theorem that says which code points are in the result.  Also the keys of a map as a list (`map-key-list`) and the ranges of the code points of a list (`code-points-to-ranges`).  With these, a property that is represented as a map, such as `Canonical_Combining_Class`, has the ranges of each of its values, which a character class needs. |
| `runs` | The macro `defruns`, which introduces, for a property with many values, the fixtype of runs of code points with the same value, the lookup, the ranges of a value (or, when the values are sets, of the code points whose set has an element), the lookup in a search tree of the runs, the change of a list of runs by other runs (`...-run-list-change`), with which the tables of later versions are computed, and the theorems that relate them. |
| `range-trees` | Search trees of ranges of code points, each with a value, and their lookup, which takes time logarithmic in the number of ranges.  The proof that the lookup in the tree of an ordered list finds the entry that the lookup in the list finds.  The macro `def-range-tree`, which introduces the trees of a table for the supported versions; the functions of the properties with long tables use them in execution. |
| `general-category-tables` | The fixtype of the thirty values of `General_Category`, the list of the thirty values (`general-category-values`), and the runs of that property. |
| `script-tables` | The fixtype of the scripts, defined from one table of their codes and names (`*script-table*`); the runs of `Script` and of `Script_Extensions`. |
| `bidi-class-tables` | The fixtype of the twenty-three values of `Bidi_Class`, with the predicates for the strong, weak, neutral and explicit formatting classes; the runs of that property. |
| `block-tables` | The runs of `Block`, whose values are the names of the blocks, as strings. |
| `identifier-type-tables` | The fixtype of the twelve values of `Identifier_Type`, and the runs of that property, whose values are lists of types. |
| `grapheme-cluster-break-tables` | The fixtype of the fourteen values of `Grapheme_Cluster_Break`, and the runs of that property. |
| `hangul-syllable-type-tables` | The fixtype of the six values of `Hangul_Syllable_Type`, and the runs of that property. |
| `indic-syllabic-category-tables` | The fixtype of the thirty-seven values of `Indic_Syllabic_Category`, and the runs of that property. |
| `indic-positional-category-tables` | The fixtype of the sixteen values of `Indic_Positional_Category`, and the runs of that property. |
| `age-tables` | The fixtype of the values of `Age`, one for each version of Unicode from 1.1 to 18.0 and one for the code points without an age, with the order of the versions (`age<=`); the runs of `Age`. |
| `word-break-tables` | The fixtype of the nineteen values of `Word_Break`, and the runs of that property. |
| `sentence-break-tables` | The fixtype of the fifteen values of `Sentence_Break`, and the runs of that property. |
| `east-asian-width-tables` | The fixtype of the six values of `East_Asian_Width`, and the runs of that property. |
| `joining-type-tables` | The fixtype of the six values of `Joining_Type`, and the runs of that property. |
| `joining-group-tables` | The fixtype of the joining groups, defined from one table of their names (`*joining-group-table*`); the runs of `Joining_Group`. |
| `line-break-tables` | The fixtype of the line breaking classes, defined from one table of their short and long names (`*line-break-table*`), with constructors named by the short names, such as `(line-break-op)`; the runs of `Line_Break`. |
| `vertical-orientation-tables` | The fixtype of the four values of `Vertical_Orientation`, and the runs of that property. |
| `idna-status-tables` | The fixtype of the five values of the Status of the IDNA Mapping Table, and the runs of that property. |
| `collation-element-tables` | The fixtypes of the collation elements, of the mappings and of the collation element tables, which are tree maps from lists of code points to lists of collation elements (`collation-element-table-lookup`), and of the lines `@implicitweights` of `allkeys.txt`.  The rows in which the generated books write the DUCET (`collation-element-mappings-from-rows`, `collation-element-rows`), and the shifts of the weights from a version to the next (`collation-element-mappings-change`, `collation-element-table-changes`). |
| `numeric-type-tables` | The fixtype of the four values of `Numeric_Type`, and the runs of that property. |
| `decomposition-type-tables` | The fixtype of the eighteen values of `Decomposition_Type`, with the tag of each in `UnicodeData.txt`, such as `<noBreak>` (`decomposition-type-tag`), and the runs of that property. |
| `special-casing-tables` | The fixtypes of the lines of `SpecialCasing.txt` whose conditions include a language: the three languages (`casing-language`), the five casing contexts of the Standard, Table 3-17 (`casing-context`), a condition, which is a context that may be negated (`casing-condition`), and a line (`language-special-casing`). |
| `name-tables` | The fixtypes of the tables of the names: the tree maps from code points to names, the patterns of the names that end in the code point, and the tree maps from the keys of loose matching to code points.  The fixtypes of the aliases of the names, of their types, and of the tree maps from code points to lists of aliases.  The fixtype of the named sequences. |
| `coverage` | Documentation only: what the library models of each Unicode specification, what it does not, and for which programming languages that is enough. |
| `top` | All of the above, and the overview topics of the documentation. |
| `data/v<version>/` | **Generated** tables, from files of the Unicode Character Database, three data files of UTS #39, two of UTS #51, two of UTS #46 and one of UTS #10 (see "The data"). |
| `data/tests/` | **Generated**: the files of four conformance tests of every supported version, as Unicode publishes them, in tar files compressed with xz, which the tests read when they are certified: `NormalizationTest.txt`, `BidiTest.txt`, `BidiCharacterTest.txt`, and the two SHORT files of `CollationTest.zip` of UTS #10. |
| `data/names/` | **Generated**: the names of the Hangul syllables as `DerivedName.txt` lists them, which are the same for all the supported versions.  Only a test loads it. |
| `tests/` | Tests that run when certified, including the whole of `NormalizationTest.txt`, `BidiTest.txt`, `BidiCharacterTest.txt`, `GraphemeBreakTest.txt`, `WordBreakTest.txt`, `SentenceBreakTest.txt`, `LineBreakTest.txt`, `IdnaTestV2.txt` and the two SHORT files of `CollationTest.zip`, the sample grapheme clusters of UAX #29, Table 1a, the regular expressions of the grapheme clusters against the rules, examples of emoji sequences and variation sequences, examples of the identifiers of UAX #31, examples of the compatibility properties, of the simple loose matches and of the logical lines of UTS #18, examples of the character classes and of the matching of regular expressions, and the examples of the encoding forms and schemes in Chapter 3 of the Standard. |
| `tools/` | The generator of the data books, and the pinned SHA-256 of its inputs.  Two checks, run by hand, on small lines of source code: of their display (`isolate-insertion-check`) and of their conversion to plain text (`plain-text-conversion-check`); see "Validation". |
| `validation/` | Tools to compare the library, on every code point, with other implementations, to compare the displayed text of random strings with ICU, to compare the grapheme clusters and the words of random strings with the Rust crate `unicode-segmentation` and with ICU, to compare the break opportunities of random strings with ICU4X and with ICU, to compare ToUnicode and ToASCII of random domain names with ICU, to compare the conversions of random strings to lowercase and to uppercase with the standard library of Rust, with Python and with ICU, and to titlecase with ICU, to compare the conversions tailored for a language and the case foldings for Turkic languages with ICU, to compare toNFKC_Casefold of random strings with ICU, to compare the RGI emoji sets with ICU, to compare the sets of code points of the identifiers of UAX #31 with ICU and the identifiers of random strings with Python, to compare the compatibility properties of UTS #18, the code points that match without regard to case and the lines of random texts with ICU, and three classes of the regular expressions of Python with what they are in terms of the properties, to compare the encoders and decoders of UTF-16 and UTF-32 with the codecs of Python, to compare the UTF-8 decoder with Python and with the standard library of Rust, to compare the first matches of random regular expressions with the Rust crate `regex`, and to compare the first matches of the two named orders with eight regular expression engines. |

What is not modeled is listed, specification by specification, in the
documentation topic `unicode-coverage` (book `coverage`).  Among other
things: collation, and the syntax and the matching of regular
expressions.  That topic is also the
only place where the library names programming languages: it says, for C,
Java, Python, Rust, Scheme and Remora, whether the library has all that
the language takes from Unicode, in three parts: its lexical rules, its
operations on characters and strings, and its library for Unicode.

UTF-16 and UTF-32 are here.  For UTF-8, `[books]/unicode` has a verified
decoder and encoder, which the book `utf-8` connects to the scalar values
of this library; that decoder fails on an ill-formed byte sequence, and the
decoder of the book `utf-8-substitution` replaces the ill-formed parts by
U+FFFD, and is proved to be that decoder on the well-formed byte sequences.
`[books]/kestrel/unicode-light` has
utilities for UTF-8 and UTF-16; this library uses its surrogate
recognizers, and the UTF-16 decoder its function that combines a
surrogate pair.

## Using it

```lisp
(include-book "kestrel/unicode/top" :dir :system)

(unicode::xid-start-p #x03BB (unicode::version-v16.0.0))        ; T
(unicode::nfc '(#x0073 #x0307 #x0323) (unicode::version-v16.0.0)) ; (#x1E69)
```

All the functions are in logic mode with guards verified.  Their arguments
and results have fixtypes: code points, scalar values, lists of those,
precomposed Hangul syllables, versions, ranges, maps, and the code units
and bytes of the encodings, which are `acl2::ubyte16`, `acl2::ubyte32`
and `acl2::ubyte8` of `[books]/kestrel/fty`.  The property
functions take a code point; the normalization functions take a list of
code points.

Some theorems that hold in every supported version, proved by evaluation
over the tables, and so re-checked whenever a version is added:

- `xid-continue-p-when-xid-start-p`; a code point with either property is a
  scalar value.
- `xid-start-p-when-ascii`, `xid-continue-p-when-ascii`: on ASCII, the letters
  start identifiers, and the letters, digits and underscore continue them.
- `nfc-when-all-below-a0` (and the same for the other three forms):
  normalization leaves a list of code points below `#xA0`, in particular an
  ASCII one, unchanged.  So a tool that handles only ASCII identifiers
  without normalizing agrees, on those, with one that follows the Unicode
  rules.
- The normalization forms map lists of scalar values to lists of scalar
  values.
- `pattern-white-space-p-alt-def`, `bidi-control-p-alt-def`,
  `bidi-explicit-formatting-class-alt-def`: these properties are the same
  eleven, twelve and nine code points in every supported version.
- `white-space-p-alt-def`: `White_Space` is the same twenty-five code
  points in every supported version.
  `white-space-p-when-pattern-white-space-p`: a code point with
  `Pattern_White_Space` has `White_Space`, unless it is U+200E or U+200F.
  `white-space-p-in-terms-of-general-category`: the code points with
  `White_Space` are those whose `General_Category` is `Zs`, `Zl` or `Zp`,
  with U+0009 to U+000D and U+0085.
- Composing the decomposition of a Hangul syllable gives the syllable back
  (checked for all 11,172 syllables).  The Hangul functions take a
  `hangul-syllable`, which is a fixtype, so their theorems have no
  hypotheses.
- `composition-of-decomposition-mapping` and
  `decomposition-mapping-of-composition`: composing two code points and
  taking the canonical decomposition mapping of a code point are inverses
  of each other, on the pairs that compose and on the primary composites
  and precomposed Hangul syllables.
- `full-composition-exclusion-p-in-terms-of-composition-exclusion-p`:
  `Full_Composition_Exclusion` is `Composition_Exclusion`, the singleton
  decompositions and the non-starter decompositions, as UAX #44,
  Section 5.1, derives it.
  `non-starter-decomposition-p-in-terms-of-code-points`: the non-starter
  decompositions are those of U+0344, U+0F73, U+0F75 and U+0F81.
  `decomposition-mapping-when-composition-exclusion-p`: a code point of
  `Composition_Exclusion` is a starter whose canonical decomposition
  mapping has two code points, the first of which is a starter.
- `undecomposable-listp-of-nfd`, `canonically-ordered-p-of-nfd`: the result
  of `nfd` is fully decomposed and in canonical order; the same for `nfkd`.
- `nfd-when-undecomposable-listp-and-canonically-ordered-p`, and the same
  for `nfkd`: a list that is fully decomposed and in canonical order is its
  own decomposed form.
- `nfd-of-nfd`, `nfkd-of-nfkd`, `nfd-of-nfkd`: normalizing a second time to
  a decomposed form changes nothing.
- `nfc-of-nfd`, `nfkc-of-nfkd`, `nfc-of-nfkd`: composing after decomposing
  again is the same as composing.
- `decomposition-when-decomposition-mapping`: the decomposition of a code
  point is the decomposition of its decomposition mapping, which is how the
  standard defines the full decompositions.
- `decomposition-of-composition`: the decomposition of the code point that
  two code points compose to is the decomposition of the first one followed
  by the decomposition of the second one.
- `canonical-order-of-decompose-of-canonical-compose`: canonical composition
  can be undone.  If a list is fully decomposed and canonically ordered,
  decomposing its canonical composition and putting the result in canonical
  order gives the list back.
- `nfd-of-nfc`, `nfkd-of-nfkc`, `nfd-of-nfkc`: decomposing a composed form
  gives the decomposed form.
- `nfc-of-nfc`, `nfkc-of-nfkc`, `nfc-of-nfkc`: normalizing a second time to
  a composed form changes nothing.
- `nfd-memberp`, `nfc-memberp`, `nfkd-memberp`, `nfkc-memberp` say that a
  list is in the form (`isNFD` and so on in UAX #15), that is, that the form
  leaves it unchanged.  `nfc-memberp-of-nfc` (and the same for the other
  three): the form of a list is in that form.  `nfd-memberp-of-nfkd`,
  `nfc-memberp-of-nfkc`: the NFKD form of a list is in NFD, and the NFKC
  form is in NFC.  `nfd-memberp-when-nfkd-memberp`,
  `nfc-memberp-when-nfkc-memberp`: so a list that is in NFKD is in NFD, and
  a list that is in NFKC is in NFC.
- `decompose-of-canonical-decompose`: decomposing a list canonically first
  makes no difference to its decomposition.
- `canonical-order-of-decompose-of-canonical-order`: putting a list in
  canonical order before decomposing it does not change the canonical order
  of its decomposition.
- `nfkd-of-nfd`, `nfkd-of-nfc`, `nfkc-of-nfd`, `nfkc-of-nfc`: normalizing to
  a canonical form first makes no difference to the compatibility forms.
  With these, all sixteen ways of applying one form after another are
  covered: the form applied last says whether the result is composed, and
  the result is a compatibility form if either of the two is.
- `xid-identifier-p-of-nfc` (and the same for the other three forms):
  normalizing an XID identifier gives an XID identifier, that is, a
  code point with `XID_Start` followed by code points with `XID_Continue`.
  This is the closure under normalization of UAX #31, Section 5.1.3.  For
  `nfd` and `nfc` the theorems are equalities: a list is an identifier
  exactly when its form is.  The same theorems hold for
  `xid-continue-listp`, the lists of code points with `XID_Continue`.
- `xid-continue-p-in-terms-of-id-continue-p-and-nfkc`,
  `xid-start-p-in-terms-of-id-start-p-and-nfkc`: a formula for the
  derivation of the two properties, which UAX #31, Section 5.1.3, and
  `DerivedCoreProperties.txt` describe only as a modification of
  `ID_Start` and `ID_Continue` for closure under NFKC.  A code point has
  `XID_Continue` exactly when it has `ID_Continue` and every code point of
  its NFKC form has `ID_Continue`; it has `XID_Start` exactly when it has
  `ID_Start`, the first code point of its NFKC form has `ID_Start`, and
  the others have `ID_Continue`.  Checked on every code point, for each
  version.
- `canonical-combining-class-when-xid-start-p`: a code point with
  `XID_Start` is a starter.
- `canonical-equivalent-p` and `compatibility-equivalent-p` say that two
  lists are canonical equivalents (definition D70 of the Unicode Standard:
  they have the same NFD form) and compatibility equivalents (D67: the same
  NFKD form).  Each is reflexive, symmetric and transitive.
  `canonical-equivalent-p-of-nfc-arg1` (and `-arg2`, and the same for
  `nfd`; for compatibility equivalence, the same for all four forms): a
  form of a list can take the place of the list.
  `canonical-equivalent-p-in-terms-of-nfc`: two lists are canonical
  equivalents exactly when they have the same NFC form;
  `compatibility-equivalent-p-in-terms-of-nfkc`: the same for the NFKC
  form.  `compatibility-equivalent-p-when-canonical-equivalent-p`:
  canonical equivalents are compatibility equivalents.
- `xid-identifier-p-when-canonical-equivalent-p`: two canonical equivalents
  are both XID identifiers, or neither is.  The same holds for
  `xid-continue-listp`.
- `optional-start-p` says that a code point is the dollar sign or the
  underscore, the two optional characters for the start of an identifier
  in UAX #31, Table 3.  `nfc-of-cons-when-optional-start-p` (and the same
  for the other three forms): the form of such a code point followed by a
  list is that code point followed by the form of the list.  So an
  identifier that starts with `$` or `_` and goes on with code points with
  `XID_Continue` normalizes to one of the same kind.
  `nfc-memberp-of-cons-when-optional-start-p` (and the same for the other
  three): such a list is in the form exactly when the rest of it is.
- `nfd-memberp-alt-def`, `nfkd-memberp-alt-def`: a list is in NFD, or in
  NFKD, exactly when it is fully decomposed and in canonical order.
- `nfd-quick-check-yes-p-alt-def`, `nfkd-quick-check-yes-p-alt-def`: the
  `NFD_Quick_Check` (or `NFKD_Quick_Check`) of a code point is Yes exactly
  when the code point is its own canonical (or compatibility)
  decomposition.  `nfd-memberp-in-terms-of-quick-check`,
  `nfkd-memberp-in-terms-of-quick-check`: so a list is in NFD (or NFKD)
  exactly when every code point has the value Yes and the list is in
  canonical order, which is what the quick check of UAX #15, Section 9,
  tests.  For these two forms, which have no Maybe values, the quick check
  is exact.
- `nfc-changes-p-in-terms-of-quick-check`,
  `nfkc-changes-p-in-terms-of-quick-check`: NFC (or NFKC) changes a code
  point, taken alone, exactly when its `NFC_Quick_Check` (or
  `NFKC_Quick_Check`) is No.  So "the characters that NFKC changes" and
  "the characters whose `NFKC_Quick_Check` is No" are the same set.
- `nfc-quick-check-of-list` (and the same for the other three forms) is
  the quick check of a list of code points, the algorithm `quickCheck` of
  UAX #15, Section 9: it goes through the list once and answers Yes, No or
  Maybe.  `nfc-memberp-when-nfc-quick-check-of-list-is-yes`,
  `not-nfc-memberp-when-nfc-quick-check-of-list-is-no` (and the same for
  NFKC): if the answer is Yes the list is in NFC, and if the answer is No
  it is not.  When the answer is Maybe the list may or may not be in the
  form.  `nfd-quick-check-of-list-in-terms-of-nfd-memberp` (and the same
  for NFKD): for the two decomposed forms the answer is Yes if the list is
  in the form and No if it is not.  So an implementation can use the quick
  check in place of normalizing and comparing whenever the answer is not
  Maybe.
- `nfc-quick-check-is-not-no-when-member-equal-of-nfc` (and the same for
  NFKC): no code point of the NFC form of a list has the value No.
  `not-composes-with-previous-p-when-nfc-quick-check-is-yes`: a code point
  whose value is Yes does not compose with any code point before it.
  `nfc-quick-check-is-yes-of-first-of-decomposition-mapping`: if the
  `Decomposition_Mapping` of a code point whose value is Yes has more than
  one code point, the first of them has the value Yes.  These are parts of
  the descriptions of the values in UAX #15, Table 9.  (Table 9 also says
  that a code point whose value is Yes is a starter.  That does not hold
  of the values in the Unicode Character Database: U+0316 COMBINING GRAVE
  ACCENT BELOW has the value Yes, and its combining class is 220.)
- `starter-p-of-composition`: what two code points compose to is a
  starter.  `canonically-ordered-p-of-canonical-compose`: the canonical
  composition of a list in canonical order is in canonical order.
  `canonically-ordered-p-when-nfc-memberp`,
  `canonically-ordered-p-when-nfkc-memberp`: so text in NFC, or in NFKC,
  is in canonical order.
- `nfc-memberp-of-parts-of-append` (and the same for the other three
  forms): if two lists, one after the other, make up a list in NFC, then
  each of the two is in NFC.  `nfc-memberp-of-take`,
  `nfc-memberp-of-nthcdr`: so the first code points of a list in NFC are
  in NFC, and so is the rest of the list.  UAX #15, Section 1.4, calls
  this closed under substringing.  (The converse fails: the letter `a` is
  in NFC, U+0302 COMBINING CIRCUMFLEX ACCENT is in NFC, and the two
  together are not.  It holds when the second list starts with an inert
  code point: see `normalization-inert-p` below.)
- `composition-when-not-composes-with-following-p`,
  `composition-when-not-composes-with-previous-p`: two code points do not
  compose if the first one is not the first code point of any pair that
  composes, or the second one is not the second code point of any.
  `composes-with-following-p-when-ascii`: the ASCII code points that compose
  with a code point after them are the letters other than `Q` and `q`, and
  `<`, `=`, `>`.  `not-composes-with-previous-p-when-below-300`.
- `normalization-inert-p` says that a code point is a starter, has no
  decomposition, and composes neither with a code point after it nor with
  one before it.  `nfc-of-append-of-cons-when-normalization-inert-p` (and
  the same for the other three forms): the form of a list, then an inert
  code point, then another list, is the form of the first list, then the
  code point, then the form of the second list.  So if the delimiters of a
  language are inert, normalizing its text is the same as normalizing each
  piece between delimiters.
  `nfc-memberp-of-append-of-cons-when-normalization-inert-p` (and the same
  for the other three): such a list is in the form exactly when the first
  list is and the second list is.  `normalization-inert-p-when-ascii`: an
  ASCII code point is inert unless it is a letter other than `Q` and `q`,
  or one of `<`, `=`, `>`.
  `normalization-inert-p-when-pattern-white-space-p`.  These generalize the
  theorems about `$` and `_` above.
- `canonical-order-of-append-of-cons-when-starter-p`: canonical ordering
  does not move code points past a starter.
- `member-equal-of-canonical-order`: the canonical order of a list has the
  same code points as the list.
  `member-equal-of-nfd-when-member-equal-of-nfc`: a code point with no
  canonical decomposition that occurs in NFC occurs in NFD (composition
  does not make such a code point).
  `member-equal-of-nfc-when-normalization-inert-p`: an inert code point
  occurs in NFC exactly when it occurs in NFD; the same for NFKC and NFKD.
- `member-equal-of-nfd-when-inert-ascii`,
  `member-equal-of-nfc-when-inert-ascii`: an inert ASCII code point occurs
  in NFD (or NFC) of a list exactly when it occurs in the list, or it is the
  semicolon and U+037E GREEK QUESTION MARK occurs in the list, or it is the
  grave accent and U+1FEF GREEK VARIA occurs in the list.  So the canonical
  forms neither bring in nor take away the ASCII digits, the space, or the
  ASCII punctuation other than `<`, `=`, `>`, with those two exceptions.
- `member-equal-of-nfc-when-ascii`: NFC brings in no ASCII code point, with
  three exceptions.  If an ASCII code point, inert or not, occurs in NFC of
  a list, then it occurs in the list, or it is the semicolon and U+037E
  occurs in the list, or it is the grave accent and U+1FEF occurs in the
  list, or it is the letter `K` and U+212A KELVIN SIGN occurs in the list.
  So an ASCII letter, or `<`, `=` or `>`, that comes out of the
  decomposition of a code point always composes again.  (The converse
  fails for those: a letter followed by a mark that it composes with is not
  in the NFC form.  There is no such theorem for NFKD and NFKC.)
- `stream-safe-p-of-stream-safe-process`: the Stream-Safe Text Process of
  UAX #15, Section 13, gives text in Stream-Safe Text Format, that is, text
  whose NFKD form has no more than 30 non-starters in a row.
  `stream-safe-process-when-stream-safe-p`: the process leaves such text
  unchanged.  `stream-safe-p-in-terms-of-decompose`: the format can be
  checked on the compatibility decomposition, before it is put in canonical
  order.  `stream-safe-p-of-nfc` (and the same for the other three forms):
  putting text in a normalization form does not change whether it is in
  the format.  `nfc-memberp-of-stream-safe-process` (and the same for the
  other three forms): the process keeps text that is in a normalization
  form in that form, as UAX #15, Section 13, says.

Theorems about two versions.  `(version<= ver1 ver2)` says that `ver1` is
`ver2` or was released before it.  The Unicode Standard promises some of
these in its
[stability policies](https://unicode.org/policies/stability_policy.html);
here they are theorems about the supported versions, proved by evaluation
on the tables of each pair of versions, and so re-checked whenever a
version is added.  They are disabled by default, because the earlier
version is in their hypotheses only.

- `assigned-p-of-later-version`: a code point that is assigned in a version
  is assigned in every later version.  `assigned-listp` says that every
  code point of a list is assigned.
- `xid-start-p-of-later-version`, `xid-continue-p-of-later-version`,
  `xid-identifier-p-of-later-version`: a code point that has `XID_Start` or
  `XID_Continue` keeps it, and an XID identifier stays one.
  `id-identifier-p-of-later-version`: so does an `ID` identifier.
  `identifier-syntax-p-of-optional-characters-profile-of-later-version`,
  `identifier-syntax-p-of-mathematical-profile-of-later-version`,
  `identifier-syntax-p-of-default-ignorable-exclusion-profile-of-later-version`,
  `operator-identifier-p-of-later-version`: so does an identifier of each
  of three profiles of the default identifiers, and an operator.
- `nfc-of-later-version` (and the same for the other three forms): if every
  code point of a list is assigned in a version, the form of the list is
  the same in every later version.  This is the normalization stability of
  the standard.  So are `nfc-memberp-of-later-version` (and the other
  three), `canonical-equivalent-p-of-later-version` and
  `compatibility-equivalent-p-of-later-version`: such a list is in a form,
  and two such lists are equivalent, in the later version exactly when
  they are in the earlier one.  The hypothesis is needed: U+1ACF COMBINING
  DOUBLE CARON is not assigned in 16.0.0, and the NFC form of the letter
  `a`, U+1ACF and U+0323 COMBINING DOT BELOW is not the same in 16.0.0 and
  in 17.0.0 (a test in `tests/properties` shows it).
- `canonical-combining-class-of-later-version`,
  `decomposition-of-later-version`, `composition-of-later-version`: the
  combining class and the decompositions of an assigned code point, and
  what two assigned code points compose to, are the same in every later
  version.  `assigned-listp-of-nfc` (and the other three forms): the forms
  of a list of assigned code points consist of assigned code points.
- `pattern-white-space-p-same-in-all-versions`,
  `pattern-syntax-p-same-in-all-versions`,
  `noncharacter-p-same-in-all-versions`: these properties have the same
  code points in every version, as the standard promises.
  `bidi-control-p-same-in-all-versions`,
  `join-control-p-same-in-all-versions`,
  `variation-selector-p-same-in-all-versions`,
  `deprecated-p-same-in-all-versions`,
  `default-ignorable-p-same-in-all-versions`,
  `prepended-concatenation-mark-p-same-in-all-versions`: so do these, in the
  supported versions; the standard does not promise it.
- The `General_Category` of an assigned character can change.
  `code-point-in-general-category-changes`: a code point is in the ranges
  of `(general-category-changes ver1 ver2)` exactly when its
  `General_Category` is not the same in the two versions;
  `general-category-changes-of-assigned` leaves out the code points that
  are not assigned in the first version.
  `code-point-general-category-of-later-version`: in the supported
  versions, the `General_Category` of an assigned code point is the same in
  every later version, unless the code point is U+0295 LATIN LETTER
  PHARYNGEAL VOICED FRICATIVE, which went from `Ll` to `Lo` in 17.0.0.
  The code points of `Control`, `Private_Use` and `Surrogate` are the same
  in every version, as the standard promises
  (`general-category-control-ranges-same-in-all-versions` and two more).
- `alphabetic-p-of-later-version`, `uppercase-p-of-later-version`,
  `case-ignorable-p-of-later-version`: a code point that has `Alphabetic`,
  `Uppercase` or `Case_Ignorable` keeps it.
  `lowercase-p-of-later-version`, `cased-p-of-later-version`: a code point
  that has `Lowercase` or `Cased` keeps it in a later version in which its
  `General_Category` is the same; with
  `code-point-general-category-of-later-version`, the one exception in the
  supported versions is U+0295, which has both in 16.0.0 only.  The
  standard promises none of these.

Operations on lists of ranges, for a model that defines its own sets of
code points from the properties, or that compares a property between two
versions:

- `ranges-union`, `ranges-intersection`, `ranges-difference`,
  `ranges-complement`, each with a theorem such as
  `code-point-in-ranges-p-of-ranges-union`: a code point is in the ranges
  of the union exactly when it is in the ranges of one of the two lists.
  These theorems have no hypotheses.  The results are in a normal form
  (`ranges-normalized-p`): no empty range, increasing order, and at least
  one code point between two ranges; `ranges-normalize` puts any list in
  that form.  A list in normal form has no code point exactly when it is
  `nil`, so that two sets are disjoint, or one is within the other, can be
  tested by evaluation
  (`code-point-in-ranges-p-when-ranges-difference-is-empty`).
- `range-list-code-points` is the list of the code points of a list of
  ranges, in order; its length is `range-list-size`, and it has no
  duplicates when the list is in normal form.
- `ranges-change`, with `code-point-in-ranges-p-of-ranges-change`: a code
  point is in the result exactly when it is in the third list, or in the
  first one and not in the second one.  It adds and removes ranges one at
  a time, and keeps the normal form (`ranges-normalized-p-of-ranges-change`).
  The tables of a later version are computed with it from those of the
  version before (see "The data").
- For example, `(ranges-difference (xid-start-ranges (version-v17.0.0))
  (xid-start-ranges (version-v16.0.0)))` is the list of the 4,647 code
  points that got `XID_Start` in 17.0.0.

The properties with many values are tables of runs (`runs`, `defruns`).
For each, one function gives the value of a code point and another the
ranges of the code points that have a value, and a theorem says that the
two agree: `code-point-in-general-category-ranges`,
`code-point-in-script-ranges`, `code-point-in-bidi-class-ranges`,
`code-point-in-block-ranges`; and, for the properties whose values are
sets, `code-point-in-script-extensions-ranges` and
`code-point-in-identifier-type-ranges`: a code point is in the ranges of
an element exactly when the element is in its set.  So a fact about every
code point is proved by evaluation on a few thousand ranges; most of the
theorems below are proved that way.  For each, `...-run-list-change`
gives the code points of the runs of a second list their values, with a
theorem such as
`general-category-run-list-lookup-of-general-category-run-list-change`:
the value of a code point in the result is its value in the first run of
the second list that contains it, if there is one, and otherwise its
value in the first list.  The tables of a later version are computed
with it from those of the version before (see "The data").

The functions of the properties with long tables look up search trees of
the tables in execution (`range-trees`, `def-range-tree`).  They keep their
definitions, which go through the lists, so no proof about the properties
sees the trees.

- `range-tree-find-of-range-tree-from-entries`: the lookup in the search
  tree of a list of entries in increasing order, with no entry empty and
  no two overlapping (`range-entries-ordered-p`), finds the entry that
  the lookup in the list finds.  It follows from
  `range-tree-entries-of-range-tree-from-entries` (the entries of the
  tree of a list, from left to right, are the list) and
  `range-tree-find-when-range-entries-ordered-p` (in a tree whose entries
  are in order, the lookup finds the entry that the lookup in the list of
  the entries finds).  For each table, `def-range-tree` proves by
  evaluation that its entries are in order, in every supported version.

About identifiers:

- `id-start-p-in-terms-of-general-category`,
  `id-continue-p-in-terms-of-general-category`: `ID_Start` and
  `ID_Continue`, which the library reads from `DerivedCoreProperties.txt`,
  are what UAX #31, Table 2, derives them from: the letters and letter
  numbers (and, to continue, the marks, the decimal digits and the
  connector punctuation), with `Other_ID_Start` and `Other_ID_Continue`,
  without `Pattern_Syntax` and `Pattern_White_Space`.
- `id-start-p-in-terms-of-general-category-and-u+2e2f`,
  `id-continue-p-in-terms-of-general-category-without-exception`: in each
  supported version, that exception takes one code point out of
  `ID_Start`, U+2E2F VERTICAL TILDE, a modifier letter that has
  `Pattern_Syntax`, and nothing more out of `ID_Continue`.
- `id-start-p-in-terms-of-xid-start-p`,
  `id-continue-p-in-terms-of-xid-continue-p`: a code point has `ID_Start`
  exactly when it has `XID_Start` or is one of 23 code points, which
  `id-start-not-xid-start-ranges` lists; the same for `ID_Continue`, with
  19 code points.  The lists are the same in every supported version.
- `id-start-p-of-later-version`, `id-continue-p-of-later-version`: these
  two properties only grow, as the standard promises.
- `not-id-continue-p-when-id-compat-math-continue-p`: the characters of
  the mathematical notation profile are not characters of the default
  identifiers.
- `identifier-allowed-p-in-terms-of-types`: the `Identifier_Status` of a
  code point is `Allowed` exactly when each of its `Identifier_Type`s is
  `Inclusion` or `Recommended`.  The two properties come from two files.
- `not-nfkc-changes-p-when-identifier-allowed-p`,
  `nfkc-of-list-when-identifier-allowed-p`: NFKC changes no allowed code
  point.  `nfkc-changes-p-when-identifier-type-not-nfkc`: NFKC changes
  every code point that has the type `Not_NFKC`.  (The converse fails for
  seven code points, which are `Deprecated` or `Default_Ignorable`.)
- `identifier-type-not-character-in-terms-of-general-category`,
  `identifier-type-deprecated-in-terms-of-deprecated-p`,
  `default-ignorable-p-when-identifier-type-default-ignorable`,
  `not-xid-continue-p-when-identifier-type-not-xid`: the identifier types
  are what UTS #39, Table 1, says they are, in terms of the other
  properties.

About the identifier syntax of UAX #31, its profiles, and the comparison
of identifiers:

- `identifier-continuation-p-is-the-grammar`: the function that
  recognizes what follows the first code point of an identifier reads
  the list from left to right; the theorem says that it accepts exactly
  what `<Continue>* (<Medial> <Continue>+)*` derives: a list of code
  points of `Continue`, or a list that it accepts followed by a code
  point of `Medial` and one or more of `Continue`.
  `identifier-syntax-p-when-no-medial`: without `Medial`, an identifier
  is a code point of `Start` followed by code points of `Continue`.
- `identifier-syntax-p-of-default-identifier-classes`,
  `identifier-syntax-p-of-id-identifier-classes`: with the default
  classes, and with those of `ID_Start` and `ID_Continue`, the
  identifiers of the syntax are those of `xid-identifier-p` and of
  `id-identifier-p`.  `id-identifier-p-when-xid-identifier-p`: every XID
  identifier is an `ID` identifier.
- `identifier-syntax-p-of-identifier-classes-add`: adding code points to
  the classes takes no identifier away.
  `identifier-syntax-p-when-identifier-classes-within-p`: if each class
  is within the class of the same name of other classes, each
  identifier is an identifier for those.
- `not-xid-continue-p-when-optional-medial-p`,
  `not-id-continue-p-when-optional-medial-p`, and the same for
  `optional-continue-p`: none of the eleven optional characters for
  `Medial` of UAX #31, Table 3a, and not the one for `Continue` of Table
  3b, has `XID_Continue` or `ID_Continue`.
  `medial-of-optional-characters-profile-of-default-identifier-classes`:
  in the profile that adds the three tables to the default classes,
  `Medial` is disjoint from `Start` and from `Continue`, as a note of
  UAX31-R1-2 asks.
- `default-ignorable-exclusion-profile-of-default-identifier-classes`:
  the Default Ignorable Exclusion Profile takes four code points out of
  `Start`, which are Hangul fillers, and 269 out of `Continue`.
- `immutable-identifier-p-same-in-all-versions`: a list is an immutable
  identifier in a version exactly when it is one in another.
  `immutable-identifier-ranges-size`: 971,700 code points are allowed in
  immutable identifiers and 142,412 are not.
  `immutable-identifier-p-when-id-identifier-p`,
  `immutable-identifier-p-when-xid-identifier-p`: an `ID` or an XID
  identifier is an immutable identifier.
- `immutable-identifier-ranges-without-xid-continue-sizes`,
  `xid-continue-ranges-without-xml-name-char-ranges`,
  `immutable-identifier-ranges-and-xml-name-char-ranges-sizes`,
  `xml-name-char-ranges-without-xid-continue-sizes`: the numbers of the
  table of UAX #31, Section 3.  809,619 code points are allowed in
  immutable identifiers and do not have `XID_Continue` in 18.0.0
  (827,178 in 16.0.0 and 822,479 in 17.0.0); four code points have
  `XID_Continue` and are not name characters of XML, in each version;
  259 code points are allowed in immutable identifiers and are not name
  characters of XML; 192 name characters of XML are not allowed in
  immutable identifiers, 28 noncharacters and 164 code points of
  `Pattern_Syntax`; and 809,556 name characters of XML do not have
  `XID_Continue` in 18.0.0 (827,115 in 16.0.0 and 822,416 in 17.0.0).
- `pattern-white-space-class-alt-def`: of the eleven code points of
  `Pattern_White_Space`, seven are ends of lines, U+200E and U+200F are
  ignorable format controls, and U+0009 and U+0020 are horizontal space.
  `pattern-white-space-class-same-in-all-versions`.
- `lexical-sets-disjoint-p-of-default-identifier-classes`, and the same
  for the `ID` and the immutable identifiers: the characters of the
  identifiers, `Pattern_White_Space` and `Pattern_Syntax` are disjoint.
  `pattern-syntax-and-id-compat-math-continue`: three code points of the
  mathematical profile have `Pattern_Syntax`, U+2202, U+2207 and U+221E;
  `lexical-sets-disjoint-p-of-mathematical-profile`: without them in the
  characters of syntax, the three sets of that profile are disjoint.
  `optional-characters-and-pattern-syntax`: eight of the optional
  characters have `Pattern_Syntax`.
- `operator-identifier-classes-start-sizes`: of the 2,760 code points of
  `Pattern_Syntax`, 2,680 are assigned in 16.0.0, 2,681 in 17.0.0 and
  2,685 in 18.0.0; those start an operator.
  `operator-start-and-xid-continue`: none of them has `XID_Continue`.
  `operator-continue-and-decimal-digits`: no code point that can be in
  an operator is a decimal digit (the category `Nd`).
  `operator-continue-and-xid-start`: two code points can continue an
  operator and start a default identifier, U+1885 and U+1886 (see
  "Issues found in the specifications and in other software").
- `hashtag-start-in-terms-of-nfkd`: the three code points that start a
  hashtag identifier are the code points whose NFKD form is the number
  sign.  `emoji-component-p-of-number-sign`: the number sign has
  `Emoji_Component`, so it would be in `Continue` if UAX31-R8-1 did not
  take the three out of it; the two others have none of the properties
  that `Continue` is made of.
  `hashtag-identifier-p-of-black-star-example`,
  `hashtag-continue-lost-sizes`: `Continue` of the hashtag identifiers
  loses 689 code points from 16.0.0 to 17.0.0 and 18 from 17.0.0 to
  18.0.0, with `Extended_Pictographic`; the number sign followed by
  U+2605 BLACK STAR is a hashtag identifier in 16.0.0 only.
- `equivalent-normalized-identifiers-p-in-terms-of-equivalence`: the
  identifiers that are equivalent under NFC or under NFD are the
  canonical equivalents, and under NFKC or under NFKD the compatibility
  equivalents.  `equivalent-case-insensitive-identifiers-p-when-full`:
  under full case folding they are the caseless matches (D144).
  `filtered-normalized-identifier-p-of-to-normalization-form`: the form
  of a default identifier is an identifier that UAX31-R6 allows.
- `nfkc-quick-check-is-not-no-when-in-normalization-form-p` (and the
  same for NFC): a list in NFKC has no code point whose
  `NFKC_Quick_Check` is `No`, which the note of UAX31-R6 says to
  disallow.  `filtered-normalized-identifier-p-examples`: the letter `a`
  followed by U+0301 has no such code point and is not in NFKC.
- `full-case-folding-unchanged-in-terms-of-changes-when-casefolded`:
  full case folding leaves a code point unchanged exactly when the code
  point does not have `Changes_When_Casefolded` and is not one of the 24
  code points of `changes-when-casefolded-exceptions`.
  `in-case-folded-form-p-in-terms-of-changes-when-casefolded`: so a
  list is its own full case folding exactly when it has no code point
  with the property and none of the 24.
  `canonical-equivalent-p-of-full-case-folding-of-exception`: each of
  the 24 is a canonical equivalent of its case folding.
  `in-case-folded-form-p-when-nfd-memberp`: a list in NFD is its own
  full case folding exactly when it has no code point with the
  property.  Checked on every code point, for each version.
- `xid-identifier-p-of-to-lowercase`, `xid-identifier-p-of-to-uppercase`,
  `xid-identifier-p-of-to-casefold`,
  `xid-identifier-p-of-to-simple-casefold`: the lowercase, the uppercase
  and the two case foldings of an XID identifier are XID identifiers.
  This is the closure under case of UAX #31, Section 5.1.3, Figure 6.
  `xid-start-p-when-xid-identifier-p-of-case-mapping`: a code point
  whose lowercase mapping is an identifier has `XID_Start`, and so does
  one whose uppercase mapping or case folding is an identifier, unless
  it is U+0345.  Checked on every code point, for each version.
- `reverse-closure-fails-for-compatibility-forms`: for each of the 193
  code points of UAX #31, Table 8, the letter `a` followed by the code
  point is not an identifier, and its forms in NFKC and in NFKD are.

About the regular expressions of UTS #18:

- `code-point-in-ranges-p-of-compatibility-property-ranges`: the ranges
  of a compatibility property have the code points that have the
  property, in each variant.
  `not-has-compatibility-property-p-when-exclusive`,
  `has-compatibility-property-p-when-included`: the classes that POSIX
  keeps apart, such as `alpha` and `digit` or `cntrl` and `print`, have
  no code point in common, and the classes that POSIX includes in
  others, such as `upper` in `alpha` and `graph` in `print`, are
  included, in both variants.  `compatibility-variants-compared`:
  `digit`, `xdigit` and `alnum` of the POSIX Compatible variant are
  within the standard ones, and `punct` is the other way round.
  `not-compatibility-punct-and-space`: no code point has `punct` and
  `space`.
- `compatibility-property-ranges-of-ascii`,
  `has-compatibility-property-p-when-ascii`: among the ASCII characters
  each property is a fixed set, `compatibility-property-ascii-ranges`,
  which depends on the variant for `punct` only: 32 characters in the
  POSIX Compatible variant, 23 in the standard one.
  `compatibility-blank-longer-formulation`, `compatibility-print-alt-def`:
  `blank` is the longer formulation that Annex C gives for older
  versions, and `print` is `graph` with the space separators.
  `compatibility-property-ranges-same-in-all-versions`: `space`, `blank`
  and `cntrl` are the same code points in every supported version.
- `has-compatibility-property-p-of-word-in-terms-of-id-continue-p`,
  `compatibility-word-and-id-continue`: `word` is `ID_Continue` without
  18 code points and with 144 others, the same in every supported
  version.  The 18 are those of `Other_ID_Start` and
  `Other_ID_Continue` except U+1885, U+1886, U+200C and U+200D; the 144
  are the 13 enclosing marks, 130 symbols that have `Alphabetic`, and
  U+2E2F.  `has-compatibility-property-p-of-digit-in-terms-of-decimal-digit-p`:
  the standard `digit` is the decimal digits.
  `has-compatibility-property-p-of-blank-in-terms-of-white-space-p`:
  `blank` is the code points that have `White_Space` and are not a
  newline sequence by themselves.
- `member-equal-of-simple-case-equivalents`: the list
  `simple-case-equivalents` has exactly the code points with the same
  simple case folding.  `len-of-simple-case-equivalents-upper-bound`:
  it has at most four.  `member-equal-of-simple-case-variants`,
  `len-of-simple-case-variants`: the code points that match another one
  are 2,938 in 16.0.0, 2,994 in 17.0.0 and 3,035 in 18.0.0.  Checked on
  every code point, for each version.
- `code-point-in-ranges-p-of-ranges-simple-case-closure`: the closure of
  a set under case has the code points that match one of the set.
  `simple-case-closed-p-of-compatibility-property-ranges`,
  `has-compatibility-property-p-when-simple-case-equivalent-p`: each
  compatibility property other than `lower` and `upper` is closed, in
  both variants.  `simple-case-closure-of-lower-and-upper`: the closure
  adds 1,459, 1,487 and 1,507 code points to `lower` in the three
  versions, and 1,450, 1,478 and 1,499 to `upper`.
  `simple-case-closure-of-ascii-and-marks`: the closure of ASCII adds
  U+017F and U+212A, and the closure of the marks adds three Greek
  letters, which match the mark U+0345.
  `simple-case-closure-of-phonetic-extensions-example`: the example of
  UTS #18, Section 1.5, with 133 and 140 code points.
- `len-of-logical-lines`: a text has one more line than it has newline
  sequences.  `not-newline-character-p-when-member-equal-of-logical-lines`:
  no line has a code point that is a newline sequence by itself.
  `logical-lines-when-no-newline-sequence`: a text without a newline
  sequence is one line.  These three are proved by induction, not by
  evaluation.
- `member-equal-of-regular-expression-match-ends`: a position is among the
  ends that the matcher lists from a start exactly when the regular
  expression matches the stretch from the start to it.  The proof is by
  induction on the definition of matching.
  `regular-expression-match-p-of-regular-expression-literal`: a literal
  matches the stretches of a text that are its string.
  `regular-expression-match-p-of-regular-expression-class-boundary`: the
  boundary of a class matches the empty stretch at the positions where
  exactly one of the code points around the position is in the class.
  `regular-expression-match-p-of-regular-expression-start-of-line` and
  `...-end-of-line`: the start of a line is the position 0 and each
  position after a code point that is a newline sequence by itself, the
  end of a line is the length of the text and each position before such a
  code point, and the position between U+000D and U+000A is neither. There
  is a theorem of this kind for each of the other boundaries: the start
  and the end of the code points of a class, and the lines that end with
  U+000A only or with U+000D U+000A, U+000D or U+000A.
  `capture-match-list-ends-of-regular-expression-capture-matches`: the
  matches with captures have the ends of `regular-expression-match-ends`,
  in the same order; and `regular-expression-search-captures-and-search`:
  the first match with captures is the first match.
  `regular-expression-match-p-of-lazy-regular-expression-plus`: a lazy
  repetition matches the stretches that the greedy one matches; the two
  differ in the order of the ends only.  The same for `X*?` and `X*`, and
  for `X??` and `X?`.
  `regular-expression-match-p-of-regular-expression-alt`: a choice matches
  what one of its alternatives matches.
  `regular-expression-match-p-of-regular-expression-search` and
  `regular-expression-search-when-match-p`: the search gives a match, and
  it finds one, that starts no later, whenever there is a match.
  `member-equal-of-regular-expression-ending-match-ends` and
  `member-equal-of-regular-expression-rejecting-match-ends`: the two
  other named orders of the matches list the ends of the same matches.
  For the second, which counts the repetitions of a repetition with
  numbers and rejects those that are not needed and match the empty
  stretch, the proof shows that the counts and the regular expression
  that the repetition stands for give the same ends.
  `regular-expression-ending-match-ends-when-repetitions-nonempty` and
  `regular-expression-rejecting-match-ends-when-repeated-parts-nonempty`:
  the three orders give the same list of ends, and so a search the same
  match (`regular-expression-ordered-search-when-repeated-parts-nonempty`),
  for a regular expression in which no repetition, with numbers or not,
  repeats a part that can match the empty stretch, as far as the form
  of the part says; the first two orders already when this holds of the
  `X+` of the regular expression whose repetitions with numbers are
  taken as what they stand for.
  `regular-expression-match-p-when-member-equal-of-all-matches` and
  `match-stretches-in-order-p-of-regular-expression-all-matches`: in
  each of the three named iterations, each element of the list of the
  matches of a text is a match, the matches come one after the other
  without overlapping, and the match after an empty match ends after
  it.  `regular-expression-all-matches-when-skipping`: the list of the
  `:skipping` iteration is that of the `:advancing` iteration without
  each empty match that starts where the match before it ends.
  `regular-expression-all-matches-when-not-nullable`: any two
  iterations give the same list for a regular expression that cannot
  match the empty stretch, as far as its form says.
- `string-class-resolve-correct`: the enhanced set that a character
  class with strings resolves to, by the rules of UTS #18, Annex D, has
  the strings that the operations of the class mean, for every class
  and every version; the proof is by induction on the class.  There is
  a theorem of this kind for each operation on enhanced sets, such as
  `enhanced-string-set-contains-p-of-symmetric-difference`.
  `regular-expression-match-p-of-string-set-expression` and
  `regular-expression-match-p-of-string-class-expression`: the regular
  expression of a set of strings, and that of a class that does not
  resolve to a full complement, match the stretches of a text that are
  strings of the set or of the class.
  `string-list-longest-first-p-of-string-list-sort-by-length`: in that
  regular expression no string comes after a shorter one.
  `string-property-set-of-rgi-emoji` and six more: the sets of the
  seven properties of strings are those of the predicates of the emoji
  sequences, such as `rgi-emoji-p`.
- `capture-match-list-ends-of-ending-capture-matches` and
  `capture-match-list-ends-of-rejecting-capture-matches`: the matches
  with captures of the `:ending` order and of the `:rejecting` order
  have the ends that the functions of those orders list, in the same
  order, whatever the captures at the start; each is proved by
  induction on the definition of the matcher.
  `regular-expression-ordered-search-captures-and-search`: in each of
  the three named orders, the first match with captures is the first
  match of `regular-expression-ordered-search`.
  `group-capture-with-index-of-group-captures-without`: after the
  captures of some groups are taken out of a list, those groups have no
  capture and the others have the one that they had.
- `character-class-contains-p-when-case-closed-and-equivalent` and
  `regular-expression-match-p-when-case-closed-and-loose-match`: a
  class whose lists of ranges and properties are under closures under
  case has both or neither of two code points with the same simple case
  folding, and a regular expression with such classes matches the same
  stretches of two texts with the same simple case folding.
  `regular-expression-match-p-of-case-insensitive-literal`: a literal
  matched without regard to case matches the stretches that have the
  same simple case folding as its string.  These are proved by
  induction, for every version.

About scripts, bidirectional classes, emoji, digits and blocks:

- `member-equal-of-code-point-script-and-script-extensions`: the script
  extensions of a code point contain its script, unless the script is
  `Common` or `Inherited`.  `consp-of-code-point-script-extensions`: they
  are never empty.
- `script-unknown-in-terms-of-general-category`: the script of a code
  point is `Unknown` exactly when the code point is unassigned, private
  use or a surrogate.
- `bidi-explicit-formatting-class-in-terms-of-bidi-class`: the full table
  of `Bidi_Class` agrees with the small table of the nine explicit
  formatting classes that `bidi-controls` has.
  `general-category-when-bidi-class-nonspacing-mark`: a code point of
  class `NSM` is a nonspacing or an enclosing mark.
- `code-point-bidi-bracket-of-partner-when-open`,
  `code-point-bidi-bracket-of-partner-when-close`: the partner of an
  opening paired bracket is a closing paired bracket whose partner is the
  first one, and the other way round.
  `code-point-bidi-mirroring-glyph-of-code-point-bidi-mirroring-glyph`:
  the mirroring glyph of a mirroring glyph is the first code point.
  `code-point-bidi-mirroring-glyph-when-bracket`: the partner of a paired
  bracket is its mirroring glyph.
  `scalar-value-p-of-code-point-bidi-mirroring-glyph`: a mirroring glyph
  is not a surrogate.
  `bidi-mirrored-p-when-code-point-bidi-mirroring-glyph`,
  `bidi-mirrored-p-when-code-point-bidi-bracket`: a code point with a
  mirroring glyph has `Bidi_Mirrored`, and so has a paired bracket, as
  the stability policies promise.
  `code-point-bidi-class-when-bidi-mirrored-p`: a code point with
  `Bidi_Mirrored` has the class `ON`.
- `emoji-p-when-emoji-presentation-p` (and the same for the modifiers,
  the modifier bases and the regional indicators);
  `extended-pictographic-p-or-emoji-component-p-when-emoji-p`: an emoji is
  a pictograph or an emoji component.  `emoji-modifier-p-alt-def`,
  `regional-indicator-p-alt-def`, `emoji-component-ranges-alt-def`: these
  three are the same code points in every supported version.
- `emoji-sequence-of-one-kind`: an emoji sequence is fully qualified,
  minimally qualified or unqualified, and only one of the three.
  `unqualified-emoji-p-alt-def`: it is unqualified exactly when its first
  code point is not a qualified emoji character.
  `fully-qualified-emoji-p-when-rgi-emoji-p`: every RGI emoji is fully
  qualified.
- `decimal-digit-value-of-decimal-digit-zero-plus`: the decimal digits of a
  system are ten consecutive code points with the values 0 to 9; so
  `decimal-digit-zero`, the code point of a digit less its value, tells the
  systems of digits apart.  `decimal-digit-p-in-terms-of-general-category`:
  the decimal digits are the code points of category `Nd`.
- `code-point-numeric-value-iff-numeric-type-not-none`: a code point has
  a `Numeric_Value` exactly when its `Numeric_Type` is not `None`.
  `decimal-digit-p-in-terms-of-code-point-numeric-type`,
  `code-point-numeric-value-when-decimal-digit-p`: the type is `Decimal`
  exactly for the decimal digits, with the same value; the two come from
  different files.
  `digit-value-p-of-code-point-numeric-value-when-digit`: the value of a
  code point of type `Digit` is a whole number from 0 to 9.
  `code-point-numeric-type-when-general-category-is-number`: a code point
  of category `Nd`, `Nl` or `No` has a type other than `None`.
  `numeric-type-digit-ranges-same-in-all-versions`: the code points of
  type `Digit` are the same 128 in every version.  The last three are
  rows of the table of Property Value Stability.
- `code-point-decomposition-type-is-none`,
  `code-point-decomposition-type-is-canonical`: the `Decomposition_Type`
  is `None` exactly when `decomposition-mapping` gives no mapping, and
  `Canonical` exactly when it says that the mapping is canonical; the
  type and the mapping come from different files.
- `canonically-ordered-p-of-decomposition-mapping`,
  `canonically-ordered-p-of-decomposition`,
  `len-of-canonical-decomposition-mapping`,
  `no-canonical-mapping-of-second-of-canonical-decomposition-mapping`,
  `starter-p-of-first-of-canonical-decomposition-mapping`: the
  decomposition mappings and the full decompositions are in canonical
  order; a canonical mapping has one or two code points; the second of
  two has no canonical mapping; and the first of two is a starter,
  unless the code point is U+0344, U+0F73, U+0F75 or U+0F81.
  `code-point-general-category-when-not-starter-p`: a code point whose
  combining class is not 0 has the category `Mn` or `Mc`.  These are
  rows of the same table.
- `len-of-to-casefold-upper-bound`,
  `utf-8-list-length-of-to-casefold-upper-bound`,
  `utf-16-list-length-of-to-casefold-upper-bound`: the case folding of a
  list has at most three times its code points, its bytes of UTF-8 and
  its code units of UTF-16; `len-of-ustring=>utf8-of-to-casefold-upper-bound`
  and `len-of-utf-16-encode-of-to-casefold-upper-bound` say the same of
  the encoders, for a list of scalar values.
  `nfc-of-one-code-point-upper-bounds` (and the same for the other three
  forms): the NFC form of a code point alone has at most 3 code points,
  3 times its bytes of UTF-8 and 3 times its code units of UTF-16; for
  NFD the three numbers are 4, 3 and 4, and for NFKC and NFKD they are
  18, 11 and 18.  `case-folding-expansion-is-reached` and
  `normalization-expansion-is-reached` have a code point for each
  number.
  `len-of-nfc-upper-bound`, `utf-8-list-length-of-nfc-upper-bound`,
  `utf-16-list-length-of-nfc-upper-bound`: the NFC form of a list has at
  most three times its code points, its bytes of UTF-8 and its code units
  of UTF-16.
- `len-of-block-ranges-upper-bound`: a block is one range.
  `block-ranges-of-later-version`: a block of a version is the same block
  in every later version.

About the other binary properties of `PropList.txt`, `Math` and
`Grapheme_Base`:

- `math-p-in-terms-of-other-properties`: `Math` is the category `Sm` and
  `Other_Math`, as `DerivedCoreProperties.txt` derives it.
  `code-point-general-category-when-other-math-p`: no code point of
  `Other_Math` has the category `Sm`.
- `grapheme-base-p-in-terms-of-other-properties`: `Grapheme_Base` is
  every code point without the categories `Cc`, `Cf`, `Cs`, `Co`, `Cn`,
  `Zl` and `Zp` and without `Grapheme_Extend`, as that file derives it.
  `assigned-p-when-grapheme-base-p`,
  `not-grapheme-extend-p-when-grapheme-base-p`: a code point that has it
  is assigned and does not have `Grapheme_Extend`.
- `default-ignorable-p-in-terms-of-other-properties`:
  `Default_Ignorable_Code_Point` is `Other_Default_Ignorable_Code_Point`,
  the category `Cf` and `Variation_Selector`, without `White_Space`,
  U+FFF9 to U+FFFB, U+13430 to U+13440 and
  `Prepended_Concatenation_Mark`, as that file derives it.
  `default-ignorable-p-in-terms-of-other-properties-as-in-uax44`: the
  same with U+13430 to U+1343F, the range that UAX #44 gives (see "Issues
  found in the specifications and in other software").
  `default-ignorable-derivation-without-white-space`: no code point of
  `White_Space` is in the union, so that part of the derivation takes
  nothing away in the supported versions.
- `hex-digit-p-in-terms-of-decomposition`: a code point has `Hex_Digit`
  exactly when it has `ASCII_Hex_Digit`, or its `Decomposition_Type` is
  `Wide` and its mapping is one code point that has `ASCII_Hex_Digit`.
  `hex-digit-relations-examples`: U+1D7CE MATHEMATICAL BOLD DIGIT ZERO,
  whose type is `Font` and whose mapping is U+0030, does not have it.
- `ideographic-p-when-unified-ideograph-p`,
  `code-point-general-category-when-unified-ideograph-p`: a code point
  that has `Unified_Ideograph` has `Ideographic` and the category `Lo`.
  `decomposition-mapping-when-unified-ideograph-p`: it has no
  decomposition mapping.  `decomposition-mapping-when-ideographic-p`: an
  ideographic code point that has a mapping is mapped to one code point,
  which has `Unified_Ideograph`.  `ideograph-decompositions-examples`:
  U+FA0E CJK COMPATIBILITY IDEOGRAPH-FA0E has `Unified_Ideograph` and no
  mapping; U+2F00 KANGXI RADICAL ONE is mapped to U+4E00 and is not
  ideographic.
- `at-most-one-ideographic-description-property`: no code point has two
  of `Radical`, `IDS_Unary_Operator`, `IDS_Binary_Operator` and
  `IDS_Trinary_Operator`.  `not-ideographic-p-when-radical-p`,
  `not-ideographic-p-when-ids-operator-p`: none of them is ideographic.
- `terminal-punctuation-p-when-sentence-terminal-p`: a code point of
  `Sentence_Terminal` has `Terminal_Punctuation`.  `dash-p-when-hyphen-p`:
  a code point of `Hyphen` has `Dash`, unless it is U+00AD, U+30FB or
  U+FF65.  `code-point-general-category-when-terminal-punctuation-p`:
  the category of a code point of `Terminal_Punctuation` is `Po`.
  `general-category-punctuation-p-when-quotation-mark-p`: a quotation
  mark is punctuation.  `code-point-general-category-when-dash-p`: the
  category of a dash is `Pd` or `Sm`, unless it is U+2053 SWUNG DASH,
  whose category is `Po`.
- `code-point-general-category-when-logical-order-exception-p`,
  `code-point-script-when-logical-order-exception-p`: a code point of
  `Logical_Order_Exception` has the category `Lo` and the script `Thai`,
  `Lao`, `New_Tai_Lue` or `Tai_Viet`.
- `code-point-general-category-when-modifier-combining-mark-p`,
  `canonical-combining-class-when-modifier-combining-mark-p`,
  `code-point-script-when-modifier-combining-mark-p`: a code point of
  `Modifier_Combining_Mark` has the category `Mn`, the combining class
  220 or 230, and the script `Arabic` or `Inherited`.
- The properties that are the same in all the supported versions, each
  with a theorem that lists its ranges or says so: `ASCII_Hex_Digit`,
  `Hex_Digit`, `Dash`, `Hyphen`, `Quotation_Mark`, `Radical`, the three
  properties of the operators, `Logical_Order_Exception`,
  `Other_Default_Ignorable_Code_Point` and
  `Default_Ignorable_Code_Point`.  Of these the Standard stabilizes only
  `Hyphen` (UAX #44, Section 2.3.4).

About confusable strings and mixed scripts (UTS #39):

- `own-prototype-listp-of-prototype`,
  `replace-by-prototypes-of-replace-by-prototypes`: each code point of a
  prototype is its own prototype, so replacing code points by their
  prototypes a second time changes nothing.
- `internal-skeleton-of-nfc`, `internal-skeleton-of-nfd`,
  `internal-skeleton-when-canonical-equivalent-p`: a list, its NFC form
  and its NFD form have the same internal skeleton, and so do canonical
  equivalents.  `nfd-memberp-of-internal-skeleton`: the internal skeleton
  is in NFD.
- `internal-skeleton-of-internal-skeleton-from-v18.0.0`: from Unicode
  18.0.0 on, the internal skeleton of the internal skeleton of a list is
  the internal skeleton of the list, as the specification says.
- `internal-skeleton-of-internal-skeleton`: in every version, that holds
  for a list that has none of the code points of
  `internal-skeleton-unstable-code-points`, of which there are thirteen in
  16.0.0 and 17.0.0 and none in 18.0.0.
  `internal-skeleton-of-internal-skeleton-when-unstable`: it fails for
  each of the thirteen.  So in 16.0.0 and 17.0.0 the data does not do what
  the specification says of it; the documentation topic
  `skeleton-idempotence` has an example.
- `confusable-p-reflexive`, `confusable-p-symmetric`,
  `confusable-p-transitive`: being confusable is an equivalence relation.
  `confusable-p-in-context-counterexample`: two confusable lists with the
  same code points put before them need not be confusable, although
  UTS #39, Section 6.1, says that they are (see "Issues found in the
  specifications and in other software").
- `potential-mixed-script-confusable-p-in-terms-of-rules`: the potential
  mixed-script confusables, which are not in UTS #39 but in the Rust
  crate `unicode-security`, are the allowed code points whose `Script` is
  not `Common`, `Inherited` or `Unknown` and for which one of the two
  rules of the crate holds: an allowed code point with the same prototype
  has another `Script` (`same-prototype-other-script-p`), or the
  prototype has two or more allowed code points, in other scripts, as the
  rule for such prototypes says (`prototype-in-other-scripts-p`).  The
  sets are computed from the rules when the book is certified; the
  theorem is proved by checking them on every code point.
- `confusable-p-when-canonical-equivalent-p`: canonical equivalents are
  confusable.
- `confusable-p-in-terms-of-kinds`,
  `not-mixed-script-confusable-p-when-single-script-confusable-p`,
  `mixed-script-confusable-p-when-whole-script-confusable-p`: confusable
  strings are single-script confusables or mixed-script confusables, not
  both, and whole-script confusables are mixed-script confusables.
- `resolved-script-set-of-append`: the resolved script set of two lists
  put together is the intersection of their resolved script sets.
  `mixed-script-p-of-append-when-mixed-script-p-left` (and `-right`): a
  list with a mixed-script part is mixed-script.
  `not-script-set-empty-p-of-code-point-augmented-script-set`: a single
  code point is never mixed-script.
- `traditional-han-with-latin-in-resolved-script-set-when-latin`: from
  Unicode 18.0.0 on, a resolved script set that has Latin also has
  `Hntl`, so no list has the resolved script set `{Latn}`.

About the unlikely sequences of combining marks (UTS #39, Section 5.4):

- `repeated-nonspacing-mark-p-when-doubled-nonspacing-mark-p`: a list in
  which a nonspacing mark is directly followed by the same mark has a
  nonspacing mark that is there again among the nonspacing marks that
  directly follow it, so the second reading of the check forbids
  whatever the first one forbids.
- `doubled-nonspacing-mark-p-of-append`,
  `repeated-nonspacing-mark-p-of-append`,
  `long-nonspacing-mark-run-p-of-append`: when a check finds something
  in one of two lists, it finds it in the two lists put together.
- `repeated-nonspacing-mark-exec-in-terms-of-repeated-nonspacing-mark-p`:
  the pass over the list by which `repeated-nonspacing-mark-p` is
  executed, which keeps the nonspacing marks of the sequence that it is
  in, finds a mark that is one of the kept ones exactly when the
  definition does or a nonspacing mark at the start of the list is one
  of the marks that it was given.

About the restriction levels (UTS #39, Section 5.2):

- `detect-restriction-level-by-process-correct`: the logical process of the
  specification, which computes the level of a string from its SOSS,
  gives the levels as the specification defines them, for every string,
  identifier profile and version.  For Moderately Restrictive, the
  process asks for a Recommended script in the intersection of the
  entries of the SOSS that do not contain Latin, and the definition asks
  for Latin and one other Recommended script that cover the string; the
  two are the same for a string that is not single-script.
- `scripts-cover-p-of-latin-han-hiragana-katakana`,
  `scripts-cover-p-of-latin-han-bopomofo`,
  `scripts-cover-p-of-latin-han-hangul`: the two forms that the
  specification gives for each set of scripts of Highly Restrictive
  (Latin, Han, Hiragana and Katakana, or Latin and `Jpan`, and so on)
  cover the same strings, as it says.
- `restriction-level-qualifies-p-when-<=`: the levels are nested.
  `restriction-level-qualifies-p-of-detect-restriction-level`,
  `restriction-level-number-of-detect-restriction-level-<=`: a string qualifies
  as its restriction level and as no level before it.
- `single-script-p-when-ascii-code-point-listp`: a list of code points in
  the ASCII range is single-script, so the first case of the definition
  of Single Script is part of the second.
- `scripts-cover-p-of-singleton`: a set of one script covers a string
  exactly when the script is in the resolved script set of the string.

About the chunks of an identifier (UTS #55):

- `flatten-of-identifier-chunks`: the chunks of a list, put together in
  order, are the list.  `not-member-equal-of-nil-and-identifier-chunks`:
  no chunk is empty.  `consp-of-identifier-chunks`: a list has a chunk
  exactly when it is not empty.
- `script-extensions-of-titlecase-letter`: the `Script_Extensions` of a
  titlecase letter is its `Script` alone.  The specification writes
  `\p{Grek}` for the Greek titlecase letters, which could be read as
  either property; by this theorem the two readings are the same.
- `confusing-chunk-p-when-allowed-witness`: a chunk whose restriction
  level is above Highly Restrictive is confusing if some string Y is
  confusable with it, has a resolved script set that is neither empty
  nor ALL and is within the union of the `Script_Extensions` of the
  chunk (`chunk-script-witness-p`, which is executable), and has only
  allowed code points.  `confusing-chunk-p-when-chunk-witness-p` is the
  same with a Y that is in the General Security Profile.
  `confusing-chunk-examples`: the three chunks that the specification
  gives as confusing are confusing, the third in 16.0.0 and 17.0.0.
  `not-chunk-script-witness-p-when-latin-from-v18.0.0`,
  `not-chunk-script-witness-p-when-ascii-from-v18.0.0`: from 18.0.0 on,
  no string whose resolved script set has Latin satisfies the
  conditions, and so no ASCII string does.
  `not-chunk-script-witness-p-when-script-with-writing-system`, in
  `visibly-mixed-script-chunks`: the same in every version for Han,
  Bopomofo, Hiragana, Katakana and Hangul, which come with `Hanb`,
  `Jpan` or `Kore` (`script-with-writing-system-p`).
- `not-chunk-witness-p-when-chunk-scripts-blocked-p`: no string
  satisfies the four conditions for a chunk whose scripts are all
  blocked (`chunk-scripts-blocked-p`, which is executable): each script
  of the `Script_Extensions` of the chunk comes with a writing system
  that uses several scripts, or some code point of the bidirectional
  skeleton of the chunk is in the internal skeleton of no code point,
  and of no mirroring glyph of one, that has the script in its augmented
  script set and whose canonical decomposition has only code points that
  satisfy `allowed-decomposition-p` (see below).
  `visibly-mixed-script-chunk-p-when-chunk-scripts-blocked-p`,
  `not-confusing-chunk-p-when-chunk-scripts-blocked-p`: so such a chunk
  is visibly mixed-script if its restriction level is above Highly
  Restrictive, and it is not confusing.
  `visibly-mixed-script-chunk-examples`: the three chunks that the
  specification gives as visibly mixed-script are so in each version;
  `micro` followed by U+15AF is confusing exactly in 16.0.0 and 17.0.0,
  and visibly mixed-script exactly in 18.0.0; and U+0394 followed by
  U+1D42D MATHEMATICAL BOLD SMALL T satisfies the conditions (a) to (c)
  for U+0394 followed by the letter t and is not in the General Security
  Profile.
- `allowed-decomposition-listp-of-nfd-when-general-security-profile-p`:
  every code point of the NFD form of a string in the General Security
  Profile is allowed, or is a conjoining jamo, or is one of three code
  points in 16.0.0 and fifteen in 17.0.0 and 18.0.0
  (`allowed-decomposition-p`, `allowed-decomposition-exceptions`).  The
  proof checks, on every code point, that the canonical decomposition of
  an allowed code point has only such code points.
  `member-equal-of-internal-skeleton-of-append`: a code point is in the
  internal skeleton of two lists put one after the other exactly when it
  is in the internal skeleton of one of the two.
- `general-security-profile-p-when-identifier-allowed-listp`,
  `general-security-profile-p-when-nfc-is-allowed`,
  `general-security-profile-p-when-nfd-is-allowed`: a string is in the
  General Security Profile if its code points are allowed, or those of
  its NFC form, or those of its NFD form.
  `general-security-profile-p-when-canonical-equivalent-p`: two
  canonically equivalent strings are both in the profile or both out of
  it.  `general-security-profile-examples`: in 17.0.0, U+0114 followed
  by the jamo U+1100 and U+1161 is in the profile, and neither its NFC
  form nor its NFD form has only allowed code points.
- `source-code-security-profile-p-when-allowed`,
  `source-code-security-profile-p-when-nfc-is-allowed`: a string is in the
  General Security Profile for the identifiers of source code of UTS #55
  if its join controls, in its NFC form, satisfy the conditions on their
  contexts, and its code points, or those of its NFC form, are allowed or
  are join controls.
  `source-code-security-profile-p-when-canonical-equivalent-p`: two
  canonically equivalent strings are both in the profile or both out of
  it.  `source-code-security-profile-p-when-general-security-profile-p`:
  every string in the General Security Profile is in the profile for
  source code.
  `security-profile-with-join-controls-p-when-no-join-controls`: a string
  whose NFD form has no join control is in the General Security Profile
  exactly when it is in that profile with the join controls allowed.
  `source-code-security-profile-examples`: the examples of UTS #55,
  Section 5.1.3.
- `newline-character-p-in-terms-of-line-break`: the seven code points
  that are a newline sequence by themselves in UTS #18 are the code points
  whose `Line_Break` is `BK`, `CR`, `LF` or `NL`, the hard line breaks of
  UAX #14; so the comment content atoms of UTS #55 are the lines of
  `logical-lines`.  `block-comment-warning-examples`: the check of the
  extent of block comments of UTS #55, Section 5.1.5, warns about its two
  examples, and not about the second without its asterisk operator and
  its two solidi.

About the order in which source code is displayed (UTS #55, Section 4.1):

- `basic-ordering-of-first-example`, `basic-ordering-of-second-example`:
  the line of thirteen atoms of UTS #55, Section 4.1.1, and the line of
  twenty-five atoms of Section 4.1.2, as the basic ordering displays them
  with the atoms from left to right and from right to left.  For the
  second line, the Unicode Bidirectional Algorithm alone, in a paragraph
  from left to right, exchanges the three arguments of the call; the
  basic ordering with the atoms from left to right leaves each atom
  where it is in the text.  For both lines and both orders of the atoms,
  the algorithm displays the line with the isolates of Section 4.1.2.1
  in the basic ordering.
- `basic-ordering-with-isolates-differences`: seven lines for which the
  algorithm does not display the line with the isolates in the basic
  ordering (see "Issues found in the specifications and in other
  software").  `bidi-separators-and-newline-characters`: the code
  points whose `Bidi_Class` is `B` are four hard line breaks and U+001C,
  U+001D and U+001E; those whose `Bidi_Class` is `S` are U+000B, which
  is a hard line break, the tab and U+001F.  So five separators of the
  algorithm can be inside an atom.
- `nested-ordering-of-plain-atoms`: for a line whose atoms are all
  atoms of the basic ordering, the equivalent isolate insertion with
  the step for nested languages, the order and the levels that it
  gives, and the order described without isolates, are those of the
  basic ordering (`nested-text-with-isolates-of-plain-atoms`,
  `nested-ordering-with-isolates-order-of-plain-atoms`,
  `nested-ordering-with-isolates-levels-of-plain-atoms`,
  `nested-ordering-order-of-plain-atoms`).
  `nested-text-with-isolates-originals`: the insertion inserts
  characters and changes nothing else; the list of the origins has an
  element for each character of the line with the isolates
  (`len-of-nested-text-with-isolates-origins`), and the characters that
  it does not give as inserted are the characters of the line, in their
  order (`source-originals-of-nested-text-with-isolates`).  Each is
  proved by induction on the structure of the text, for every text.

About the conversion of source code to plain text (UTS #55, Section
5.2).  The three theorems are for the lines each of whose atoms has a
code point, has no paragraph separator and, if it is a whitespace atom,
can have a mark put before it (`conversion-atoms-regular-p`); they hold
for every character that ends the line and for both values of the
variable `Needs_LRM` before it:

- `plain-text-conversion-of-atoms-idempotent`: the conversion of the
  atoms that the conversion of a line gives yields the same atoms, and
  the same value of `Needs_LRM` after the line.
  `plain-text-conversion-of-lines-idempotent`: the conversion of the
  lines that the conversion gives yields the same lines.  The proof
  takes the conversion of one atom apart: a second conversion of an
  atom changes nothing when the atom is followed by a character that
  is not a paragraph separator in the second only if it was in the
  first, and when both are the same if `Needs_LRM` is set after the
  atom; and that holds of an atom and the atoms after it, before and
  after their conversion.  The errors that the two conversions report
  can differ.
- `no-directional-formatting-warning-after-conversion`: when the
  conversion of a line reports no error, no atom of the line that it
  gives is followed by a character that is not a paragraph separator
  and has an isolate initiator without a matching `PDI`, or an
  embedding initiator, in no isolate, without a matching `PDF`
  (`directional-formatting-warning-p`, the diagnostic of UTS #55,
  Section 5.1.6).

About the conversion of source code to plain text with the four
changes of this library (`corrected-plain-text-conversion`), for a line
that is plain: it has no explicit directional formatting character, no
character that rule X9 removes and no paragraph separator
(`bidi-plain-p`).  The display is that of the Unicode Bidirectional
Algorithm for a paragraph from left to right (`bidi-display`), and the
order of the specification is the basic ordering with the atoms from
left to right (`basic-ordering-display`):

- `plain-text-display-when-self-contained-atoms`: a plain line whose
  atoms are self-contained segments
  (`bidi-self-contained-segments-p`), and whose comment content atoms
  are each a paragraph from left to right alone, is displayed as plain
  text in the basic ordering.  This is for any such line, converted or
  not: it is the theorem about self-contained segments, with the atoms
  for segments.
- `corrected-plain-text-conversion-gives-self-contained-atoms`: the
  atoms that the loop over the atoms of the conversion gives without an
  error are self-contained segments, when the atoms of the line are
  regular (`conversion-atoms-regular-p`), the converted line is plain,
  each converted atom with a character from right to left asks for a
  mark after it (`conversion-atoms-end-right-to-left-p`), and no
  bracket of such an atom is paired with a bracket of another atom
  (`conversion-atoms-brackets-apart-p`).  The proof is by induction on
  the atoms.  It shows what the variable `Needs_LRM` stands for: when
  it is set before an atom, the converted text from that atom on turns
  to left to right before any other letter or number, and does not
  start with a character that attaches to the text before it, because
  a mark is put there or the atom passes the two tests of its start.
  Those are the conditions on the classes of the guarded segments.
- `plain-text-display-after-corrected-conversion`: the two together.
  Under the conditions of both, the line that the conversion gives is
  displayed as plain text in the basic ordering.
- `plain-text-bracket-error-p-when-plain`: for a plain line, the check
  of the bracket pairs that the conversion makes
  (`plain-text-bracket-error-p`) is the negation of the condition on
  the bracket pairs of the second theorem.  The two are stated in two
  ways.  The check finds the pairs with the functions that follow the
  algorithm through its isolating run sequences, and then goes through
  the pairs, looking for the atoms of the two brackets of each.  The
  condition takes the pairs of the line as one sequence, and goes
  through the atoms, looking at every pair for each.  The theorem
  rests on two facts: in a plain paragraph the pairs of the first kind
  are those of the second
  (`bracket-pairs-of-bidi-paragraph-directed-pairs-when-plain` and
  `bidi-paragraph-bracket-overflow-p-when-plain`, in
  `bidi-plain-bracket-pairs`); and the opening bracket of a pair is
  before its closing bracket.
- `plain-text-display-after-corrected-conversion-of-line`: the third
  theorem for the conversion of a line
  (`corrected-plain-text-conversion-of-line`), whose error is that of
  the loop over the atoms or that of the check of the bracket pairs.
  The condition on the bracket pairs is no longer a hypothesis: a line
  of regular atoms that is converted without an error, that is plain
  after the conversion, and each of whose converted atoms with a
  character from right to left asks for a mark after it, is displayed
  as plain text in the basic ordering, when its comment content atoms
  are paragraphs from left to right.

Two things are not proved.  An atom with a character from right to left
whose last letter is from left to right, such as the text of a string
with a Hebrew word and then an English one, is outside the second
theorem.  And so is every line that is not plain after the conversion:
a comment written from right to left gets U+2068.  The checks that are
run by hand have lines of those kinds (see "Validation").

About grapheme clusters (UAX #29).  What says that the rules are right is
the test `GraphemeBreakTest.txt` (see "Validation"); these theorems are
about the clusters and the properties:

- `flatten-of-grapheme-clusters`: the extended grapheme clusters of a
  list, put together in order, are the list.
  `not-member-equal-of-nil-and-grapheme-clusters`: no cluster is empty.
  `consp-of-grapheme-clusters`: a list has a cluster exactly when it is
  not empty.  `grapheme-clusters-in-terms-of-grapheme-pieces`: the
  clusters are the pieces between the positions whose rules make a
  boundary.
- `grapheme-cluster-break-extend-iff`: a code point has the
  `Grapheme_Cluster_Break` value `Extend` exactly when it has
  `Grapheme_Extend` or `Emoji_Modifier` (UAX #29, Table 2).
  `grapheme-cluster-break-ranges-of-spacing-mark` and
  `grapheme-cluster-break-ranges-of-control`: the code points of
  `SpacingMark` and of `Control` are those that Table 2 describes, except
  that those of `Grapheme_Extend` are not `Control` (see "Issues found in
  the specifications and in other software").
  `code-point-grapheme-cluster-break-when-hangul-syllable-p`: a Hangul
  syllable is `LV` if it has no trailing consonant and `LVT` if it has
  one, by the arithmetic of the Hangul syllables; and only Hangul
  syllables are `LV` or `LVT`.
- `grapheme-extend-p-in-terms-of-other-properties`: `Grapheme_Extend` is
  `Me`, `Mn` and `Other_Grapheme_Extend`, as `DerivedCoreProperties.txt`
  says.  `indic-conjunct-break-consonant-iff` and two more: the three
  lists of ranges of `Indic_Conjunct_Break` have no code point in common,
  so each value is had exactly by the code points of its list.
- `grapheme-clusters-of-nfd`: for a list without U+21AE, the extended
  grapheme clusters of its NFD form are the NFD forms of its clusters,
  in order (UAX #29, Section 3).
  `grapheme-clusters-when-canonical-equivalent-p`: so two canonical
  equivalents without U+21AE have the same number of clusters, and their
  clusters are canonical equivalents one by one.
  `grapheme-clusters-of-nfd-counterexample`: a list with U+21AE for which
  that fails (see "Issues found in the specifications and in other
  software").  The proof uses facts about the data that are checked on
  every code point: every non-starter has the `Grapheme_Cluster_Break`
  `Extend`, the `Indic_Conjunct_Break` `Extend` or `Linker`, and not
  `Extended_Pictographic`; and the rules see the canonical decomposition
  of every code point but U+21AE as they see the code point.
- `legacy-grapheme-boundary-p-when-grapheme-boundary-p`: every boundary
  of the extended grapheme clusters is a boundary of the legacy ones.
  `legacy-grapheme-clusters-of-nfd` and
  `legacy-grapheme-clusters-when-canonical-equivalent-p`: the same as
  for the extended clusters, for the legacy ones.
- `grapheme-boundary-p-between-nonspacing-marks` and
  `grapheme-boundary-p-between-base-character-and-nonspacing-mark`: in
  both variants, no boundary within a sequence of nonspacing marks, nor
  between a base character and a nonspacing mark after it (UAX #29,
  Section 6.1).
- `grapheme-break-class-is-one-of-grapheme-break-classes`: the
  `Grapheme_Cluster_Break`, the `Indic_Conjunct_Break` and the
  `Extended_Pictographic` of every code point are one of 18 combinations
  in 16.0.0 and 17.0.0, and one of 19 in 18.0.0.
  `grapheme-boundary-p-in-terms-of-grapheme-break-state` and
  `grapheme-clusters-in-terms-of-grapheme-break-state`, with the same two
  for the legacy clusters: a state of six components, updated at each
  code point, decides the boundaries as the rules do, so that one pass
  over a list gives its clusters (UAX #29, Section 6.3).
- `regex-clusters-of-extended-grapheme-cluster-regex` and
  `regex-clusters-of-legacy-grapheme-cluster-regex`: for every list of
  code points, the clusters that the regular expressions of UAX #29,
  Table 1b, determine, with the first match taken, are the extended and
  the legacy grapheme clusters of the rules (UAX #29, Section 6.3).  The
  proof follows the list with the state of the rules and with what is
  left to match of the regular expression, and evaluates a check of the
  pairs of these that are reached, for each version.
  `regex-match-lengths-of-cons`: the matches of a regular expression at
  the start of a list are given by its derivatives by the first code
  point.
- `grapheme-cluster-break-ranges-of-prepend`, and
  `grapheme-cluster-break-ranges-of-l` and four more: the values
  `Prepend`, `L`, `V`, `T`, `LV` and `LVT` of `Grapheme_Cluster_Break` are
  what UAX #29, Table 2, describes with `Indic_Syllabic_Category` and
  `Hangul_Syllable_Type`, with the Kirat Rai vowel signs that it adds to
  `V`.  `indic-conjunct-break-linker-ranges-derivation` and two more:
  `Indic_Conjunct_Break` is what UAX #44 derives it from, in each version.
- `grapheme-boundary-p-between-hangul-characters`: between two jamo or
  precomposed Hangul syllables, there is a boundary of the grapheme
  clusters, in both variants, exactly where there is a syllable break
  (UAX #29, Section 8, Table 6).
  `standard-korean-syllable-block-p-in-terms-of-form`: the standard
  Korean syllable blocks are the lists of the form `(L+ V+ T*) | (L* LV
  V* T*) | (L* LVT T*)` (UAX #29, Section 8.1).
  `nfc-of-modern-standard-korean-syllable-blocks`: a modern leading
  consonant and vowel, with or without a trailing consonant, have an NFC
  of one precomposed syllable.
  `standard-korean-jamo-sequence-listp-of-hangul-standard-syllables`:
  with the fillers of UAX #29, Section 8.2, the syllables of a sequence
  of jamo are standard Korean syllable blocks.

About the word boundaries (UAX #29).  What says that the rules are right
is the test `WordBreakTest.txt` (see "Validation"); these theorems are
about the words and the grapheme clusters:

- `flatten-of-words`: the words of a list, put together in order, are the
  list.  `not-member-equal-of-nil-and-words`: no word is empty.
  `consp-of-words`: a list has a word exactly when it is not empty.
  `words-in-terms-of-word-pieces`: the words are the pieces between the
  positions whose rules make a boundary.
- `legacy-grapheme-boundary-p-when-word-boundary-p`: a word boundary is a
  boundary of the legacy grapheme clusters, unless the rule of the legacy
  clusters there is GB12 or GB13, which pair the regional indicators.
  `grapheme-boundary-p-when-word-boundary-p`: it is a boundary of the
  extended grapheme clusters, unless the rule of the extended clusters
  there is GB9a, GB9b, GB9c, GB12 or GB13.  The proof uses facts about
  the data that are checked on every code point: a code point whose
  `Grapheme_Cluster_Break` is `Extend` or `ZWJ` has the `Word_Break`
  `Extend`, `Format` or `ZWJ`; one whose `Grapheme_Cluster_Break` is
  `CR`, `LF`, `L`, `V`, `T`, `LV` or `LVT` has the `Word_Break` `CR`,
  `LF` or `ALetter`; and one whose `Word_Break` is `Newline`, `CR` or
  `LF` has the `Grapheme_Cluster_Break` `Control`, `CR` or `LF`.
  `word-boundaries-and-grapheme-clusters-examples`: texts with a word
  boundary inside a grapheme cluster of both variants, or of the
  extended variant, and a text with U+21AE whose words are not those of
  its NFD, although UAX #29, Section 6.1, says otherwise (see "Issues
  found in the specifications and in other software").

About the sentence boundaries (UAX #29).  What says that the rules are
right is the test `SentenceBreakTest.txt` (see "Validation"); these
theorems are about the sentences, the property, the grapheme clusters
and the words:

- `flatten-of-sentences`: the sentences of a list, put together in
  order, are the list.  `not-member-equal-of-nil-and-sentences`: no
  sentence is empty.  `consp-of-sentences`: a list has a sentence
  exactly when it is not empty.  `sentences-in-terms-of-sentence-pieces`:
  the sentences are the pieces between the positions whose rules make a
  boundary.
- `sentences-when-not-has-sentence-ender-p`: a list that is not empty
  and has no code point whose `Sentence_Break` is `Sep`, `CR`, `LF`,
  `STerm` or `ATerm` is one sentence.
  `not-sentence-boundary-p-when-not-has-sentence-ender-p`: there is a
  sentence boundary at a position inside a list only if such a code
  point is before the position.
  `sentence-boundary-p-when-sentence-break-parasep-p`: there is a
  boundary after `Sep`, `CR` and `LF`, except between `CR` and `LF`.
  `not-sentence-boundary-p-when-sb5-ignorable-p`: there is none before a
  code point whose `Sentence_Break` is `Extend` or `Format`, except after
  `Sep`, `CR` and `LF`.
  `not-sentence-boundary-p-when-not-after-ender-close-or-sp`: there is
  none at a position where the nearest code point before it that rule
  SB5 does not ignore has a `Sentence_Break` other than `Sep`, `CR`,
  `LF`, `STerm`, `ATerm`, `Close` and `Sp`.
- `sentence-break-ranges-of-extend` and thirteen more, one for each
  value of `Sentence_Break` but `Other`: the ranges of the code points
  of the value, in terms of other properties, in each supported version.
  For `CR`, `LF`, `Sep`, `Extend`, `Sp`, `Lower`, `Upper`, `ATerm`,
  `SContinue`, `STerm` and `Close` they are those that the row of
  UAX #29, Table 4, describes.  For the other three they are not:
  `Format` is `General_Category=Format` without the code points whose
  `Sentence_Break` is `Extend` or `Numeric`; `OLetter` is `Alphabetic`
  and U+05F3, without `Lower`, `Upper` and `Extend`, and so without
  U+00A0; `Numeric` is `Line_Break=Numeric` and
  `General_Category=Decimal_Number`.  `sentence-break-and-table-4` has a
  code point for each difference (see "Issues found in the
  specifications and in other software").
- `legacy-grapheme-boundary-p-when-sentence-boundary-p`: a sentence
  boundary is a boundary of the legacy grapheme clusters, unless the
  rule of the legacy clusters there is GB9 or GB11.
  `grapheme-boundary-p-when-sentence-boundary-p`: it is a boundary of
  the extended grapheme clusters, unless the rule of the extended
  clusters there is GB9, GB9a, GB9b or GB11, or the version is 18.0.0
  and the rule is GB9c.  `sentence-boundary-p-inside-grapheme-cluster`:
  where a sentence boundary is not a boundary of the extended grapheme
  clusters, the rule of the clusters is GB9 and the code point after the
  position is an emoji modifier; or it is GB9a and that code point is
  U+0E33 or U+0EB3; or it is GB9b and the code point before the position
  is U+070F; or it is GB9c and the version is 18.0.0; or it is GB11.
  `sentence-break-kind-when-emoji-modifier-p`: the `Sentence_Break` of
  an emoji modifier is `Other`.
  The proofs use facts about the data that are checked on every code
  point: a code point whose `Grapheme_Cluster_Break` is `CR` or `LF` has
  the same `Sentence_Break`; one where it is `L`, `V`, `T`, `LV` or
  `LVT` has the `Sentence_Break` `OLetter`; one where it is
  `Regional_Indicator` has `Other`; one whose `Sentence_Break` is `Sep`,
  `CR` or `LF` has the `Grapheme_Cluster_Break` `Control`, `CR` or `LF`;
  one whose `Grapheme_Cluster_Break` is `Extend` or `ZWJ` has the
  `Sentence_Break` `Extend`, or is an emoji modifier; one where it is
  `SpacingMark` has `Extend`, or is U+0E33 or U+0EB3; one where it is
  `Prepend` has `Numeric` or `OLetter`, or is U+070F; one whose
  `Indic_Conjunct_Break` is `Consonant` has the `Sentence_Break`
  `OLetter`; and one where it is `Extend` or `Linker` has `Extend`,
  `Other` or `OLetter`.
  `sentence-boundaries-and-other-segments-examples`: texts with a
  sentence boundary inside a grapheme cluster of both variants, or of
  the extended variant, although UAX #29, Section 6.1, says otherwise
  (see "Issues found in the specifications and in other software"), and
  a text with a sentence boundary inside a word.

About line breaking (UAX #14).  What says that the rules are right is
the test `LineBreakTest.txt` (see "Validation"); these theorems are about
the positions that the rules required of all implementations decide, and
about the marks:

- `mandatory-line-break-p-inside`: inside a text, a line must end
  exactly after `BK`, after `CR` that is not followed by `LF`, after
  `LF` and after `NL`, the hard line breaks of rules LB4 and LB5.
- `line-break-decision-at-before-joined-mark`: no break before a
  combining mark or a zero width joiner that follows a code point that
  is not `BK`, `CR`, `LF`, `NL`, `SP` or `ZW` (rule LB9).
  `line-break-decision-at-of-combining-mark-before` and
  `line-break-decision-at-of-mark-after`: a combining mark after such a
  code point, just before a position or after the code point just after
  it, does not change the decision there, as rule LB9 says that the
  rules after it treat the code point and its marks as the code point.
  `line-break-decision-at-of-lone-mark`: a mark after `BK`, `CR`, `LF`,
  `NL`, `SP` or `ZW` is decided as U+0041 would be (rule LB10).
- `not-line-break-opportunity-p-before-space`,
  `not-line-break-opportunity-p-before-word-joiner`,
  `not-line-break-opportunity-p-after-word-joiner`,
  `not-line-break-opportunity-p-after-glue` and
  `not-line-break-opportunity-p-after-zero-width-joiner`: no break
  before `SP` and `ZW` except after a hard line break, before `WJ`
  except after a hard line break or after `ZW SP*`, and after `WJ`, `GL`
  and `ZWJ`; UAX #14, Section 6.1, requires these rules of all
  implementations.
- `line-breaking-examples`: the numbers of rule LB25 and `person(s)` of
  rule LB30, which are not broken; the Japanese text of rule LB30,
  broken before its corner bracket; a hyphen after a no-break space and
  a combining mark, which rule LB20a keeps with the letter after it; and
  texts broken differently in Unicode 16.0.0, 17.0.0 and 18.0.0: U+2013
  EN DASH and U+00A0 NO-BREAK SPACE, and a hyphen at the start of a word
  before a Hebrew letter.  `line-breaks-and-grapheme-clusters-examples`:
  texts with a break opportunity inside a grapheme cluster.

About letters and case:

- `lowercase-p-in-terms-of-other-properties`,
  `uppercase-p-in-terms-of-other-properties` and
  `alphabetic-p-in-terms-of-other-properties`: these properties are what
  `DerivedCoreProperties.txt` derives them from.
  `alphabetic-p-in-terms-of-letters`: `Alphabetic` is also the letters,
  `Nl` and `Other_Alphabetic`, without `Other_Lowercase` and
  `Other_Uppercase`.
- `cased-p-in-terms-of-other-properties` and
  `case-ignorable-p-in-terms-of-other-properties`: `Cased` and
  `Case_Ignorable` are the cased and the case-ignorable characters of the
  Standard, Section 3.13, D135 and D136.  `word-break-ranges-of-mid-letter`
  and two more: the three values of `Word_Break` that D136 uses are the
  seventeen code points that UAX #29, Table 3, lists.
- `not-lowercase-p-when-uppercase-p`: no code point is both uppercase and
  lowercase.  `alphabetic-p-when-cased-p`: every cased character is
  alphabetic.  `cased-p-and-case-ignorable-p-of-u+0345`: U+0345 COMBINING
  GREEK YPOGEGRAMMENI is both cased and case-ignorable, as the note on
  Table 3-17 of the Standard says.
- `uppercase-mapping-when-single`, `lowercase-mapping-when-single`,
  `titlecase-mapping-when-single`: a full case mapping that is a single
  code point is the simple case mapping.
- `final-sigma-special-casing-when-not-u+03a3` and
  `final-sigma-special-casing-titlecase-and-uppercase`: only U+03A3 GREEK
  CAPITAL LETTER SIGMA has a line of `SpecialCasing.txt` for the casing
  context `Final_Sigma`, and its uppercase and titlecase mappings there
  are the full ones.  `lowercase-mapping-in-context-of-u+03a3`: U+03A3 is
  lowercased to the final sigma in that context and to U+03C3 otherwise.
- `to-uppercase-of-append`, and `to-lowercase-of-append-when-no-u+03a3`:
  the conversions of a concatenation are the concatenations of the
  conversions, for lowercasing when the strings have no U+03A3.
  `to-uppercase-of-list` and `to-lowercase-of-list`: the conversions of
  one code point are its full mappings.
- `to-titlecase-when-one-word`: on a string that is one word for the
  word boundaries of UAX #29, `to-titlecase` is `to-titlecase-word`.
- `case-mappings-when-not-cased-p`: the three full case mappings, the
  three simple ones and the two case foldings of a code point that is not
  cased are the code point itself.  The converse does not hold: U+00AA
  FEMININE ORDINAL INDICATOR is cased and is its own mappings
  (`case-mappings-of-u+00aa-example`).
- `to-lowercase-of-to-lowercase`, `to-uppercase-of-to-uppercase`:
  converting a string twice to lowercase, or twice to uppercase, is
  converting it once.  `to-titlecase-twice-example`: `to-titlecase`
  takes U+03A3 U+002E U+0345, which is two words, to U+03A3 U+002E
  U+0399, which is one word, and that to U+03A3 U+002E U+03B9.
- `canonical-combining-class-when-soft-dotted-p`,
  `lowercase-p-when-soft-dotted-p`: a code point that has `Soft_Dotted`
  has the combining class 0 and has `Lowercase`.
  `canonical-combining-class-of-u+0307-and-u+0049`: U+0307 COMBINING DOT
  ABOVE has the class 230 and U+0049 the class 0.
  `more-above-p-when-before-dot-p`: a character in the casing context
  `Before_Dot` is in `More_Above`.
- `tailored-code-points-values`: the code points that have a line of
  `SpecialCasing.txt` with a language are U+0307, U+0049, U+004A, U+012E,
  U+00CC, U+00CD and U+0128 for Lithuanian, and U+0130, U+0307, U+0049
  and U+0069 for Turkish and for Azerbaijani;
  `no-duplicatesp-equal-of-tailored-code-points`: each has one line for
  its language.  `lowercase-mapping-for-language-when-not-tailored` and
  the same for uppercase and titlecase: a character that is not one of
  them has the default mappings, whatever its context;
  `to-lowercase-for-language-when-not-tailored`,
  `to-uppercase-for-language-when-not-tailored`,
  `to-titlecase-for-language-when-not-tailored`: so the tailored
  conversions of a string without them are `to-lowercase`, `to-uppercase`
  and `to-titlecase`.  `to-lowercase-for-language-when-azerbaijani` and
  the other two: the conversions for Azerbaijani are those for Turkish.
  `not-cased-p-of-u+0307`: U+0307 is not cased, so the titlecase
  conversion does not use the titlecase mappings of its lines.
- `changes-when-lowercased-p-in-terms-of-to-lowercase`,
  `changes-when-uppercased-p-in-terms-of-to-uppercase` and
  `changes-when-titlecased-p-in-terms-of-to-titlecase`: the three
  properties are what `DerivedCoreProperties.txt` and the Standard,
  Section 3.13.4, define with the case conversions of the NFD of a code
  point; the check also shows that the NFD of a code point is one word,
  so that `changes-when-titlecased-p-in-terms-of-to-titlecase-word` says
  the same with `to-titlecase-word`.
  `changes-when-casemapped-p-in-terms-of-other-properties`:
  `Changes_When_Casemapped` is the union of the other three (D143).
- `changes-when-casefolded-p-in-terms-of-to-casefold`:
  `Changes_When_Casefolded` is what `DerivedCoreProperties.txt` and D142
  define with the case folding of the NFD of a code point.
- `lowercase-string-p-in-terms-of-changes-when-lowercased`,
  `uppercase-string-p-in-terms-of-changes-when-uppercased`,
  `casefolded-string-p-in-terms-of-changes-when-casefolded`: a string is
  lowercase (D139) exactly when no code point of its NFD has
  `Changes_When_Lowercased`, and the same for uppercase (D140) and for
  case-folded (D142).  `cased-string-p-in-terms-of-changes-when-casemapped`:
  a string is cased (D143) exactly when some code point of its NFD has
  `Changes_When_Casemapped`;
  `titlecase-string-p-when-changes-when-casemapped-free-p`: so a string
  of which none has it is titlecase (D141).  They rest on
  `consp-of-lowercase-mapping` and the same for the other two mappings
  and for the full case folding (none is empty),
  `changes-when-case-mapped-when-undecomposable-p` (for a code point that
  has no canonical decomposition, each of the four properties holds
  exactly when the mapping of that name is not the code point itself) and
  `changes-when-casemapped-p-in-terms-of-lowercased-and-uppercased`
  (`Changes_When_Casemapped` is the union of `Changes_When_Lowercased` and
  `Changes_When_Uppercased`: a code point that has
  `Changes_When_Titlecased` has one of the two).
- `full-case-folding-when-single`: a full case folding that is a single
  code point is the simple case folding.  `to-casefold-of-to-casefold`,
  `to-simple-casefold-of-to-simple-casefold`: folding a folded string
  does not change it.
- `turkic-case-foldings-of-u+0049-and-u+0130`,
  `turkic-full-case-folding-when-not-u+0049-or-u+0130`,
  `turkic-simple-case-folding-when-not-u+0049-or-u+0130`: the foldings
  for Turkic languages take U+0049 to U+0131 and U+0130 to U+0069, and
  are the default foldings of every other code point;
  `to-turkic-casefold-when-no-u+0049-or-u+0130`: so a string without the
  two is folded as by default.
  `to-turkic-casefold-of-to-turkic-casefold`,
  `to-turkic-simple-casefold-of-to-turkic-simple-casefold`: folding a
  folded string does not change it.
- `to-uppercase-greek-when-no-greek-letter-p`: the uppercase for Greek
  of ICU4X is the default uppercase on a string in which no code point
  is a Greek letter (`no-greek-letter-p`): it removes diacritics only
  after a Greek letter.
  `member-equal-of-icu-case-closure-code-points`: a code point is in the
  case closure of another, as ICU4X defines it, exactly when the two are
  different and have the same `Simple_Case_Folding`;
  `icu-case-closure-code-points-symmetric`: so the relation is
  symmetric; `no-duplicatesp-equal-of-icu-case-closure-code-points`,
  `no-duplicatesp-equal-of-icu-string-case-closure`: the closures have
  no duplicates.  `after-i-p-when-after-leading-capital-i-p`: the
  context in which ICU4X keeps U+0307 in a Turkish titlecase is a case
  of the casing context `After_I`.  `dutch-ij-length-possibilities`: a
  Dutch IJ at the start of a segment has two or three code points.
  `greek-uppercase-examples`, `armenian-ligature-examples`,
  `icu-titlecase-segment-examples`, `dutch-ij-examples`,
  `turkish-titlecase-dot-above-examples`, `icu-case-closure-examples`:
  examples in every supported version, among them those of the
  documentation of ICU4X;
  `turkish-titlecase-canonical-equivalence-examples`: the two spellings
  of the Turkish name of Istanbul, with U+0130 and with U+0049 U+0307,
  are canonically equivalent; in Turkish and in Azerbaijani, the
  titlecase of a segment leaves both as they are, while the conversion
  to titlecase of the Unicode Standard turns the second into a word that
  starts with U+0049 without the dot, which is not canonically
  equivalent to the first and whose Turkish lowercase starts with
  U+0131; `icu-case-closure-of-sharp-s-by-version`: the case closure of
  U+00DF has U+1DF95 from 18.0.0 on.
- `simple-case-folding-of-simple-lowercase-of-uppercase`,
  `simple-lowercase-of-uppercase-of-simple-case-folding`: for a code
  point that is not in the list `simple-lowercase-of-uppercase-exceptions`
  (U+0130, U+0131, U+1FD3, U+1FE3 and U+FB05, and U+1DF95 from 18.0.0
  on), the `Simple_Case_Folding` of the simple lowercase mapping of its
  simple uppercase mapping is its `Simple_Case_Folding`, and the other
  way round.  `equal-of-simple-lowercase-of-uppercase-in-terms-of-folding`,
  `equal-of-to-simple-lowercase-of-uppercase-in-terms-of-folding`: so two
  code points that are not in the list are made equal by the one exactly
  when they are by the other, and so are two strings without code points
  of the list.  `simple-lowercase-of-uppercase-exception-fails`: every
  code point of the list fails one of the first two.
- `to-casefold-of-lowercase-mapping`, `to-casefold-of-uppercase-mapping`,
  `to-casefold-of-titlecase-mapping`: the case folding of a full case
  mapping of a code point is the case folding of the code point, except
  for the uppercase and titlecase mappings of U+0131 LATIN SMALL LETTER
  DOTLESS I (`case-folding-of-u+0131`), which is U+0049, which folds to
  U+0069, while U+0131 folds to itself.  `to-casefold-of-to-lowercase`,
  `to-casefold-of-to-uppercase`, `to-casefold-of-to-titlecase`,
  `to-casefold-of-to-titlecase-word`: so the case folding of a string
  does not change when it is lowercased, with `Final_Sigma`, nor when it
  is uppercased or titlecased if it has no U+0131;
  `caseless-match-p-of-to-lowercase` and the other three say the same
  with caseless matching (D144).
- `nfkc-casefold-round-of-code-point`,
  `nfkc-casefold-round-of-nfkc-casefold` and the same two for
  `NFKC_Simple_Casefold`: the mapping of a code point is the result of one
  round of its derivation from the code point, and a round leaves it
  unchanged, so repeating the rounds as `DerivedNormalizationProps.txt`
  describes gives it after one round.  The round ends with NFC, which that
  file does not mention; `nfkc-casefold-derivation-example` shows that it
  is needed, with U+01F0 LATIN SMALL LETTER J WITH CARON.
- `consp-of-nfkc-casefold`, `consp-of-nfkc-simple-casefold`: the mappings
  are empty exactly for the default ignorable code points.
  `nfkc-memberp-of-nfkc-casefold`, `nfkc-memberp-of-nfkc-simple-casefold`:
  they are in NFKC, so that `to-nfkc-casefold-of-code-point`:
  toNFKC_Casefold of a code point alone is its mapping.
  `changes-when-nfkc-casefolded-p-in-terms-of-nfkc-casefold`:
  `Changes_When_NFKC_Casefolded` is what `DerivedNormalizationProps.txt`
  defines.  `not-starter-p-of-car-of-nfkc-casefold`: the `NFKC_Casefold`
  of a non-starter starts with a non-starter, except for U+0345 COMBINING
  GREEK YPOGEGRAMMENI, which maps to U+03B9 GREEK SMALL LETTER IOTA.
- `to-nfkc-casefold-when-changes-when-nfkc-casefolded-free-p`: a string in
  NFC none of whose code points has `Changes_When_NFKC_Casefolded` is
  unchanged by toNFKC_Casefold; `to-nfkc-casefold-needs-nfc-example`
  shows that the string has to be in NFC.
- `identifier-caseless-match-p-when-canonical-equivalent-p`: canonical
  equivalents are an identifier caseless match (D147).
  `to-nfkc-casefold-of-nfd-of-code-point`,
  `identifier-caseless-match-p-of-code-points`: two code points alone are
  an identifier caseless match exactly when their `NFKC_Casefold` mappings
  are equal.  `nfkd-of-nfkc-casefold`,
  `compatibility-caseless-match-p-of-code-points`: for a code point that
  is not default ignorable, the NFKD of its mapping is the form that the
  compatibility caseless match compares, so for two such code points alone
  the two matches agree.  `identifier-caseless-matching-examples`: for
  strings they do not always agree, and two identifiers that differ only by
  U+034F COMBINING GRAPHEME JOINER are not an identifier caseless match.
- `to-casefold-of-later-version`, `to-simple-casefold-of-later-version`,
  `to-nfkc-casefold-of-later-version`: the case foldings and
  toNFKC_Casefold of a string of assigned code points are the same in
  every later version; they follow from
  `full-case-folding-of-later-version` and the same theorems for the other
  three mappings of a code point.  `to-casefold-of-nfkc-of-later-version`
  and `to-nfkc-casefold-of-later-version-when-xid-continue-listp` are the
  two statements of Case Folding Stability.
  `caseless-match-p-of-later-version` and the other three: the four
  caseless matches of two strings of assigned code points are the same in
  every later version.

About East Asian Width (UAX #11) and the widths of characters on a
display:

- `east-asian-width-when-emoji-presentation-p`: the characters with
  `Emoji_Presentation` other than the regional indicators are wide, as
  ED4 says; `east-asian-width-when-regional-indicator-p`: the regional
  indicators are neutral.  `east-asian-width-when-private-use` and
  `east-asian-width-of-u+fffd`: the private-use characters and U+FFFD are
  ambiguous (Sections 4.2 and 6.1).  `east-asian-width-when-unassigned`:
  the unassigned code points are wide in the ranges of Section 6.1
  (`wide-unassigned-range-p`) and neutral elsewhere.  The revision of
  UAX #11 for 17.0.0 gave other ranges, which end at U+2FFFF and U+3FFFF,
  where the four noncharacters of the two ends are neutral; the revision
  for 18.0.0 ends them at U+2FFFD and U+3FFFD.
- `code-point-display-width-when-control`: a character has no width
  exactly when it is a control character.
  `code-point-display-width-upper-bound`: no character takes more than
  three columns.  `code-point-display-width-in-east-asian-context`:
  a width differs in an East Asian context only for a character of
  `display-width-ambiguous-p`, which takes two columns there and one
  otherwise.
- `string-display-width-of-one-code-point`: the width of a string of one
  code point is one column for a code point up to U+00A0, a control
  character included, and the width of the code point for the others
  (`code-point-width-in-string`).
  `string-display-width-when-not-has-display-width-special-p`: the width
  of a string is the sum of those widths of its code points
  (`code-point-widths-sum`) when it has no U+000A and no code point above
  U+00A0 that leaves another state than the default one
  (`display-width-special-p`); these are the code points that can end a
  sequence whose width is not that sum.
  `string-display-width-of-emoji-presentation-sequence`: a code point
  followed by U+FE0F takes two columns, in both contexts, when the two
  are a sequence of `emoji-variation-sequences.txt`.
  `string-display-width-examples`: a string for each case of rule 1 of
  the documentation of `unicode-width`, with its two widths, in every
  supported version; in an East Asian context the width of U+2019
  U+FE02 is 2 in 16.0.0 and 1 from 17.0.0 on.
  `joining-group-lam-ranges-in-every-version`: the code points whose
  `Joining_Group` is `Lam` are the same eight in the three versions,
  those that the crate lists.

About four more properties of the Unicode Character Database:

- `joining-group-alef-p-in-terms-of-joining-group`,
  `joining-group-lam-p-in-terms-of-joining-group`: the predicates of the
  two groups that the widths of strings use agree with `Joining_Group`.
  `code-point-joining-group-when-join-causing-or-transparent`: a code
  point whose `Joining_Type` is `C` or `T` is in no joining group.
- `line-break-ambiguous-p-in-terms-of-line-break`,
  `line-break-numeric-p-in-terms-of-line-break`,
  `line-break-quotation-p-in-terms-of-line-break`: the predicates of the
  classes `AI`, `NU` and `QU` agree with `Line_Break`.
  `line-break-examples`: a code point for most of the classes, in every
  supported version; U+2010 HYPHEN is `BA` in 16.0.0 and `HH` from
  17.0.0 on.
- `grapheme-link-p-in-terms-of-canonical-combining-class`: a code point
  has `Grapheme_Link` exactly when its combining class is 9, which is
  how `DerivedCoreProperties.txt` says that the property is derived.
- `vertical-orientation-examples`: code points of the four values of
  `Vertical_Orientation`, and two grapheme clusters, of which the one
  with an enclosing mark is upright.

About the six properties of ICU that are not properties of Unicode
(`Case_Sensitive`, `Segment_Starter` and the four that say that a code
point is inert under a normalization form):

- `case-sensitive-p-when-member-equal-of-case-mapping-changes`: a code
  point that a case mapping or a case folding changes, and each code
  point of its eight mappings, is case sensitive.
  `member-equal-of-case-mapping-changes-of-case-sensitive-witness`: a
  case sensitive code point is such a code point, or is in the mappings
  of one, namely of its witness.  The two say that the set, which is
  computed when the book is certified, is exactly the one of the
  definition.
- `decomposition-trailer-p-when-member-equal-of-cdr-of-decomposition`,
  `member-equal-of-decomposition-of-decomposition-trailer-witness`: the
  same two directions for the code points that a canonical decomposition
  has after its first code point; a segment starter is a starter that is
  not one of them.
  `not-composes-with-previous-p-when-segment-starter-p`: a segment
  starter is not the second code point of a pair that composes.
- `nfd-of-append-of-cons-when-nfd-inert-p`,
  `nfkd-of-append-of-cons-when-nfkd-inert-p`: the NFD form of a list,
  followed by a code point that is inert under NFD, followed by another
  list, is the NFD form of the first list, the code point, and the NFD
  form of the second list; and the same for NFKD.
- `nfc-of-append-of-cons-when-nfc-inert-p`,
  `nfkc-of-append-of-cons-when-nfkc-inert-p`: the NFC form of a list,
  followed by a code point that is inert under NFC and by another list,
  is the NFC form of the first list, followed by the NFC form of the
  code point and the second list; and the same for NFKC.
  `nfc-of-append-of-cons-when-nfc-inert-p-and-nfd-inert-p`: when the
  code point is also inert under NFD, it stays as it is and the second
  list is normalized separately, as for NFD.
  `nfc-of-cons-when-nfc-inert-p`, `nfkc-of-cons-when-nfkc-inert-p`: the
  NFC form of a code point that is inert under NFC followed by a list is
  the code point followed by the NFC form of the list, also when the
  code point has a decomposition (a precomposed character, or a Hangul
  syllable with a trailing consonant); and the same for NFKC.
- `nfd-stable-p-is-nfd-inert-p`, `nfc-stable-p-is-nfc-inert-p`,
  `nfkd-stable-p-is-nfkd-inert-p`, `nfkc-stable-p-is-nfkc-inert-p`: the
  code points that are stable under a form (UAX #15, Section 9.1), which
  the form leaves as they are and around which it normalizes the text
  apart, are exactly those that are inert under the form.
  `normalization-stable-code-points-example`: U+0105 is stable under NFC
  and not under NFD, and U+16D68 is not stable under NFC, though it is
  not the second code point of any pair that composes.
- `normalization-inert-p-in-terms-of-forms`: the code points that are
  inert under both NFKD and NFKC are those of `normalization-inert-p`,
  so that predicate, which is enough for all four forms, is also what
  the four properties have in common.
  `nfc-inert-p-when-nfkc-inert-p`, `nfd-inert-p-when-nfkd-inert-p`: the
  property of a compatibility form implies that of the canonical form.
  `inert-under-normalization-forms-examples`: code points that are
  inert under some forms and not under others;
  `nfc-of-precomposed-and-dot-below`: U+01FA followed by U+0323 has the
  NFC form U+1EA0 U+030A U+0301, and U+01FA is the first code point of
  no pair that composes.

About the joining controls in identifiers (UTS #39, Section 3.1.1.1) and
the rules CONTEXTJ (RFC 5892, Appendix A):

- `contextj-zwnj-p-when-zwnj-rule-a1-p`: a ZWNJ that satisfies A1
  satisfies its rule CONTEXTJ, in every version.
- `joining-control-after-virama-or-mark-when-rule-a2-or-b`: under A2 or
  B, the code point right before the joining control is a virama or a
  nonspacing mark whose class is not 0.
  `contextj-zwj-p-when-zwj-rule-b-p`: a ZWJ that satisfies B satisfies
  its rule CONTEXTJ exactly when that code point has the class Virama (9);
  `contextj-zwnj-p-when-zwnj-rule-a2-p-after-virama`: a ZWNJ that
  satisfies A2 satisfies its rule when it does.
- `joining-controls-allowed-p-and-not-contextj-p`: U+0915 U+094D U+0301
  U+200D and U+0915 U+094D U+0301 U+200C U+0915 satisfy the conditions
  and not the rules CONTEXTJ, in every version (see "Issues found in the
  specifications and in other software", below).

About emoji sequences (UTS #51) and variation sequences.  What says that
the sets are right is the comparison with ICU (see "Validation"); these
theorems check them against the definitions of the specifications:

- `basic-emoji-p-alt-def`: the basic emoji (UTS #51, ED-20) are the code
  points with `Emoji_Presentation` but the regional indicators, and the
  emoji presentation sequences that are emoji variation sequences and
  whose first code point has neither `Emoji_Presentation` nor
  `Emoji_Component`.  `member-equal-of-emoji-keycap-sequences`: the
  keycap sequences that the file lists are all the emoji keycap sequences
  (ED-14c, ED-21).
  `emoji-modifier-sequence-p-when-rgi-emoji-modifier-sequence-p` and
  three more: each RGI modifier, flag, tag and ZWJ sequence is of its
  kind (ED-22 to ED-25).  `emoji-sequence-p-when-rgi-emoji-p`: each RGI
  emoji is an emoji sequence (ED-17, ED-27).
- `grapheme-clusters-when-rgi-emoji-p`,
  `grapheme-clusters-when-emoji-core-sequence-p` and
  `grapheme-clusters-when-emoji-tag-sequence-p`: every RGI emoji, every
  emoji core sequence and every emoji tag sequence is one extended
  grapheme cluster.  `emoji-zwj-sequences-of-two-grapheme-clusters`: two
  emoji ZWJ sequences that are two clusters each (see "Issues found in the
  specifications and in other software").
  `not-member-equal-of-zwj-when-emoji-zwj-element-p`: no element of an
  emoji ZWJ sequence has U+200D in it, so the elements are the pieces
  between the joiners.
- `variation-sequence-p-when-standardized-variation-sequence-p` and
  `variation-sequence-p-when-emoji-variation-sequence-p`: each listed
  sequence is a variation sequence (D57c).
  `mongolian-free-variation-selector-p-when-standardized`: a standardized
  variation sequence uses a Mongolian free variation selector exactly when
  its first code point is in the Mongolian script (D57e).
  `emoji-p-when-emoji-variation-sequence-p`,
  `selector-when-emoji-variation-sequence-p` and
  `emoji-variation-sequence-p-of-text-and-emoji-selectors`: an emoji
  variation sequence is an emoji character followed by U+FE0E or U+FE0F,
  and the characters listed with one are those listed with the other
  (D57f; UTS #51, ED-8a, ED-9a).
  `not-standardized-variation-sequence-p-when-emoji`: no sequence is
  listed as both.  `grapheme-clusters-when-variation-sequence-p`: every
  variation sequence is one extended grapheme cluster.

About the Unicode Bidirectional Algorithm.  What says that the
definitions are right is the conformance tests (see "Validation"); these
theorems are about what the algorithm does:

- `perm-of-bidi-display-order` (and `perm-of-bidi-order-of-levels`,
  `perm-of-bidi-paragraph-order`): the order of display is a permutation
  of the positions of the characters that have a level, and
  `no-duplicatesp-equal-of-bidi-positions-with-level`: no position is
  there twice.  So each such character is displayed exactly once.  The
  relation is `perm` of `kestrel/lists-light/perm`.
- `perm-of-bidi-arrange`: the code points of the text in the order of
  display, with every character kept, after rules L2 and L3, are a
  permutation of the code points of the text.  `len-of-bidi-display`:
  rule L4 then replaces code points in place, so the displayed text has
  the length of the text.  `scalar-value-listp-of-bidi-display`: a list of
  scalar values is displayed as a list of scalar values.
- `bidi-levels-even-p-of-bidi-levels-when-right-to-left-free-p`,
  `bidi-display-order-when-right-to-left-free-p`,
  `bidi-display-when-right-to-left-free-p`: a list that satisfies
  `right-to-left-free-p` (no code point of class `R`, `AL`, `AN`, `RLE`,
  `RLO` or `RLI`), in a paragraph from left to right or whose direction is
  that of its first strong character, gets only even levels; its order of
  display is the stored order; and `bidi-display` returns it unchanged.
  The condition looks only at the `Bidi_Class` of each code point.  A list
  of code points below U+0590, where the Hebrew block starts, satisfies
  it (`right-to-left-free-p-when-all-below-590`).
- `bidi-resolve-sequences-from-when-one-level`: when the characters of a
  paragraph that are left after rule X9 all have the same explicit level,
  they are one isolating run sequence, and rule X10 gives the levels that
  one call of `bidi-resolve-sequence` gives on all of them, with `sos` and
  `eos` in the direction of the higher of that level and the paragraph
  embedding level.  The bracket pairs of the paragraph are then those of
  that sequence, and so is the check that the search for them gives up
  (`bidi-directed-pairs-from-when-one-level`,
  `bidi-bracket-overflow-from-p-when-one-level`).
- `perm-of-take-of-bidi-arrange-paragraph-when-bidi-clean-cut-p`: in a
  paragraph from left to right, if the character before a place of the
  text or the character after it has level 0 (a clean cut,
  `bidi-clean-cut-p`), then the characters displayed to the left of that
  place are the characters stored before it, in another order.  So rules
  L2 and L3 move no character across a clean cut.
- `perm-of-take-of-bidi-arrange-paragraph-when-bidi-confined-p`: a text
  cut into segments is confined (`bidi-confined-p`) when the cuts between
  its segments are all clean.  A confined text is displayed segment by
  segment: for every k, the display begins with the characters of the
  first k segments, in another order.
- `bidi-confined-p-when-bidi-guarded-segments-p`: a plain text whose
  segments are guarded (`bidi-plain-p`, `bidi-guarded-segments-p`) is
  confined.  A plain text has no paragraph separator, no explicit
  directional formatting character and no character that rule X9
  removes.  The predicate states three conditions on each segment that
  has a character of class `R`, `AL` or `AN`: after it, the first
  character of class `L`, `R`, `AL`, `EN` or `AN` is of class `L`; the
  character right after it is not of class `ET` or `NSM`; and no bracket
  pair opens inside it and closes after it.  They look only at the
  `Bidi_Class` of each code point and at the bracket pairs, so they can
  be checked without running the algorithm.  The proof follows the
  algorithm rule by rule; each condition is needed (see "Tests").
  `perm-of-take-of-bidi-arrange-paragraph-when-bidi-guarded-segments-p`
  puts this together with the theorem before: such a text is displayed
  segment by segment.
- `bidi-arrange-with-levels-of-append-when-bidi-clean-cut-p`: the two
  parts of a paragraph joined at a clean cut are each put in the order of
  display that they have with their own levels.  Rules L2 and L3 do in
  each part what they would do if the part were a paragraph with the same
  levels (`bidi-arrange-with-levels` is the order of display of some code
  points with given levels).
- `bidi-paragraph-all-levels-when-bidi-self-contained-segments-p` and
  `bidi-display-when-bidi-self-contained-segments-p`: in a plain text
  whose segments are self-contained (`bidi-self-contained-segments-p`),
  in a paragraph from left to right, each segment is displayed as it is
  alone.  Each character has the level that it has when its segment is a
  paragraph from left to right of its own
  (`bidi-levels-of-each-segment`), and `bidi-display` of the text is
  `bidi-display` of the first segment, followed by that of the second
  segment, and so on (`bidi-display-of-each-segment`).  The segments are
  self-contained if they are guarded and two more conditions hold.  No
  bracket pair of the text closes inside a segment that has a character
  of class `R`, `AL` or `AN` after opening before that segment
  (`bidi-bracket-pairs-opened-p`).  And the search for the bracket pairs
  of the text does not give up (`bidi-bracket-pairs-overflow-p`), which
  it does when it meets an opening bracket while 63 opening brackets
  already wait for their closing brackets (UAX #9, BD16); the text then
  has no bracket pair, while a segment alone could have some.  Both
  conditions can be checked without running the algorithm, and each is
  needed (see "Tests").
- `bidi-paragraph-levels-of-mark-insertion` and
  `bidi-paragraph-all-levels-of-mark-insertion`: a character inserted
  after another one gets the level of that one, and the other characters
  keep their levels, when neither is a paired bracket, the one before
  has the class `L`, `R`, `AL`, `ON` or `NSM` (`bidi-char-mark-base-p`),
  and the inserted one has the class `NSM` or the class of the one before
  (`bidi-char-insertable-p`).  The levels of the paragraph are the levels
  before the insertion, with the level of the character before the
  inserted one repeated (`dup-nth`).  The proof follows the algorithm
  rule by rule.
- `code-point-bidi-class-when-code-point-bidi-bracket`: every paired
  bracket has the class `ON`, as `BidiBrackets.txt` says the stability
  policy guarantees; checked on every code point, for each version.
- `code-point-bidi-class-of-car-of-canonical-decomposition`,
  `code-point-bidi-class-when-in-cdr-of-canonical-decomposition`: a code
  point has the bidirectional class of the first code point of its
  canonical decomposition, and each other code point of that
  decomposition has the class `NSM` or that same class.  This holds of
  every code point in 18.0.0; in 16.0.0 and 17.0.0 it fails for U+1B3B,
  U+1B3D and U+1B43, and only for them
  (`bidi-class-of-balinese-vowel-signs`).  Checked on every code point,
  for each version.
- `bidi-display-of-canonical-equivalents-example`,
  `bidi-mirroring-of-canonical-equivalents-example`: the algorithm does
  not preserve canonical equivalence.  The texts U+05D0 U+05D1 U+1D165
  U+0323 and U+05D0 U+05D1 U+0323 U+1D165 are canonically equivalent,
  get the levels 1 1 0 0 and 1 1 1 0 in a paragraph from left to right,
  and are displayed as texts that are not canonically equivalent; and
  rule L4 replaces U+2224 by U+2AEE at an odd level and leaves its
  canonical equivalent U+2223 U+0338 as it is.  See "Issues found",
  below.
- `decomposition-of-bidi-mirror-code-point`: replacing a code point by
  its mirroring glyph, if it has one, which is how `bidi-display` applies
  rule L4 (`bidi-mirror-code-point`), commutes with canonical
  decomposition, for every code point but nine: U+2224 and its mirroring
  glyph U+2AEE, and seven code points that have no mirroring glyph while
  the first code point of their canonical decomposition has one
  (`code-point-bidi-mirroring-glyph-of-car-of-decomposition`).  Checked on
  every code point, for each version.
- `bidi-display-of-nfd` and `bidi-display-of-canonical-equivalents`: the
  algorithm displays two canonically equivalent texts in canonically
  equivalent ways, however the direction of the paragraphs is given
  (`paragraph-direction`), when both meet three conditions
  (`bidi-canonical-conditions-p`).  Every non-starter of the text in NFD
  has the class `NSM`.  The canonical decomposition of each code point of
  the text is, to the algorithm, a character like the code point followed
  by characters that can be inserted after it, which holds of every text
  from 18.0.0 on and, before, of every text without U+1B3B, U+1B3D and
  U+1B43.  And no character that the algorithm displays at a right-to-left
  level is a precomposed Hangul syllable, one of the vowel signs U+16D68,
  U+16D69 and U+16D6A of Kirat Rai, or one of the eight code points of
  `decomposition-of-bidi-mirror-code-point` that have a canonical
  decomposition.  Each condition is needed
  (`bidi-canonical-conditions-of-examples`): the first by the two texts
  with U+1D165 above, the second by U+05D0 U+1B3B and U+05D0 U+1B3A U+1B35
  in a paragraph from right to left in 16.0.0 and 17.0.0, and the third by
  U+202E U+AC00 and U+202E U+1100 U+1161, which are displayed as U+202E
  U+AC00 and U+202E U+1161 U+1100
  (`bidi-hangul-canonical-equivalents-example`), and by the two texts with
  U+2224 above.  The proof goes paragraph by paragraph.  In a paragraph,
  it replaces each code point by its canonical decomposition, whose code
  points get the level of the code point by the second condition and the
  theorem above on inserting a mark; then it exchanges non-starters next
  to each other, which by the first condition the algorithm does not tell
  apart.

About the Bidi Rule (RFC 5893, Section 2) and the two rules derived from
it:

- `bidi-right-to-left-label-p-when-bidi-rule-p`: the RFC says in two ways
  which labels are right-to-left labels, by the first character (in the
  first condition of the rule) and by the characters of the whole label
  (in its terminology).  For a label that satisfies the rule the two
  agree: the label has a character of class `R`, `AL` or `AN` exactly
  when its first character is not of class `L`.
- `right-to-left-free-p-when-bidi-rule-p`,
  `right-to-left-free-p-when-bidi-rule-wide-p`: a left-to-right label
  that satisfies the Bidi Rule, and a left-to-right name that satisfies
  the wide rule, satisfy `right-to-left-free-p`.  So, by
  `bidi-display-when-right-to-left-free-p`, they are displayed as they
  are stored when the paragraph is not set from right to left.
- `bidi-rule-wide-p-when-bidi-rule-strict-p`: a label that satisfies the
  strict rule satisfies the wide rule.
- `bidi-name-read-of-bidi-name-display`: for a name that satisfies the
  wide rule, `bidi-name-read` gives the name back from what
  `bidi-name-display` gives for it.  `bidi-name-display` says how such a
  name is displayed in a paragraph from left to right without going
  through the rules of the algorithm.  The proof uses two conditions of
  the rule: no digit and no paired bracket before the first right-to-left
  letter, and not both European and Arabic digits.
- `bidi-name-display-is-one-to-one`: so two names that satisfy the wide
  rule and for which `bidi-name-display` gives the same list are the same
  name.
- `bidi-display-when-bidi-rule-wide-p`: in a paragraph from left to
  right, the Unicode Bidirectional Algorithm displays a name that
  satisfies the wide rule as `bidi-name-display` says.  The name is the
  whole paragraph.  The proof goes through the rules of the algorithm:
  `bidi-resolve-weak-types-when-bidi-rule-wide-p` for the classes after
  rules W1 to W7, `bidi-paragraph-all-levels-when-bidi-rule-wide-p` for
  the levels, and
  `bidi-mirror-chars-of-bidi-arrange-with-levels-of-bidi-name-levels`
  for rules L2 to L4 on those levels.
- `bidi-display-is-one-to-one-when-bidi-rule-wide-p`: so two names that
  satisfy the wide rule and that the algorithm displays alike, in a
  paragraph from left to right, are the same name.
- `bidi-resolve-weak-types-when-bidi-rule-wide-p-after-right-to-left`,
  `bidi-paragraph-all-levels-at-level-1-when-bidi-rule-wide-p`: in a
  paragraph from right to left, a right-to-left name that satisfies the
  wide rule and does not start with a mark gets the same classes from
  rules W1 to W7 as in a paragraph from left to right, and the levels of
  `bidi-middle-levels` for the whole name.  No character has level 0.
- `bidi-paragraph-all-levels-at-level-1-when-left-to-right-label`: in a
  paragraph from right to left, a left-to-right label that satisfies the
  strict rule gets level 2 for each of its characters.
- `bidi-mirror-chars-of-bidi-arrange-with-levels-when-even`: a paragraph
  in which no level is odd is displayed as it is stored.
- `bidi-paragraph-all-levels-at-level-1-when-bidi-rule-strict-p`: a
  right-to-left label that satisfies the strict rule gets the levels of
  `bidi-name-levels` in a paragraph from right to left, the same as in a
  paragraph from left to right.
- `bidi-display-when-bidi-rule-strict-p`: the algorithm displays a label
  that satisfies the strict rule as `bidi-name-display` says, whatever
  the direction of the paragraph: from left to right, from right to left,
  or taken from the first strong character.  The label is the whole
  paragraph.
- `bidi-display-is-one-to-one-when-bidi-rule-strict-p`: so two labels
  that satisfy the strict rule and that the algorithm displays alike are
  the same label.  The two labels can be in paragraphs of different
  directions.
- `bidi-pairs-nested-p-of-bidi-bracket-pairs`: no two of the bracket
  pairs that `bidi-bracket-pairs` finds cross, and the pairs are in the
  order of their opening brackets.  The proof above needs it for rule N0.
- `bidi-combining-mark-p-when-not-left-to-right`: a code point whose
  class is not `L` is a combining mark for rule L3 exactly when its class
  is `NSM`; checked for each version, by computing with lists of ranges.
- `code-point-bidi-class-when-code-point-bidi-mirroring-glyph`: a code
  point that has a mirroring glyph has the class `ON`; checked on every
  code point, for each version.  With it, replacing a code point by its
  mirroring glyph keeps its class, twice gives the code point back, and a
  paired bracket stays one.
- What does not hold.  The Bidi Rule as it is written does not keep two
  labels from being displayed alike: the tests have two labels with a
  character of class `ET`, and two with a character of class `BN`, that
  satisfy it and are displayed alike.  The wide rule does not in a
  paragraph from right to left: the tests have two names that satisfy it
  and are displayed alike there, one of which starts with a mark.  The
  documentation topic `bidi-rule-proof-outline` says how the proofs for the
  wide rule and for the strict rule go: a function reads a name back from
  its display, the algorithm is proved to give that display, and for the
  strict rule the display is proved to be the same in every direction.

About Unicode IDNA Compatibility Processing (UTS #46).  What says that
the processing is right is the test `IdnaTestV2.txt` (see "Validation");
these theorems relate it to the rules that it uses, and to its options:

- `idna-contextj-errors-iff-contextj-p`, `idna-bidi-errors-iff-bidi-rule-p`:
  a label has the errors `C1` or `C2` exactly when it does not satisfy
  the rules CONTEXTJ (`contextj-p`), and one of the errors `B1` to `B6`
  exactly when it does not satisfy the Bidi Rule (`bidi-rule-p`).
- `punycode-basic-listp-of-idna-to-ascii`: ToASCII gives a string of
  code points of ASCII, unless it records the error `A3`, which is that
  a label cannot be written in Punycode.
- `idna-process-of-ignore-invalid-punycode`,
  `idna-to-ascii-of-ignore-invalid-punycode`: the option
  `IgnoreInvalidPunycode` changes neither the string that the processing
  and ToASCII give nor whether they record an error (see "Issues found in
  the specifications and in other software").
- `idna-join-of-idna-break`: joining the labels of a string with full
  stops gives the string back.
- `code-point-idna-status-of-later-version`,
  `code-point-idna-mapping-of-later-version`: a code point whose Status
  in the IDNA Mapping Table is not `disallowed` has the same Status and
  the same Mapping in every later supported version, as UTS #46, Section
  5, says.
- `idna-examples`: the examples of UTS #46, Table 2;
  `punycode-examples`: the samples of RFC 3492, Section 7.1.

About the Unicode Collation Algorithm (UTS #10).  The conformance test
checks the algorithm (see "Validation"); these theorems are about the
comparison and about the DUCET:

- `sort-key-compare-of-same`, `sort-key-compare-when-swapped` (disabled,
  since it would loop), `sort-key-compare-transitive` and
  `sort-key-compare-is-equal`: the comparison of sort keys is a total
  order, in which two keys compare as equal exactly when they are the
  same list.
- `collation-sort-key-of-nfd`, `collation-compare-when-canonical-equivalent-p`:
  a sort key depends only on the NFD of the string, so canonical
  equivalents compare as equal, as UTS #10, UTS10-C1, requires.
- `collation-compare-with-identical-strength`: with the strength
  `:identical`, two strings compare as equal exactly when they are
  canonical equivalents.
- `ducet-wf1` to `ducet-wf5`: the well-formedness conditions of UTS #10,
  Section 5, on the DUCET of each supported version.  WF1 holds for every
  collation element but those that come after the first half of an
  implicit weight, such as the second collation element of U+2F00
  KANGXI RADICAL ONE, `[.FB40.0020.0004][.CE00.0000.0000]`, which
  Section 9.2 allows.  WF5 holds from 18.0.0 on; in
  16.0.0 and 17.0.0 it fails for the contractions U+0FB2 U+0F71 U+0F80
  and U+0FB3 U+0F71 U+0F80, since there are no mappings of their first
  two code points, which Section 6.7 says the DUCET lacks before UCA
  18.0.
- `ducet-consistent-with-nfd`: each mapping of the DUCET whose code points
  are not in NFD, which the algorithm never uses, has the collation
  elements that the algorithm gives to their NFD.
- `size-of-ducet-table`: no two mappings of the DUCET have the same code
  points.  `ducet-max-length-value`: the longest mappings have three code
  points.  `ducet-mappings-with-other-elements-in-17.0.0`: 36,394 of the
  39,407 mappings of the DUCET of 16.0.0 have other collation elements in
  17.0.0.
- `collation-examples`: the orders of UTS #10, Figure 3 and Tables 5 and
  12, the backward secondary weights of strings with U+FFFE, which UCA
  18.0 changed, the implicit weights of U+4E00, and a discontiguous
  match.

About the bidirectional skeleton:

- `bidi-skeleton-when-right-to-left-free-p`,
  `bidi-confusable-p-when-right-to-left-free-p`: for the lists that
  satisfy `right-to-left-free-p`, and a direction that is not from right
  to left, the bidirectional skeleton is `skeleton`, which is the internal
  skeleton, and `bidi-confusable-p` is `confusable-p`.  So `skeleton` and
  `confusable-p`, whose guard is that condition, are the functions of the
  specification on their guard, and they do not need the algorithm; for
  any other list, the skeleton of the specification is `(bidi-skeleton cps
  (paragraph-direction-left-to-right) ver)`.
- `nfd-memberp-of-bidi-skeleton`, `scalar-value-listp-of-bidi-skeleton`;
  `bidi-confusable-p-reflexive`, `-symmetric`, `-transitive`.
- The specification states the condition of the first theorem with the
  classes `R` and `AL` only (UTS #39, Section 4, "a fast path").  That is
  not enough, and the tests have a counterexample for each of the four
  other classes: U+0661, a space and U+0662 (class `AN`, the Arabic-Indic
  digits) are displayed with U+0662 first; after U+202E RIGHT-TO-LEFT
  OVERRIDE (class `RLO`) the letters a, b are displayed as b, a; and after
  U+202B RIGHT-TO-LEFT EMBEDDING (class `RLE`) or U+2067 RIGHT-TO-LEFT
  ISOLATE (class `RLI`), an exclamation mark and a question mark are
  displayed with the question mark first.  None of these lists has a
  character of class `R` or `AL`, and for each the bidirectional skeleton
  is not the internal skeleton.
- The three classes of confusable strings (`confusable-kinds`) are
  defined with `confusable-p`, so only for the lists that satisfy its
  guard.  For every list, the classes of the specification are those of
  `bidi-confusable-kinds` for the direction from left to right:
  `bidi-single-script-confusable-p-when-right-to-left-free-p` and the
  same theorem for the other two classes say that they agree.
- `name-code-point-of-code-point-name`,
  `code-point-name-of-name-code-point`: the name of a code point gives the
  code point back, and the code point with a name has that name.
  `loose-name-code-point-of-code-point-name` is the first of the two for
  loose matching.
- `code-points-equal-when-names-match-loosely`: two code points whose
  names match loosely (UAX #44, rule UAX44-LM2) are the same code point.
  So no two code points have the same name
  (`code-points-equal-when-names-equal`).
- `name-char-listp-of-code-point-name`: a name is made of capital letters,
  digits, spaces and hyphens.
- `code-point-name-is-empty-in-terms-of-general-category`: the code
  points without a name are those whose `General_Category` is `Cc`, `Cs`,
  `Co` or `Cn`, that is, the control codes, the surrogates, the private
  use code points and the code points that are not assigned.
- `name-alias-code-point-when-member-of-code-point-name-aliases`: an
  alias of a code point gives the code point back.  The theorems about
  an alias of a code point are stated for a member of the list that
  `code-point-name-aliases` gives.
  `find-name-alias-of-name-alias-code-point` is the other direction: the
  code point found for a string has the string as an alias.
- `code-points-equal-when-aliases-match-loosely`: two code points that
  have aliases that match loosely are the same code point.
- `property-with-loose-alias-of-alias`,
  `property-value-with-loose-alias-of-alias`: an alias of a property
  finds the line of that property by the loose matching of UAX44-LM3,
  and an alias of a value of a property finds the aliases of that value
  among those of the property; so no two properties, and no two values
  of a property, have aliases that match loosely.
  `symbolic-value-loose-key-when-same-symbolic-value-key`: two strings
  that are the same without regard to case, white space, underscores and
  hyphens match loosely.
  `value-aliases-with-initial-is-of-property-value-alias-lines`: the
  aliases of values that start with `is` are `IS` of
  `Canonical_Combining_Class`, `Iso`, `Isolated` and `iso` of
  `Decomposition_Type`, and `IS` of `Line_Break`.
  `symbolic-value-loose-key-examples`, `property-alias-examples`: the
  examples of the rule, and the names for which UAX #44 advises
  caution.
- `not-loose-name-code-point-when-member-of-code-point-name-aliases`,
  `not-loose-name-alias-code-point-of-code-point-name`: no alias matches
  a name loosely, and no name matches an alias.  So
  `name-or-alias-code-point` and `loose-name-or-alias-code-point` give
  the code point back from its name and from each of its aliases
  (`name-or-alias-code-point-of-code-point-name`,
  `name-or-alias-code-point-when-member-of-code-point-name-aliases`, and
  the two for loose matching).
- `name-char-listp-of-name-alias->name-when-member`: an alias is made of
  capital letters, digits, spaces and hyphens.
- `code-point-basic-type-is-control`,
  `code-point-basic-type-is-private-use`,
  `code-point-basic-type-is-surrogate`,
  `code-point-basic-type-is-noncharacter`: the control codes are U+0000
  to U+001F and U+007F to U+009F; the private-use code points are
  U+E000 to U+F8FF, U+F0000 to U+FFFFD and U+100000 to U+10FFFD; the
  surrogates are those of `surrogate-p`; the noncharacters are those of
  `noncharacter-p`.  `assigned-p-in-terms-of-basic-type`: a code point is
  assigned exactly when it is neither a noncharacter nor reserved.
  `code-point-in-basic-type-ranges`: the ranges of a type are the code
  points that have the type.
- `code-point-label-is-empty`: the label of a code point is the empty
  string exactly when its name is not, so every code point has a name or
  a label and not both.
  `code-point-name-is-empty-in-terms-of-basic-type`,
  `code-point-label-is-empty-in-terms-of-basic-type`: the code points
  with a name are the graphic and format ones.
- `label-code-point-of-code-point-label`,
  `code-point-label-of-label-code-point`: the label of a code point gives
  the code point back, and the code point with a label has that label.
- `not-loose-name-code-point-of-code-point-label`,
  `not-loose-name-alias-code-point-of-code-point-label`,
  `not-loose-label-code-point-of-code-point-name`,
  `not-loose-label-code-point-when-member-of-code-point-name-aliases`: no
  label matches a name or an alias loosely, and no name or alias matches
  a label.
- `code-points-equal-when-names-or-labels-match-loosely`: two code
  points for which `code-point-name-or-label` gives strings that match
  loosely are the same code point.

About the encoding forms UTF-8, UTF-16 and UTF-32, and the encoding
schemes of the last two (Unicode, Sections 3.9 and 3.10).  What says that
the functions agree with other implementations is the comparison with
Python, and for UTF-8 also with Rust (see "Validation"); these theorems
check them against the definitions:

- The guard proof of `utf-16-encode-scalar-value` shows that the code
  units that Table 3-5 gives, written with `acl2::slice` and
  `acl2::bvcat` as in the table, are those that most implementations
  compute, by subtracting `#x10000` and splitting the 20 bits that are
  left; it checks every scalar value from `#x10000` to `#x10FFFF`.
- `utf-16-decode-of-utf-16-encode`, `utf-16-encode-of-utf-16-decode`:
  decoding undoes encoding, and encoding undoes the decoding of a
  well-formed sequence.  `equal-of-utf-16-encode`,
  `equal-of-utf-16-encode-scalar-value`: so the encoding is one-to-one
  (Unicode, D79).
- `utf-16-encoded-p-is-utf-16-well-formed-p`: a sequence of code units
  follows the specification of UTF-16, that is, it is the encoding of a
  list of scalar values (D85, D87), exactly when `utf-16-well-formed-p`
  says so.  `utf-16-encoded-p-witness-is-utf-16-decode`: the scalar
  values that the quantifier finds are those that the decoder gives.
- `utf-16-substitute-maximal-subparts-is-utf-16-decode`: the decoder does
  the U+FFFD Substitution of Maximal Subparts (Section 3.9.6), as defined
  with the unconvertible offsets of D93a and the maximal subparts of
  D93b.  `utf-16-unconvertible-p-alt-def`,
  `utf-16-maximal-subpart-length-when-unconvertible-p`: in UTF-16 an
  offset is unconvertible where an isolated surrogate starts, and the
  maximal subpart there is that one code unit.
- `utf-16-encode-of-append`, `utf-16-well-formed-p-of-append`,
  `utf-16-decode-of-append`: encoding and decoding go with
  concatenation, the latter when the first part is well-formed.
  `utf-16-concatenation-example`: two ill-formed sequences whose
  concatenation is well-formed (D89).
- Most of these have a counterpart for UTF-32, with `utf-32` in place of
  `utf-16`; in UTF-32 the concatenation of two sequences is well-formed
  exactly when both are, and the maximal subpart at an unconvertible
  offset is the code unit there that is not a scalar value.
- `utf-8-decode-of-ustring=>utf8`, `ustring=>utf8-of-utf-8-decode`,
  `utf-8-well-formed-p-of-ustring=>utf8`: `utf-8-decode` undoes the UTF-8
  encoding of `[books]/unicode` (`acl2::ustring=>utf8`), whose results are
  well-formed, and that encoding undoes the decoding of a well-formed byte
  sequence.  `utf-8-encoded-p-is-utf-8-well-formed-p`: a byte sequence is
  the encoding of a list of scalar values (D85, D86) exactly when
  `utf-8-well-formed-p` says so.  `utf8=>ustring-in-terms-of-utf-8-decode`:
  the decoder of `[books]/unicode` (`acl2::utf8=>ustring`) gives what
  `utf-8-decode` gives on a well-formed byte sequence, and fails on the
  others.
- `utf-8-substitute-maximal-subparts-is-utf-8-decode`: the UTF-8 decoder
  does the U+FFFD Substitution of Maximal Subparts, as defined with D93a
  and D93b.  `utf-8-unconvertible-p-alt-def`,
  `utf-8-maximal-subpart-length-when-unconvertible-p`: in UTF-8 an offset
  is unconvertible where the bytes do not start with a whole row of Table
  3-7, and the maximal subpart there is made of the bytes that match the
  start of a row, or of the first byte if none does.
- `utf-8-well-formed-p-of-take-of-utf-8-error-offset`,
  `utf-8-well-formed-p-of-take-past-utf-8-error-offset`: the bytes before
  the offset of the first error are well-formed, and no longer prefix
  is; `equal-of-utf-8-error-offset-and-len`: the offset is the length of
  the bytes exactly when they are well-formed;
  `utf-8-unconvertible-p-of-nthcdr-of-utf-8-error-offset`: the offset is
  unconvertible (D93a).  The same for UTF-16 and UTF-32.
- `utf-8-to-utf-16-is-utf-16-encode-of-utf-8-decode` and the five others:
  each conversion between UTF-8, UTF-16 and UTF-32 gives what decoding
  and then encoding gives (D93), with U+FFFD for each maximal subpart.
  `utf-8-to-utf-16-strict-when-utf-8-well-formed-p` and the five others:
  a conversion that treats ill-formed code units as an error gives the
  same on well-formed code units.
  `utf-8-minimal-subsequence-to-utf-16-of-uchar=>utf8`,
  `utf-16-minimal-subsequence-to-utf-8-of-utf-16-encode-scalar-value`:
  the code units of UTF-16 computed from the bytes of UTF-8 of a scalar
  value, and the other way round, are those of its encoding.
  `encoding-form-conversion-example`: the example of Table 3-4 of the
  Standard in the three forms; `encoding-form-conversion-ill-formed-example`:
  the bytes of Table 3-8, converted with U+FFFD and strictly.
- `lexorder-of-ustring=>utf8`, `lexorder-of-utf-32-encode`: the UTF-8 and
  UTF-32 encodings of two lists of scalar values are in the order
  `lexorder` exactly when the lists are, which is the binary order of the
  Standard, Section 5.17.  `lexorder-of-utf-16-encode-when-below-10000`:
  so are the UTF-16 encodings of lists with no code point above U+FFFF.
  `lexorder-of-utf-16-encode-example`: U+FF61 comes before U+10000, and
  in UTF-16 after it, because U+10000 is encoded as `#xD800` `#xDC00`.
- `utf-16-deserialize-of-utf-16-serialize`,
  `utf-16-serialize-of-utf-16-deserialize`, and the same for UTF-32:
  deserializing undoes serializing, and serializing undoes deserializing
  bytes that make whole code units.
- `utf-16-scheme-deserialize-with-big-endian-mark`,
  `utf-16-scheme-deserialize-with-little-endian-mark`,
  `utf-16-scheme-deserialize-without-mark`, and the same for UTF-32: the
  UTF-16 and UTF-32 encoding schemes give back the code units after a
  byte order mark of either order, and, without a byte order mark,
  exactly when the first code unit is not `#xFEFF` or `#xFFFE` (for
  UTF-32, `#x0000FEFF` or `#xFFFE0000`), which would be taken for one.

And about two versions, besides the theorems listed further up:
`stream-safe-p-of-later-version`, `stream-safe-process-of-later-version`
(text of assigned characters stays in Stream-Safe Text Format, and the
process gives the same result), `nfc-quick-check-of-later-version`
(and the other three: the quick check values of an assigned code point
stay the same), `code-point-name-of-later-version` (a code point that
has a name has the same name in every later version),
`code-point-name-aliases-of-later-version` (an alias of a code point is
an alias of it in every later version),
`named-sequence-code-points-of-later-version` (a name of a sequence names
the same sequence in every later version),
`case-pair-p-of-later-version` (two code points that are assigned in a
version form a case pair in a later version exactly when they form one
in that version),
`code-point-decomposition-type-of-later-version` and
`decomposition-mapping-of-later-version` (the `Decomposition_Type` and
the decomposition mapping of an assigned code point stay the same),
`bidi-mirrored-p-of-later-version` (an assigned code point has
`Bidi_Mirrored` in a later version exactly when it has it in the earlier
one), `ideographic-p-of-later-version`,
`unified-ideograph-p-of-later-version`,
`terminal-punctuation-p-of-later-version`,
`sentence-terminal-p-of-later-version`, `extender-p-of-later-version`,
`math-p-of-later-version`, `other-math-p-of-later-version`,
`grapheme-base-p-of-later-version` and
`modifier-combining-mark-p-of-later-version` (the same for `Ideographic`,
`Unified_Ideograph`, `Terminal_Punctuation`, `Sentence_Terminal`,
`Extender`, `Math`, `Other_Math`, `Grapheme_Base` and
`Modifier_Combining_Mark`), `diacritic-p-of-later-version` (a code point
that has `Diacritic` keeps it; assigned code points gain it, such as
U+05A2 in 17.0.0 and U+0656 in 18.0.0),
`code-point-numeric-type-of-later-version` and
`code-point-numeric-value-of-later-version` (a code point whose
`Numeric_Type` is not `None` keeps its type, and its value unless it is
U+5146, whose value is 1,000,000 in 16.0.0 and 1,000,000,000,000 from
17.0.0 on; eight cuneiform signs that have the type `None` in 16.0.0
have the type `Numeric` from 17.0.0 on, and two ideographs from 18.0.0
on),
`code-point-basic-type-of-later-version` (a code point that is not
reserved has the same basic type in every later version), and
`code-point-label-of-later-version` (such a code point has the same
label, or no label, in every later version).

### Including only what you need

Each of these books can be included on its own; none of them needs `top`.
Including one brings in the books in its row, with the tables of every
supported version, and nothing else of this library.

| To get | Include | Books of this library that it loads | Tables that it loads |
|--------|---------|-------------------------------------|----------------------|
| `code-point-p`, `scalar-value-p`, and the types of their lists | `code-points` | | |
| `xid-start-p`, `xid-continue-p`, `xid-identifier-p`, `optional-start-p` | `xid` | `code-points`, `versions`, `ranges`, `range-trees` | `derived-core-properties` |
| `id-start-p`, `id-continue-p`, `other-id-start-p`, `other-id-continue-p` | `id` | `xid`, and the books that it loads | `derived-core-properties`, `prop-list` |
| `id-compat-math-start-p`, `id-compat-math-continue-p` | `id-compat-math` | `id`, and the books that it loads | the same |
| `identifier-syntax-p`, `identifier-classes`, `identifier-classes-within-p` | `identifier-syntax` | `code-points`, `ranges` | none |
| `default-identifier-classes`, `id-identifier-classes`, `identifier-classes-add`, `identifier-classes-remove`, `optional-characters-profile`, `mathematical-compatibility-notation-profile`, `default-ignorable-exclusion-profile` | `identifier-profiles` | `identifier-syntax`, `xid`, `id`, `id-compat-math`, `default-ignorable`, `range-operations`, and the books that those load | `derived-core-properties`, `prop-list` |
| `immutable-identifier-p`, `immutable-identifier-ranges`, `xml-name-char-ranges` | `immutable-identifiers` | `identifier-profiles`, `pattern-white-space`, `pattern-syntax`, `noncharacters`, `general-category`, and the books that those load | the tables of those books |
| `pattern-white-space-class`, `lexical-sets-disjoint-p`, `operator-identifier-p` | `whitespace-and-syntax` | `immutable-identifiers`, `line-boundaries`, and the books that those load | the same |
| `hashtag-identifier-p`, `hashtag-identifiers-match-p` | `hashtag-identifiers` | `identifier-syntax`, `xid`, `emoji`, `general-category`, `nfkc-case-folding`, `range-operations`, and the books that those load | the tables of those books |
| `code-point-script`, `script-ranges`, `code-point-script-extensions`, `script-extensions-ranges`; the type `script` | `scripts` | `code-points`, `versions`, `ranges`, `range-trees`, `runs`, `script-tables` | `scripts`, `script-extensions` |
| `code-point-bidi-class`, `bidi-class-ranges`; the type `bidi-class` and its predicates such as `bidi-class-right-to-left-p` | `bidi-class` | `bidi-controls`, `range-trees`, `runs`, `bidi-class-tables`, and the books that those load | `derived-bidi-class`, `prop-list` |
| `code-point-block`, `block-ranges`, `block-names` | `blocks` | `code-points`, `versions`, `ranges`, `range-trees`, `runs`, `block-tables` | `blocks` |
| `code-point-name`, `name-code-point`, `loose-name-code-point`, `name-loose-key`, `hangul-syllable-name` | `names` | `name-tables`, `jamo-short-names`, `hangul`, `general-category`, and the books that those load | `derived-name`, `jamo`, `derived-general-category` |
| `jamo-short-name`, `jamo-short-name-ranges` | `jamo-short-names` | `name-tables`, `versions`, `map-value-ranges`, and the books that those load | `jamo` |
| `code-point-name-aliases`, `name-alias-code-point`, `name-or-alias-code-point`, `loose-name-or-alias-code-point`, `find-name-alias`; the types `name-alias` and `name-alias-type` | `name-aliases` | `names`, and the books that it loads | `name-aliases`, and the tables of `names` |
| `property-with-alias`, `property-with-loose-alias`, `property-values`, `property-value-with-alias`, `property-value-with-loose-alias`, `property-value-with-alias-key`, `symbolic-value-loose-key`, `symbolic-values-match-loosely-p`, `numeral-value`, `numerals-match-p` | `property-aliases` | `property-alias-tables` | `property-aliases` |
| `code-point-basic-type`, `basic-type-ranges`; the type `basic-type` | `code-point-types` | `general-category`, `noncharacters`, `range-operations`, and the books that those load | `derived-general-category`, `prop-list` |
| `printable-code-point-p`, `escaped-code-point-p`, `escaped-code-point-ranges` | `escaped-code-points` | `code-point-types`, `grapheme-extend`, and the books that those load | the tables of those books |
| `code-point-label`, `code-point-name-or-label`, `label-code-point`, `loose-label-code-point` | `code-point-labels` | `name-aliases`, `code-point-types`, and the books that those load | the tables of `name-aliases` and of `code-point-types` |
| `emoji-p`, `emoji-presentation-p`, `emoji-modifier-p`, `emoji-modifier-base-p`, `emoji-component-p`, `extended-pictographic-p`, `regional-indicator-p` | `emoji` | `code-points`, `versions`, `ranges`, `range-trees` | `emoji-data`, `prop-list` |
| `decimal-digit-value`, `decimal-digit-p`, `decimal-digit-zero` | `decimal-digits` | `code-points`, `versions`, `ranges`, `maps` | `unicode-data` |
| `code-point-numeric-type`, `numeric-type-ranges`, `code-point-numeric-value`, `numeric-value-ranges`; the type `numeric-type` | `numeric` | `numeric-type-tables`, `maps`, `map-value-ranges`, `decimal-digits`, `general-category`, and the books that those load | `numeric`, `unicode-data`, `derived-general-category` |
| `code-point-decomposition-type`, `decomposition-type-ranges`, `decomposition-type-tag`; the type `decomposition-type` | `decomposition-type` | `decomposition-type-tables`, `decompositions`, `general-category`, and the books that those load | `decomposition-type`, `unicode-data`, `derived-general-category` |
| `named-sequence-code-points`, `loose-named-sequence-code-points`, `named-sequence-name`, `named-sequence-table`; the type `named-sequence` | `named-sequences` | `name-aliases`, and the books that it loads | `named-sequences`, and the tables of `name-aliases` |
| `case-pair-p` | `case-pairs` | `case-mappings`, `general-category`, and the books that those load | the tables of those books |
| `utf-8-length`, `utf-8-list-length`, `utf-16-length`, `utf-16-list-length`, `code-unit-length`, `code-unit-count`, `code-unit-offset`, `code-unit-offset-position`; the type `encoding-form` | `code-unit-offsets` | `utf-8-substitution`, `utf-16`, and the books that those load | none |
| The theorems about how much longer case folding and normalization make a text | `expansion-factors` | `normalization`, `case-folding`, `code-unit-offsets`, and the books that those load | the tables of those books |
| The theorems that NFC makes no text more than three times as long | `nfc-text-expansion` | `expansion-factors`, `normalization-inert`, and the books that those load | the tables of those books |
| The theorems about the form of the decomposition mappings and about the combining classes of marks | `decomposition-constraints` | `normalization`, `general-category`, and the books that those load | the tables of those books |
| `identifier-allowed-p`, `code-point-identifier-types`, `identifier-type-ranges`; the type `identifier-type` | `identifier-status` | `code-points`, `versions`, `ranges`, `range-trees`, `runs`, `identifier-type-tables` | `identifier-status`, `identifier-type` |
| The theorems that relate the identifier status and types to NFKC | `identifier-status-normalization` | `property-relations`, `quick-check-theorems`, and the books that those load | the tables of those books |
| `prototype`, `replace-by-prototypes` | `confusables` | `versions`, `maps` | `confusables` |
| `internal-skeleton`, `skeleton`, `confusable-p` | `skeleton` | `confusables`, `normalization`, `default-ignorable`, `right-to-left-free`, and the books that those load | the tables of those books |
| `bidi-skeleton`, `bidi-confusable-p` | `bidi-skeleton` | `skeleton`, `bidi-left-to-right`, and the books that those load | the tables of those books |
| `right-to-left-free-p`, `right-to-left-code-point-p` | `right-to-left-free` | `bidi-class`, and the books that it loads | `derived-bidi-class` |
| `bidi-rule-p`, `bidi-rule-domain-name-p`, `bidi-right-to-left-label-p`, `bidi-domain-name-p`, `bidi-rule-strict-p`, `bidi-rule-wide-p` | `bidi-rule` | `bidi-class`, `bidi-brackets`, `right-to-left-free`, and the books that those load | `derived-bidi-class`, `bidi-brackets` |
| `bidi-name-display`, `bidi-name-read`, `bidi-clusters`, `bidi-name-levels` | `bidi-rule-display` | `bidi-rule`, `bidi-mirroring`, `bidi-neutral-types`, and the books that those load | the tables of those books |
| `bidi-clusters-weak-classes`, `bidi-cluster-weak-class` | `bidi-rule-display-weak` | `bidi-rule-display`, `bidi-weak-types`, and the books that those load | the tables of those books |
| the theorems `bidi-display-when-bidi-rule-wide-p` and `bidi-display-is-one-to-one-when-bidi-rule-wide-p`, and the same two for `bidi-rule-strict-p` | `bidi-rule-display-theorem` | `bidi-rule-display-order`, `bidi-rule-display-levels`, `bidi-rule-left-to-right-label`, and the books that those load, which are the whole algorithm | the tables of those books |
| `punycode-encode`, `punycode-decode` | `punycode` | `code-points` | none |
| `code-point-idna-status`, `code-point-idna-mapping`, `idna-base-mapping`; the type `idna-status` | `idna-mapping-table` | `idna-status-tables`, `nfkc-case-folding`, `bidi-controls`, and the books that those load | `idna-mapping-table`, and the tables of those books |
| `idna-to-unicode`, `idna-to-ascii`, `idna-process`, `idna-label-errors`, `idna-test-options`; the types `idna-options` and `idna-error-p` | `idna` | `idna-mapping-table`, `punycode`, `normalization`, `bidi-rule`, `joining-control-contexts`, and the books that those load | the tables of those books |
| `ducet-mappings`, `ducet-table`, `ducet-implicit-weights`; the types `collation-element`, `collation-element-mapping` and `collation-element-table` | `ducet` | `collation-element-tables`, `combining-classes`, and the books that those load | `allkeys`, `derived-combining-class` |
| `collation-sort-key`, `collation-compare`, `collation-element-array`, `implicit-collation-elements`, `sort-key-compare`; the types `collation-options`, `collation-variable-weighting` and `collation-strength` | `collation` | `ducet`, `normalization`, `general-category`, `ideographic`, `blocks`, and the books that those load | `allkeys`, and the tables of those books |
| `single-script-confusable-p`, `mixed-script-confusable-p`, `whole-script-confusable-p` | `confusable-kinds` | `skeleton`, `mixed-scripts`, and the books that those load | the tables of those books |
| `bidi-single-script-confusable-p`, `bidi-mixed-script-confusable-p`, `bidi-whole-script-confusable-p` | `bidi-confusable-kinds` | `bidi-skeleton`, `confusable-kinds`, and the books that those load | the tables of those books |
| `code-point-augmented-script-set`, `resolved-script-set`, `single-script-p`, `mixed-script-p`; the types `writing-system` and `script-set` | `mixed-scripts` | `scripts`, and the books that it loads | `scripts`, `script-extensions` |
| `decimal-digit-zeros`, `mixed-number-systems-p` | `mixed-numbers` | `decimal-digits`, and the books that it loads | `unicode-data` |
| `nonspacing-mark-p`, `doubled-nonspacing-mark-p`, `repeated-nonspacing-mark-p`, `long-nonspacing-mark-run-p`, `leading-nonspacing-marks` | `unlikely-mark-sequences` | `general-category`, and the books that it loads | `derived-general-category` |
| `detect-restriction-level`, `detect-restriction-level-by-process`, `restriction-level-qualifies-p`, `scripts-cover-p`, `recommended-scripts`; the type `restriction-level` | `restriction-levels` | `mixed-scripts`, `identifier-status`, and the books that those load | the tables of those books |
| `potential-mixed-script-confusable-p`, `potential-mixed-script-confusable-ranges` | `potential-mixed-script-confusables` | `confusables`, `identifier-status`, `scripts`, `range-operations`, and the books that those load | `confusables`, `identifier-status`, `identifier-type`, `scripts`, `script-extensions` |
| `identifier-word-boundary-p`, `identifier-chunks` | `identifier-chunks` | `general-category`, `scripts`, `range-operations`, and the books that those load | `derived-general-category`, `scripts`, `script-extensions` |
| `confusing-chunk-p`, `visibly-mixed-script-chunk-p`, `identifier-has-confusing-chunk-p`, `chunk-script-witness-p`, `general-security-profile-p` | `confusing-chunks` | `identifier-chunks`, `restriction-levels`, `bidi-skeleton`, `potential-mixed-script-confusables`, and the books that those load | the tables of those books |
| `chunk-scripts-blocked-p`, `allowed-decomposition-listp`, `script-with-writing-system-p` | `visibly-mixed-script-chunks` | `confusing-chunks`, and the books that it loads | the tables of those books |
| `source-code-allowed-p`, `security-profile-with-join-controls-p`, `source-code-security-profile-p` | `source-code-security-profile` | `visibly-mixed-script-chunks`, `joining-control-contexts`, `join-controls`, and the books that those load | the tables of those books |
| `block-comment-warning-p`, `block-comment-atom-warning-p` | `block-comments` | `bidi-skeleton`, `line-boundaries`, `line-break`, and the books that those load | the tables of those books |
| `basic-ordering-display`, `basic-ordering-order`, `basic-ordering-with-isolates`, `basic-ordering-with-isolates-order`; the types `source-atom`, `source-atom-kind`, `atom-order` | `source-code-ordering` | `bidi-display`, `line-boundaries`, `right-to-left-free`, and the books that those load | the tables of those books |
| `isolate-insertion-conditions-p`, `isolate-insertion-closed-atoms-p`, `bidi-closed-code-points-p`, `bidi-white-end-at-paragraph-level-p`, `bidi-reset-by-rule-l1-p`; the theorems `basic-ordering-with-isolates-order-when-conditions` and `basic-ordering-with-isolates-levels-when-conditions` | `source-code-ordering-theorem` | `source-code-ordering`, `bidi-closed-classes`, and the books that those load | the tables of those books |
| `plain-text-conversion-of-lines`, `plain-text-conversion-of-atoms`, `plain-text-conversion-of-comment`, `atom-starts-right-to-left-p`, `atom-ends-right-to-left-p`, `unmatched-embedding-initiators`, `directional-formatting-warning-p`; the types `conversion-atom` and `conversion-line` | `source-code-plain-text` | `source-code-ordering`, and the books that it loads | the tables of those books |
| `conversion-atom-regular-p`, `conversion-atoms-regular-p`, `conversion-lines-regular-p`; the theorems `plain-text-conversion-of-atoms-idempotent`, `plain-text-conversion-of-lines-idempotent` and `no-directional-formatting-warning-after-conversion` | `source-code-plain-text-theorem` | `source-code-plain-text`, and the books that it loads | the tables of those books |
| `nested-text-with-isolates`, `nested-ordering-with-isolates-order`, `nested-ordering-with-isolates-levels`, `nested-ordering-order`, `nested-text-code-points`, `text-isolate`; the types `nested-text`, `nested-atom`, `nested-run` and `paragraph-direction-option` | `source-code-nested-ordering` | `source-code-ordering`, and the books that it loads | the tables of those books |
| `corrected-plain-text-conversion-of-lines`, `corrected-plain-text-conversion-of-line`, `corrected-plain-text-conversion-of-atoms`, `plain-text-bracket-error-p`, `plain-text-bracket-overflow-p`, `atom-needs-mark-after-p`, `atom-starts-other-direction-p`, `atom-starts-attached-p` | `source-code-plain-text-corrected` | `source-code-plain-text-brackets`, `right-to-left-free`, and the books that those load | the tables of those books |
| `conversion-atom-list-segments`, `conversion-atom-list-comments-as-other`, `conversion-atoms-end-right-to-left-p`, `conversion-atoms-brackets-apart-p`, `comment-atoms-left-to-right-p`, `bidi-segments-closed-from-p`; the six theorems of `corrected-plain-text-conversion-display` | `source-code-plain-text-corrected-theorem` | `source-code-plain-text-corrected`, `source-code-plain-text-theorem`, `bidi-self-contained`, and the books that those load | the tables of those books |
| `marks-only-plain-text-conversion-of-lines`, `marks-only-plain-text-conversion-of-line`, `conversion-line-list-comment-notes`, `marks-only-conversion-marks-of-lines`, `marks-only-conversion-marks-of-atoms`, `conversion-line-list-code-points-with-marks`, `conversion-atom-list-code-points-with-marks`, `conversion-atom-code-points-with-mark`; the theorems of `marks-only-plain-text-conversion` | `source-code-plain-text-marks-only` | `source-code-plain-text-corrected-theorem`, and the books that it loads | the tables of those books |
| `plain-text-bracket-warning-p`, `plain-text-directed-bracket-pairs`, `directed-pairs-across-atoms`, `directed-pairs-with-direction-p`, `positions-in-one-atom-p` | `source-code-plain-text-brackets` | `source-code-plain-text`, `bidi-bracket-pair-directions`, and the books that those load | the tables of those books |
| `bidi-paragraph-directed-pairs`, `bidi-paragraph-bracket-overflow-p`, `bidi-n0-pair-direction`, `bidi-sequence-directed-pairs`, `bidi-kept-positions`, `directed-bracket-pair-list-pairs`; the type `directed-bracket-pair`; the theorem `bidi-n0-pair-in-terms-of-direction` | `bidi-bracket-pair-directions` | `bidi-resolved-levels`, and the books that it loads | the tables of those books |
| The two theorems of `bidi-plain-bracket-pairs` | `bidi-plain-bracket-pairs` | `bidi-bracket-pair-directions`, `bidi-confinement`, and the books that those load | the tables of those books |
| `multiple-visual-forms-p` | `multiple-visual-forms` | `normalization`, and the books that it loads | the tables of those books |
| `bidi-closed-classes-p`, `bidi-white-end-at-level-p` | `bidi-closed-classes` | `bidi-explicit-levels`, and the books that it loads | the tables of those books |
| `bidi-lowest-level-between`, `bidi-displayed-before-p` | `bidi-reordering-pairs` | `bidi-rearrangement`, and the books that it loads | the tables of those books |
| `bidi-remove-boundary-neutrals`, `bidi-restore-boundary-neutrals`, `bidi-positions-without-boundary-neutrals`, `bidi-original-positions`; the theorems of `bidi-boundary-neutrals-theorems` | `bidi-boundary-neutrals` | `bidi-reordering`, and the books that it loads | the tables of those books |
| `bidi-levels-of-line`, `bidi-display-order-of-line`, `bidi-line-levels`, `bidi-line-order`; the theorems of `bidi-lines-theorems` | `bidi-lines` | `bidi-reordering`, and the books that it loads | the tables of those books |
| `grapheme-extend-p`, `other-grapheme-extend-p` | `grapheme-extend` | `general-category`, `range-operations`, `range-trees`, and the books that those load | `derived-core-properties`, `prop-list`, `derived-general-category` |
| `code-point-indic-conjunct-break`, `indic-conjunct-break-ranges`; the type `indic-conjunct-break` | `indic-conjunct-break` | `code-points`, `versions`, `ranges`, `range-trees`, `range-operations` | `derived-core-properties` |
| `code-point-grapheme-cluster-break`, `grapheme-cluster-break-ranges`; the type `grapheme-cluster-break` | `grapheme-cluster-break` | `grapheme-cluster-break-tables`, `grapheme-extend`, `emoji`, `default-ignorable`, `prepended-concatenation-marks`, `hangul`, and the books that those load | `grapheme-break-property`, and the tables of those books |
| `grapheme-clusters`, `grapheme-boundary-p`, `grapheme-boundary-rule-at`, `grapheme-boundary-rules`, `grapheme-pieces`, `legacy-grapheme-clusters`, `legacy-grapheme-boundary-p`; the type `grapheme-boundary-rule` | `grapheme-clusters` | `grapheme-cluster-break`, `indic-conjunct-break`, and the books that those load | the tables of those books |
| `nfd-of-each`, and the theorems `grapheme-clusters-of-nfd` and `legacy-grapheme-clusters-of-nfd` | `grapheme-clusters-normalization` | `grapheme-clusters`, `normalization`, `code-point-types`, and the books that those load | the tables of those books |
| `legacy-grapheme-cluster-regex`, `extended-grapheme-cluster-regex`, `regex-clusters`, `regex-match-lengths`; the types `regex` and `regex-set` | `grapheme-cluster-regexes` | `grapheme-clusters`, and the books that it loads | the tables of those books |
| `grapheme-clusters-from-state`, `grapheme-break-state-next`, `grapheme-break-state-breaks-p`, `code-point-grapheme-break-class`, `grapheme-break-classes`; the types `grapheme-break-state` and `grapheme-break-class` | `grapheme-cluster-states` | `grapheme-clusters`, and the books that it loads | the tables of those books |
| `regex-derivatives`, `regex-nullable-p`, and the theorems `regex-clusters-of-extended-grapheme-cluster-regex` and `regex-clusters-of-legacy-grapheme-cluster-regex` | `grapheme-cluster-regex-equivalence` | `grapheme-cluster-regexes`, `grapheme-cluster-states`, and the books that those load | the tables of those books |
| `code-point-hangul-syllable-type`, `hangul-syllable-type-ranges`; the type `hangul-syllable-type` | `hangul-syllable-type` | `hangul-syllable-type-tables`, `grapheme-cluster-break`, and the books that those load | `hangul-syllable-type`, and the tables of those books |
| `code-point-indic-syllabic-category`, `indic-syllabic-category-ranges`; the type `indic-syllabic-category` | `indic-syllabic-category` | `indic-syllabic-category-tables`, `grapheme-cluster-break`, and the books that those load | `indic-syllabic-category`, and the tables of those books |
| `code-point-indic-positional-category`, `indic-positional-category-ranges`; the type `indic-positional-category` | `indic-positional-category` | `indic-positional-category-tables`, `general-category`, `logical-order-exception`, and the books that those load | `indic-positional-category`, and the tables of those books |
| `code-point-age`, `age-ranges`, `age-at-most-p`, `age-at-most-ranges`, `version-age`; the type `age` | `age` | `age-tables`, `general-category`, `noncharacters`, and the books that those load | `derived-age`, and the tables of those books |
| `derived-linker-ranges`, `derived-consonant-ranges`, `derived-extend-ranges` | `indic-conjunct-break-derivation` | `indic-syllabic-category`, `indic-conjunct-break`, `scripts`, and the books that those load | the tables of those books |
| `hangul-syllable-break-p`, `hangul-syllables`, `standard-korean-syllable-block-p`, `standard-korean-syllable-form-p`, `hangul-standard-syllables` | `hangul-syllable-boundaries` | `hangul-syllable-type`, `grapheme-clusters`, `normalization`, and the books that those load | the tables of those books |
| `variation-base-p`, `variation-sequence-p`, `standardized-variation-sequence-p`, `emoji-variation-sequence-p`, `mongolian-free-variation-selector-p` | `variation-sequences` | `grapheme-clusters`, `variation-selectors`, `code-point-types`, `combining-classes`, `quick-check`, `scripts`, and the books that those load | `variation-sequences`, and the tables of those books |
| `emoji-sequence-p` and the predicates of its kinds, `zwj-split`, `basic-emoji-p`, `rgi-emoji-p` and the predicates and lists of the RGI sets | `emoji-sequences` | `emoji`, `variation-sequences`, and the books that those load | `emoji-sequences`, and the tables of those books |
| `qualified-emoji-character-p`, `fully-qualified-emoji-p`, `minimally-qualified-emoji-p`, `unqualified-emoji-p` | `emoji-qualification` | `emoji-sequences`, and the books that it loads | the tables of `emoji-sequences` |
| `code-point-general-category`, `general-category-ranges`, `assigned-p`; the type `general-category` and its predicates such as `general-category-letter-p` | `general-category` | `code-points`, `versions`, `ranges`, `range-trees`, `general-category-tables` | `derived-general-category` |
| `general-category-changes`, `general-category-changes-of-assigned`, and the theorem that the `General_Category` of an assigned code point stays the same, with one exception | `general-category-changes` | `general-category`, `range-operations`, and the books that those load | `derived-general-category` |
| `ranges-union`, `ranges-intersection`, `ranges-difference`, `ranges-complement`, `ranges-normalize`, `range-list-code-points`, `ranges-change` | `range-operations` | `code-points`, `ranges` | none |
| `map-value-ranges`, `map-key-list`, `code-points-to-ranges` | `map-value-ranges` | `code-points`, `ranges`, `range-operations` | none |
| `canonical-combining-class`, `canonical-combining-class-ranges`, `starter-p` | `combining-classes` | `versions`, `maps`, `map-value-ranges`, and the books that those load | `derived-combining-class` |
| `range-tree-from-entries`, `range-tree-find`, `range-entries-find`, `range-entries-ordered-p`, `def-range-tree` | `range-trees` | `code-points`, `versions`, `ranges` | none |
| `pattern-white-space-p` | `pattern-white-space` | `code-points`, `versions`, `ranges` | `prop-list` |
| `white-space-p` | `white-space` | `code-points`, `versions`, `ranges` | `prop-list` |
| `lowercase-p`, `lowercase-ranges`, `other-lowercase-p` | `lowercase` | `general-category`, `range-operations`, `range-trees`, and the books that those load | `derived-core-properties`, `prop-list`, `derived-general-category` |
| `uppercase-p`, `uppercase-ranges`, `other-uppercase-p` | `uppercase` | `lowercase`, and the books that it loads | the same |
| `alphabetic-p`, `alphabetic-ranges`, `other-alphabetic-p` | `alphabetic` | `uppercase`, and the books that it loads | the same |
| `soft-dotted-p`, `soft-dotted-ranges` | `soft-dotted` | `combining-classes`, `lowercase`, and the books that those load | `prop-list`, and the tables of those books |
| `ideographic-p`, `ideographic-ranges`, `unified-ideograph-p`, `unified-ideograph-ranges` | `ideographic` | `general-category`, `range-operations`, and the books that those load | `prop-list`, and the tables of `general-category` |
| `radical-p`, `ids-unary-operator-p`, `ids-binary-operator-p`, `ids-trinary-operator-p`, and their ranges | `ideographic-description` | `ideographic`, and the books that it loads | the same |
| `hex-digit-p`, `ascii-hex-digit-p`, and their ranges | `hex-digits` | `code-points`, `versions`, `ranges` | `prop-list` |
| `dash-p`, `hyphen-p`, `quotation-mark-p`, `terminal-punctuation-p`, `sentence-terminal-p`, and their ranges | `punctuation-properties` | `general-category`, `range-operations`, `range-trees`, and the books that those load | `prop-list`, and the tables of `general-category` |
| `diacritic-p`, `extender-p`, and their ranges | `diacritics-and-extenders` | the same | the same |
| `math-p`, `math-ranges`, `other-math-p` | `math` | the same | `derived-core-properties`, `prop-list`, and the tables of `general-category` |
| `grapheme-base-p`, `grapheme-base-ranges` | `grapheme-base` | `grapheme-extend`, and the books that it loads | the same |
| `logical-order-exception-p`, `logical-order-exception-ranges` | `logical-order-exception` | `general-category`, `scripts`, `range-operations`, and the books that those load | `prop-list`, and the tables of `general-category` and of `scripts` |
| `modifier-combining-mark-p`, `modifier-combining-mark-ranges` | `modifier-combining-marks` | `general-category`, `scripts`, `combining-classes`, `range-operations`, and the books that those load | `prop-list`, and the tables of those books |
| `cased-p`, `cased-ranges` | `cased` | `alphabetic`, and the books that it loads | the same |
| `code-point-word-break`, `word-break-ranges`; the type `word-break` | `word-break` | `code-points`, `versions`, `ranges`, `range-trees`, `runs`, `word-break-tables` | `word-break-property` |
| `case-ignorable-p`, `case-ignorable-ranges` | `case-ignorable` | `cased`, `word-break`, and the books that those load | the tables of `cased` and of `word-break` |
| `words`, `word-boundary-p`, `word-boundary-rule-at`, `word-boundary-rules`, `word-pieces`, `wb4-skip-before`, `wb4-skip-after`; the type `word-boundary-rule` | `word-boundaries` | `word-break`, `emoji`, and the books that those load | the tables of those books |
| the theorems `legacy-grapheme-boundary-p-when-word-boundary-p` and `grapheme-boundary-p-when-word-boundary-p` | `word-boundaries-grapheme-clusters` | `word-boundaries`, `grapheme-clusters`, `normalization`, and the books that those load | the tables of those books |
| `code-point-sentence-break`, `sentence-break-ranges`; the type `sentence-break` | `sentence-break` | `code-points`, `versions`, `ranges`, `range-trees`, `runs`, `sentence-break-tables` | `sentence-break-property` |
| `sentences`, `sentence-boundary-p`, `sentence-boundary-rule-at`, `sentence-boundary-rules`, `sentence-pieces`, `sb5-skip-before`, `sentence-ender-p`, `has-sentence-ender-p`; the type `sentence-boundary-rule` | `sentence-boundaries` | `sentence-break`, and the books that it loads | `sentence-break-property` |
| the theorems `sentence-break-ranges-of-extend` and the like | `sentence-break-derivation` | `sentence-break`, `general-category`, `grapheme-extend`, `white-space`, `lowercase`, `uppercase`, `alphabetic`, `punctuation-properties`, `line-break-numeric-quotation`, `range-operations`, and the books that those load | the tables of those books |
| the theorems `legacy-grapheme-boundary-p-when-sentence-boundary-p`, `grapheme-boundary-p-when-sentence-boundary-p` and `sentence-boundary-p-inside-grapheme-cluster` | `sentence-boundaries-grapheme-clusters` | `sentence-boundaries`, `grapheme-clusters`, `word-boundaries`, and the books that those load | the tables of those books |
| `uppercase-mapping`, `lowercase-mapping`, `titlecase-mapping`, and the three simple case mappings | `case-mappings` | `code-points`, `versions`, `maps` | `case-mappings` |
| `to-uppercase`, `to-lowercase`, `to-titlecase`, `to-titlecase-word`, `final-sigma-p` | `case-conversions` | `case-mappings`, `case-ignorable`, `word-boundaries`, and the books that those load | `case-mappings`, and the tables of `case-ignorable` and of `word-boundaries` |
| The theorems `case-mappings-when-not-cased-p`, `to-lowercase-of-to-lowercase` and `to-uppercase-of-to-uppercase` | `case-conversion-properties` | `case-folding`, and the books that it loads | the tables of `case-folding` |
| `after-soft-dotted-p`, `more-above-p`, `before-dot-p`, `after-i-p`, `casing-conditions-hold-p`; the types `casing-language`, `casing-context`, `casing-condition` and `language-special-casing` | `casing-contexts` | `special-casing-tables`, `soft-dotted`, `case-conversions`, and the books that those load | the tables of `soft-dotted` and of `case-conversions` |
| `to-uppercase-for-language`, `to-lowercase-for-language`, `to-titlecase-for-language`, the three mappings for a language, `tailored-code-points` | `tailored-case-conversions` | `casing-contexts`, and the books that it loads | the same |
| `simple-case-folding`, `full-case-folding`, `to-casefold`, `to-simple-casefold` | `case-folding` | `case-conversions`, and the books that it loads | `case-folding`, and the tables of `case-conversions` |
| `turkic-full-case-folding`, `turkic-simple-case-folding`, `to-turkic-casefold`, `to-turkic-simple-casefold` | `turkic-case-folding` | `case-folding`, `normalization`, and the books that those load | the tables of those books |
| `icu-to-uppercase`, `icu-to-lowercase`, `icu-titlecase-segment`, `to-uppercase-greek`, `to-uppercase-armenian`, `icu-case-closure-code-points`, `icu-case-closure-string`, `icu-string-case-closure` | `icu-case-conversions` | `tailored-case-conversions`, `case-folding`, `simple-loose-matches`, `decompositions`, `normalization`, `scripts`, `general-category`, and the books that those load | the tables of those books |
| `simple-lowercase-of-uppercase`, `to-simple-lowercase-of-uppercase`, `simple-lowercase-of-uppercase-exceptions` | `case-folding-by-case-mappings` | `case-folding`, and the books that it loads | the same |
| `changes-when-lowercased-p`, `changes-when-uppercased-p`, `changes-when-titlecased-p`, `changes-when-casemapped-p`, `changes-when-casefolded-p`, and their ranges | `case-detection` | `case-folding`, `normalization`, and the books that those load | the tables of `case-folding` and of `normalization` |
| `lowercase-string-p`, `uppercase-string-p`, `titlecase-string-p`, `casefolded-string-p`, `cased-string-p`, `changes-when-lowercased-free-p` and the other three | `string-case-detection` | `case-detection`, and the books that it loads | the same |
| `nfkc-casefold`, `nfkc-simple-casefold`, `changes-when-nfkc-casefolded-p`, `nfkc-casefold-each`, `to-nfkc-casefold`, `nfkc-casefold-round`, `nfkc-simple-casefold-round` | `nfkc-case-folding` | `case-folding`, `normalization`, `default-ignorable`, and the books that those load | `nfkc-casefold`, and the tables of those books |
| `caseless-match-p`, `canonical-caseless-match-p`, `compatibility-caseless-match-p`, `identifier-caseless-match-p` | `caseless-matching` | `nfkc-case-folding`, `xid`, and the books that those load | the tables of those books |
| The theorems that the case foldings, toNFKC_Casefold and the caseless matches of strings of assigned code points are the same in every later version | `case-folding-across-versions` | `caseless-matching`, `normalization-across-versions`, and the books that those load | the tables of those books |
| `code-point-east-asian-width`, `east-asian-width-ranges`; the type `east-asian-width` | `east-asian-width` | `east-asian-width-tables`, `general-category`, `emoji`, and the books that those load | `east-asian-width`, and the tables of those books |
| `line-break-ambiguous-p` | `line-break-ambiguous` | `code-points`, `versions`, `ranges`, `range-trees` | `line-break` |
| `line-break-numeric-p`, `line-break-quotation-p` | `line-break-numeric-quotation` | `code-points`, `versions`, `ranges`, `range-trees` | `line-break` |
| `code-point-display-width`, `display-width-zero-p`, `display-width-ambiguous-p` | `display-width` | `east-asian-width`, `line-break-ambiguous`, `default-ignorable`, `grapheme-extend`, `hangul-syllable-type`, `prepended-concatenation-marks`, `decompositions`, and the books that those load | the tables of those books |
| `string-display-width`, `string-width-step`, `string-width-fold`, `code-point-width-info`, `code-point-width-in-string`, `code-point-widths-sum`, `display-width-special-p`, `solidus-transparent-p` | `string-display-width` | `display-width`, `joining-group-alef-lam`, `joining-type`, `combining-classes`, `emoji`, `variation-sequences`, `blocks`, and the books that those load | the tables of those books |
| `joining-group-alef-p`, `joining-group-lam-p` | `joining-group-alef-lam` | `code-points`, `versions`, `ranges`, `range-trees` | `joining-group` |
| `code-point-joining-type`, `joining-type-ranges`; the type `joining-type` | `joining-type` | `code-points`, `versions`, `ranges`, `range-trees`, `runs`, `joining-type-tables` | `joining-type` |
| `code-point-joining-group`, `joining-group-ranges`; the type `joining-group` | `joining-group` | `joining-group-tables`, `joining-group-alef-lam`, `joining-type`, and the books that those load | `joining-group`, `joining-type` |
| `code-point-line-break`, `line-break-ranges`; the type `line-break` | `line-break` | `line-break-tables`, `line-break-ambiguous`, `line-break-numeric-quotation`, and the books that those load | `line-break` |
| `line-break-opportunities`, `mandatory-line-breaks`, `line-break-opportunity-p`, `mandatory-line-break-p`, `line-break-decisions`, `line-break-decision-at`, `line-break-resolved-class`; the types `line-break-rule`, `line-break-action` and `line-break-decision` | `line-breaking` | `line-break`, `east-asian-width`, and the books that those load | the tables of those books |
| the theorem `line-breaks-and-grapheme-clusters-examples` | `line-breaking-grapheme-clusters` | `line-breaking`, `grapheme-clusters`, and the books that those load | the tables of those books |
| `code-point-vertical-orientation`, `vertical-orientation-of-cluster`, `vertical-orientation-ranges`; the type `vertical-orientation` | `vertical-orientation` | `vertical-orientation-tables`, `general-category`, and the books that those load | `vertical-orientation`, `derived-general-category` |
| `grapheme-link-p` | `grapheme-link` | `code-points`, `versions`, `ranges`, `combining-classes` | `derived-core-properties`, `derived-combining-class` |
| `case-sensitive-p`, `case-sensitive-witness`, `case-mapping-changes` | `case-sensitive` | `case-mappings`, `case-folding`, `lowercase`, and the books that those load | the tables of those books |
| `segment-starter-p`, `decomposition-trailer-p`, `decomposition-trailer-witness` | `segment-starter` | `combining-classes`, `composing-pairs`, and the books that those load | the tables of those books |
| `nfd-inert-p`, `nfc-inert-p`, `nfkd-inert-p`, `nfkc-inert-p`, and the theorems about normalization around a code point that is inert under a form | `normalization-form-inert` | `normalization-inert`, `quick-check`, `quick-check-theorems`, `quick-check-algorithm-theorems`, `range-operations`, and the books that those load | the tables of `normalization`, and `prop-list` |
| `nfd-stable-p`, `nfc-stable-p`, `nfkd-stable-p`, `nfkc-stable-p`, and the theorems that they hold of the code points that are inert under the forms | `normalization-stable` | `normalization-form-inert`, and the books that it loads | the tables of those books |
| `joining-controls-allowed-p`, `zwnj-rule-a1-p`, `zwnj-rule-a2-p`, `zwj-rule-b-p`, `contextj-p` | `joining-control-contexts` | `joining-type`, `general-category`, `combining-classes`, `indic-syllabic-category`, `scripts`, `normalization`, `identifier-status`, and the books that those load | the tables of those books |
| `pattern-syntax-p` | `pattern-syntax` | `code-points`, `versions`, `ranges` | `prop-list` |
| `default-ignorable-p`, `remove-default-ignorable` | `default-ignorable` | `code-points`, `versions`, `ranges` | `derived-core-properties` |
| `variation-selector-p`, `join-control-p`, `noncharacter-p`, `deprecated-p`, `prepended-concatenation-mark-p` | `variation-selectors`, `join-controls`, `noncharacters`, `deprecated`, `prepended-concatenation-marks` (one book each) | `code-points`, `versions`, `ranges` | `prop-list` |
| `bidi-control-p`, `bidi-explicit-formatting-p`, `bidi-explicit-formatting-class` | `bidi-controls` | `code-points`, `versions`, `ranges`, `maps` | `prop-list`, `derived-bidi-class` |
| `code-point-bidi-bracket`, `code-point-bidi-paired-bracket-type`, `code-point-bidi-paired-bracket`, `bidi-paired-bracket-type-ranges`; the types `bidi-bracket` and `bidi-paired-bracket-type` | `bidi-brackets` | `versions`, `maps`, `map-value-ranges`, and the books that those load | `bidi-brackets` |
| `bidi-mirrored-p`, `bidi-mirrored-ranges`, `code-point-bidi-mirroring-glyph`, `bidi-mirror-code-point`, `bidi-mirror-code-points` | `bidi-mirroring` | `bidi-brackets`, `bidi-class`, `general-category`, `range-trees`, and the books that those load | `bidi-brackets`, `bidi-mirroring`, and the tables of `bidi-class` and of `general-category` |
| `bidi-levels`, `bidi-display-order`, `bidi-display`, `bidi-arrange`, `bidi-paragraph-levels`, `bidi-paragraph-embedding-level`; the types `bidi-char`, `paragraph-direction` and `bidi-shown-char`; `bidi-confined-p`, `bidi-guarded-segments-p`, `bidi-self-contained-segments-p`; the theorems about the algorithm | `bidirectional-algorithm` | `bidi-display` and the six other books of the rules, `bidi-rearrangement`, `right-to-left-free`, `bidi-left-to-right`, `bidi-confinement`, `bidi-guarded-theorem`, `bidi-self-contained`, `bidi-class`, `bidi-brackets`, `bidi-mirroring`, `decompositions`, `general-category`, `kestrel/lists-light/perm`, `std/lists/flatten`, and the books that those load | `derived-bidi-class`, `bidi-brackets`, `bidi-mirroring`, `unicode-data`, `derived-general-category` |
| `nfd`, `nfc`, `nfkd`, `nfkc`; `nfd-memberp` and the other three; `canonical-equivalent-p`, `compatibility-equivalent-p` | `normalization` | `code-points`, `versions`, `ranges`, `range-trees`, `maps`, `hangul`, `combining-classes`, `decompositions`, `compositions` | `unicode-data`, `derived-combining-class`, `derived-normalization-props` |
| `composes-with-following-p`, `composes-with-previous-p`; the type `code-point-set` | `composing-pairs` | `compositions`, and the books that it loads | `unicode-data`, `derived-normalization-props` |
| `composition-exclusion-p`, `composition-exclusion-ranges`, `singleton-decomposition-p`, `non-starter-decomposition-p` | `composition-exclusions` | `compositions`, `combining-classes`, and the books that those load | `composition-exclusions`, `unicode-data`, `derived-normalization-props`, `derived-combining-class` |
| `normalization-inert-p`, and the theorems about normalization around an inert code point | `normalization-inert` | `composing-pairs`, `normalization`, `pattern-white-space`, and the books that those load | the tables of `normalization`, and `prop-list` |
| The theorems about the code points that occur in a normalization form | `normalization-members` | `normalization-inert`, and the books that it loads | the same |
| The theorems that every part of a list in a normalization form is in that form | `normalization-substrings` | `normalization`, and the books that it loads | the tables of `normalization` |
| `stream-safe-p`, `stream-safe-process` | `stream-safe` | `normalization`, and the books that it loads | the tables of `normalization` |
| The theorems that the normalization forms of assigned code points are the same in every later version, and the same for Stream-Safe text and for the quick check properties | `normalization-across-versions` | `normalization`, `stream-safe`, `quick-check`, `general-category`, and the books that those load | the tables of `normalization`, and `derived-general-category` |
| The theorems that normalizing an identifier gives an identifier, and the derivation of `XID_Start` and `XID_Continue` | `identifier-closure` | `xid`, `id`, `normalization`, and the books that those load | the tables of `xid`, of `id` and of `normalization` |
| `equivalent-normalized-identifiers-p`, `equivalent-case-insensitive-identifiers-p`, `filtered-normalized-identifier-p`, `filtered-case-insensitive-identifier-p`, `changes-when-casefolded-exceptions` | `identifier-comparison` | `identifier-profiles`, `identifier-closure`, `caseless-matching`, `string-case-detection`, `quick-check-algorithm-theorems`, and the books that those load | the tables of those books |
| The theorems that the case conversions and the case foldings of an identifier are identifiers | `identifier-case-closure` | `xid`, `case-conversions`, `case-folding`, and the books that those load | the tables of those books |
| `has-compatibility-property-p`, `compatibility-property-ranges`, `compatibility-property-ascii-ranges`, `simple-word-character-p`; the types `compatibility-property` and `compatibility-variant` | `compatibility-properties` | `alphabetic`, `lowercase`, `uppercase`, `white-space`, `hex-digits`, `join-controls`, `general-category`, `range-operations`, and the books that those load | the tables of those books |
| `simple-case-equivalent-p`, `simple-case-equivalents`, `simple-loose-match-p`, `ranges-simple-case-closure`, `simple-case-closed-p` | `simple-loose-matches` | `case-folding`, `compatibility-properties`, `blocks`, and the books that those load | the tables of those books |
| `newline-character-p`, `newline-sequence-length`, `newline-sequence-count`, `logical-lines` | `line-boundaries` | `code-points` | none |
| `property-name-ranges`, `property-value-ranges`, `general-category-value-ranges`, `script-value-ranges`, `binary-property-ranges`, `age-value-ranges`, `block-value-ranges`, the functions such as `line-break-value-ranges` of twenty enumerated properties, `canonical-combining-class-value-ranges`, `jamo-short-name-value-ranges`, `numeric-value-value-ranges`, `name-value-ranges`, `name-alias-value-ranges`, `identifier-status-value-ranges` and `identifier-type-value-ranges` | `property-classes` | `property-aliases`, `scripts`, `age`, `blocks`, the books of the twenty enumerated properties (from `bidi-brackets` to `word-break`), `combining-classes`, `jamo-short-names`, `code-point-labels`, `identifier-status`, `range-operations`, the 34 books of the binary properties (from `alphabetic` to `variation-selectors`), and the books that those load | the tables of those books |
| `property-string-ranges`, and the functions such as `simple-lowercase-mapping-ranges` of twelve properties | `property-string-classes` | `property-classes`, `case-mappings`, `case-folding`, and the books that those load | the tables of those books |
| `character-class-ranges`, `character-class-contains-p`, `character-class-valid-p`, `character-class-of-code-point`; the type `character-class` | `character-classes` | `property-string-classes`, `simple-loose-matches`, and the books that those load | the tables of those books |
| `regular-expression-match-p`, `regular-expression-match-ends`, `regular-expression-search`, `regular-expression-search-p`, `regular-expression-literal`, `regular-expression-star`, `regular-expression-optional`, `regular-expression-lazy-star`, `regular-expression-lazy-optional`, `regular-expression-repeat-exactly`, `regular-expression-repeat-at-least`, `regular-expression-repeat-at-most`, `regular-expression-repeat-between`, `regular-expression-class-boundary`, `regular-expression-not-class-boundary`, `regular-expression-class-start`, `regular-expression-class-end`, `regular-expression-start-of-line`, `regular-expression-end-of-line`, `regular-expression-nullable-p`, `regular-expression-repetitions-nonempty-p`, `regular-expression-repeated-parts-nonempty-p`; the type `regular-expression` | `regular-expressions` | `character-classes`, `line-boundaries`, and the books that those load | the tables of those books |
| `regular-expression-case-insensitive`, `regular-expression-case-closed-p`, `character-class-case-insensitive`, `character-class-case-closed-p` | `case-insensitive-matching` | `regular-expressions`, and the books that it loads | the tables of those books |
| `string-class-contains-p`, `string-class-valid-p`, `string-class-outcome`, `string-class-resolve`, `string-class-set`, `string-class-expression`, `string-property-set`, `string-set-contains-p`; the types `string-class`, `string-set` and `enhanced-string-set` | `string-classes` | `regular-expressions`, `emoji-sequences`, and the books that those load | the tables of those books |
| `regular-expression-start-of-lf-line`, `regular-expression-end-of-lf-line`, `regular-expression-start-of-crlf-line`, `regular-expression-end-of-crlf-line` | `regular-expression-line-variants` | `regular-expressions`, and the books that it loads | the tables of those books |
| `regular-expression-capture-matches`, `regular-expression-search-captures`, `group-capture-with-index`; the types `group-capture` and `capture-match` | `regular-expression-captures` | `regular-expressions`, and the books that it loads | the tables of those books |
| `regular-expression-ordered-match-ends`, `regular-expression-ordered-search`, `regular-expression-ending-match-ends`, `regular-expression-rejecting-match-ends`; the type `match-order` | `regular-expression-match-orders` | `regular-expressions`, and the books that it loads | the tables of those books |
| `regular-expression-ordered-capture-matches`, `regular-expression-ordered-search-captures`, `regular-expression-ending-capture-matches`, `regular-expression-rejecting-capture-matches`, `regular-expression-group-indices`, `group-captures-without` | `regular-expression-ordered-captures` | `regular-expression-captures`, `regular-expression-match-orders`, and the books that those load | the tables of those books |
| `regular-expression-all-matches`, `regular-expression-matches-from`, `regular-expression-next-match`, `match-stretches-in-order-p`, `match-stretches-without-adjacent-empty`, `first-position-other-than`; the types `match-iteration` and `match-stretch` | `regular-expression-match-iterations` | `regular-expression-match-orders`, and the books that it loads | the tables of those books |
| `bidi-char-mark-base-p`, `bidi-char-insertable-p`, `insert-after-nth`, `dup-nth`, and the theorems about the levels after a mark is inserted | `bidi-insertion-theorem` | `bidi-insertion`, `bidi-display`, and the books that those load | the tables of those books |
| The theorems about the bidirectional algorithm on canonically equivalent texts | `bidi-canonical-equivalence` | `bidi-display`, `bidi-insertion`, `normalization`, and the books that those load | the tables of those books |
| `bidi-canonical-conditions-p`, and the theorems that the bidirectional algorithm displays canonically equivalent texts in canonically equivalent ways | `bidi-canonical-theorem` | `bidi-canonical-equivalence`, and the books that it loads | the tables of those books |
| `nfc-quick-check` and the other three, `nfc-quick-check-ranges` and the other three; the type `quick-check-value` | `quick-check` | `code-points`, `versions`, `ranges`, `range-trees`, `range-operations` | `derived-normalization-props` |
| The theorems that the quick check is exact for NFD and NFKD, and `nfc-changes-p`, `nfkc-changes-p` | `quick-check-theorems` | `quick-check`, `normalization`, and the books that those load | the tables of `normalization` |
| `nfc-quick-check-of-list` and the other three, which are the quick check of a list of code points | `quick-check-algorithm` | `quick-check`, `combining-classes`, and the books that those load | `derived-normalization-props`, `derived-combining-class` |
| The theorems that the answers Yes and No of the quick check of a list are right | `quick-check-algorithm-theorems` | `quick-check-algorithm`, `normalization`, `composing-pairs`, and the books that those load | the tables of `normalization` |
| Theorems that what the UTF-8 decoder of `[books]/unicode` returns are scalar values | `utf-8` | `code-points` | none (it loads that decoder) |
| `utf-8-decode`, `utf-8-well-formed-p`, `utf-8-encoded-p`, the definitions of Section 3.9.6 for UTF-8, `utf-8-code-point-boundary-p` and `utf-8-code-point-offsets` | `utf-8-substitution` | `utf-8` | none |
| `utf-16-encode-scalar-value`, `utf-16-encode`, `utf-16-decode`, `utf-16-well-formed-p`, `utf-16-encoded-p`, and the definitions of Section 3.9.6 for UTF-16 | `utf-16` | `code-points` | none |
| The same for UTF-32 | `utf-32` | `code-points` | none |
| `utf-16-serialize`, `utf-16-deserialize`, `utf-16-scheme-deserialize`, the same for UTF-32; the type `byte-order` | `encoding-schemes` | `utf-16`, `utf-32` | none |
| `utf-8-to-utf-16`, `utf-8-to-utf-16-strict` and the ten other conversions between UTF-8, UTF-16 and UTF-32 | `encoding-form-conversions` | `utf-8-substitution`, `utf-16`, `utf-32`, and the books that those load | none (`utf-8` loads the decoder of `[books]/unicode`) |
| The theorems about the binary order of the encodings | `binary-order` | `utf-8`, `utf-16`, `utf-32` | none (`utf-8` loads the decoder of `[books]/unicode`) |
| `cesu-8-encode`, `cesu-8-decode`, `cesu-8-well-formed-p` | `cesu-8` | `utf-8-substitution`, `utf-16`, and the books that those load | none |
| Theorems that relate properties to each other | `property-relations` | the books of all the properties that it relates, which are most of the library except normalization | the tables of those books |

A front end for a language whose identifiers follow UAX #31 typically needs
`xid`; `identifier-profiles` if its identifiers have other characters than
the default ones, or characters that stand only in the middle;
`identifier-comparison` if it compares identifiers under a normalization
form or under case folding, or allows only those that are in such a form;
`normalization` if it normalizes or compares identifiers, and then
`identifier-closure` to know that what it normalizes is still an identifier,
and `normalization-inert` to know that normalization does not reach across
its delimiters;
`quick-check-algorithm` if it uses the quick check to tell that text is
already normalized, and then `quick-check-algorithm-theorems` to know that
the answers Yes and No are right;
`pattern-white-space` and `bidi-controls` if its white space or the
characters it rejects are defined by those properties; `utf-8` if it
decodes its input with `[books]/unicode`, and `utf-8-substitution` if it
decodes input that can be ill-formed, with U+FFFD; `utf-16` or `utf-32`
if its text or its literals are made of UTF-16 or UTF-32 code units;
`encoding-schemes` if it reads them from bytes; and
`encoding-form-conversions` if it converts text from one encoding form to
another.  A front end for a language that
has escape sequences that denote a character by its name needs `names`,
or `name-aliases` if an alias can be written for the name.
A model of the regular expressions of a language typically needs
`compatibility-properties` for its classes of characters,
`simple-loose-matches` if it matches without regard to case, and
`line-boundaries` for the lines of a text; `regular-expressions` has an
abstract syntax and the matching to relate it to.
A front end for a language that
defines its identifiers or its white space by general categories needs
`general-category`.  The predicates on values, such as
`general-category-letter-p`, apply to the result of
`code-point-general-category`; a set of code points given by a list of
categories can also be had as lists of ranges, with
`general-category-ranges`, and the theorem
`code-point-in-general-category-ranges` says that the two agree.

- **`top`** is all of the above, and the documentation.  Neither `top` nor
  any book in the table loads the tests or the test vectors: only the books
  in `tests/` do.
- **Cost.**  All of them need `centaur/fty/top`, which is most of what it
  costs to include the small ones.  `names` and `normalization` cost the
  most.  `names` has the largest tables: about 35,000 names for each
  version, and as many keys for the way back from a name to its code
  point.  `normalization` loads the compatibility decompositions even if
  only NFC is used.
- **Effect on the including book.**  The settings that these books certify
  under (`controlled-configuration`) are local to them.  What they leave
  enabled are the definitions and the theorems about the functions of this
  library.
- **Packages.**  A book in another package can call these functions with
  the package prefix, e.g. `unicode::xid-start-p`, once it has included the
  book; nothing else is needed.  To import symbols of this library into
  another package, put
  `(include-book "kestrel/unicode/portcullis" :dir :system)` before the
  `defpkg` in that package's `package.lsp`.  To work on the books of this
  directory, start ACL2 in it: the file `acl2-customization.lsp` defines
  the package and makes it the current one.
- **Versions.**  A front end should pick its version of Unicode in one
  place: a function from its own configuration (the edition of the
  language, the release of the compiler being modeled) to a `version`,
  whose result it passes down.
- **Types.**  The functions take code points (`code-point-p`) and lists of
  them (`code-point-listp`), and the normalization functions return a
  `scalar-value-listp` when given one.  A front end with its own type of
  scalar values needs a theorem that its values are scalar values of this
  library, and the converse to get results back; `scalar-value-p-alt-def`
  (a scalar value is a natural number below `#xD800`, or from `#xE000` to
  `#x10FFFF`) makes both easy to prove.
- **Small sets.**  `Pattern_White_Space`, the bidirectional controls, the
  join controls, the variation selectors and the noncharacters are a few
  code points or a few ranges, the same in all the supported versions.  A
  front end that lists them in its own grammar or lexer can keep its list
  and prove it equal to the property, for any version, from
  `pattern-white-space-p-alt-def`, `bidi-control-p-alt-def`,
  `bidi-explicit-formatting-p-alt-def`, `join-control-p-alt-def`,
  `variation-selector-p-alt-def` and `noncharacter-p-alt-def`.
- **Speed of the lookups.**  `code-point-general-category` and the other
  functions of the properties with long tables are defined by going
  through the table, and they look up a search tree of the table in
  execution (see `range-trees`), so a call takes time logarithmic in the
  length of the table.  `general-category-ranges` and the other functions
  that return the ranges of a value go through the whole list of runs at
  each call.

## Versions

Every function whose result depends on the Unicode Character Database takes
the version as an argument, of type `version`.  The supported versions are
`(version-v16.0.0)`, `(version-v17.0.0)` and `(version-v18.0.0)`.  There is
no default version,
and nothing means "latest": adding a version never changes the result of an
existing call.  Which version a use needs is for that use to say, and it
need not be tied to a release of the language being modeled.

`(version<= ver1 ver2)` says that `ver1` is `ver2` or was released before
it.  A model that moves from a version to a later one can use the theorems
about two versions, listed under "Using it": what is assigned stays
assigned, an identifier stays an identifier, and the normalization forms of
text whose characters are all assigned stay the same.  What can change is
the `General_Category` of an existing character;
`general-category-changes-of-assigned` lists those changes for any two
versions.  The documentation topic `versions` has the whole list.

## The data

The books in `data/v<version>/` are written by
`tools/generate-ucd-books.py` from these files of the Unicode Character
Database (UCD) of that version, at
`https://www.unicode.org/Public/<version>/ucd/`, from three data files
of UTS #39, from three data files of UTS #51, from two data files of
UTS #46, and from two data files of UTS #10:

| UCD file | Generated book | Tables |
|----------|----------------|--------|
| `DerivedCoreProperties.txt` | `derived-core-properties` | `XID_Start`, `XID_Continue`, `Default_Ignorable_Code_Point`, `ID_Start`, `ID_Continue`, `Grapheme_Extend`, `Alphabetic`, `Lowercase`, `Uppercase`, `Cased`, `Case_Ignorable`, `Changes_When_Lowercased`, `Changes_When_Uppercased`, `Changes_When_Titlecased`, `Changes_When_Casemapped`, `Changes_When_Casefolded`, `Math`, `Grapheme_Base`, `Grapheme_Link`; the ranges of the three values of `Indic_Conjunct_Break` other than `None`.  That is every property of the file |
| `PropList.txt` | `prop-list` | `Pattern_White_Space`, `Bidi_Control`, `Join_Control`, `Variation_Selector`, `Noncharacter_Code_Point`, `Deprecated`, `Prepended_Concatenation_Mark`, `Pattern_Syntax`, `Other_ID_Start`, `Other_ID_Continue`, `ID_Compat_Math_Start`, `ID_Compat_Math_Continue`, `Regional_Indicator`, `White_Space`, `Other_Grapheme_Extend`, `Other_Alphabetic`, `Other_Lowercase`, `Other_Uppercase`, `Soft_Dotted`, `Ideographic`, `ASCII_Hex_Digit`, `Hex_Digit`, `Dash`, `Hyphen`, `Quotation_Mark`, `Terminal_Punctuation`, `Sentence_Terminal`, `Diacritic`, `Extender`, `Other_Math`, `Other_Default_Ignorable_Code_Point`, `Unified_Ideograph`, `Radical`, `IDS_Unary_Operator`, `IDS_Binary_Operator`, `IDS_Trinary_Operator`, `Logical_Order_Exception`, `Modifier_Combining_Mark`.  That is every property of the file |
| `extracted/DerivedGeneralCategory.txt` | `derived-general-category` | `General_Category` |
| `extracted/DerivedCombiningClass.txt` | `derived-combining-class` | `Canonical_Combining_Class` |
| `UnicodeData.txt` | `unicode-data` | `Decomposition_Mapping` (canonical and compatibility); the values of the decimal digits |
| `UnicodeData.txt` and `SpecialCasing.txt` | `case-mappings` | `Simple_Uppercase_Mapping`, `Simple_Lowercase_Mapping` and `Simple_Titlecase_Mapping`, each as the map of the code points whose field is not empty; the lines of `SpecialCasing.txt` without conditions, and those whose condition is `Final_Sigma`, each as a map from code points to the three mappings of the line; the lines with a language, as a list, each with its code point, its language, its other conditions and its three mappings, in the order of the file |
| `CaseFolding.txt` | `case-folding` | `Simple_Case_Folding`, as the map of the code points of the lines with the status `C` or `S`; the full case foldings of the lines with the status `F`, as a map from code points to their two or three code points; the lines with the status `T`, for Turkic languages, as a map from code points to the one code point of each |
| `DerivedNormalizationProps.txt` | `derived-normalization-props` | `Full_Composition_Exclusion`, `NF*_Quick_Check` |
| `CompositionExclusions.txt` | `composition-exclusions` | `Composition_Exclusion` |
| `DerivedNormalizationProps.txt` | `nfkc-casefold` | `NFKC_Casefold` and `NFKC_Simple_Casefold`, each as a map from the code points that the file lists to their mappings, which may be empty; `Changes_When_NFKC_Casefolded` |
| `extracted/DerivedBidiClass.txt` | `derived-bidi-class` | `Bidi_Class`: a map for the nine explicit formatting classes, and the runs of the whole property |
| `Scripts.txt` | `scripts` | `Script` |
| `ScriptExtensions.txt` | `script-extensions` | `Script_Extensions` |
| `Blocks.txt` | `blocks` | `Block` |
| `emoji/emoji-data.txt` | `emoji-data` | `Emoji`, `Emoji_Presentation`, `Emoji_Modifier`, `Emoji_Modifier_Base`, `Emoji_Component`, `Extended_Pictographic` |
| `IdentifierStatus.txt` of UTS #39 | `identifier-status` | `Identifier_Status` |
| `IdentifierType.txt` of UTS #39 | `identifier-type` | `Identifier_Type` |
| `confusables.txt` of UTS #39 | `confusables` | the prototypes of confusable characters |
| `BidiBrackets.txt` | `bidi-brackets` | `Bidi_Paired_Bracket_Type` with `Bidi_Paired_Bracket` |
| `BidiMirroring.txt` and `UnicodeData.txt` | `bidi-mirroring` | `Bidi_Mirroring_Glyph`; `Bidi_Mirrored`, from field 9 of `UnicodeData.txt`, as a list of ranges |
| `extracted/DerivedName.txt` | `derived-name` | `Name`: the names that are listed one by one, and a pattern for each range of the names that end in the code point.  The book of 16.0.0 has every listed name; the book of a later version has the names that the version adds |
| `Jamo.txt` | `jamo` | `Jamo_Short_Name` |
| `NameAliases.txt` | `name-aliases` | `Name_Alias`: for each code point that has aliases, the list of them, each with its type, in the order of the file |
| `StandardizedVariants.txt` and `emoji/emoji-variation-sequences.txt` | `variation-sequences` | The standardized and the emoji variation sequences, without the descriptions of the appearance that they ask for |
| `emoji-sequences.txt` and `emoji-zwj-sequences.txt` of UTS #51 | `emoji-sequences` | The RGI emoji sets: the basic emoji, as a list of ranges of single code points and a list of sequences, the keycap sequences, and the RGI modifier, flag, tag and ZWJ sequences, each set in the order of its file |
| `emoji-test.txt` of UTS #51 | `emoji-test.tar.xz`, in `data/tests/`, an archive and not a book | The file, unchanged, for every version, compressed with xz (see below) |
| `extracted/DerivedName.txt` | `hangul-syllable-names`, in `data/names/` | The names of the Hangul syllables, once for all versions, for a test |
| `BidiTest.txt` | `bidi-test.tar.xz`, in `data/tests/`, an archive and not a book | The file, unchanged, for every version, compressed with xz (see below) |
| `BidiCharacterTest.txt` | `bidi-character-test.tar.xz`, in `data/tests/`, an archive and not a book | The file, unchanged, for every version, compressed with xz (see below) |
| `NormalizationTest.txt` | `normalization-test.tar.xz`, in `data/tests/`, an archive and not a book | The file, unchanged, for every version, compressed with xz (see below) |
| `auxiliary/GraphemeBreakProperty.txt` | `grapheme-break-property` | `Grapheme_Cluster_Break` |
| `auxiliary/WordBreakProperty.txt` | `word-break-property` | `Word_Break` |
| `auxiliary/SentenceBreakProperty.txt` | `sentence-break-property` | `Sentence_Break` |
| `auxiliary/GraphemeBreakTest.txt` | `grapheme-break-test` | The test of the grapheme clusters: for each line, the code points and the rules of its positions |
| `auxiliary/WordBreakTest.txt` | `word-break-test` | The test of the word boundaries: for each line, the code points and the rules of its positions |
| `auxiliary/SentenceBreakTest.txt` | `sentence-break-test` | The test of the sentence boundaries: for each line, the code points and the rules of its positions |
| `auxiliary/LineBreakTest.txt` | `line-break-test` | The test of the line breaking algorithm: the samples whose pairs its first lines test, and for each line, the rules of its positions and the positions where it breaks, with the code points of the lines after those |
| `HangulSyllableType.txt` | `hangul-syllable-type` | `Hangul_Syllable_Type` |
| `IndicSyllabicCategory.txt` | `indic-syllabic-category` | `Indic_Syllabic_Category` |
| `IndicPositionalCategory.txt` | `indic-positional-category` | `Indic_Positional_Category` |
| `DerivedAge.txt` | `derived-age` | `Age`, with `NA` for the code points that the file does not list |
| `EastAsianWidth.txt` | `east-asian-width` | `East_Asian_Width` |
| `LineBreak.txt` | `line-break` | `Line_Break`, as runs; and, as lists of ranges that are checked against the runs, the code points whose `Line_Break` is `AI`, those where it is `NU` and those where it is `QU` |
| `extracted/DerivedJoiningType.txt` | `joining-type` | `Joining_Type` |
| `ArabicShaping.txt` | `joining-group` | `Joining_Group`, as runs, with the names of the groups as in `PropertyValueAliases.txt`; and, as lists of ranges that are checked against the runs, the code points whose `Joining_Group` is `Alef` and those where it is `Lam` |
| `VerticalOrientation.txt` | `vertical-orientation` | `Vertical_Orientation`, as runs |
| `extracted/DerivedNumericType.txt` and `extracted/DerivedNumericValues.txt` | `numeric` | `Numeric_Type`, as runs; `Numeric_Value`, as a map from the code points that have one to rational numbers |
| `extracted/DerivedDecompositionType.txt` | `decomposition-type` | `Decomposition_Type`, as runs |
| `NamedSequences.txt` | `named-sequences` | The named sequences: each with its name and its code points, in the order of the file |
| `PropertyAliases.txt` and `PropertyValueAliases.txt` | `property-aliases` | The lines of the two files, each as a list of strings, in the order of the files |
| `IdnaMappingTable.txt` of UTS #46 | `idna-mapping-table` | The Status of every code point, as runs; the fourth field, the IDNA2008 Status, which is not normative, is left out, and the Mapping is checked and not written (see below) |
| `IdnaTestV2.txt` of UTS #46 | `idna-test` | The conformance test of UTS #46: for each line, its seven fields, with its blank fields |
| `allkeys.txt` of UTS #10 | `allkeys` | The Default Unicode Collation Element Table: its lines `@implicitweights`, and its mappings, as rows, in the order of the file for 16.0.0, and for a later version as the shifts of the weights of the version before and the mappings that the shifts do not give (see below) |
| `CollationTest.zip` of UTS #10 | `collation-test.tar.xz`, in `data/tests/`, an archive and not a book | Its two SHORT files, unchanged, for every version, compressed with xz (see below) |

One more file is read only to cross-check those:
`extracted/DerivedBinaryProperties.txt`, which lists the code points of
`Bidi_Mirrored`.  `PropertyValueAliases.txt` is also read for the names
of the values in other books.  The generator stops if a line of
`PropertyValueAliases.txt` starts with a name that is not the first
field of a line of `PropertyAliases.txt`.  The generator also checks
the books `numeric` and
`decomposition-type` against `UnicodeData.txt`: fields 6 to 8 of each
line against the numeric type and value of the code point (field 8 can
be a fraction that is not in lowest terms, such as `2/12`), and the tag
of field 5 against its decomposition type.

The generator stops if `PropList.txt` or `DerivedCoreProperties.txt`
has a property that it neither writes nor leaves out on purpose
(`check_properties`); so a property that a version adds to one of the
two files is seen when the tables of that version are generated.

The three files of UTS #39 are not in the `ucd/` directory, and they
moved: they are at `https://www.unicode.org/Public/security/16.0.0/` for
16.0.0, and at `https://www.unicode.org/Public/<version>/security/` from
17.0.0 on.  The generator knows both places (`canonical_url`), and expects
the three files in the subdirectory `security/` of the directory it is
given.

The three files of UTS #51, `emoji-sequences.txt`,
`emoji-zwj-sequences.txt` and `emoji-test.txt`, are not in the `ucd/`
directory either, and they moved too: they are at
`https://www.unicode.org/Public/emoji/16.0/` for 16.0.0, and at
`https://www.unicode.org/Public/<version>/emoji/` from 17.0.0 on.  The
generator expects them in the subdirectory `uts51/` of the directory it is
given, because `emoji/` there is the directory of the UCD that has
`emoji-data.txt` and `emoji-variation-sequences.txt`.  It writes
`emoji-test.txt` in an archive, as below.  For the other two, the
generator checks the number of sequences of each section of a file
against the line `# Total elements:` that ends the section, and that no
sequence is listed twice; for `emoji-variation-sequences.txt`, that each
`text style` line ends with U+FE0E and each `emoji style` line with
U+FE0F.

The two files of UTS #46 are not in the `ucd/` directory either, and
they moved too: they are at `https://www.unicode.org/Public/idna/16.0.0/`
for 16.0.0, and at `https://www.unicode.org/Public/<version>/idna/` from
17.0.0 on.  The generator expects them in the subdirectory `idna/` of
the directory it is given.  For `IdnaMappingTable.txt`, it checks that
every code point is listed once, that each line has one of the five
values of the Status, that a line whose Status is `mapped` has a Mapping
that is not empty and one whose Status is `deviation` a Mapping that may
be empty, and that the only other field is the IDNA2008 Status, `NV8` or
`XV8`, of a line whose Status is `valid`.  The Mapping is not written:
UTS #46, Section 6, Step 1, defines a base mapping of the code points,
which is `NFKC_Casefold` but for the separators of labels, the code
points with `Bidi_Control` and U+1E9E LATIN CAPITAL LETTER SHARP S, and
the generator checks that the Mapping of each code point whose Status is
`mapped` or `deviation` is its base mapping, which the book
`idna-mapping-table` computes.  The check holds for the three supported
versions, where 3 of the about 6,400 Mappings are not `NFKC_Casefold`.

The two files of UTS #10 are not in the `ucd/` directory either: they
are at `https://www.unicode.org/Public/UCA/16.0.0/` for 16.0.0, and at
`https://www.unicode.org/Public/<version>/uca/` from 17.0.0 on.  The
generator expects them in the subdirectory `uca/` of the directory it is
given.  For `allkeys.txt`, it checks that the line `@version` is the
version, that each other line is either a line `@implicitweights`, with
a range of code points and a weight, or a mapping, with its code points
and its collation elements of three weights of four hex digits, and that
no two mappings have the same code points.  `CollationTest.zip` has four
files: two whose lines give each string with its name and its sort key
in a comment, and two SHORT ones with the strings only, which take 14 MB
for the three supported versions.  The generator writes the two SHORT
files in an archive, as the next paragraph says; it checks that the
header of each names the version and that its other lines are lists of
code points.

The files of four conformance tests, and the test file of UTS #51, are
not written as books: `NormalizationTest.txt`, `BidiTest.txt`,
`BidiCharacterTest.txt`, the two SHORT files of `CollationTest.zip`, and
`emoji-test.txt`.  Each is written as it is, under `<version>/`, in an
archive of `data/tests/`: `normalization-test.tar.xz`,
`bidi-test.tar.xz`, `bidi-character-test.tar.xz`,
`collation-test.tar.xz` and `emoji-test.tar.xz`.  An archive is a tar
file compressed with xz, with the files of every version that the
generator has been run for.  The files of the three supported versions
take 69 MB, and the five archives 1.03 MB: 207 KB, 433 KB, 113 KB,
235 KB and 40 KB.  xz finds the text
that the versions share, so that an archive takes little more than the
files of one version would: 433 KB for the three files `BidiTest.txt`,
of 8.0 MB each.  A run of the generator writes the files of its version
and keeps those of the other versions, each with the time that the line
`# Date:` of its header gives.  It writes an archive again only if its
files differ, in their names, their bytes or their times, so that
regenerating with another version of liblzma, which may compress
differently, does not change it.  The files of the UCD and of UTS #51 in the
archives have the SHA-256 that `tools/ucd-sources.json` records.  The tests read
the files when they are certified (see "Validation").

For `confusables.txt` the generator checks that the number of entries is
the one in the last line of the file, that no code point is listed twice
or is its own prototype, and that no code point of a prototype is listed.

Each generated book records the URL of its source file and the SHA-256 of
the bytes that were read.  `tools/ucd-sources.json` has the same for all the
files that are read, for each version; the generator refuses to run on files
whose SHA-256 is not the one recorded there.

How the generator reads the UCD:

- **Derived properties come from the derived files**; they are not
  recomputed.  Where the same information is also computable from the
  primary files (the combining classes, decomposition types and general
  categories from `UnicodeData.txt`; `Full_Composition_Exclusion` from
  `CompositionExclusions.txt` and `UnicodeData.txt`), the generator computes
  it too, compares, and stops on any difference.
- **Defaults come from the `@missing` lines.**  A code point that a file does
  not list takes the value of the last `@missing` line that covers it.
  (`extracted/DerivedBidiClass.txt` has two dozen such lines.)  Binary
  properties have no `@missing` lines; their default is "no".  The default
  of `Script_Extensions` is written `<script>`: the set of the one script
  that `Scripts.txt` gives to the code point.  The default of
  `NFKC_Casefold` and `NFKC_Simple_Casefold` is written `<code point>`:
  the code point itself; their maps have the code points that the file
  lists, whose mappings may be empty.
- **The properties with many values are written as runs that cover every
  code point**, the defaults included: `Unknown` for the script,
  `No_Block` for the block, `Not_Character` for the identifier type,
  `Other` for `Grapheme_Cluster_Break`.
- **`GraphemeBreakTest.txt`, `WordBreakTest.txt` and
  `SentenceBreakTest.txt` are written with their rules.**  For each
  line, the book has the code points and the rule that the comment of
  the line gives for each position inside the string; the generator
  checks that the rules that break are where the line has breaks.  The
  comments number the start and the end of the string 0.2 and 0.3 up to
  17.0.0, and 1.0 and 2.0 from 18.0.0 on.  `LineBreakTest.txt` is written
  with its rules and also with its breaks, because rules LB5 and LB30a
  break or not; the generator checks that the other rules agree with the
  breaks.  Its comments number the start and the end of the string 0.3
  and 0.3 up to 17.0.0, and 2.0 and 3.0 from 18.0.0 on, and the last
  rule, LB31, 999.0 up to 17.0.0 and 31.01 from 18.0.0 on.
- **The scripts are checked against the type.**  The book `scripts` of a
  version asserts that every script of `PropertyValueAliases.txt`, with
  its code and its long name, is an entry of `*script-table*`.  The
  books `joining-group` and `line-break` assert the same of the joining
  groups and of the line breaking classes of that file, with
  `*joining-group-table*` and `*line-break-table*`.
- **`First`/`Last` pairs of lines in `UnicodeData.txt` are ranges.**
- **The names are read from `extracted/DerivedName.txt`**, which has all
  of them: the names that are listed one by one, a pattern such as
  `CJK UNIFIED IDEOGRAPH-*` for each range of the names that end in the
  code point, and the names of the Hangul syllables.  The generator checks
  the listed names against field 1 of `UnicodeData.txt`.  It checks that
  the names of the Hangul syllables are the ones that rule NR1 of the
  standard makes from `Jamo.txt`, and leaves them out of the tables of the
  versions: the library computes them by that rule.  They are written
  once, in `data/names/`, for the test that the rule in ACL2 gives them.
- **A table of a later version is written as the table of the version
  before it, or as the changes to that table.**  The tables of 16.0.0 are
  written in full.  A table of a later version that is the same as the
  table of the version before it is written as that table, with
  `defconst`.  A table of which fewer than half of the items change is
  written as the changes, with `defconsts`, and as a `defconst` that
  computes the table from them: for a list of ranges, the ranges of the
  code points that lose the property and of those that gain it, which
  `ranges-change` (book `range-operations`) applies; for a list of runs,
  its runs that are not runs of the table before, which the function
  `...-run-list-change` of the property applies; for a tree map, its
  entries that are not entries of the map before, which
  `tmap::update-from-alist` puts in, if no entry of that map is removed.
  The other tables are written in full.  A list of emoji sequences or of
  variation sequences is written as the list of the version before it,
  if the two are the same, and otherwise in full.  A book with such
  tables includes the book of the version before it; the generator reads
  the tables of that version back from the generated books, and checks
  that the changes give the table.  In 17.0.0, 35 tables are the same as
  in 16.0.0, 47 are written as changes and 5 in full (the values `Linker`
  and `Consonant` of `Indic_Conjunct_Break`, `Extended_Pictographic`,
  `Identifier_Status` and `Identifier_Type`); in 18.0.0, 30 are the same,
  56 are written as changes and 1 in full (the prototypes of confusable
  characters).  Of the eight lists of sequences, five are the same in
  17.0.0 as in 16.0.0, and six are the same in 18.0.0 as in 17.0.0.
  The certificate of a book records the changes, which `defconsts`
  evaluates when the book is certified, and not the tables, which are
  computed when the book is included.  A table that is
  computed has the value that it had when it was written in full; the
  generated assertions on its length, its number of code points and the
  cover of its runs still hold, and so does the normal form of a list of
  ranges.
- **The names of a version are written as what it adds to the version
  before it.**  The book `derived-name` of 16.0.0 has the whole table; the
  book of a later version includes the book of the version before it and
  has only the names that the version adds.  The generator reads the
  earlier names back from the generated books, and stops if the new
  version changes or removes a name, or takes a code point out of a range
  with a pattern.  So the versions are generated from the earliest up.
- **The test of line breaking is written by its samples, and a version
  as what it changes in the version before it.**  The first lines of
  `LineBreakTest.txt` test the pairs of a list of samples: for each
  sample X and each sample Y, the strings X Y, X SP Y, X U+0308 Y and
  X U+0308 SP Y.  These are 16,384 of the 16,672 lines of 16.0.0, for 64
  samples, and 19,044 of the 19,338 and 19,346 lines of 17.0.0 and
  18.0.0, for 69 samples.  The book `line-break-test` writes the samples,
  each with the name and the properties that the file gives it, the
  rules and the breaks of these lines, and the other lines in full; the
  generator checks that the strings of the first lines are those of the
  samples, and the test makes them.  The book of a later version writes
  a table that is the same as in the version before it as that table.
  Otherwise it writes the samples in full, and each of the other two
  tables as edits of the table of the version before it (edits that keep
  the next lines, that drop the next lines, and that add lines, which
  `test-data-apply-edits` applies), if the edits drop and add fewer than
  half as many lines as the table has and if, for the lines that test the
  pairs, the version before it has as many samples; else in full.  The book of
  16.0.0 takes 378 KB, and the book of 17.0.0, which has 69 samples
  instead of 64 and adds 6 other lines, takes 384 KB.  The book of
  18.0.0, which changes one sample and the rules and the breaks of 8
  lines that test pairs, and drops one other line and adds 9, takes
  14 KB.
- **The test of UTS #46 is written with its repeated fields marked, and
  a version as what it changes in the version before it.**  The lines of
  `IdnaTestV2.txt` come in groups whose results are the same: in the
  book of 16.0.0, a field of a line, other than the source, that is the
  same as that field of the line before and is not blank is written `=`,
  and the function `test-data-fill-repeats` puts it back.  So that book,
  with its 6,389 lines, takes 665 KB instead of 936 KB.  The books of
  17.0.0 and 18.0.0 write the lines as edits of the lines of the version
  before, as for the test of line breaking: they drop 15 and 30 lines and
  add 17 and 35, and take 5 KB and 9 KB.  The generator reads the
  earlier lines back from the generated books, and checks that the
  marked fields and the edits it writes give the lines of the file.
- **The DUCET of a later version is written as the shifts of its
  weights.**  From one version to the next, the DUCET gives new weights
  to most of its collation elements, so that the characters that
  the version adds fit in: 36,394 of the 39,407 mappings of 16.0.0 have
  other collation elements in 17.0.0
  (`ducet-mappings-with-other-elements-in-17.0.0`).  But at each level
  the new weights are the old ones moved by amounts that change at a few
  weights only.  The book
  of a later version writes, for each level, the list of the shifts that
  move the weights of the mappings that are in both versions
  (`collation-weight-shift`): 27 shifts of the primary weights and one
  of the secondary weights in 17.0.0, and 75 of the primary weights in
  18.0.0.  It also writes the mappings that the shifts do not give, which
  are the 342 and 718 mappings that 17.0.0 and 18.0.0 add; none changes
  in another way, and none is removed.  The function
  `collation-element-mappings-change` applies the changes when the book is
  included.  The generator reads the mappings of the version before back
  from the generated books, and checks that the changes give the
  mappings of the file.  The book of 16.0.0 writes its 39,407 mappings as
  rows, in which a collation element `[.P.0020.0002]` is written `#xP`
  (see the topic `collation-element-rows`), and takes 1.1 MB; those of
  17.0.0 and 18.0.0 take 14 KB and 28 KB.
- **The aliases of the names are read from `NameAliases.txt`**, and
  written like the other tables: in full for 16.0.0, as the 4 code points
  with aliases that 17.0.0 adds, and as the table of 17.0.0 for 18.0.0.
  A code point can have several aliases; they are kept in the order of
  the file.  The generator checks that each is
  written like a name, has one of the five types, is listed once, and is
  not a listed name.
- **Surrogates are code points** and get property values like any others.

What is computed in ACL2 rather than generated: the full decompositions
(by expanding the mappings, with a check that the result cannot be expanded
further), the table of the pairs that compose (from the canonical
mappings and `Full_Composition_Exclusion`), the tables from the keys
of loose matching to code points (from the tables of the names and of
their aliases, when `names` and `name-aliases` are certified), and the
Mapping of the IDNA Mapping Table (the base mapping of UTS #46, Section
6, Step 1, which the generator checks against the file), the mappings of
the DUCET of 17.0.0 and 18.0.0 (from those of the version before and the
shifts of the weights, in their data books), and the tables of the DUCET
(tree maps, from its mappings, in `ducet`).  The
Hangul syllables are
handled by the arithmetic of the standard, not by tables, and so are
their names.

The tables are fixtypes.  A binary property is a list of ranges of code
points (`fty::defprod range`, `fty::deflist range-list`); the generated
books build these lists with the constructor of ranges.  `General_Category`
is a list of runs (`fty::defprod general-category-run`: a first code point,
a last code point, and the value they all have, which is of the type
`fty::deftagsum general-category`); the runs are in order and cover every
code point exactly once, which each generated book checks by evaluation.
A generated book writes each run as a triple, such as `(#x0041 #x005A "Lu")`,
inside the macro `general-category-run-table`, which expands to one call of
the constructor of runs per triple, with the constructor of the value that
the two-letter abbreviation stands for; so these lists too are built with
the typed constructors, and the files are a third of the size that they
would have with the calls written out.  `Script`, `Script_Extensions`,
`Bidi_Class`, `Block` and `Identifier_Type` are lists of runs in the same
way; the macro `defruns` (book `runs`) introduces the type of the runs and
the functions on them for each, and each has its own macro to write the
runs compactly.  The values of `Script_Extensions` and of
`Identifier_Type` are lists, which stand for sets.  The other
tables are tree maps (`fty::deftmap`) from code points to values, or,
for composition, from pairs of code points (`fty::defprod code-point-pair`)
to scalar values; and the sets of the code points that are the first, or
the second, of a pair that composes are tree sets (`fty::deftset
code-point-set`).  Every table that is not built with typed constructors is
checked against the recognizer of its type, by evaluation, in the book
that defines it.  The listed names are a tree map from code points to
strings (`fty::deftmap name-map`), and the patterns are a list of
products of a range and a prefix (`fty::defprod name-pattern`).
An alias is a product of a string and a type (`fty::defprod name-alias`,
`fty::deftagsum name-alias-type`), and the table of the aliases is a
tree map from code points to lists of aliases; the generated books
build the aliases with the typed constructors.
The conformance test vectors are typed too: the tests read the lines of
`NormalizationTest.txt` into values of `normalization-test-line`, a
product with one field per column (`tests/normalization-test-types`), and
those of `BidiTest.txt` and `BidiCharacterTest.txt` into values of the
types of `tests/bidi-test-types`.  The edits of the tables of
`LineBreakTest.txt` and of `IdnaTestV2.txt` are values of
`test-data-edit` (`fty::deftagsum`, with the kinds `:keep`, `:drop` and
`:add`, in `tests/test-data-edits`), and the function
`test-data-apply-edits` applies them; the items of these tables are
lists, whose form the tests check.

### Where the bytes came from

The files of Unicode are not in the repository, except the files of four
conformance tests and the test file of UTS #51, which are in the archives
of `data/tests/`.  The data
books are generated from the files of `www.unicode.org`, at the URLs
recorded in the books, and `tools/ucd-sources.json` has the SHA-256 of
each file.  For every supported version, `Scripts.txt`,
`ScriptExtensions.txt`, `Blocks.txt`,
`emoji/emoji-data.txt` and two files of UTS #39 were downloaded on
2026-11-19, with `extracted/DerivedGeneralCategory.txt` of 18.0.0;
`confusables.txt`, `BidiBrackets.txt`, `BidiMirroring.txt`,
`BidiTest.txt` and `BidiCharacterTest.txt` on 2026-11-20;
`extracted/DerivedName.txt`, `Jamo.txt` and `NameAliases.txt` on
2026-11-26; `auxiliary/GraphemeBreakProperty.txt`,
`auxiliary/GraphemeBreakTest.txt`, `StandardizedVariants.txt`,
`emoji/emoji-variation-sequences.txt`, `emoji-sequences.txt` and
`emoji-zwj-sequences.txt` of UTS #51 on 2026-12-01; `HangulSyllableType.txt`
and `IndicSyllabicCategory.txt` on 2026-12-03;
`DerivedAge.txt` and `IndicPositionalCategory.txt` on 2026-12-22;
`auxiliary/WordBreakProperty.txt` on 2026-12-04; `SpecialCasing.txt`,
`CaseFolding.txt`, `EastAsianWidth.txt` and `LineBreak.txt` on 2026-12-06;
`extracted/DerivedJoiningType.txt` and `auxiliary/WordBreakTest.txt` on
2026-12-07; `extracted/DerivedNumericType.txt`,
`extracted/DerivedNumericValues.txt`,
`extracted/DerivedBinaryProperties.txt` and `NamedSequences.txt` on
2026-12-09; `auxiliary/SentenceBreakProperty.txt`,
`auxiliary/SentenceBreakTest.txt`, `ArabicShaping.txt` and
`VerticalOrientation.txt` on 2026-12-11; `auxiliary/LineBreakTest.txt`, the
two files of UTS #46, and the two files of UTS #10 of 16.0.0 on 2026-12-12;
the two files of UTS #10 of 17.0.0 and 18.0.0, and `emoji-test.txt` of
UTS #51, on 2026-12-13; and the other files on 2026-11-13.
The dates are in Pacific time.

To check the files and the books of a version:

```
python3 tools/generate-ucd-books.py 16.0.0 /tmp/ucd-16.0.0 --fetch --check
```

This downloads the files from `www.unicode.org`, fails if the SHA-256 of any
of them differs from the one in `tools/ucd-sources.json`, and then checks
that the books it would generate are the ones in the tree.

### Regenerating

```
python3 tools/generate-ucd-books.py 16.0.0 UCD_DIR [--fetch]
```

where `UCD_DIR` is laid out like `https://www.unicode.org/Public/16.0.0/ucd/`,
with the three files of UTS #39 in its subdirectory `security/`, the
three files of UTS #51 in `uts51/`, the two files of UTS #46 in `idna/`
and the two files of UTS #10 in `uca/`
(`--fetch` downloads into it the files that are missing).  The version must
be written in full.  The script needs only the Python standard library.
To regenerate the books of several versions, run it for the earliest
version first: the books of a later version are written from the books of
the version before it.

### Adding a version

For example 19.0.0:

1. Generate the tables and record the SHA-256 of the inputs:
   `python3 tools/generate-ucd-books.py 19.0.0 UCD_DIR --fetch --pin`.
   (If the generator stops with an error, it has changed neither the
   books nor `tools/ucd-sources.json`.)
2. In `versions.lisp`, add `(:v19.0.0 ())` to the type `version`, a line
   to `version-string` and to `version-rank`, and a line to the statement
   and to the hint of the theorem `version-fix-in-terms-of-version-case`.
3. In `script-tables.lisp`, add to `*script-table*` the scripts that the
   new version adds, with their codes and long names as in
   `PropertyValueAliases.txt`.  (If one is missing, the generated book
   `scripts` of the new version does not certify, and says which.)
   In the same way, add the new joining groups to
   `*joining-group-table*` in `joining-group-tables.lisp`, and the new
   line breaking classes to `*line-break-table*` in
   `line-break-tables.lisp`.
4. In each book that selects tables by version (`general-category`, `xid`,
   `id`, `id-compat-math`, `scripts`, `bidi-class`, `blocks`, `emoji`,
   `decimal-digits`, `identifier-status`, `confusables`,
   `pattern-white-space`, `white-space`, `pattern-syntax`,
   `bidi-controls`, `bidi-brackets`, `bidi-mirroring`,
   `default-ignorable`, `variation-selectors`, `join-controls`,
   `noncharacters`, `deprecated`, `prepended-concatenation-marks`,
   `combining-classes`, `decompositions`, `compositions`,
   `composition-exclusions`, `composing-pairs`,
   `quick-check`, `names`, `name-aliases`, `grapheme-extend`,
   `indic-conjunct-break`, `grapheme-cluster-break`,
   `variation-sequences`, `emoji-sequences`, `hangul-syllable-type`,
   `indic-syllabic-category`, `word-break`, `sentence-break`,
   `line-break-numeric-quotation`, `lowercase`, `uppercase`,
   `alphabetic`, `cased`, `case-ignorable`, `case-mappings`,
   `case-conversions`, `case-folding`, `nfkc-case-folding`,
   `case-detection`, `east-asian-width`, `line-break-ambiguous`,
   `joining-type`, `joining-group-alef-lam`, `joining-group`,
   `line-break`, `vertical-orientation`, `grapheme-link`, `numeric`,
   `decomposition-type`, `named-sequences`,
   `soft-dotted`, `ideographic`, `tailored-case-conversions`,
   `turkic-case-folding`, `ideographic-description`, `hex-digits`,
   `punctuation-properties`, `diacritics-and-extenders`, `math`,
   `grapheme-base`, `logical-order-exception`,
   `modifier-combining-marks`, `simple-loose-matches`,
   `idna-mapping-table`, `ducet`,
   `property-aliases`),
   add the `include-book` of the new data book and a `:v19.0.0` line to each
   selector; `grep -n v18.0.0 *.lisp` finds every place.  In
   `grapheme-cluster-regexes` and `indic-conjunct-break-derivation`, which
   have regular expressions and derivations that change from a version to
   the next, add a `:v19.0.0` line to each `version-case`, after reading
   the specifications for the new version (step 5).  In
   `grapheme-cluster-states`, add a `:v19.0.0` line to
   `grapheme-break-classes` and to `grapheme-break-state-next`: the
   theorem `grapheme-break-class-is-one-of-grapheme-break-classes` fails
   if a code point of the new version has a class that is not in the
   list.  `grapheme-cluster-regex-equivalence` needs no change: it
   evaluates its check for the new version, and fails if the regular
   expressions of the new version do not pass it with the rules of that
   version.  In `range-trees`,
   add the new version to `*def-range-tree-versions*`, from which
   `def-range-tree` makes the search trees of each version.  In
   `decompositions`, `compositions`, `composing-pairs`, `case-sensitive`
   and `segment-starter`, also copy the
   block that defines and checks the computed tables.  In `skeleton`, add a
   `:v19.0.0 nil` line to `internal-skeleton-unstable-code-points`.  In
   `restriction-levels`, add a `:v19.0.0` line to `recommended-scripts`,
   with the scripts of Table 5 of the revision of UAX #31 for the new
   version.  In
   `names`, also copy the constant `*name-keys-v18.0.0*` with its two
   assertions, and add the new version to the local function `name-stable-ok`
   and to the local lemma `code-point-name-in-terms-of-version-case`.  In
   `name-aliases`, do the same with `*name-alias-keys-v18.0.0*`,
   `aliases-stable-ok` and
   `code-point-name-aliases-in-terms-of-version-case`; the assertion on the
   size of the new constant has the number of aliases of the new version.  In
   `code-point-types`, add the new version to the local lemma
   `basic-type-ranges-in-terms-of-version-case`.  In `age-tables`, add
   the value of `Age` of the new version: its constructor, its name, its
   numbers and its place in `age-versions`; the script
   `tools/generate-ucd-books.py` has the same list (`AGES`).  In `age`,
   add a line to `version-age` and to `age-runs`, and the theorems about
   the code points that the new version assigns, like those for 18.0.
   In `indic-positional-category`, add a line to the runs.  In
   `potential-mixed-script-confusables`, add a `make-event` form for the
   new version, like the three that are there, and a `:v19.0.0` line to
   `potential-mixed-script-confusable-ranges`.  In `ducet`, copy the
   constants `*ducet-table-v18.0.0*` and `*ducet-max-length-v18.0.0*`
   for the new version, and add it to their selectors.
   `simple-loose-matches` includes no data book: copy its two constants
   `*simple-case-folding-sources-v18.0.0*` and
   `*simple-case-variants-v18.0.0*`, which are computed from the case
   folding of the version, and add a `:v19.0.0` line to its two selectors
   and to the theorem `len-of-simple-case-variants`.
5. Read Section 5.1 of the revision of UTS #39 for the new version.  If
   the rules for the augmented script set have changed, as they did in
   the revision for 18.0.0, change `augment-script-extensions` in
   `mixed-scripts`, with a condition on the version.  Read Section 5.2 of
   the same revision: `restriction-level-qualifies-p` and
   `detect-restriction-level-by-process` in `restriction-levels` follow its
   definitions and its logical process, and
   `detect-restriction-level-by-process-correct` fails if a change makes them
   disagree.  Read Section 3.1.1
   of the revision of UAX #29 for the new version, and its list of
   modifications: in `grapheme-clusters`, `gb9c-left-context-p` selects
   the form of rule GB9c by version, and needs a line for the new
   version; a rule that changes otherwise needs the same kind of
   condition, and `grapheme-break-state` in `grapheme-cluster-states`
   needs what the changed rule uses of the code points before a
   position.  Read Section 4.1.1 of the same revision: the rules of
   `word-boundary-rule-at` in `word-boundaries` are the same for the
   supported versions, and a rule that changes needs a condition on the
   version.  Read Section 5.1.1 of the same revision: the rules of
   `sentence-boundary-rule-at` in `sentence-boundaries` are the same
   for the supported versions too, and a rule that changes needs a
   condition on the version.  The theorems of `sentence-break-derivation`
   are proved by computing the ranges of each value of `Sentence_Break`
   for each version: if one fails for the new version, compare the
   ranges of that value with the row of UAX #29, Table 4, and with
   `SentenceBreakProperty.txt`, and give the theorem a condition on the
   version.  The book `sentence-boundaries-grapheme-clusters` checks on
   every code point the facts that its theorems rest on; if the check
   fails for the new version, a code point has a `Sentence_Break` that
   the facts do not allow for its `Grapheme_Cluster_Break` or its
   `Indic_Conjunct_Break`, and the theorems need another exception.
   Read Section 6 of the revision of UAX #14 for the new version, and
   its list of modifications: in `line-breaking`, the predicates of the
   rules LB12a, LB20a, LB21 and LB21a have a `version-case` on the
   version, which needs a case for the new version, and a rule that
   changes otherwise needs the same.  The numbers of the rules in the
   comments of `LineBreakTest.txt` are mapped to the rules by
   `LINE_BREAK_RULES` in the generator, which stops on a number that it
   does not know, and also stops if the first lines of the file do not
   test the pairs of a list of samples.
   Read Section 4 of the revision of UTS #46 for the new version, and
   its list of modifications: the processing of `idna` follows revisions
   33, 35 and 36, whose Section 4 is the same, and a step that changes
   needs a condition on the version.  The generator stops on a line of
   `IdnaMappingTable.txt` whose Status is not one of the five, and the
   theorems of `idna-mapping-table-stability` fail if a code point whose
   Status is not `disallowed` changes Status or Mapping.
   Read Sections 4, 5, 7 and 10.1 of the revision of UTS #10 for the new
   version, and its list of modifications: `collation` follows revisions
   51, 53 and 55, and the rules that UCA 18.0 added for U+FFFE, for the
   backward secondary weights and the identical level, apply from 18.0.0
   on; a step that changes needs a condition on the version.  The lead
   weights of the siniform ideographic scripts of Table 16 come from the
   lines `@implicitweights` of `allkeys.txt`, and the rows for the Han
   ideographs are in `implicit-collation-elements`.  The theorems
   `ducet-wf1` to `ducet-wf5` check the conditions of well-formedness on
   the new DUCET, and the generator stops if the shifts and the mappings
   that it writes do not give the mappings of the file.
   Read the definitions ED-8a to ED-28 of the revision of
   UTS #51 for the new version, which `emoji-sequences` and
   `emoji-qualification` model, and
   Section 3.6.2 of the core specification, for the variation sequences.
   Read Section 3.13 of the core specification, for the case
   algorithms: the generator stops if `SpecialCasing.txt` has a line
   whose conditions are casing contexts other than `Final_Sigma` alone,
   a line with a language other than `lt`, `tr` and `az` or with two
   languages, a second line for a code point and a language, or a
   condition that is neither a language nor one of the five casing
   contexts of Table 3-17, and if `CaseFolding.txt` has a line with the
   status `T` whose mapping is not one code point.  A new language needs
   a value in the type `casing-language` of `special-casing-tables` and
   in `LANGUAGES` of the generator, and a new casing context a value in
   `casing-context` and a definition in `casing-contexts`.  The theorems
   `tailored-code-points-values` and the ones about Azerbaijani in
   `tailored-case-conversions` fail if the lines with a language change;
   then they have to say what the new lines are.  In
   `case-folding-by-case-mappings`, add a `:v19.0.0` line to
   `simple-lowercase-of-uppercase-exceptions` with the list of the
   version before; the check after it fails if the list is not exactly
   the code points on which the two mappings disagree, and finding them
   is a matter of evaluating the two equations of that check on every
   code point.  The theorems of `final-sigma-casing-theorems` in
   `case-conversions` fail if a line for `Final_Sigma` is for another
   code point than U+03A3 or changes an uppercase or titlecase mapping;
   the theorems of `case-folding-theorems` in `case-folding` fail if a
   case mapping of a code point other than U+0131 folds differently from
   the code point; and those of `nfkc-casefold-derivation` in
   `nfkc-case-folding` fail if a mapping of
   `DerivedNormalizationProps.txt` is not the result of one round of its
   derivation, or changes in a second round.
   If `unicode-security` has a release for the new version, read the
   rules for the potential mixed-script confusables in its program
   `scripts/unicode.py` (they are the same in 0.1.2 and 0.1.3), which
   `potential-mixed-script-confusables` follows, and compare the set with
   that of the crate (see "Validation").  If `unicode-width` has a release
   for the new version, read the rules for one character in its
   documentation, which `code-point-display-width` follows (they changed
   in 0.2.3, which added U+FF9E and U+FF9F to rule 2.1), and compare the
   widths with that release.  For the widths of strings, read the
   function `width_in_str` of its source code and the constants of its
   states, which `string-width-step` and `string-width-info` follow:
   the function changed in 0.2.2, which treats U+FE02 like U+FE00 in an
   East Asian context, and in 0.2.3, which looks at the mark of a
   variation selector of the quotation marks also when the state has
   that of U+FE0E; a change needs a condition on the version, as these
   two have.  Then compare the widths of strings with that release, in
   both contexts (see "Validation").
6. In `tests/`, copy `normalization-test-v18.0.0.lisp` and
   `quick-check-v18.0.0.lisp`, changing the version (and the counts of
   the lines and of the parts of `NormalizationTest.txt`), and add to
   `bidi-test.lisp` (the comparison of the file of the new version with
   that of 16.0.0), `bidi-character-test.lisp` and `collation-test.lisp`
   (the version, with its counts of lines), `grapheme-break-test.lisp`,
   `word-break-test.lisp`, `sentence-break-test.lisp`,
   `line-break-test.lisp`, `idna-test.lisp` (with its counts of lines),
   `sentence-boundaries.lisp`, `grapheme-cluster-regexes.lisp` and
   `grapheme-cluster-states.lisp` the assertions for the new version,
   and to `names.lisp`, `name-aliases.lisp` and `code-point-types.lisp`
   the tests of the new version that count code points or aliases.
   In `numeric.lisp`, `decomposition-type.lisp` and
   `named-sequences.lisp`, add the counts of the new version to the
   tests that count the code points of each numeric type and of each
   decomposition type, and the named sequences; and in
   `properties.lisp`, the number of the code points of `Bidi_Mirrored`.  In
   `emoji-sequences.lisp`, add a line for the new version to the macro
   `assert-in-all-versions`; in `emoji-test.lisp`, add the version to the
   call of `emoji-test-run` and its counts of lines to the assertion.  Then
   run the generator with `--check` for each of the older versions.  If
   `bidi-test` finds that `BidiTest.txt` of the new version does not have
   the lines of 16.0.0, the new version has changed a test case: run the
   lines of each version, and read the revision of UAX #9 for the new
   version for the rule that changed.  Read its list of modifications in any
   case: the algorithm of this library is the one of revisions 50 to 52.
7. Certify `top` and `tests/*`.  This checks the invariants of the new
   tables, re-proves for the new version the theorems listed above (if one
   fails, that is a real change in Unicode to look at), and runs the
   conformance test.  The theorems about two versions are re-proved for
   the new version with each of the others.  Some theorems can fail
   without anything being wrong, because they say more than the standard
   promises:
   - `code-point-general-category-of-later-version` names the characters
     whose `General_Category` has changed.  If the new version changes
     another one, evaluate
     `(general-category-changes-of-assigned (version-v18.0.0)
     (version-v19.0.0))` and add what it lists to the statement of the
     theorem and to the range list in the lemma before it.
   - The six theorems that end with `-same-in-all-versions` and that the
     standard does not promise (bidirectional controls, join controls,
     variation selectors, deprecated characters, default ignorable code
     points, prepended concatenation marks) fail if the new version adds a
     code point to the property.  Then the theorem has to go, or to become
     a theorem that the property only grows, like those for `XID_Start`.
     The same goes for the theorems that list the code points of
     `Other_ID_Start`, `Other_ID_Continue`, `ID_Compat_Math_Start`,
     `ID_Compat_Math_Continue`, `Emoji_Modifier`, `Emoji_Component` and
     `Regional_Indicator` (names ending in `alt-def`), and for the two
     lists of the code points that have an `ID` property and not the `XID`
     one.
   - `nfc-quick-check-of-later-version` and
     `nfkc-quick-check-of-later-version` fail if the new version gives the
     value Maybe to a code point that had the value Yes, which the
     stability of normalization allows.
   - The checks of the tables in `quick-check-algorithm-theorems` and in
     `normalization-substrings` say more than the standard promises about
     a code point whose `NFC_Quick_Check`, or `NFKC_Quick_Check`, is not
     No: that it is a non-starter that is its own decomposition, or a
     starter whose decomposition is a starter, then starters, then
     non-starters in canonical order, and that composing the first of
     these with the others, one after the other, gives the code point
     back.  The checks fail if the new version has a code point of
     another shape, for example one whose decomposition has a non-starter
     before a starter.  Then the proofs of the theorems about the quick
     check of a list for NFC and NFKC, and about the parts of a list in
     NFC or NFKC, have to be made more general.
   - `block-ranges-of-later-version` fails if the new version changes a
     block; the stability policies do not cover blocks.
   - `code-point-numeric-value-of-later-version` names the one code
     point, U+5146, whose `Numeric_Value` has changed.  The check before
     it fails if the new version changes the value of another code
     point, or the type of one whose type is not `None`; the stability
     policies allow both, except that no code point is to get the type
     `Digit`.  Find the code points by comparing the two files of the
     new version with those of the version before, and add them to the
     statement.
   - `confusing-chunk-examples`, in `confusing-chunks`, says in which
     versions three strings satisfy the conditions of UTS #55 for
     three chunks.  It fails if the new version changes the prototypes,
     the scripts or the identifier status of their characters, or if
     the revision of UTS #39 for the new version changes the augmented
     script sets again; then the statement has to say what holds in
     the new version.
   - `allowed-decomposition-exceptions`, in
     `visibly-mixed-script-chunks`, lists for each version the code
     points that are not allowed, that are not conjoining jamo, and
     that the canonical decompositions of allowed code points have.
     Give the new version the list of the version before.  The check
     after it fails if the new version needs more; find them by looking
     for the allowed code points of `IdentifierStatus.txt` whose
     canonical decomposition has a code point that is not allowed.
     `visibly-mixed-script-chunk-examples`, in the same book, says in
     which versions four chunks are visibly mixed-script; it fails for
     the same reasons as `confusing-chunk-examples`.
   - `bidi-mirrored-p-of-later-version` fails if the new version gives
     `Bidi_Mirrored` to a code point that was assigned before, or takes
     it away; the stability policies allow that.  It is the same for
     `ideographic-p-of-later-version` and `Ideographic`, and for the
     theorems of that form about `Unified_Ideograph`,
     `Terminal_Punctuation`, `Sentence_Terminal`, `Extender`, `Math`,
     `Other_Math`, `Grapheme_Base` and `Modifier_Combining_Mark`.
     `diacritic-p-of-later-version` fails if a code point loses
     `Diacritic`.
   - The theorems with names ending in `alt-def` of `hex-digits`,
     `ideographic-description`, `logical-order-exception` and
     `punctuation-properties` (for `Hyphen`) list the ranges of a
     property, and the theorems with names ending in
     `same-in-all-versions` say that a property is the same in all the
     versions.  One fails if the new version changes its property; then
     give the theorem a hypothesis on the version, or the ranges of each
     version.  Only `Hyphen` is stabilized.
   - The derivations (`math-p-in-terms-of-other-properties`,
     `grapheme-base-p-in-terms-of-other-properties`, and
     `default-ignorable-p-in-terms-of-other-properties` in
     `property-relations`) fail if `DerivedCoreProperties.txt` derives
     the property in another way in the new version; read the comment
     above the property in that file.  The two checks of
     `property-relations` about the decomposition mappings
     (`hex-digit-relations`, `ideograph-decompositions`) fail if the new
     version has a code point of `Hex_Digit` that is not an ASCII one
     or the `Wide` form of one, a code point of `Unified_Ideograph` with
     a decomposition mapping, or an ideographic code point whose mapping
     is not one code point of `Unified_Ideograph`.
   - The checks of `case-conversion-properties`, of
     `string-case-detection-theorems` and of `soft-dotted-theorems` fail
     if the new version has a code point that is not cased and has a
     case mapping or folding other than itself; a case mapping whose code
     points are not their own mappings of that kind; an empty case
     mapping or folding; a code point without a canonical decomposition
     for which a property `Changes_When_` is not what its mapping says; a
     code point with `Changes_When_Titlecased` and neither
     `Changes_When_Lowercased` nor `Changes_When_Uppercased`; or a code
     point with `Soft_Dotted` whose combining class is not 0 or that does
     not have `Lowercase`.  The Standard promises none of these; then the
     theorems that rest on the fact have to be restated.
   - The check in the section `normalization-expansion` of
     `expansion-factors` fails if a code point of the new version makes
     NFD, NFKC or NFKD longer than the numbers of that section say,
     which the stability policies allow; they do not allow it for NFC.
     Then the numbers have to be raised.
   - The check of `nfc-text-expansion` fails if two code points of the
     new version compose to one that is longer than the two in UTF-8 or
     in UTF-16, or if the canonical decomposition of a code point is more
     than three times as long as the code point and is not a starter
     that composes with the non-starter after it as in the 36 Greek code
     points.  The stability policies promise the bound for NFC, not these
     facts; the proof then has to follow another path.
   - The check of `normalization-stable` fails if the decomposition of a
     code point of the new version that is inert under NFC or NFKC is not
     starters followed by non-starters in canonical order that compose
     back to it, or if a non-starter could compose with what the starter
     has become; or if none of the lists that it tries shows that a code
     point that is not inert under a form is not stable under it.  Then
     the proof or the lists have to be extended.
   - `bidi-mirrored-p-of-car-of-canonical-decomposition`, in
     `bidi-canonical-equivalence`, has a list of the six code points
     that have `Bidi_Mirrored` and whose canonical decompositions do
     not.  The check before it fails if the new version has another,
     which is then added to the list and to the issues below; if the
     new version takes `Bidi_Mirrored` away from one of the six, the
     theorem `bidi-mirrored-of-negated-symbols` fails, and the code
     point is taken off the list.
   - The check of the tables in the section `skeleton-idempotence` of
     `skeleton` fails if the internal skeleton of some code point of the
     new version is not its own internal skeleton.  UTS #39 says that
     there is none, and there was none in 18.0.0, but there were thirteen
     in 16.0.0 and in 17.0.0.  To find them, evaluate, for each code point
     that has a prototype, whether the internal skeleton of its internal
     skeleton is its internal skeleton; put those that fail in the new
     line of `internal-skeleton-unstable-code-points`.  Then
     `internal-skeleton-of-internal-skeleton-from-v18.0.0` has to be
     restated for 18.0.0 alone.
   - `code-point-basic-type-of-later-version` fails if the new version
     makes a graphic character a format character, or the reverse, by
     changing its `General_Category`; the stability policies allow that.
     `code-point-label-of-later-version` follows from it.
   - The theorems of `property-relations` are facts about the data, some
     of which the specifications state and some not.  If one fails, that
     is a change in Unicode to look at, as before.
   - The check of the tables in the section `xid-derivation` of
     `identifier-closure` fails if `XID_Start` or `XID_Continue` of the
     new version is not what the formula of that section gives; and
     `id-start-ranges-as-derived-without-u+2e2f`, in `property-relations`,
     fails if another letter gets `Pattern_Syntax` or
     `Pattern_White_Space`.
   - The check of the tables in `bidi-canonical-equivalence` fails if a
     code point of the new version does not have the bidirectional class
     of the first code point of its canonical decomposition.  The theorem
     has a list of three code points for which that is so before 18.0.0:
     a new one is added to the condition of the theorem, and to the
     issues below.  The four examples of that book, and
     `bidi-canonical-conditions-of-examples` in `bidi-canonical-theorem`,
     fail if the new version changes the classes, the combining classes,
     the decompositions or the mirroring glyphs of their characters.
   - The checks in `bidi-canonical-equivalence` of the facts that
     `bidi-canonical-theorem` uses fail if, in the new version, a
     non-starter is not a combining mark or has a mirroring glyph, or a
     paragraph separator is not a starter, is not its own canonical
     decomposition or is in the canonical decomposition of another code
     point (the sections `bidi-non-starters-are-marks` and
     `bidi-paragraph-separators-of-canonical-decompositions`); the proof
     then needs another condition.
     `bidi-decomposition-insertable-p-when-not-balinese` fails if the
     canonical decomposition of a code point other than the three
     Balinese vowel signs is not, to the algorithm, a character like the
     code point followed by characters that can be inserted after it, and
     `bidi-right-to-left-decomposition-p-in-terms-of-exceptions` fails if
     the new version has another code point that is not displayed at a
     right-to-left level as its canonical decomposition is.  The code
     point is then added to the list of the theorem, to the documentation
     of `bidi-canonical-conditions-p`, and to the issues below.
   - The check in the section `full-composition-exclusion-derivation` of
     `composition-exclusions` fails if `Full_Composition_Exclusion` of the
     new version is not what UAX #44, Section 5.1, derives it from, if a
     code point other than the four of
     `non-starter-decomposition-p-in-terms-of-code-points` has a
     non-starter decomposition, or if a code point of
     `Composition_Exclusion` is not a starter whose canonical decomposition
     mapping has two code points, the first of which is a starter.  The
     Standard does not promise the last two; a theorem that fails then has
     to be restated.
   - The check in the section
     `bidi-mirroring-glyph-of-canonical-decomposition` of
     `bidi-canonical-equivalence` fails if, for a code point of the new
     version other than the nine of
     `decomposition-of-bidi-mirror-code-point`, replacing it by its
     mirroring glyph does not commute with its canonical decomposition.
     The code point is then added to the list, and to the issues below.
   - `newline-character-p-in-terms-of-line-break`, in `block-comments`,
     fails if the new version gives the `Line_Break` `BK`, `CR`, `LF` or
     `NL` to another code point.  The comment content atoms of UTS #55
     are then not the lines of `logical-lines`, and
     `block-comment-warning-p` has to cut the text at the hard line breaks
     itself.
   - `bidi-separators-and-newline-characters`, in
     `source-code-ordering`, fails if the code points whose `Bidi_Class`
     is `B` or `S` are not the same ten in the new version.
     The documentation of `basic-ordering-with-isolates-differences` and
     the issue below then name other code points.
   - `full-case-folding-of-later-version`,
     `simple-case-folding-of-later-version`,
     `nfkc-casefold-of-later-version` and
     `nfkc-simple-casefold-of-later-version` fail if the new version
     changes a case folding of an assigned code point.  The standard
     promises less: that toCasefold of the NFKC form of a string of
     assigned characters, and toNFKC_Casefold of a string of characters
     with `XID_Continue`, do not change.  Then the theorems about strings
     of `case-folding-across-versions` have to be restated with the
     hypotheses of the promise.

   - In the books about the identifiers of UAX #31:
     `full-case-folding-unchanged-in-terms-of-changes-when-casefolded`,
     in `identifier-comparison`, fails if the new version has another
     code point that full case folding changes and that does not have
     `Changes_When_Casefolded`; it is then added to
     `changes-when-casefolded-exceptions`.  The checks of
     `identifier-case-closure` fail if a case mapping or a case folding
     of the new version has a code point without `XID_Continue` for a
     code point that has it, or if another code point than U+0345
     without `XID_Start` has an uppercase mapping or a case folding
     that is an identifier.  `hashtag-start-in-terms-of-nfkd` fails if
     another code point has the number sign as its NFKD form.  The
     check of `reverse-normalization-closure`, in `identifier-closure`,
     fails if a code point of UAX #31, Table 8, gets `XID_Continue`.
     The theorem about the Default Ignorable Exclusion Profile in
     `identifier-profiles-across-versions` fails if a code point that
     had `XID_Continue` becomes default ignorable, the one about the
     mathematical profile if a code point loses a property of that
     profile, and `operator-identifier-p-of-later-version` if a
     nonspacing mark gets another `General_Category`; the stability
     policies allow these.  The theorems that give numbers of code
     points for each version
     (`immutable-identifier-ranges-without-xid-continue-sizes`,
     `xml-name-char-ranges-without-xid-continue-sizes`,
     `operator-identifier-classes-start-sizes`,
     `hashtag-continue-lost-sizes`) name the versions, so they do not
     fail: add the numbers of the new version to them, and compare the
     first two with the table of UAX #31, Section 3, for that version.
   - In the books about the regular expressions of UTS #18: the theorems
     of `compatibility-property-relations` fail if two classes that
     POSIX keeps apart get a code point in common, or a class is no
     longer within one that includes it; then Annex C of UTS #18 no
     longer meets what it says it meets, which is to report.
     `compatibility-property-ranges-same-in-all-versions` fails if the
     new version adds a code point with `White_Space`, a space separator
     or a control character, which no stability policy rules out for
     the first two.  The check of `simple-case-equivalents-theorems`
     fails if more than four code points of the new version have the
     same simple case folding; the bound is then raised.
     `simple-case-closed-p-of-compatibility-property-ranges` fails if a
     compatibility property other than `lower` and `upper` is no longer
     closed under case: the theorem is then restated without that
     property, and the documentation of
     `simple-case-closed-properties` says which they are.
     `simple-case-closure-of-lower-and-upper` names the versions: add
     the numbers of the new version.  `compatibility-word-and-id-continue`,
     in `property-relations`, fails if the new version has a code point
     on which `word` and `ID_Continue` differ and that is not among the
     162, for example a new enclosing mark; it is then added to
     `compatibility-word-not-id-continue-ranges` or to
     `id-continue-not-compatibility-word-ranges`.  The sizes of the
     properties in `tests/regular-expressions` name the versions too.

   A failure of any of the others (assigned code points, `XID_Start`,
   `XID_Continue`, `ID_Start`, `ID_Continue`, normalization, Stream-Safe
   text, the quick check for NFD and NFKD, the names of the characters
   and their aliases, the labels, the code points of `XID_Continue`,
   which are assigned,
   `Pattern_White_Space`, `Pattern_Syntax`,
   noncharacters, the three fixed values of `General_Category`) would mean
   that the new version breaks a stability policy of the standard, or that
   a table is wrong.
8. For the comparison with other implementations, add
   `validation/rust-oracle/v19.0.0/Cargo.toml` with the versions of the
   crates that implement Unicode 19.0.0, and
   `validation/icu4x-oracle/v19.0.0/Cargo.toml` with the version of
   `icu_properties` whose data are for Unicode 19.0.0; in
   `validation/icu4x-oracle/src/main.rs`, add a code point that the new
   version assigns to the check of the version of the data.  Do the
   same in `validation/icu4x-case-conversions`, with the version of
   `icu_casemap` and a case mapping that is new in the version.

Nothing else changes: no definition other than the table of the scripts
and, if the specification changed it, the rule of the augmented script
sets; and no theorem statement other than those just listed.

## Validation

Nothing here is a proof that the functions implement the Unicode Standard;
there is no formal specification to prove that against.  The evidence is:

### Tests that run when the books are certified (`tests/`)

The tests `normalization-test-v<version>`, `bidi-test`,
`bidi-character-test`, `collation-test` and `emoji-test` read the files
of the conformance tests, and the test file of UTS #51, from the archives
of `data/tests/` (see "The data"), and depend on them (`depends-on`).  The
book `tests/test-archives` extracts the files that a test asks for with
`tar -xf` into a new directory that `mktemp -d` makes, reads them with
`read-file-into-string`, and removes the directory, so that nothing is left
in the tree.  Running these programs needs a trust tag,
`:unicode-test-archives`, which `tests/cert.acl2` allows, and certifying
these tests needs a tar that reads files compressed with xz, such as the tar
of macOS, or GNU tar with the program `xz`.  The files are not read from the
standard output of tar, because in GCL `sys-call+` reads the output of a
command line by line, concatenating each line to the text before it, which
takes time quadratic in the length of the text.

- `normalization-test-v<version>`: **all of `NormalizationTest.txt`**, for
  each version: all the invariants for NFC, NFD, NFKC and NFKD on every line
  of its six parts (19,965 lines for 16.0.0, 20,034 for 17.0.0, 20,171 for
  18.0.0), and the
  requirement that every code point not listed in Part 1 is unchanged by the
  four forms, checked for all the code points, assigned or not.
- `quick-check-v<version>`: for every code point, the `NF*_Quick_Check`
  properties and `Full_Composition_Exclusion`, which are read from
  `DerivedNormalizationProps.txt`, agree with the normalization functions,
  which are computed from other files.
- `properties`: examples.  Among them, for the properties `Joining_Group`,
  `Line_Break`, `Vertical_Orientation` and `Grapheme_Link`, the numbers
  of the code points of some values in each version, as the comments of
  the generated tables give them; and the numbers of the case sensitive
  code points, 2,992, 3,048 and 3,089 in the three versions, which are
  the sizes of the sets of that property of ICU 76.1, 78.3 and 79.1.
  Also the number of code points that each
  version adds, computed from the tables of `General_Category` with the
  operations on lists of ranges: 4,803 for 17.0.0 and 13,007 for 18.0.0.
  These are the numbers of the code points whose `Age` is 17.0 and
  18.0, which the tests also have from the tables of `Age`; the theorems
  `age-ranges-of-v17-0` and `age-ranges-of-v18-0` of the book `age` say
  that the two sets of code points are the same.
  Examples of `Age` and of `Indic_Positional_Category`, with the numbers
  of the code points of some values, as the comments of the data files
  give them.  Examples of CESU-8, among them the one of UTR #26; of the
  code point boundaries of UTF-8; of the lines of a paragraph for the
  bidirectional algorithm, with two texts whose levels the Rust crate
  `unicode-bidi` 0.3.18 gives otherwise (see "Issues found"); and of the
  escaped code points, with the number of the scalar values that are
  escaped in 17.0.0, which is 954,586.

- `bidi-test`: **all of `BidiTest.txt`**, the conformance test of the
  bidirectional algorithm on bidirectional classes: 490,846 lines, each in
  the one, two or three paragraph directions that it asks for, which
  makes 770,241 tests of the resolved levels and of the order of display.
  The file covers every sequence of up to four classes, and some longer
  ones.  It has no code points, and the files of the three versions have
  the same lines, which the test checks, so the lines are run once.
- `bidi-character-test`: **all of `BidiCharacterTest.txt`**, the
  conformance test on code points, which is the one that has paired
  brackets: the 91,707 lines of the file of each of the three versions,
  each checked for the paragraph embedding level, the resolved levels and
  the order of display, with the properties of that version.
- `grapheme-break-test`: **all of `GraphemeBreakTest.txt`**, for each
  version (1,093 lines for 16.0.0, 766 for 17.0.0, 853 for 18.0.0): for
  each position inside the string of a line, the rule of UAX #29 that
  decides it is the rule that the comment of the line gives, and the
  extended grapheme clusters of the string are the pieces between its
  breaks.  Then examples, among them the change of rule GB9c in 18.0.0: a
  Devanagari virama with no consonant before it keeps the consonant after
  it in its cluster in 18.0.0 and not in 17.0.0.
- `grapheme-clusters`: the sample grapheme clusters of UAX #29, Table 1a,
  in both variants and the three versions: those that are one cluster in
  both, those that are one extended cluster and several legacy ones, and
  the two samples of tailored clusters, which are two default clusters.
- `grapheme-cluster-regexes`: the regular expressions of UAX #29, Table
  1b, run on every line of `GraphemeBreakTest.txt`, in both variants and
  the three versions: the clusters that they determine are the clusters
  of the rules.  That this holds for every list of code points is a
  theorem (see "Theorems").  The regular expressions, as patterns of the
  regular expression engine of Python, which also takes the first match,
  were compared with the rules once, on 2026-12-03, outside the certified
  books: on every list of up to five code points taken from one code
  point for each combination of the values of `Grapheme_Cluster_Break`,
  `Indic_Conjunct_Break` and `Extended_Pictographic` (18 combinations in
  16.0.0 and 17.0.0, 19 in 18.0.0).
- `grapheme-cluster-states`: the list of the classes of each version has
  no class twice, and some code point has each class of the list; the
  states at some positions; and the extended and the legacy clusters of
  seven texts, found in one pass, in the three versions, among them a
  text whose clusters differ in 18.0.0 because of the change of rule
  GB9c, and one because U+1CF5 is a linker in 18.0.0.
- `word-break-test`: **all of `WordBreakTest.txt`**, for each version
  (1,826 lines for 16.0.0, 1,944 for 17.0.0 and for 18.0.0): for each
  position inside the string of a line, the rule of UAX #29 that decides
  it is the rule that the comment of the line gives, and the words of the
  string are the pieces between its breaks.  Then examples of rule WB4,
  which does not ignore a code point at the start of the text or after
  `CR`, `LF` or `Newline`, and of the regional indicators, which rules
  WB15 and WB16 pair over the code points that rule WB4 ignores.
- `sentence-break-test`: **all of `SentenceBreakTest.txt`**, for each
  version (512 lines for each): for each position inside the string of a
  line, the rule of UAX #29 that decides it is the rule that the comment
  of the line gives, and the sentences of the string are the pieces
  between its breaks.
- `sentence-boundaries`: 24 texts that are not in `SentenceBreakTest.txt`,
  with their sentences and the rules of their positions, in each
  version: the empty text and a text of one code point; a text of
  UAX #29, Section 5; texts for each rule from SB3 to SB11, among them
  line feeds one after the other, a combining mark after a line feed and
  at the start of a text, ignored code points after a full stop, a full
  stop before a digit and before a space and a digit, three full stops
  before a lowercase and before an uppercase letter, and closing
  punctuation, spaces and a line feed after a full stop; and a text
  without sentence enders.  For each, the pieces by its rules are its
  sentences.  Then the boundaries at the ends of a text, and examples of
  `sentence-ender-p` and `has-sentence-ender-p`.
- `line-break-test`: **all of `LineBreakTest.txt`**, for each version
  (16,672 lines for 16.0.0, 19,338 for 17.0.0 and 19,346 for 18.0.0): for
  each position inside the string of a line, the rule of UAX #14 that
  decides it is the rule that the comment of the line gives, and the
  break opportunities of the string are the breaks of the line and its
  end.
- `idna-test`: **all of `IdnaTestV2.txt`**, for each version (6,389
  lines for 16.0.0, 6,391 for 17.0.0 and 6,396 for 18.0.0): ToUnicode,
  and ToASCII without and with Transitional Processing, with the options
  of the file (`idna-test-options`), give the three strings of the line,
  also when there are errors, and the status codes of the line, but
  `X4_2` and `V4`.  The code `X4_2` is in the status of ToUnicode of
  exactly the lines whose string for ToUnicode has an empty label that
  is not its last label after a full stop (`idna-x4_2-p`): 271 lines of
  each version, 50 of which have no other code; and `V4` is in two
  lines.  See "Issues found in the specifications and in other
  software".  Also, for each of the 706, 711 and 720 lines whose
  ToUnicode records no error, ToUnicode of its string gives the same
  string, without error.
- `collation-test`: **all of the two SHORT files of `CollationTest.zip`**
  of UTS #10, for each version (206,316 and 227,831 lines for 16.0.0,
  208,070 and 229,860 for 17.0.0, and 212,066 and 212,066 for 18.0.0):
  each line sorts at or above the line before it, compared with the
  strength `:identical` and the option `:non-ignorable` or `:shifted`
  (`collation-test-options`).  The test also counts the lines that sort
  below the line before them in two variants of the comparison: with the
  weight that U+FFFE has before 18.0.0 at the identical level, four lines
  of each file of 18.0.0 and none of the other versions; and without a
  level separator before the identical level, 4,737, 4,814 and 58 lines
  of the files for `:shifted` of 16.0.0, 17.0.0 and 18.0.0, and none of
  the files for `:non-ignorable` (see "Issues found in the specifications
  and in other software").
- `emoji-sequences`: examples of each kind of emoji sequence, in and out
  of the RGI sets (a flag of two regional indicators that is no region, a
  keycap without U+FE0F, an emoji that is new in 17.0.0), of their
  grapheme clusters, and of variation sequences, assigned and not.
- `emoji-test`: **all of `emoji-test.txt`** of UTS #51, for each version
  (5,042 lines for 16.0.0, 5,225 for 17.0.0 and 5,244 for 18.0.0).  The
  status of each line, fully-qualified, minimally-qualified or
  unqualified, is the kind that the library gives to its emoji, but for
  the twelve emoji keycap sequences without U+FE0F, which the file lists
  as unqualified and which are not emoji sequences (see "Issues found in
  the specifications and in other software"); and the lines with the
  status component are the code points with `Emoji_Component` and
  `Emoji`, but for the regional indicators and the ASCII code points, as
  the header of the file says.  As the header also says, the
  fully-qualified lines and the components are the RGI emoji, and the
  minimally-qualified and unqualified lines are the RGI emoji with one or
  more of their U+FE0F taken out, all of them.  The numbers of
  fully-qualified, minimally-qualified, unqualified and component lines
  are 3,781, 1,009, 243 and 9 for 16.0.0, 3,944, 1,029, 243 and 9 for
  17.0.0, and 3,963, 1,029, 243 and 9 for 18.0.0.
- `identifiers`: examples of each function of the books about the
  identifiers of UAX #31: the identifier syntax with a hyphen as
  `Medial` (`a-b-c` is an identifier, and `a-`, `-a` and `a--b` are
  not); the `ID` identifiers; the optional characters and the three
  profiles; immutable identifiers and the name characters of XML; the
  classes of white space, the three disjoint sets and the operators;
  hashtag identifiers, with the one that is not one after 16.0.0; the
  four normalization forms and the two case foldings, with the
  equivalent and the filtered identifiers; the case conversions of
  identifiers, with U+0345; and an example of UAX #31, Table 8.
- `source-code-plain-text`: examples of the conversion of source code to
  plain text.  The statement of UTS #55, Section 5.2, in which the
  algorithm puts U+200E after two Hebrew letters, and which a second
  conversion does not change; the statement with a sum of the same
  section, which is displayed in the basic ordering as plain text after
  the conversion and not before; a block comment with Hebrew letters,
  which gets U+2068 and U+2069; a comment to the end of a line, which
  gets U+2069 when U+2028 ends the line and not when U+000A does; the
  characters that end an embedding of a comment; a string literal with
  an escape sequence between Hebrew letters and one with an isolate that
  it does not end, which cannot be converted; two lines, where the mark
  goes to the start of the second line when U+2028 ends the first.
  Three lines that are converted without an error and are not displayed
  in the basic ordering as plain text: an identifier that ends with
  U+0661 ARABIC-INDIC DIGIT ONE, an atom that starts with U+202E
  RIGHT-TO-LEFT OVERRIDE, and the string with an unpaired parenthesis
  of Section 5.2.1.  And the block
  comment displayed with each atom alone, where the conversion moves a
  space from the left of the letters to their right.
- `source-code-plain-text-theorem`: lines for the theorems about that
  conversion.  A line that meets the three conditions, which a second
  conversion does not change.  Three lines that each meet two of the
  conditions: with U+2029 PARAGRAPH SEPARATOR at the start of a
  comment, a second conversion puts a mark before the comment; with a
  whitespace atom without a code point after a comment, it puts U+2069
  at the end of the comment; with a whitespace atom that is U+200E and
  before which no mark can be put, the atoms are the same and
  `Needs_LRM` after the line is not.  A line that meets the conditions
  for which the first conversion reports an error and the second none.
  For the diagnostic of Section 5.1.6: a comment that leaves an isolate
  open, which the conversion closes without an error, after which the
  diagnostic does not warn; a string literal with the same characters,
  for which the conversion reports an error; and an isolate open at the
  end of a line, which has an effect after its atom when U+2028 ends
  the line and not when U+000A does.
- `source-code-plain-text-corrected`: the conversion with the four
  changes, next to the algorithm of UTS #55.  The statement of Section
  5.2, for which the two give the same line.  A line for each change,
  which the algorithm converts without an error and which is displayed
  in another order as plain text: an identifier that ends with U+0661,
  after which the conversion with the changes puts a mark; an atom that
  starts with U+202E after a Hebrew letter; an atom that starts with
  U+0300 after a Hebrew letter, where the mark is displayed with the
  letter; an atom that starts with a percent sign after a Hebrew letter
  and a digit, where the percent sign is displayed with the digit; and
  the call whose argument is a string with a closing parenthesis
  between two Hebrew letters.  The last four are errors with the
  changes.  The example of Section 5.2.1, an error too.  The call
  `f(a)` and a string with its two parentheses, no error.  A call whose
  string ends with a closing parenthesis after a Hebrew letter, which
  is reported and is displayed in the basic ordering.  A line with 64
  opening brackets, for which the search for the pairs gives up.  And
  two lines, where the mark goes to the start of the second.
- `source-code-plain-text-corrected-theorem`: two lines that meet the
  six conditions of the theorems, the statement of Section 5.2 and the
  identifier that ends with U+0661; a string with a Hebrew letter and
  then the letter `a`, which does not meet the condition on the end of
  an atom and is displayed in the basic ordering; and the call with a
  parenthesis in its string, which does not meet the condition on the
  bracket pairs and is not.  And a count on the 13,924 lines of two
  atoms that are a space or one to three characters among U+05D0 and
  the parentheses, in each version: 7,399 are plain after a conversion
  without an error; on all of those the condition on the bracket pairs
  of the theorems is the negation of the check of the conversion, as
  the fourth theorem says; and 6,101 meet the six conditions.  The same
  on 3,721 lines with the letter `a`, of which 2,486 meet the
  conditions.  And the five conditions of the theorem for the
  conversion of a line, on the four lines: the two first meet them, the
  call is an error of that conversion, and the string does not meet
  the condition on the end of an atom.
- `source-code-plain-text-marks-only`: a line comment with Hebrew text
  after a statement, which stays as it is, with a note: the line is
  displayed in the basic ordering with the comment from left to right,
  and not in the basic ordering, and without the flag the conversion
  changes the comment.  A comment whose first letter is from left to
  right, without a note.  A whitespace atom that has only marks, which
  becomes one U+200E: between two identifiers, after a Hebrew letter,
  with U+200F, and with two marks; and one with a mark and a space,
  which loses the mark.  A string and a block comment with a Hebrew
  letter each, where a mark is put before the comment.  And two
  errors: a comment with an isolate that is not closed before other
  atoms, and a comment that starts with a Hebrew letter right after a
  Hebrew letter.  The places of the marks of that string and comment,
  and the converted text from them; a mark that is wanted before an atom
  that does not allow one, which is not put; white space with marks,
  with and without a mark put before it; and two lines with U+000B
  between them, where the mark that the first line needs is put on the
  second.
- `source-code-plain-text-brackets`: the check of UTS #55, Section 5.2.1.
  The string of that section, delimited by a quotation mark and a
  parenthesis, whose text has an opening parenthesis after a Hebrew
  letter: the conversion emits no error, rule N0 sets the pair of that
  parenthesis and the one of the closing delimiter to `R`, the check
  fails, and the line is displayed in another order as plain text.  The
  call `f(a)`, whose parentheses are in two atoms and are set to `L`,
  and a string with a pair of parentheses among Hebrew letters, set to
  `R` in one atom: the check passes, and both are displayed in the
  basic ordering.  And the call whose argument is a string that is
  U+05D0, a closing parenthesis and U+05D1: the conversion emits no
  error, the check passes, and as plain text the two letters are
  displayed in the opposite order.  Positions of a line in one atom, in
  two, and after the line.
- `bidi-bracket-pair-directions`: the bracket pairs of ten paragraphs,
  with their directions: the three cases of rule N0, a paragraph from
  right to left, a pair inside another, a closing bracket that ends an
  outer pair, a character that rule X9 removes before a pair, and pairs
  inside an isolate and around one.  And a comparison with the levels
  of the algorithm: each bracket of a pair to which the rule gives a
  direction is at an odd level if the direction is `R` and at an even
  one if it is `L`.  It runs on the 11,111 paragraphs of at most four
  characters among ten (the letter `a`, U+05D0, the parentheses, the
  square brackets, the digit `1`, U+2067, U+2069 and U+202B) in each
  version, and on the 111,111 of at most five in 18.0.0, each in the
  two directions: none fails, and the latter have 28,892 bracket pairs.
- `bidi-plain-bracket-pairs`: the two theorems about the bracket pairs
  of a plain paragraph, evaluated at the paragraph embedding levels 0
  and 1.  A paragraph with a pair inside another.  A paragraph that is
  not plain, a parenthesis closed inside an isolate, which has no
  bracket pair while its characters as one sequence have one.
  Paragraphs of 63 and of 64 opening parentheses, for the search that
  gives up.  And the 11,111 paragraphs of at most four characters
  among ten (the letter `a`, U+05D0, the parentheses, the square
  brackets, the digits `1` and U+0661, U+0300 and U+2067) in each
  version: 7,381 are plain, and the two theorems hold on all of those.
- `source-code-nested-ordering`: the examples of UTS #55, Sections 4.1.3
  and 4.1.4.  Each is given as a text of the library, with its atoms,
  runs and syntactic elements, and as the HTML of the specification
  (revision 5) marks it up, with an isolate for each element that has
  the attribute `dir`; the two have the same text, and the Unicode
  Bidirectional Algorithm displays the second in the order that the
  library gives for the first, with the isolates inserted and without.
  The examples are a regular expression with Hebrew letters, in the
  basic ordering and as literal text with interspersed syntax, alone
  and in a line of Python; a document in the JSON format in a string
  literal of C#; a string literal of C with an escape sequence; a
  template literal of JavaScript with a placeholder; and an element of
  HTML whose attribute `dir` gives the direction of its text, in the
  basic ordering with the atoms from left to right and from right to
  left, and with that direction.  For the regular expression, the three
  displays of the table of the specification, as lists of characters.
  The regular expression `a[bc]d(e|f[g]h)i|j`, whose ordering the
  specification goes through in five steps, as a text with five levels
  of nesting.  And a comment whose nested text leaves an isolate open:
  the characters that the insertion puts after it, and a line that is
  displayed in another order when one more U+2069 is put, as a count
  taken before the insertion in the nested text would ask.
- `multiple-visual-forms`: the two examples of UTS #55, Section 5.1.4,
  `so3` and `SO3`, and the letter `r` and U+1D493, each of which has two
  forms under Normalization Form C; U+00E9 and the letter `e` followed
  by U+0301, which have one; and lists of one, of none, and of three
  references.
- `string-display-width`: the empty string and 36 strings, with their
  widths outside an East Asian context and in one, in each version: one
  for each kind of sequence whose width is not the sum of the widths of
  its code points (a carriage return and a line feed; emoji
  presentation, text presentation, modifier, flag, keycap, ZWJ and tag
  sequences; the quotation marks with the variation selectors 1, 2 and
  3; the vowel signs of Kirat Rai; the ligatures of the Arabic, Hebrew,
  Buginese, Khmer, Lisu, Old Turkic and Tifinagh scripts; the signs
  before U+0338), and a string on which the library follows the
  documentation of the crate `unicode-width` and not its tables.  The
  widths are those of the crate, but for that string.
- `icu-case-conversions`: the case conversions of ICU4X, in each
  version, with the results of `icu_casemap` 2.4.0: the uppercase for
  Greek and the default uppercase of twenty strings (seven of them
  examples of the page "Greek Upper" of the design documents of ICU);
  the uppercase of the Armenian ligature; the titlecase of fourteen
  segments, each with the six combinations of the two options (examples
  of the documentation of the crate, the Dutch IJ with and without
  accents, the Armenian ligature, and the Turkish I with a dot above);
  the titlecase of the two spellings of the Turkish name of Istanbul, in
  Turkish and in Azerbaijani; and the case closures of code points and
  of strings, with the two code points U+01C5 and U+10D0, which are not
  in their own closures and are their own simple titlecase mappings.
- `regular-expression-matching`: examples of the character classes and of
  the matching of regular expressions.  Properties by name, with names
  that match loosely, and names that are not known; fifteen binary
  properties by long and short names, and two that have no names;
  `\p{Age=...}` for three code points, by three forms of a name, with
  the difference of two ages, and the names that are not versions;
  values of the three break properties, with a value that no code point
  has; blocks by their short and long names and by their names in
  `Blocks.txt`, with a block that is not a script and the code points of
  no block; values of ten more enumerated properties; the line breaking
  class that is a name from 17.0.0 on; combining classes by numerals
  (`230`, `0230`, `230.0` and `460/2`) and by short and long aliases, with
  a class that no code point has, a number that is not a class, and
  strings that are neither numerals nor aliases; values of the four
  quick checks, with `Maybe`, which is not a value of two of them;
  values of `Bidi_Paired_Bracket_Type`, of `Indic_Conjunct_Break` and
  of `Joining_Group`, with the group that has two names and the groups
  that are names from 17.0.0 and from 18.0.0 on; the two jamo with the
  short name `G`, and the empty short name, which is not a value;
  numeric values by numerals (`1/2`, `0.5`, `2/4`), `NaN`, a number
  that no code point has, and strings that are not numerals; the
  examples of names of UTS #18, Section 2.5, with aliases, a computed
  name and labels, the label of a reserved code point and a string
  that is no name; `Identifier_Status` and `Identifier_Type`; the
  twelve properties whose values are strings, with the three code
  points that fold to U+006B, the empty string as the value of the
  code points without a mirroring glyph, a string that no code point
  has, and the mappings of U+00DF, which U+1DF95 has too from 18.0.0
  on; the operations on classes;
  `a(b|c)*d` on a text and the search for it; the order of the
  ends for a choice, a repetition and an optional part, with repetitions
  of a part that matches the empty stretch, where `X+` and `X X*` differ;
  the lazy repetitions and the repetitions with numbers on a text of three
  letters; the boundaries of `\p{Alphabetic}` in a text of two words; `^$`
  around and between U+000D and U+000A, and between U+000A and U+000D;
  matching without regard to case: the letter k and U+212A, the three
  sigmas, `[^k]`, `\p{Lu}`, and `ss` against U+00DF; the line boundaries
  with fewer line terminators; the captures of `(a)(b)?`, of `(a|b)*`
  and of `((a)|b)+`, where a group keeps the stretch of its last match;
  and the repetition with numbers of the abstract syntax: the captures
  of `((a|b)){2,3}` in `abaa`, which are those of the regular expression
  that it stands for, and `a{1,2}` without regard to case, which is the
  repetition with the same numbers and matches `A` and `Aa`.
- `regular-expression-match-orders`: examples of the three named orders
  of the matches.  The ends and the first match of `(\B|a)+` and of
  `(\B|a)(\B|a)*` in `aa`, which the `:passing` order tells apart and the
  `:ending` order does not; three more patterns on which the first
  matches of those two orders differ, `(\B|.)*` in `aaa`, `(a*b??)+` in
  `ab` and `(.*?)*a` in a space and `aa`; `(|a)+` in `a`, where their
  first match is the same and the lists of the ends are not; `(|a)?` in
  `a`, which matches the empty stretch in both; a regular expression in
  which no repetition repeats a part that can match the empty stretch,
  where the lists are the same; `(a|^){2}b`, `(a|^){2,}b`,
  `(a|^){2,3}b` and `(a|^){1,2}b` in `ab`, which match as two copies do,
  with the start of the text for the first copy; and the empty text,
  where the assertion for a boundary of a class does not hold and its
  negation does.  For the `:rejecting` order and the repetition with
  numbers of the abstract syntax: `(\B|a)+` in `aa`, and
  `(\B|a)(\B|a)*` with the second part as the repetition with the
  numbers 0 and none, which has the whole text in the `:rejecting` order
  and the first letter in the two others; `(|a)?`, `(|a){0,2}`, `(|a)*`
  and `(|a)+` in `a`, which match the letter in the `:rejecting` order
  and the empty stretch in the two others, and `(|a){2}`, which matches
  the empty stretch in the three; the three patterns above with
  repetitions with numbers, on which the `:rejecting` order has the first
  match of the `:passing` order; the regular expressions that
  repetitions with numbers stand for, one of them with a least number
  above the greatest; `a{2,3}` in the relation of the matches; a
  repetition with numbers inside another, for the check of the empty
  stretch and for the depth; `(|a)?` and `(|a)+`, for the check that no
  `X+` repeats a part that can match the empty stretch, which holds of
  the first only; `(ab|a){1,2}b*` in `ababb`, which passes the check
  that no repetition, with numbers or not, repeats such a part, and
  whose ends are the same list in the three orders; the four patterns
  `(a|^){2}b` to `(a|^){1,2}b` in `ab`, which match the whole text in the
  three orders as repetitions with numbers too; that check for `(|a)?`,
  which fails it as a repetition with numbers and passes it as a
  choice, for `(a|^){2}b`, which fails it though the three orders agree
  on it, and for three more regular expressions; and the search for
  `(ab|a){1,2}?b*` in a space and `ababb`, which finds the same match in
  the three orders and with `regular-expression-search`.
- `string-classes`: examples of the character classes with strings.
  The class `[a-m\q{ch|chh|rr|}...]` of UTS #18, Section 2.2.1, with a
  range of Greek letters: its strings, its regular expression, which is
  the alternation that the section gives, and its first match in `chhx`,
  which is `chh` in the three named orders, where `(ch|chh)` finds `ch`;
  a string of one code point in `\q{...}`, which is that code point; the
  order of the strings by length.  The seven properties of strings:
  strings that each has and has not, names that match loosely, a name
  that is not known, `RGI_Emoji` without three flags,
  `[\p{Basic_Emoji}&&\p{any}]`, and the first match of `\p{RGI_Emoji}`
  in a text with a family of five code points, which is the five and
  not the first.  The complement: `[^\p{RGI_Emoji}]`, which has `a` and
  not `ab`, and the example `[\P{Script=Greek}&&\P{Basic_Emoji}]` of
  UTS #18, Section 1.3, which with the full complement in the place of
  `\P` is not valid.  The five examples of Annex D with a full
  complement; the sixteen rows of its table of the operations on two
  enhanced sets, with its examples; and the first row of the symmetric
  difference, whose columns for the set and the flag do not give the
  result of its example (see "Issues found in the specifications and in
  other software").
- `regular-expression-ordered-captures`: examples of the captures in
  the three named orders.  `(?:(a)|b)*` in `ab`, where the group has the
  letter `a` in the first two orders and no capture in the `:rejecting`
  order, and in `ba`, where it has the letter in the three; `(a(b)?)+`
  in `aba`, where the second group has `b` in the first two orders and
  no capture in the third; two examples of the notes of ECMA-262,
  `(a*)*` in `b` and `(z)((a+)?(b+)?(c))*` in `zaacbbbcac`, whose groups
  have in the `:rejecting` order what the notes say, and whose fourth
  group has `bbb` in the two others; `((a)|b){2}` in `ab`; a repetition
  that is not made, which keeps the captures; a choice, whose captures
  are those of the alternative that matched; `(?:b|(a))*` in `ab`,
  whose captures are those of `(?:(a)|b)*`; `(?:(^)|a)+b` in `ab`,
  whose group has no capture in the `:ending` order, where the same
  with `X` followed by `X*` in place of `X+` has the empty stretch at
  0; `(?:b|^){0}a` in the text of a space and `a`, in which the three
  orders find the letter; the numbers of the groups of a regular
  expression and a list of captures without those of some groups; and
  the first match with captures, which is the first match.
- `regular-expression-match-iterations`: the three named iterations
  over the matches of a text.  The two examples of the topic: `a*` in
  `baaac`, where the `:skipping` iteration does not have the empty
  stretch after the three letters, and `|a` in `a`, where the
  `:retrying` iteration has the letter after the empty stretch at 0.
  `a|` in `a`; `a*|b` in `aab`, on which the three lists differ; the
  lazy `a??` in `aa`; `a+`, which cannot match the empty stretch, with
  one list for the three; a text without a match, and the empty text.
  The check of the order on a list that overlaps and on a list with
  the same empty stretch twice, and a list without its empty stretches
  that start where the stretch before ends.  And the theorems,
  evaluated for eight regular expressions on the 364 texts of at most
  five characters among `a`, `b` and the space, in the three orders
  and in each version: the lists are in order, the list of the
  `:skipping` iteration is that of the `:advancing` iteration without
  those empty stretches, and the three lists are the same for the
  regular expressions that cannot match the empty stretch.
- `regular-expressions`: examples of each function of the books about
  UTS #18.  The number of code points of each of the thirteen
  compatibility properties, in both variants and in each version, which
  were computed from the files of the Unicode Character Database with a
  script that is not part of the library (for example, 144,667, 149,366
  and 162,226 for `word`); the ASCII characters of the properties; code
  points that have and that do not have each property, among them a
  digit that is not an ASCII digit, a symbol that is punctuation in the
  POSIX Compatible variant only, a symbol that is alphabetic, a
  surrogate and an unassigned code point; the code points that match
  without regard to case, with the classes of four, with U+0130 and
  U+0131, which match only themselves, and with U+1DF95, which matches
  U+00DF from 18.0.0; the closure of sets under case; strings that
  match; and newline sequences and logical lines, with the carriage
  return and the line feed in both orders.
- `bidi-confinement`: the theorem that a plain text whose segments are
  guarded is confined, checked by running the algorithm on every text of
  one to four characters over sixteen characters (one for each of the
  twelve bidirectional classes that a plain text can have, and two kinds
  of paired brackets), with every way of cutting the text: 435,434 cases
  with guarded segments at length four, all confined.  Lengths one to
  three are run for the three versions and length four for 17.0.0; the
  sixteen characters have the same properties in the three.  Then
  examples: for each of the conditions, a text that fails it and is not
  confined; and a confined text one of whose segments is not displayed as
  it would be alone.  The same check at length five, 12,592,378 cases
  with guarded segments and none that is not confined, was run once, on
  2026-11-23, outside the certified books.
- `bidi-self-contained`: the two theorems about a plain text whose
  segments are self-contained, checked by running the algorithm on the
  same texts, with the same ways of cutting them, as `bidi-confinement`:
  434,252 cases with self-contained segments at length four (1,182 fewer
  than with guarded segments), and in each of them the levels and the
  display of the text are those of the segments alone.  Lengths one to
  three are run for the three versions and length four for 17.0.0.  Then
  examples: a text whose segments are self-contained; and, for each of
  the two conditions added to those on guarded segments, a text that
  fails only that one and has a segment that is not displayed as it is
  alone (for the second, 63 opening parentheses come first).  The same
  check at length five, 12,521,266 cases with self-contained segments and
  none that differs, was run once, on 2026-11-24, outside the certified
  books.
- `bidi-rule`: examples of the Bidi Rule (labels that satisfy it, labels
  that fail each of its six conditions, domain names); the two pairs of
  labels that satisfy the rule and are displayed alike, one with a
  character of class `ET` and one with a character of class `BN`;
  examples of the wide rule, and for each of its conditions two names
  that are displayed alike and that the condition keeps apart.  Then the
  search.  It takes every list of up to five characters from a small set,
  keeps the lists that are right-to-left labels satisfying a rule,
  displays each one and compares the displays.  For the strict rule the
  set has thirteen characters (two letters of class `R` and one of class
  `AL`, two digits of class `EN` and two of class `AN`, the hyphen, the
  comma, the asterisk, the two parentheses and a Hebrew point): 36,543
  labels of five characters and 3,474 shorter ones, none displayed like
  another, in a paragraph of either direction.  For the wide rule it has
  sixteen (those, the percent sign, `<` and `>`): 297,633 names of five
  characters and 20,742 shorter ones, none displayed like another in a
  paragraph from left to right.  For the Bidi Rule as it is written, with
  the percent sign added to the thirteen characters, 16 labels of five
  characters are displayed like another; with U+200C added, 36 labels of
  four characters are.  Two more searches have letters of class `L` in
  the set and compare the left-to-right labels and the right-to-left
  ones together: 10,728 labels of five characters for the strict rule,
  in each direction, and 90,351 names for the wide rule, none displayed
  like another.  The searches at six characters were run once, on
  2026-11-24, outside the certified books: 416,724 labels for the strict
  rule in each direction and 4,437,669 names for the wide rule, and with
  the letters of class `L` 85,486 labels and 816,451 names; none
  displayed like another.  The searches were written before the proofs,
  and are kept as tests of the rules and of the algorithm.
- `bidi-rule-display`: examples of the display of a name computed
  without the rules of the algorithm (`bidi-name-display`) and of the way
  back (`bidi-name-read`): numbers,
  separators after a Hebrew and after an Arabic letter, a mirrored
  character, bracket pairs with and without a digit inside, brackets that
  do not match, marks.  Examples of names that do not satisfy the wide
  rule and that the algorithm displays in another way, one for each of
  three conditions; and two names with both kinds of digits that are
  displayed alike.  Then the search: for every name of up to five
  characters that satisfies the wide rule, the display of
  `bidi-name-display` is the display of the algorithm in a paragraph from
  left to right, and the way back gives the name (the search was written
  before the proofs, and is kept as a test of the functions).  Five
  examples of the levels (`bidi-name-levels`) and of the classes after
  the weak rules (`bidi-clusters-weak-classes`), each compared with the
  algorithm.  Seven labels that satisfy the strict rule, four
  right-to-left and three left-to-right, each displayed in a paragraph
  from left to right, in one from right to left and in one that takes its
  direction from the label, with its levels in a paragraph from right to
  left; and a name that satisfies the wide rule only, with its levels
  and its display in a paragraph from right to left.  The search goes
  through the 318,375 right-to-left
  names over the sixteen characters of the search for the wide rule,
  through the 101,423 names of both kinds over the twelve characters
  with letters of class `L`, and through 41,262 right-to-left names over
  eleven characters with two kinds of brackets; none fails.  The same
  checks at six characters were run once, on 2026-11-25, outside the
  certified books: 4,437,669, 816,451 and 394,108 names, and none fails.

- `names`: examples of the three kinds of names, of the code points
  without a name, of loose matching, with the examples of UAX #44, and
  of the functions from a name to its code point; the short names of
  nine code points, and the ranges of the code points with a short
  name: two jamo for `G`, and all but 66 code points for the empty
  one.  Then, for each
  version, three checks on whole sets of code points.  The rule for the
  names of the Hangul syllables gives the 11,172 names that
  `DerivedName.txt` lists for them.  The number of code points with a name
  is 154,998 for 16.0.0, 159,801 for 17.0.0 and 172,808 for 18.0.0: the
  listed names, the Hangul syllables, and the ranges of the names that
  end in the code point, with no code point counted twice.  And the
  characters that loose matching ignores as white space are, among the
  first 256 code points, those that have `White_Space`.
- `name-aliases`: examples of the aliases of code points, with their
  types, and of the functions from an alias, or from a name or an alias,
  to its code point, exactly and by loose matching.  Then, for each
  version, the number of aliases of each type: 35 corrections in 16.0.0
  and 39 in the other two, 84 of type control, 1 alternate, 3 of type
  figment and 354 abbreviations.
- `numeric`: examples of `Numeric_Type` and `Numeric_Value`: decimal
  digits, digits that are not decimal, fractions, the value below zero,
  Roman, Tamil, cuneiform and Mayan numbers, ideographs, and the code
  points whose type or value is not the same in two versions.  Then, for
  each version, the number of code points of each type: 760 of type
  `Decimal` in 16.0.0 and 770 in the other two; 128 of type `Digit`;
  1,114, 1,125 and 1,450 of type `Numeric`.  No code point has the
  value 5/3, the fraction of the example of rule UAX44-LM1.
- `decomposition-type`: for each kind of mapping, a code point with its
  tag and its mapping as `UnicodeData.txt` writes them; a Hangul
  syllable; and, for each version, the number of code points of each of
  the eighteen types, which add up to the number of code points.
- `property-aliases`: the numbers of lines of the two files of aliases
  and of the values of four properties, in each version; properties
  found exactly and loosely, among them one with three aliases and one
  that is new in 18.0.0; values of enumerated and binary properties,
  with the lines of `Canonical_Combining_Class`, which start with a
  number; values that are new in a version; the rule for an initial
  `is`, with the two values whose alias is `IS`; and numerals: the
  examples of rule UAX44-LM1, a negative number, `1.666667`, which is
  not 5/3, and fourteen strings that are not numerals.
- `named-sequences`: examples of the three functions on named sequences,
  with strings that are not names and a sequence that is canonically
  equivalent to a named one; the 461 named sequences of each version
  are 424 of two code points, 24 of three and 13 of four.  Examples of
  case pairs and of pairs that are not: the sharp S, the dotted and the
  dotless I, a titlecase letter, the final sigma, and the two pairs that
  17.0.0 and 18.0.0 add for a small letter that was assigned before.
- `code-point-types`: examples of each basic type, and, for each
  version, the number of code points of each type, counted on the
  ranges: 65 control codes, 137,468 private-use code points, 2,048
  surrogates, 66 noncharacters and 172 format characters in every
  version; 154,826 graphic characters in 16.0.0, 159,629 in 17.0.0 and
  172,636 in 18.0.0; and the rest reserved.
- `code-point-labels`: examples of the labels of the five types that have
  them, of the name or label of a code point, and of the functions from
  a label to its code point; among them the strings that are not labels
  because of the number of their digits or of their type, and the two
  aliases, `PRIVATE USE-1` and `PRIVATE USE-2`, whose keys for loose
  matching look like those of labels.
- `encodings`: the code units of the scalar values at the ends of the
  rows of Table 3-5 and of the code points of Table 3-4, in UTF-16 and
  UTF-32; well-formed and ill-formed code unit sequences and what the
  decoders give for them; the byte sequences of every row of Tables 3-12
  and 3-13; the byte order marks; bytes after the last whole code unit,
  which are ignored; and the two code units that do not come back when
  they are serialized without a byte order mark.  The examples of D89,
  D90, D91 and D96 to D101 are theorems of the books themselves.  For
  UTF-8: the decoding of the bytes of the scalar values at the ends of the
  rows of Table 3-7, of the examples of D86, D92, the text of Table 3-7
  and Section 3.9.5, and of Tables 3-8 to 3-11, the examples of U+FFFD
  Substitution of Maximal Subparts.

Certifying the conformance test of normalization takes about four
seconds per version, and the quick-check test about three and a half.
The two conformance tests of the bidirectional algorithm take about
fourteen seconds and about ten, most of the first to read and parse the
three files `BidiTest.txt` of 8.0 MB each, the confinement test about
seven seconds, the test of self-contained segments about nine and a half,
the test of the Bidi Rule about fourteen and the test of the display of
names about thirteen.  The test of `emoji-test.txt` takes about five
seconds.

The lines of the test cases of `BidiTest.txt` are the same in Unicode
16.0.0, 17.0.0 and 18.0.0, which `bidi-test` checks.  The rules of UAX #9
are also the same in the three versions (revisions 50, 51 and 52 of
UAX #9 differ in their explanations), so the algorithm is defined once,
and a version comes in only through the properties of the code points.

### Comparison with independent implementations (`validation/`)

The results of the library on **every code point** (not samples) were
compared with implementations of the *same* version of Unicode.
`validation/dump.lisp` writes, for each of the 1,114,112 code points, its
`XID_Start`, `XID_Continue`, `Pattern_White_Space`, `Bidi_Control`,
explicit formatting class, `Canonical_Combining_Class`,
`Decomposition_Mapping`, the NFD, NFC, NFKD and NFKC forms of the code
point alone, its `General_Category`, and whether it has each of
`Default_Ignorable_Code_Point`, `Variation_Selector`, `Join_Control`,
`Noncharacter_Code_Point`, `Deprecated`, `Prepended_Concatenation_Mark` and
`Pattern_Syntax`; the oracles write the same from other implementations,
and `validation/compare.py` compares the files.  A second file, with 97,080
pairs of code points (every first of a composing pair with every second of a
composing pair, Hangul included), compares composition and the NFC form of
each pair.  A third file compares the Stream-Safe Text Process on sequences
of code points, a fourth file the quick check of a list of code
points, and a fifth file the named sequences: see below.

Run on 2026-11-13, with ACL2 at commit `3ccb342c8` (SBCL 2.6.1):

| | Unicode 16.0.0 | Unicode 17.0.0 |
|---|---|---|
| `XID_Start`, `XID_Continue` | `unicode-xid` 0.2.6; `unicode-ident` 1.0.18; `regex-syntax` 0.8.5; rustc's lexer (`ra-ap-rustc_lexer` 0.145.0); Python 3.14.6; Python `regex` 2025.9.18 | `unicode-ident` 1.0.22; rustc's lexer (`ra-ap-rustc_lexer` 0.146.0); Python 3.15.0b4; Python `regex` 2026.1.15 |
| `Pattern_White_Space` | `regex-syntax`; rustc's lexer; Python `regex` | rustc's lexer; Python `regex` |
| `Bidi_Control` | `regex-syntax`; Python `regex` | Python `regex` |
| Explicit formatting classes | Python | Python |
| `Canonical_Combining_Class` | `unicode-normalization` 0.1.24; Python | `unicode-normalization` 0.1.25; Python |
| `Decomposition_Mapping` | Python | Python |
| NFD, NFC, NFKD, NFKC of each code point | `unicode-normalization`; Python | `unicode-normalization`; Python |
| Composition and NFC of 97,080 pairs | `unicode-normalization`; Python | `unicode-normalization`; Python |
| **Differences** | **none** | **none** |

Notes:

- The crates for 17.0.0 are the versions in the `Cargo.lock` of rustc 1.97.0.
  There is no release of `unicode-xid` or `regex-syntax` for 17.0.0.
- The Rust oracle cannot say anything about the 2,048 surrogates, which are
  not Rust `char`s; Python covers them.
- Each oracle checks that it implements the requested version and stops
  otherwise.  The Python `regex` module does not say which version its
  tables are for; the oracle infers it from two code points (see
  `XID_START_PROBES` in `validation/python-oracle.py`).
- Python's `unicodedata.decomposition` returns the full decomposition of a
  Hangul syllable, where the `Decomposition_Mapping` of the standard is a
  pair; for the Hangul syllables that column is compared with NFD instead.
- As a control, comparing the 16.0.0 output of the library with the 17.0.0
  oracle reports 4,647 code points that differ in `XID_Start`.
- Unicode 18.0.0 was compared in the same way, on 2026-11-14, with
  `unicode-ident` 1.0.27, `unicode-normalization` 0.1.26 and rustc's lexer
  (`ra-ap-rustc_lexer` 0.184.0), with no differences.  No Python has
  Unicode 18.0.0; for that version `Bidi_Control`, the explicit
  formatting classes and `Decomposition_Mapping` are compared with ICU
  and with the Python module `unicodedata2`, below.

`General_Category` and seven binary properties were compared on
2026-11-19, for every code point, and the comparisons above were run again
on that day:

- `General_Category`: with `unicode-properties` 0.1.3 for 16.0.0, 0.1.4 for
  17.0.0 and 0.1.5 for 18.0.0 (the versions that rustc's lexer is built
  with, which checks that they are for the same version of Unicode as
  `unicode-ident`); and with Python 3.14.6 for 16.0.0 and Python 3.15.0b4
  for 17.0.0, which also cover the surrogates.  No differences.
- `Default_Ignorable_Code_Point`, `Variation_Selector`, `Join_Control`,
  `Noncharacter_Code_Point`, `Deprecated`, `Prepended_Concatenation_Mark`
  and `Pattern_Syntax`: with `regex-syntax` 0.8.5, for 16.0.0.  No
  differences.  There is no release of `regex-syntax` for the later
  versions, and the Python `regex` module was not installed for this run.
  But each of these seven tables is the same in 16.0.0, 17.0.0 and 18.0.0,
  as evaluating `(equal (deprecated-ranges (version-v16.0.0))
  (deprecated-ranges (version-v17.0.0)))` and the like shows, so the
  comparison for 16.0.0 covers the three versions.  They are also
  compared with ICU for each version, below.
- The generator also checks `General_Category` of every code point, as
  read from `extracted/DerivedGeneralCategory.txt`, against field 2 of
  `UnicodeData.txt`.

The Stream-Safe Text Process was compared, on 2026-11-19, with the
`stream_safe` iterator of `unicode-normalization` (0.1.24, 0.1.25 and 0.1.26
for the three versions).  `validation/dump.lisp` writes what
`stream-safe-process` gives for three sequences for each code point whose
compatibility decomposition has a non-starter (the code point 35 times; 29
combining acute accents, the code point, and 3 more accents; and the code
point 16 times between two letters, and once more), and for five other
sequences: 6,275 sequences for 16.0.0, 6,377 for 17.0.0 and 6,479 for
18.0.0.  The process inserts U+034F in 1,885 of the sequences for 16.0.0.
No differences.

The quick check of a list of code points was compared, on 2026-11-30,
with the functions `is_nfd_quick`, `is_nfc_quick`, `is_nfkd_quick` and
`is_nfkc_quick` of `unicode-normalization` (the same three releases), which
answer Yes, No or Maybe from that crate's own tables.
`validation/dump.lisp` writes the four answers of the library for four
sequences for each code point that is not a starter or that has a quick
check value other than Yes (the code point alone; U+0301 COMBINING ACUTE
ACCENT and the code point; the code point and U+0316 COMBINING GRAVE
ACCENT BELOW; and the letter `a`, the code point and U+0301), and for nine
other sequences: 72,393 sequences for 16.0.0, 72,533 for 17.0.0 and
72,941 for 18.0.0, each with four answers.  Of the 289,572 answers for
16.0.0, 80,162 are Yes, 149,530 are No and 59,880 are Maybe.  No
differences.  This comparison matters for the answer Maybe, about which
the theorems say nothing.

The definitions and theorems of `composing-pairs`, `normalization-inert`,
`normalization-members` and `normalization-substrings` are statements
about the normalization functions, proved in the library; nothing is
compared for them.

The properties of identifiers, scripts, bidirectional classes, emoji and
digits were compared on 2026-11-20, for every code point
(`validation/dump.lisp` writes sixteen more columns), and the comparisons
above of every code point were run again on that day.  No differences:

- `Script` and `Script_Extensions`: with `unicode-script` 0.5.7 for
  16.0.0, 0.5.8 for 17.0.0 and 0.5.9 for 18.0.0.  (The crate has no code
  for the script `Unknown`; the oracle writes `Zzzz` for it.)
- `Bidi_Class`: with `unicode-bidi` 0.3.18 for 16.0.0, on the 292,531
  assigned code points that are not surrogates; with Python 3.14.6 for
  16.0.0, on the 294,579 assigned code points (Python 3.14 has no value
  for the others); and with Python 3.15.0b4 for 17.0.0, on every code
  point: that Python gives the unassigned code points the default values
  of the standard.  The unassigned code points are not compared with
  `unicode-bidi`, which does not follow the defaults of
  `extracted/DerivedBidiClass.txt` everywhere: it has L for the 3,835
  unassigned code points whose default is BN, and R for 135 of the 293
  whose default is AL.  There is no release of `unicode-bidi` for the
  later versions; for 18.0.0 `Bidi_Class` is compared with ICU and with
  `unicodedata2`, below.  The generator checks, for the three versions, the
  `Bidi_Class` of every code point that `UnicodeData.txt` lists against
  field 4 of that file.
- `Identifier_Status`: with `unicode-security` 0.1.2 for 16.0.0 and 0.1.3
  for 18.0.0.  There is no release of it for 17.0.0, whose table differs
  from that of 18.0.0 in one code point; for 17.0.0 the property is
  compared with ICU, below.
- The potential mixed-script confusables
  (`potential-mixed-script-confusable-p`): with
  `is_potential_mixed_script_confusable_char` of `unicode-security` 0.1.2
  for 16.0.0 and 0.1.3 for 18.0.0 (418 and 488 code points).  For
  17.0.0, which has 458, there is no release to compare with; the rules
  that compute the set are the same in the three versions.
- `Emoji`, `Emoji_Presentation`, `Emoji_Modifier`, `Emoji_Modifier_Base`
  and `Emoji_Component`: with the emoji status of `unicode-properties`
  (0.1.3, 0.1.4 and 0.1.5 for the three versions), which is one of nine
  values according to which of these five properties a code point has
  (the table `EMOJI_STATUS` of `validation/compare.py`).
- `ID_Start`, `ID_Continue`, the five emoji properties just listed,
  `Extended_Pictographic` and `Regional_Indicator`: with `regex-syntax`
  0.8.5, for 16.0.0.  For the later versions, `ID_Start` and `ID_Continue`
  are proved to be what UAX #31 derives from `General_Category`, which is
  compared, and to differ from `XID_Start` and `XID_Continue`, which are
  compared, in the same code points as in 16.0.0; `Regional_Indicator` is
  proved to be the same code points; `Extended_Pictographic` of 17.0.0 and
  18.0.0 is compared with ICU, below.
- The values of the decimal digits: with `unicodedata.decimal` of Python
  3.14.6 for 16.0.0 and of Python 3.15.0b4 for 17.0.0.  For 18.0.0 they
  are compared with ICU and with `unicodedata2`, below.  The library
  proves, for each version, that the decimal digits are the code points
  of category `Nd`, and that they come in runs of ten with the values 0
  to 9.
- As a control, comparing the 17.0.0 output of the library with the
  18.0.0 oracle reports 13,007 code points that differ in `Script`, 9 in
  emoji status, and 1 in `Identifier_Status`.
- `Numeric_Type`, `Numeric_Value`, `Bidi_Mirrored` and
  `Decomposition_Type` (the columns `nt`, `nv`, `bidim` and `dt`), for
  every code point, on 2026-12-09: with Python 3.14.6 for 16.0.0 and
  Python 3.15.0b4 for 17.0.0, with `unicodedata2` 18.0.0 (in Python
  3.13.18) for 18.0.0, and with ICU 76.1, 78.3 and 79.1 for the three
  versions.  No differences.  From Python, the type is read from which of
  `unicodedata.decimal`, `unicodedata.digit` and `unicodedata.numeric`
  give a value, the value from `unicodedata.numeric`, `Bidi_Mirrored`
  from `unicodedata.mirrored`, and the decomposition type from the tag
  that `unicodedata.decomposition` gives.  From ICU, they are
  `u_getIntPropertyValue` for the two types, `u_getNumericValue`, and
  the set of the binary property.  Python and ICU give the numeric value
  as a floating point number, which the oracles turn back into a
  fraction; the library has the fraction.  The other columns of these
  oracles were compared again in the same runs, with no differences.
- `Soft_Dotted` and `Ideographic` (the columns `sd` and `ideo`), for
  every code point, on 2026-12-10: with ICU 76.1, 78.3 and 79.1 for the
  three versions, from the sets of the two binary properties.  No
  differences.  The other columns of the ICU oracle were compared again
  in the same runs, with no differences.
- Eighteen more binary properties, for every code point, on 2026-12-10:
  `ASCII_Hex_Digit`, `Hex_Digit`, `Dash`, `Hyphen`, `Quotation_Mark`,
  `Terminal_Punctuation`, `Sentence_Terminal`, `Diacritic`, `Extender`,
  `Unified_Ideograph`, `Radical`, `IDS_Unary_Operator`,
  `IDS_Binary_Operator`, `IDS_Trinary_Operator`,
  `Logical_Order_Exception`, `Modifier_Combining_Mark`, `Math` and
  `Grapheme_Base` (the columns `ahex`, `hex`, `dash`, `hyphen`, `qmark`,
  `term`, `sterm`, `dia`, `ext`, `uideo`, `radical`, `idsun`, `idsbin`,
  `idstri`, `loe`, `mcm`, `math` and `gbase`), with ICU 76.1, 78.3 and
  79.1 for the three versions, from the sets of the binary properties.
  No differences.  The other columns of the ICU oracle were compared
  again in the same runs, with no differences.  As a control, the
  columns of 17.0.0 were compared with ICU 79.1, which has 18.0.0:
  `Terminal_Punctuation` and `Sentence_Terminal` differ on 2 code
  points, `Diacritic` on 87, `Extender` and `Unified_Ideograph` on 1,
  `Modifier_Combining_Mark` on 3, `Math` on 62 and `Grapheme_Base` on
  12,970, which are the differences of the sizes of the properties in
  the two versions, and the ten other columns do not differ.
  ICU has no property named `Other_Math` or
  `Other_Default_Ignorable_Code_Point` (`u_getPropertyEnum` gives none);
  those two are compared only through `Math` and
  `Default_Ignorable_Code_Point`, which the library proves to be
  derived from them.
- The named sequences: `validation/dump.lisp` writes the 461 of each
  version, and the Python oracle checks that `unicodedata.lookup` gives
  the sequence of each name; with the same three interpreters, on
  2026-12-09.  No differences.  ICU has no function for them.

`Block` and `Identifier_Type` are compared with ICU, below, and with
nothing else; the identifier types are also proved to agree with the
identifier status.  Not compared with another implementation, in any
version: `Other_ID_Start`, `Other_ID_Continue`, `ID_Compat_Math_Start`
and `ID_Compat_Math_Continue`.  What the library has about them is the
data files and the theorems: they are proved to be short lists of code
points, which the documentation shows.

`White_Space` was compared on 2026-11-20, for every code point but the
surrogates (`validation/dump.lisp` writes one more column for it), with
`char::is_whitespace` of the Rust standard library in the oracle of each
version, and for 16.0.0 also with `regex-syntax`; the comparisons above
of every code point were run again.  No differences.  The standard
library has its own tables, for the version of Unicode of the toolchain
that builds the oracle (rustc 1.97.0); the property is the same in
the three supported versions.

The properties of letters and of case were compared on 2026-12-04, for
every code point (`validation/dump.lisp` writes six more columns:
`Alphabetic`, `Lowercase`, `Uppercase`, `Cased`, `Case_Ignorable` and
`Word_Break`), with ICU for the three versions (below), and for 17.0.0
also with the standard library of Rust 1.97.0, whose version of Unicode
is 17.0.0: `char::is_alphabetic`, `char::is_lowercase` and
`char::is_uppercase` with the three properties, and
`char::is_alphanumeric`, `char::is_numeric` and `char::is_control` with
what the documentation of the standard library says that they test
(`Alphabetic` or one of the values `Nd`, `Nl` and `No` of
`General_Category`; one of those three values; the value `Cc`).  The Rust
oracle writes these six columns only when `char::UNICODE_VERSION` is the
version compared.  The comparisons above of every code point were run
again.  No differences.

The case mappings and the properties of case detection were compared on
2026-12-06, for every code point (`validation/dump.lisp` writes ten more
columns: the three simple case mappings, the three full case mappings,
`Changes_When_Lowercased`, `Changes_When_Uppercased`,
`Changes_When_Titlecased` and `Changes_When_Casemapped`):

- With ICU for the three versions, all ten columns: `u_toupper`,
  `u_tolower` and `u_totitle` for the simple mappings; `u_strToUpper` and
  `u_strToLower`, for the root locale, on the code point alone, for the
  full uppercase and lowercase mappings; and `ucasemap_toTitle` on the
  code point alone, with the options that map it by its
  `Titlecase_Mapping` whether it is cased or not
  (`U_TITLECASE_NO_BREAK_ADJUSTMENT` and `U_TITLECASE_NO_LOWERCASE`), for
  the full titlecase mapping.
- For 16.0.0, with `regex-syntax` 0.8.5 for the four properties, and with
  `str.upper`, `str.lower` and `str.title` of Python 3.14.6 on the code
  point alone for the three full mappings.
- For 17.0.0, with the same functions of Python 3.15.0b4, and with
  `char::to_uppercase` and `char::to_lowercase` of the standard library of
  Rust 1.97.0 for the full uppercase and lowercase mappings.

The comparisons above of every code point were run again.  No
differences.

The case foldings and `Changes_When_Casefolded` were compared on
2026-12-06, for every code point (`validation/dump.lisp` writes three
more columns: `Simple_Case_Folding`, `Case_Folding` and
`Changes_When_Casefolded`): with ICU for the three versions, all three
columns (`u_foldCase` for the simple case folding, `u_strFoldCase` on the
code point alone for the full one, both with the option
`U_FOLD_CASE_DEFAULT`, which leaves out the Turkic foldings); and with
`str.casefold` of Python 3.14.6 for 16.0.0 and of Python 3.15.0b4 for
17.0.0, on the code point alone, for `Case_Folding`.  The case folding of
a string is that of its characters one after another, so comparing the
code points alone compares it.  The comparisons above with ICU and
Python were run again.  No differences.

`East_Asian_Width`, the class `AI` of `Line_Break` and the widths of the
characters on a display were compared on 2026-12-06, for every code point
(`validation/dump.lisp` writes four more columns: the value of
`East_Asian_Width`, whether `Line_Break` is `AI`, and the width outside
and in an East Asian context): `East_Asian_Width` and `Line_Break` with
ICU 76.1, 78.3 and 79.1 (`u_getIntPropertyValue`), and
`East_Asian_Width` with `unicodedata.east_asian_width` of Python 3.14.6
and 3.15.0b4 for 16.0.0 and 17.0.0; the widths with
`UnicodeWidthChar::width` and `width_cjk` of the Rust crate
`unicode-width` 0.2.1, 0.2.2 and 0.2.3 for the three versions.  The
comparisons above with Rust, ICU and Python were run again.  No
differences.  Version 0.2.3 of the crate gives U+FF9E HALFWIDTH KATAKANA
VOICED SOUND MARK and U+FF9F HALFWIDTH KATAKANA SEMI-VOICED SOUND MARK one
column, and the earlier versions none, as their documentation says; the
library follows each, by version (see the documentation topic
`display-width`).

The widths of strings were compared on 2026-12-11 with the methods
`width` and `width_cjk` of `UnicodeWidthStr` of the crate `unicode-width`,
versions 0.2.1, 0.2.2 and 0.2.3 for the three versions, by the program
in `validation/rust-string-widths` and the book
`validation/compare-string-widths`.  The program writes 35 strings, one
for each kind of sequence whose width is not the sum of the widths of
its characters; seven strings with one of seven code points between
U+003C and U+0338; and then strings of one to six pieces, where a piece
is one of the 35 strings or one of 123 code points that the rules of the
crate name or that stand for a class of them.  It writes each string
with its two widths.  On the 35 strings and 200,000 random strings, for
each of the three versions and in both contexts, the widths of the
library are those of the crate.  On the seven strings the library gives
2 in an East Asian context and the crate 3 (see "Issues found in the
specifications and in other software").  As a control, the widths of
version 0.2.1 are not those of the library for 17.0.0 on 4,484 of the
strings, and those of version 0.2.2 are not those of the library for
18.0.0 on 4,298.  To repeat this:

```
cert.pl validation/compare-string-widths
(cd validation/rust-string-widths/v16.0.0 &&
 cargo run --release -- 200000 31) > /tmp/widths-16.lsp
(cd validation/rust-string-widths/v17.0.0 &&
 cargo run --release -- 200000 31) > /tmp/widths-17.lsp
(cd validation/rust-string-widths/v18.0.0 &&
 cargo run --release -- 200000 31) > /tmp/widths-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-string-widths")
(in-package "UNICODE")
(compare-string-widths (version-v16.0.0) "/tmp/widths-16.lsp" state)
(compare-string-widths (version-v17.0.0) "/tmp/widths-17.lsp" state)
(compare-string-widths (version-v18.0.0) "/tmp/widths-18.lsp" state)
```

The case conversions of ICU4X were compared on 2026-12-11 with the crate
`icu_casemap`, by the program in `validation/icu4x-case-conversions` and
the book `validation/compare-icu-case-conversions`: version 2.4.0 of the
crate for 18.0.0, 2.3.0 for 17.0.0, and 2.0.1 for 16.0.0, which is the
newest version with data for that version of Unicode.  The crate does
not say which version of Unicode its data are for; the program checks
the simple case mappings of U+A7CE and U+0277, which are new in 17.0.0
and in 18.0.0, and stops if they are not as in the version that it is
asked for.  It writes, with what the crate gives:

- for every code point except the surrogates, which a string of Rust
  cannot have: the five simple mappings (`simple_lowercase`,
  `simple_uppercase`, `simple_titlecase`, `simple_fold` and
  `simple_fold_turkic`); the uppercase, the lowercase and the titlecase
  of the string that has that code point alone, in each of seven
  languages (none, Lithuanian, Turkish, Azerbaijani, Greek, Dutch and
  Armenian); and its case closure (`add_case_closure_to`);
- the uppercase for Greek of every string of one to four of 19 code
  points (Greek vowels and other letters, without and with diacritics,
  the diacritics themselves, a cased letter, a space and an apostrophe):
  137,560 strings;
- the titlecase for Dutch of every string of one to four of 11 code
  points (the letters I and J, without and with an acute accent, the
  acute and the grave accent, and three others), with each of the six
  combinations of the two options: 16,104 strings;
- every operation (uppercase, lowercase, the six titlecases, `fold` and
  `fold_turkic`) on every string of one to three of 7 code points, for
  Armenian and for no language, and of 15 code points, for Lithuanian,
  Turkish and Azerbaijani: 399 and 3,615 strings;
- every operation on 20,000 strings of one to eight of 159 code points,
  drawn at random, each in one of the seven languages;
- the case closure of 2,813 strings (`add_string_case_closure_to`):
  every full case folding that has more than one code point, that
  folding without its last code point, with one more letter, and in
  uppercase, and the random strings of one and two code points.

That makes 553,427 cases of strings, the simple mappings and the case
closures of 1,112,064 code points, and 7,784,448 conversions of one code
point in a language.  The program also checks that the titlecase without
the data of `General_Category`
(`titlecase_segment_with_only_case_data`) is the titlecase with the
adjustment to the first cased character.

For 17.0.0 and for 18.0.0, the library gives what the crate gives in
every case, with two exceptions in the case closures, which are in
"Issues found in the specifications and in other software": for 50 code
points the closure of the crate has the code point itself, and for the
73 strings that are full case foldings it has the string itself; the
book counts these apart and compares the rest of each closure.  For
16.0.0 there are the same exceptions, and 983 of the 113,766 titlecases
for Dutch are different: `icu_casemap` 2.0.1 leaves the letter J as it
is when the rest of the segment is not made lowercase (971 cases), and
takes U+00ED or U+00CD followed by U+0301 for the I of an IJ whose J has
U+0301 (12 cases).  Version 2.3.0 of the crate changed both (its
changelog has the first), and the library follows 2.3.0 and 2.4.0;
versions 2.1.0 and 2.2.0, whose data are for 17.0.0, do as 2.0.1 in the
first.  As a check that the comparison can fail, the library for 17.0.0
was compared with the file of the crate for 18.0.0: 6,418 cases of
strings differ, the simple mappings of 41 code points, 287 conversions
of one code point, and 43 closures.  To repeat this:

```
cert.pl validation/compare-icu-case-conversions
(cd validation/icu4x-case-conversions/v16.0.0 &&
 cargo run --release -- 16.0.0 20000 20261211) > /tmp/cc-16.lsp
(cd validation/icu4x-case-conversions/v17.0.0 &&
 cargo run --release -- 17.0.0 20000 20261211) > /tmp/cc-17.lsp
(cd validation/icu4x-case-conversions/v18.0.0 &&
 cargo run --release -- 18.0.0 20000 20261211) > /tmp/cc-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-icu-case-conversions")
(in-package "UNICODE")
(compare-icu-case-conversions (version-v16.0.0) "/tmp/cc-16.lsp" state)
(compare-icu-case-conversions (version-v17.0.0) "/tmp/cc-17.lsp" state)
(compare-icu-case-conversions (version-v18.0.0) "/tmp/cc-18.lsp" state)
```

Each comparison takes about twelve seconds.  The definitions of the
library were written from the documentation and the source code of the
crate, version 2.2.0 at first, and then brought to what versions 2.3.0
and 2.4.0 do where the comparison showed a difference: the titlecase of
the Dutch IJ, and U+0307 after a capital I that starts a segment in
Turkish and Azerbaijani.

The names of the values of the properties, and their matching, were
compared on 2026-12-11 with the crate `icu_properties` of ICU4X
(versions 2.0.2, 2.3.0 and 2.4.0 for the three versions of Unicode), by
the program `names` of `validation/icu4x-oracle` and the book
`validation/compare-property-names`.  The crate has names for the
values of 16 properties in 2.4.0: `Bidi_Class`, `Block`,
`East_Asian_Width`, `General_Category`, `Grapheme_Cluster_Break`,
`Hangul_Syllable_Type`, `Indic_Conjunct_Break`,
`Indic_Syllabic_Category`, `Joining_Group`, `Joining_Type`,
`Line_Break`, `Numeric_Type`, `Script`, `Sentence_Break`,
`Vertical_Orientation` and `Word_Break`; 2.3.0 does not have `Block`,
and 2.0.2 has neither that nor names for `Indic_Conjunct_Break`,
`Joining_Group` and `Numeric_Type`.  The book first writes a file of
names from the tables of the library: every alias of every value of
those properties, each as it is, as its key, and after `is`, with the
empty name and the name `is` (5,162, 5,246 and 5,366 names).  The
program writes the short and the long name of each value of the crate;
what its parsers find, exactly and loosely, for those names in ten
forms each and for the names of the file; and whether its parser of
groups of general categories finds one for the names of the file for
`General_Category`.

| | 16.0.0 | 17.0.0 | 18.0.0 |
|---|---|---|---|
| Properties | 12 | 15 | 16 |
| Values with names in the crate that are values in the library | 388 | 507 | 874 |
| Cases compared | 11,027 | 14,255 | 24,178 |
| Differences | none | none | none |
| Names that the rule for an initial `is` finds and the crate does not | 2,333 | 3,048 | 5,256 |
| Codes of scripts with names in the crate that are not in `PropertyValueAliases.txt` | 36 | 37 | 36 |

Every value of those properties in the library has names in the crate,
and the names are the same.  The exact matching of the crate is
`property-value-with-alias`, and its loose matching is
`property-value-with-alias-key`: the crate ignores case, white space,
underscores and hyphens, and has no rule for an initial `is`, so it
finds nothing for `isGreek`, which `property-value-with-loose-alias`
finds by rule UAX44-LM3.  Eight of the lines of `General_Category` are
groups of values, such as `L`; the crate has them in another type, and
its parser of groups finds a group or a value for every alias of those
lines.  The crate also has names for codes of scripts of ISO 15924 that
are not values of the `Script` property in `PropertyValueAliases.txt`,
such as `Hans`, `Jpan` and `Zxxx`, each with the code as both of its
names; the book prints them and counts their cases apart (540, 555 and
540).  With the library for 17.0.0 and the file of the crate for
18.0.0, 56 values of the crate are not in the file, among them the new
scripts and blocks.  To repeat this, in ACL2:

```
(include-book "validation/compare-property-names")
(in-package "UNICODE")
(write-property-value-names (version-v18.0.0) "/tmp/names-in-18.txt" state)
```

then

```
(cd validation/icu4x-oracle/v18.0.0 &&
 cargo run --release --bin names -- 18.0.0 /tmp/names-in-18.txt) \
  > /tmp/names-18.lsp
```

and then, in ACL2 again,
`(compare-property-names (version-v18.0.0) "/tmp/names-18.lsp" state)`;
and the same for the other two versions.

`Joining_Type` and the rules CONTEXTJ were compared on 2026-12-07 with
ICU 76.1, 78.3 and 79.1, for every code point (`validation/dump.lisp`
writes six more columns): `Joining_Type` with `u_getIntPropertyValue`;
and the rules CONTEXTJ (`contextj-p`) with `uidna_labelToUnicode` of
ICU, with the options `UIDNA_CHECK_CONTEXTJ` and
`UIDNA_NONTRANSITIONAL_TO_UNICODE`, on five labels for each code point,
in which it comes before a ZWJ after U+0915 DEVANAGARI LETTER KA, before
a ZWNJ, after a ZWNJ, and between U+0628 ARABIC LETTER BEH and a ZWNJ on
each side of it.  The processing of UTS #46 maps or disallows many code
points, and ICU does not check the rules CONTEXTJ after the errors that
its code calls severe, such as a disallowed code point or a combining
mark at the start of a label; those labels are not compared.  So the
rules CONTEXTJ were compared for 146,000 to 166,000 code points in each
label and version; in 18.0.0, between 69 and 2,553 of them satisfy the
rules in each label.  The comparisons above with ICU were run again.  No
differences.  The conditions of UTS #39 on the joining controls are not
compared: the spoof checker of ICU (`uspoof.h`) does not have them, and
neither do the other implementations above.  The theorems of
`joining-control-contexts` relate them to the rules CONTEXTJ.

`NFKC_Casefold`, `NFKC_Simple_Casefold` and
`Changes_When_NFKC_Casefolded` were compared on 2026-12-07 with ICU 76.1,
78.3 and 79.1, for every code point (`validation/dump.lisp` writes three
more columns): the two mappings with `unorm2_normalize` on the code point
alone, with the normalizers of `unorm2_getNFKCCasefoldInstance` and
`unorm2_getNFKCSimpleCasefoldInstance`, which give the mapping of the
code point in NFC (the mappings of the library are in NFC, by the
theorems of `nfkc-case-folding`); and `Changes_When_NFKC_Casefolded`
with `u_getBinaryPropertySet`.  The comparisons above with ICU were run
again.  No differences.  Python and the Rust crates above have neither
mapping.

The properties of the crate `icu_properties` of ICU4X were compared on
2026-12-11, for every code point, with that crate and with ICU.
`validation/dump.lisp` writes 24 more columns: `Vertical_Orientation`,
`Grapheme_Link`, `Joining_Group`, `Line_Break` and the six properties of
ICU's own (`Case_Sensitive`, `Segment_Starter`, `NFD_Inert`, `NFC_Inert`,
`NFKD_Inert` and `NFKC_Inert`); and fourteen for properties that the
library had and did not write for every code point:
`Hangul_Syllable_Type`, `Indic_Syllabic_Category`, `Sentence_Break`,
`ID_Compat_Math_Start`, `ID_Compat_Math_Continue`,
`Bidi_Mirroring_Glyph`, `Bidi_Paired_Bracket_Type`, the five
compatibility properties of UTS #18 for which ICU has properties
(`alnum`, `blank`, `graph`, `print` and `xdigit`), and whether the code
point, alone and followed by U+FE0F, is a basic emoji.

- With ICU4X: the program `validation/icu4x-oracle` writes every binary
  property and every enumerated property of the module `props` of
  `icu_properties`, `Script_Extensions` and the set `Basic_Emoji`, in
  the format of `dump.lisp`, with the names of the values that the crate
  gives.  For 18.0.0, `icu_properties` 2.4.0: 91 columns.  For 17.0.0,
  `icu_properties` 2.3.0, which does not have `Block`: 90 columns.  For
  16.0.0, `icu_properties` 2.0.2 with `icu_properties_data` 2.0.1, which
  also lacks `Joining_Group`, `Numeric_Type`, `ID_Compat_Math_Start`,
  `ID_Compat_Math_Continue`, `IDS_Unary_Operator` and
  `Modifier_Combining_Mark`: 84 columns.  No differences in any column,
  for the three versions.  The crate does not say which version of
  Unicode its data are for; the program checks the `General_Category` of
  U+088F and U+0558, to which Unicode 17.0.0 and 18.0.0 assign
  characters, and stops if they are not as in the version that it is
  asked for.  As a check that the comparison can fail, the file of the
  library for 17.0.0 was compared with the file of ICU4X for 18.0.0: 60
  of the 91 columns differ, among them the columns of the ten new
  properties except `Grapheme_Link`, which has the same code points in
  the two versions.
- With ICU 76.1 and 77.1 for 16.0.0, 78.3 for 17.0.0 and 79.1 for
  18.0.0: `validation/icu-oracle.py` writes the 24 columns too, with
  `u_getBinaryPropertySet`, `u_getIntPropertyValue`, `u_charMirror` and
  `u_stringHasBinaryProperty`; with the earlier ones that makes 122
  columns.  No differences in any column.

The documentation of ICU has a sentence for each of its six properties
(the file `unicode/uchar.h`, and the function `isInert` of the class
`Normalizer2`), which does not say which code points have them.  The
definitions of the library were found by comparing candidates, computed
from the files of the Unicode Character Database, with the sets of ICU
76.1, 77.1, 78.3 and 79.1, until they agreed on every code point; the
comparisons above are of the definitions as the library has them.  For
`Case_Sensitive`, the mappings that count are the simple and the full
case mappings and case foldings, and not the mappings of
`SpecialCasing.txt` that have a condition: with those, U+0303 COMBINING
TILDE would be case sensitive, and it is not in ICU.  ICU4X marks the
six properties as deprecated in `icu_properties` 2.4.0, with the note
that they are not properties of the Unicode Character Database.

`validation/compare.py` now reads the file of an oracle line by line:
with the new columns, the tables of two files no longer fit in the
memory of a machine with 7 GB.  With the Rust crates for 18.0.0 and
Python 3.15.0b4 for 17.0.0, it gives the results that it gave before.

The skeletons and the script sets of UTS #39 were compared on 2026-11-20,
for every code point (`validation/dump.lisp` writes four more columns for
them), and the comparisons above of every code point were run again.  No
differences:

- The internal skeleton of each code point alone, and of each code point
  between the letter a and two combining marks that are not in canonical
  order: with `unicode-security` 0.1.3 for 18.0.0; and, for 16.0.0 and
  17.0.0, with a second implementation of the four steps, in
  `validation/python-oracle.py`, which takes NFD from Python (3.14.6 and
  3.15.0b4) and reads the prototypes and the default ignorable code
  points from the files `confusables.txt` and `DerivedCoreProperties.txt`
  themselves, not from the generated tables.  The same author wrote that
  second implementation, so it is weaker evidence than a crate.
- `unicode-security` 0.1.2, for 16.0.0, has an earlier definition of the
  skeleton, without the removal of the default ignorable code points.
  The library does not have that function; the dump computes it from
  `nfd` and `replace-by-prototypes` (the column `skelk`), and it agrees
  with the crate on every code point.
- The augmented script set of each code point: with `unicode-security`
  0.1.2 for 16.0.0 and 0.1.3 for 18.0.0.  The crate does not have the
  writing system `Hntl`, which UTS #39 has from 18.0.0 on; the comparison
  leaves it out of the sets of the library.  So the rule for `Hntl` was
  not compared with another implementation; the tests have its examples
  from Table 1a of UTS #39.  For an unassigned code point the crate has
  the empty set where the library, following the definition, has the set
  of the one script `Unknown`; the oracle writes `Zzzz` for it.
- The crate for 16.0.0 and the second implementation give, like the
  library, U+0064, U+007A, U+030C as the skeleton of U+01C6 and U+0306 as
  the skeleton of U+030C: the internal skeleton of 16.0.0 and 17.0.0 is
  not idempotent in them either.
- As a control, comparing the 17.0.0 output of the library with the
  18.0.0 oracle reports 2,529 code points that differ in the skeleton and
  13,010 in the augmented script set.

The guard of `skeleton` rests on a fact about the Unicode Bidirectional
Algorithm: a text with no character of class `R`, `AL`, `AN`, `RLE`, `RLO`
or `RLI` is displayed, in a paragraph from left to right, in the order in
which it is stored.  That is a theorem of the library
(`bidi-display-order-when-right-to-left-free-p`).  It was also tested, on
2026-11-20, with `unicode-bidi` 0.3.18 (Unicode 16.0.0), by
`oracle 16.0.0 display-order`, which `validation/run.sh` runs:

- All 67,368,420 strings of one to six characters over twenty characters
  of sixteen of the seventeen other classes are displayed in the order in
  which they are stored.  (The seventeenth class is `B`, the paragraph
  separators, which only cut a text into paragraphs.)  Explicit formatting
  characters are left out of the comparison of the two orders, because
  the skeleton removes them.
- For each of the six classes, some string of up to four characters that
  has one character of the class is displayed in another order: the test
  prints one for each.

So that implementation of the algorithm agrees with the theorem on those
strings.

The text as it is displayed with every character kept (`bidi-display`,
which the bidirectional skeleton uses) depends on things that UAX #9 and
UTS #39 leave open and that the conformance files do not test: the place
of the characters that rule X9 removes, and what rule L3 does exactly.
The documentation topic `bidi-displayed-text` states what the library
does.  It was compared on 2026-11-23 with ICU 74.2, by the script
`validation/icu-display.py` and the book `validation/compare-display`,
and on 2026-11-27 with ICU 76.1 for 16.0.0, ICU 78.3 for 17.0.0 and ICU
79.1 for 18.0.0.  The four versions of ICU give the same answers.
ICU 74.2 has Unicode 15.1.0, so the strings are made of 35 characters whose
properties have not changed since: characters of all the bidirectional
classes but `B`, among them paired brackets, other mirrored characters,
two combining marks and the formatting characters.  The strings are
random, of one to eight characters, each in a paragraph from left to
right, from right to left, or with the direction of its first strong
character.  ICU is asked for the levels and for the reordered text, with
the options that keep combining marks with their base characters and
that replace mirrored characters, which are rules L3 and L4.  The results
are the same for the three supported versions:

- Of 30,000 strings with none of the characters that rule X9 removes,
  29,948 are displayed in the same way by ICU and by `bidi-display`.  For
  the other 52, ICU does not give the levels that this library gives,
  which are the levels of the conformance files.
- Of 20,000 strings that can have those characters, 16,573 are displayed
  in the same way, and for 64 the levels of ICU are not those of this
  library.  The other 3,363 are displayed in the same way once each
  character that rule X9 removes takes the level of the character after
  it, as ICU does, instead of the level of the character before it, as
  UAX #9, Section 5.2, describes and as `bidi-display` does.  The rule
  says that the place of those characters is not specified.
- No string differs for another reason.

Two examples of the levels of ICU that are not those of the
conformance files.  For U+2067, U+05B0, U+003E, U+0009 in a paragraph
from right to left, it gives 1 1 1 1, and `BidiTest.txt` has 1 3 3 1 for
the classes of these characters (`RLI NSM ON S`); the order of display is
the same, but the combining mark is next to another character at its
level.  For line 86 of `BidiCharacterTest.txt`, `05D0 0028 05D1 0029
0331` in a paragraph from left to right, it gives 1 1 1 1 0, and the file
has 1 1 1 1 1.

Rule L3 does not speak of combining marks at a right-to-left level with
no base character next to them.  ICU puts them back in the stored order,
like the marks that have a base, and `bidi-move-marks` does too.  Two
differences are left as they are.  One is the place of the
characters that rule X9 removes, above.  The other is a text of several
paragraphs, which the comparison does not cover: ICU orders the whole
text as one line, so that two paragraphs from right to left come out
with the second one first, and `bidi-display` displays each paragraph by
itself and puts them one after the other.  Neither matters for the
skeleton of an identifier.

To repeat the comparison with ICU (it needs `acl2`, `python3` and the
shared library `libicuuc`: the one of the system, or the one in the
directory that the environment variable `ICU_LIB_DIR` names):

```
cert.pl validation/compare-display
validation/icu-display.py 11 30000 8 kept > /tmp/icu-kept.lsp
validation/icu-display.py 7 20000 8 > /tmp/icu-all.lsp
```

and then, in ACL2, for each version:

```
(include-book "validation/compare-display")
(in-package "UNICODE")
(compare-display (version-v16.0.0) "/tmp/icu-kept.lsp" state)
(compare-display (version-v16.0.0) "/tmp/icu-all.lsp" state)
```

The paragraph embedding level, the levels and the order of display were
compared on 2026-12-13 with the Rust crate `unicode-bidi` 0.3.18, which
has Unicode 16.0.0, by the program of `validation/rust-oracle` (its form
`bidi-cases`) and the book `validation/compare-bidi-levels`.  The strings
are random, made of the 35 characters of the comparison with ICU, each in
a paragraph from left to right, from right to left, or with the direction
of its first strong character.  The crate gives the paragraph embedding
level, the levels of the characters after rule L1
(`reordered_levels_per_char`), and, from the levels of the characters
that rule X9 does not remove, their order of display (`reorder_visual`,
which is rule L2).  For each of the three supported versions, all of
these are what `bidi-paragraph-embedding-level`, `bidi-levels` and
`bidi-display-order` give, on:

- 30,000 strings of one to eight characters with none of the characters
  that rule X9 removes, and 300,000 of one to twelve;
- 20,000 strings of one to eight characters that can have those
  characters, and 300,000 of one to twelve.

To repeat the comparison (it needs `acl2` and `cargo`):

```
cert.pl validation/compare-bidi-levels
(cd validation/rust-oracle/v16.0.0 && \
 cargo run --release -- 16.0.0 bidi-cases 11 30000 8 kept) > /tmp/bidi-kept.lsp
(cd validation/rust-oracle/v16.0.0 && \
 cargo run --release -- 16.0.0 bidi-cases 7 20000 8) > /tmp/bidi-all.lsp
```

and then, in ACL2, for each version:

```
(include-book "validation/compare-bidi-levels")
(in-package "UNICODE")
(compare-bidi-levels (version-v16.0.0) "/tmp/bidi-kept.lsp" state)
(compare-bidi-levels (version-v16.0.0) "/tmp/bidi-all.lsp" state)
```

The 300,000 strings of each kind are those of the seeds 23 and 29 with
the length 12, with `kept` for the first.

The levels and the order of display of a line of a paragraph were
compared on 2026-12-22 with the same crate, by the form `bidi-line-cases`
of the same program and the function `compare-bidi-line-levels` of the
same book.  The strings are made in the same way, of one to twenty-four
characters, and the line of each string is drawn at random: it starts at
a position of the string and ends at that position or after it.  The
crate gives the levels of the characters of the line
(`reordered_levels_per_char`, with the line as its range), and
`reorder_visual` their order.  For 16.0.0, these are what
`bidi-levels-of-line` and `bidi-display-order-of-line` give on 100,000
strings that can have the characters that rule X9 removes (seed
20261222), and on 99,999 of 100,000 strings that have none (seed
20261223, with `kept`).  The crate gives other levels to the last string,
for the whole paragraph as for the line: see "Issues found", below, for
what it does with rule N0.  To repeat the comparison:

```
(cd validation/rust-oracle/v16.0.0 && \
 cargo run --release -- 16.0.0 bidi-line-cases 20261222 100000 24) \
  > /tmp/bidi-lines.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-bidi-levels")
(in-package "UNICODE")
(compare-bidi-line-levels (version-v16.0.0) "/tmp/bidi-lines.lsp" state)
```

The `Age` property was compared on 2026-12-22 with the classes
`\p{Age=V}` of the Rust crate `regex-syntax` 0.8.5, which has Unicode
16.0.0, by the form `ages` of the same program and the book
`validation/compare-ages`.  For each of the 27 versions V from 1.1 to
16.0, the scalar values of the class are those of `age-at-most-ranges`:
the code points that were assigned in V or before it.  A class of the
crate has no surrogate code point, so the comparison leaves those out.
To repeat the comparison:

```
cert.pl validation/compare-ages
(cd validation/rust-oracle/v16.0.0 && \
 cargo run --release -- 16.0.0 ages) > /tmp/ages.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-ages")
(in-package "UNICODE")
(compare-ages (version-v16.0.0) "/tmp/ages.lsp" state)
```

`Indic_Positional_Category` was compared on 2026-12-24 with the
classes `\p{InPC=...}` of Perl 5.38.2, whose tables are those of Unicode
15.0.0, by the program `validation/perl-properties.pl` and the function
`compare-perl-properties` of the book
`validation/compare-regex-properties`, on the scalar values that were
assigned in 15.0 or before it.  The names are those of
`write-regex-property-names` for the property: its short name with
each alias of each of its sixteen values, and its long name with the
long name of each value.  For 16.0.0 that is 48 names; Perl accepts
them all, and 42 have the same code points.  The 6 others are the
names of `Bottom` and of `Right`: U+0D41 and U+0D42, two vowel signs
of Malayalam, are `Right` in Perl and `Bottom` here.  For 17.0.0 and
for 18.0.0, Perl accepts 46 of the 48 names, all but the two with
`Not_Applicable`, which is the long name of the value `NA` from 17.0.0
on; 36 have the same code points, and the 10 others are the names of
`Bottom` and `Right`, with the same two code points, and of `NA` and
`Top`: U+11A3A ZANABAZAR SQUARE CLUSTER-INITIAL LETTER RA is `Top` in
Perl and `NA` here.  These are changes of the data and not differences
of the implementations: the file `IndicPositionalCategory.txt` of
15.0.0 has U+0D41 and U+0D42 under `Right` and that of 16.0.0 under
`Bottom`, the files of 15.0.0 and 16.0.0 have U+11A3A under `Top` and
that of 17.0.0 does not list it, and the 48 classes of Perl are those
of the file of 15.0.0, each on all the scalar values.  To repeat the
comparison, in ACL2:

```
(include-book "validation/compare-regex-properties")
(write-regex-property-names (version-v16.0.0) "/tmp/names.txt" state)
```

then

```
perl validation/perl-properties.pl InPC Indic_Positional_Category \
  < /tmp/names.txt > /tmp/perl-inpc.lsp
```

and, in ACL2:

```
(compare-perl-properties "15.0" (version-v16.0.0) "/tmp/perl-inpc.lsp"
                         state)
```

The two labels of the tests that satisfy the Bidi Rule and are displayed
alike, U+05D0, `1`, `-`, `%`, `1` and U+05D0, `%`, `1`, `-`, `1`, were
given to other implementations once, on 2026-11-24, also with `$`, `#`,
U+00B0, U+20AC and U+066A, which are of class `ET` too, in place of the
percent sign.  The scripts are not in the library.

- The two checks of the Bidi Rule alone that were tried accept both
  labels with each of the six characters: `check_bidi` of the Python
  package `idna` 3.20, and the Go package
  `golang.org/x/text/secure/bidirule` (v0.31.0).
- Strict IDNA2008 rejects both: `encode` of the Python package `idna`
  says that the character is not allowed.  Of the 77 code points of class
  `ET` in its tables (Unicode 15.1.0), none is permitted in a label.
- Five implementations of UTS #46 accept both labels, as two different
  names, when the character is U+00B0, U+20AC or U+066A: the URL parser
  of Node 22.23.4, the npm package `tr46` 7.0.0, the Go package
  `golang.org/x/net/idna` (v0.47.0, its three profiles), the Rust crates
  `idna` 1.1.0 and `url` 2.5.9, and ICU 74.2 through `idn_to_ascii` of
  PHP with the check of the Bidi Rule on.  With U+20AC the two names
  become `xn--1-1-ppe6945a` and `xn--1-1-ppe4945a`.
- Four implementations of the algorithm display the two labels alike, in
  a paragraph of either direction, and as `bidi-display` does: the Python
  package `python-bidi` 0.6.12, the Rust crate `unicode-bidi` 0.3.18, the
  npm package `bidi-js` 1.1.0, and the class `java.text.Bidi` of JDK 21.

The names were compared on 2026-11-26, for every code point
(`validation/dump.lisp` writes one more column, with what
`code-point-name` gives), with `unicodedata.name` of Python, and the
comparisons above of every code point were run again on that day.  No
differences:

- With Python 3.15.0b4, for 17.0.0: on the 1,114,112 code points.
- With Python 3.14.6, for 16.0.0: on 1,107,967 code points.  The other
  6,145 are the Tangut ideographs of that version, U+17000 to U+187F7 and
  U+18D00 to U+18D08.  `unicodedata.name` of that Python has no name for
  them, although its `unicodedata.lookup` finds U+17000 by the name
  `TANGUT IDEOGRAPH-17000` (CPython issue 80667).  The oracle writes
  "cannot say" for a code point that has no name in Python and whose
  `General_Category`, in Python, is not `Cc`, `Cs`, `Co` or `Cn`, and
  reports how many there are.
- For 18.0.0 the names are compared with `unicodedata2` and with ICU,
  below.  The generator checks, for each version, every listed name
  against field 1 of `UnicodeData.txt`, and the names of the Hangul
  syllables against the rule; and the library proves that a name of
  17.0.0 is the same in 18.0.0.
- `name-code-point` and the loose matching were not compared with another
  implementation.  The first is proved to be the inverse of
  `code-point-name`; for the second the tests have the examples of
  UAX #44.

The aliases of the names and the labels were compared on 2026-11-27,
for every code point (`validation/dump.lisp` writes two more columns),
and the comparisons above of every code point were run again on that
day.  No differences:

- The aliases, with Python 3.14.6 for 16.0.0 and Python 3.15.0b4 for
  17.0.0.  Python has no function from a code point to its aliases, so
  the oracle takes the aliases and their types from `NameAliases.txt`
  and keeps, for each code point, those for which `unicodedata.lookup`
  gives that code point.  It kept all of them: 477 and 481.  The
  aliases of 18.0.0, which are the same as those of 17.0.0, are compared
  in the same way with `unicodedata2`, below.
- The labels, for the three versions, with the comments of
  `extracted/DerivedGeneralCategory.txt`, which give the label of the
  first and of the last code point of each range of the code points
  whose `General_Category` is `Cc`, `Cs`, `Co` or `Cn`.  The oracle
  writes "cannot say" for the code points inside such a range, and no
  label for the code points of the other categories.  So the labels
  were compared on 1,225 code points for 16.0.0, 1,234 for 17.0.0 and
  1,229 for 18.0.0, and the absence of a label on the 154,998, 159,801
  and 172,808 code points that have a name.
- The basic types of code points were not compared with another
  implementation: they are a short definition on top of
  `General_Category` and `Noncharacter_Code_Point`, which were.

The library was compared with ICU on 2026-11-27, for every code point,
by `validation/icu-oracle.py`, which calls the C functions of ICU4C: with
ICU 76.1 for 16.0.0, ICU 78.3 for 17.0.0 and ICU 79.1 for 18.0.0, each
built from the source of its release by `validation/icu/build-icu.sh`.
ICU has its own tables and its own code for normalization, names and
skeletons.  The oracle writes 50 columns: all the columns of the dump but
the earlier definition of the skeleton, the augmented script set, the
labels, and the aliases that are not corrections.  Three of them,
`Grapheme_Cluster_Break`, `Indic_Conjunct_Break` and `Grapheme_Extend`,
were added on 2026-12-01, and compared then with the same versions of
ICU; no other oracle has them.  Six more, `Alphabetic`, `Lowercase`,
`Uppercase`, `Cased`, `Case_Ignorable` and `Word_Break`, were added on
2026-12-04; only the oracle of the standard library of Rust, for 17.0.0,
also has three of them.  No differences, on each of the 1,114,112
code points, the surrogates and the unassigned code points included:

- What this adds to the comparisons above.  In the three versions:
  `Block` and `Identifier_Type`, and every property on the code points
  that an oracle above leaves out, such as the surrogates.  For 17.0.0
  and 18.0.0, what is compared above for 16.0.0 alone:
  `ID_Start`, `ID_Continue`, `Extended_Pictographic`,
  `Regional_Indicator`, each of the five emoji properties by itself, and
  the seven binary properties of 2026-11-19.  For 17.0.0,
  `Identifier_Status`.  For 18.0.0, `Bidi_Control`, the explicit
  formatting classes, `Bidi_Class`, `Decomposition_Mapping`, the decimal
  digits and the names.
- The names (`u_charName`): on every code point for 16.0.0 and 17.0.0,
  the Tangut ideographs included.  ICU 79.1 gives no name for 12,242 code
  points of 18.0.0 that have one by rule: the 914 Jurchen characters,
  U+18E00 to U+19191, and the 11,328 small seal characters, U+3D000 to
  U+3FC3F.  The oracle writes "cannot say" for them, as the Python oracle
  does, and the names of 18.0.0 are compared on the other 1,101,870 code
  points.
- ICU gives one alias for a code point, its correction.  It is compared
  with the alias of type `correction` that the library has, for the code
  points that have one (35 in 16.0.0, 39 in the later versions), and
  with there being none for the others.
- The skeleton of ICU (`uspoof_getSkeleton`) is the internal skeleton
  with its four steps.  It is compared on each code point alone and
  between the letter a and two combining marks, as above.
- The name of a block is compared without regard to case, spaces,
  hyphens and low lines (ICU has `Latin_1_Supplement` where `Blocks.txt`
  has `Latin-1 Supplement`), and the identifier types as a set.
- As a control, comparing the 17.0.0 output of the library with the
  oracle of ICU 79.1 reports differences in 25 of the 44 columns: 13,007
  code points in `General_Category` and in `Script`, 12,976 in `Block`,
  13,124 in `Identifier_Type`, 2,529 in the skeleton, 1 in
  `Identifier_Status`, 37 in `Grapheme_Cluster_Break` and in
  `Grapheme_Extend`, 42 in `Indic_Conjunct_Break`.

For 18.0.0 the library was also compared, on 2026-11-27, with the Python
module `unicodedata2` 18.0.0 (in Python 3.12.3), which has the functions
of Python's `unicodedata` with the tables of Unicode 18.0.0;
`validation/python-oracle.py` uses it when the interpreter itself has
another version.  No differences: the explicit formatting classes,
`Canonical_Combining_Class`, `Decomposition_Mapping`, the four
normalization forms, `General_Category`, the decimal digits and the names
on every code point, the 12,242 that ICU has no name for included;
`Bidi_Class` on the 312,389 assigned code points; the NFC form of the
97,080 pairs; the second implementation of the skeleton, above, with NFD
from that module; and the 481 aliases, each found by its `lookup`.

The extended grapheme clusters were compared on 2026-12-01 with the Rust
crate `unicode-segmentation`, version 1.12.0 for 16.0.0 and version
1.13.3 for 17.0.0 (each says which version of Unicode it implements), by
the program in `validation/rust-graphemes` and the book
`validation/compare-graphemes`.  The program draws strings of one to
twelve code points from 63 code points that have every value of
`Grapheme_Cluster_Break` and of `Indic_Conjunct_Break`, and some with
`Extended_Pictographic`, and writes them with the lengths of their
clusters as the crate gives them.  On 200,000 strings for each of the two
versions, the clusters of the library are the same; every rule from GB3
to GB999 decides some of the positions.  There is no release of the crate
for 18.0.0.  To repeat this (it needs `cargo` and `acl2`):

```
cert.pl validation/compare-graphemes
(cd validation/rust-graphemes/v16.0.0 && cargo run --release -- 200000 7) \
  > /tmp/graphemes-16.lsp
(cd validation/rust-graphemes/v17.0.0 && cargo run --release -- 200000 7) \
  > /tmp/graphemes-17.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-graphemes")
(in-package "UNICODE")
(compare-graphemes (version-v16.0.0) "/tmp/graphemes-16.lsp" state)
(compare-graphemes (version-v17.0.0) "/tmp/graphemes-17.lsp" state)
```

The extended grapheme clusters were compared on 2026-12-03 with ICU too:
ICU 77.1 for 16.0.0, 78.3 for 17.0.0 and 79.1 for 18.0.0, built as
above, by the script `validation/icu-graphemes.py` and the book
`validation/compare-graphemes`.  The script gives the clusters of the
character break iterator of ICU (`ubrk_open` with `UBRK_CHARACTER`, for
the root locale), on the strings that the Rust program draws for the
same number of strings and the same seed.  On those 200,000 strings for
each of the three versions, the clusters of the library are those of
ICU.  In each version every rule from GB3 to GB999 decides some of the
positions; rule GB9c decides 679 of them in 16.0.0, 2,098 in 17.0.0 and
15,819 in 18.0.0.  ICU 77.1 also has Unicode 16.0.0.  With ICU 76.1,
which the comparisons above use for 16.0.0, the clusters of 73 of the
strings are different: see "Issues found in the specifications and in
other software", below.  The rules of ICU are written with the
properties that are compared above on every code point, so the strings
check how the rules are applied.  To repeat this:

```
cert.pl validation/compare-graphemes
validation/icu/build-icu.sh release-77-1 \
  457157a92aa053e632cc7fcfd0e12f8a943b2d11 ICU_77_DIR
python3 validation/icu-graphemes.py 16.0.0 ICU_77_DIR/lib 200000 7 \
  > /tmp/icu-graphemes-16.lsp
python3 validation/icu-graphemes.py 17.0.0 ICU_78_LIB_DIR 200000 7 \
  > /tmp/icu-graphemes-17.lsp
python3 validation/icu-graphemes.py 18.0.0 ICU_79_LIB_DIR 200000 7 \
  > /tmp/icu-graphemes-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-graphemes")
(in-package "UNICODE")
(compare-graphemes (version-v16.0.0) "/tmp/icu-graphemes-16.lsp" state)
(compare-graphemes (version-v17.0.0) "/tmp/icu-graphemes-17.lsp" state)
(compare-graphemes (version-v18.0.0) "/tmp/icu-graphemes-18.lsp" state)
```

The words were compared on 2026-12-07 with the crate
`unicode-segmentation`, version 1.12.0 for 16.0.0 and version 1.13.3 for
17.0.0, by the program in `validation/rust-words` and the book
`validation/compare-words`.  The program draws strings of one to twelve
code points from 57 code points that have every value of `Word_Break`,
some of them with `Extended_Pictographic`, and writes them with the
lengths of their words as the function `split_word_bounds` of the crate
gives them.  On 200,000 strings for each of the two versions, the words
of the library are those of the crate, except on 143 strings for 16.0.0
and 153 for 17.0.0, each of which has a zero width joiner followed by a
character with `Extended_Pictographic`: there the crate departs from the
rules, and ICU agrees with the library (see "Issues found in the
specifications and in other software").  Every rule from WB3 to WB999
decides some of the positions.  To repeat this:

```
cert.pl validation/compare-words
(cd validation/rust-words/v16.0.0 && cargo run --release -- 200000 7) \
  > /tmp/words-16.lsp
(cd validation/rust-words/v17.0.0 && cargo run --release -- 200000 7) \
  > /tmp/words-17.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-words")
(in-package "UNICODE")
(compare-words (version-v16.0.0) "/tmp/words-16.lsp" state)
(compare-words (version-v17.0.0) "/tmp/words-17.lsp" state)
```

The words were compared on 2026-12-07 with ICU too: ICU 77.1 for
16.0.0, 78.3 for 17.0.0 and 79.1 for 18.0.0, by the script
`validation/icu-words.py` and the book `validation/compare-words`.  The
script gives the words of the word break iterator of ICU (`ubrk_open`
with `UBRK_WORD`, for the root locale), on the strings that the Rust
program draws for the same number of strings and the same seed, except
the strings with a character that the rules of ICU hand to a dictionary:
the characters whose `Line_Break` is `Complex_Context`, such as those of
Thai, the Han and Hiragana characters, those whose `Word_Break` is
`Katakana`, and the Hangul syllables.  That leaves 104,339 of the
200,000 strings.  On those, for each of the three versions, the words of
the library are those of ICU.  Every rule from WB3 to WB999 decides some
of the positions, except WB13, which needs two `Katakana`.  With ICU
76.1, the words of 378 of the strings are different, each of which has a
colon (see "Issues found in the specifications and in other software").
To repeat this:

```
cert.pl validation/compare-words
python3 validation/icu-words.py 16.0.0 ICU_77_DIR/lib 200000 7 \
  > /tmp/icu-words-16.lsp
python3 validation/icu-words.py 17.0.0 ICU_78_LIB_DIR 200000 7 \
  > /tmp/icu-words-17.lsp
python3 validation/icu-words.py 18.0.0 ICU_79_LIB_DIR 200000 7 \
  > /tmp/icu-words-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-words")
(in-package "UNICODE")
(compare-words (version-v16.0.0) "/tmp/icu-words-16.lsp" state)
(compare-words (version-v17.0.0) "/tmp/icu-words-17.lsp" state)
(compare-words (version-v18.0.0) "/tmp/icu-words-18.lsp" state)
```

The sentences were compared on 2026-12-11 with the crate
`unicode-segmentation`, version 1.12.0 for 16.0.0 and version 1.13.3 for
17.0.0, by the program in `validation/rust-sentences` and the book
`validation/compare-sentences`.  The program writes six texts, those of
the theorem `sentence-boundaries-and-other-segments-examples`, which
have a sentence boundary inside a grapheme cluster or inside a word, and
then strings of one to sixteen code points that it draws from 66 code
points: code points of every value of `Sentence_Break`, and ten whose
`Sentence_Break` is not the same in the three supported versions.  It
writes each with the lengths of its sentences as the function
`split_sentence_bounds` of the crate gives them.  On the six texts and
200,000 strings, for each of the two versions, the sentences of the
library are those of the crate.  Every rule from SB3 to SB998 decides
some of the positions.  As a control, the sentences of the crate for
16.0.0 are not those of the library for 17.0.0 on 9,637 of the strings.
To repeat this:

```
cert.pl validation/compare-sentences
(cd validation/rust-sentences/v16.0.0 && cargo run --release -- 200000 29) \
  > /tmp/sentences-16.lsp
(cd validation/rust-sentences/v17.0.0 && cargo run --release -- 200000 29) \
  > /tmp/sentences-17.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-sentences")
(in-package "UNICODE")
(compare-sentences (version-v16.0.0) "/tmp/sentences-16.lsp" state)
(compare-sentences (version-v17.0.0) "/tmp/sentences-17.lsp" state)
```

The sentences were compared on 2026-12-11 with ICU too: ICU 76.1 and
77.1 for 16.0.0, 78.3 for 17.0.0 and 79.1 for 18.0.0, by the script
`validation/icu-sentences.py` and the book
`validation/compare-sentences`.  The script gives the sentences of the
sentence break iterator of ICU (`ubrk_open` with `UBRK_SENTENCE`, for
the root locale), on the texts and the strings that the Rust program
writes for the same number of strings and the same seed.  On the six
texts and 200,000 strings, for each of the three versions, the
sentences of the library are those of ICU.  As a control, the sentences
of ICU 78.3 are not those of the library for 18.0.0 on 21,741 of the
strings, and those of ICU 76.1 are not those of the library for 18.0.0
on 29,899.  To repeat this:

```
cert.pl validation/compare-sentences
python3 validation/icu-sentences.py 16.0.0 ICU_77_DIR/lib 200000 29 \
  > /tmp/icu-sentences-16.lsp
python3 validation/icu-sentences.py 17.0.0 ICU_78_LIB_DIR 200000 29 \
  > /tmp/icu-sentences-17.lsp
python3 validation/icu-sentences.py 18.0.0 ICU_79_LIB_DIR 200000 29 \
  > /tmp/icu-sentences-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-sentences")
(in-package "UNICODE")
(compare-sentences (version-v16.0.0) "/tmp/icu-sentences-16.lsp" state)
(compare-sentences (version-v17.0.0) "/tmp/icu-sentences-17.lsp" state)
(compare-sentences (version-v18.0.0) "/tmp/icu-sentences-18.lsp" state)
```

The break opportunities were compared on 2026-12-12 with the line
segmenter of the crate `icu_segmenter` of ICU4X, version 2.3.0 for
17.0.0 and version 2.4.0 for 18.0.0, by the program in
`validation/icu4x-lines` and the book `validation/compare-lines`.  The
program uses the constructor `new_neo_for_non_complex_scripts` of the
feature `unstable` of the crate, which follows the rules of UAX #14 for
the version of Unicode of the data of the crate, and it checks that
version on two texts that are broken differently in 16.0.0, 17.0.0 and
18.0.0.  None of the versions 2.0.1, 2.3.0 and 2.4.0 of the crate has
the rules of 16.0.0: the constructors of its line segmenter outside the
feature `unstable` follow those of 15.1.0, as the documentation of the
versions 2.3.0 and 2.4.0 says, and with its constructor `new_dictionary`
the version 2.0.1 breaks 8,738 of the strings otherwise than the library
for 16.0.0.  The program writes 19 texts, those of the theorems
`line-breaking-examples` and
`line-breaks-and-grapheme-clusters-examples`, and then strings of one to
twelve code points that it draws from 103 code points: code points of
every class of `Line_Break` but `SA` and `SG`, those that rules LB15a to
LB30b look at for other properties (quotation marks of the general
categories `Pi` and `Pf`, East Asian brackets and an East Asian space,
U+25CC DOTTED CIRCLE, and an unassigned code point that is
`Extended_Pictographic`), and the code points whose class is not the
same in the three supported versions.  The scripts of the class `SA`,
such as Thai, are left out: the crate breaks them with models and
dictionaries, and the rules of ICU hand them to a dictionary.  It writes
each string with its break opportunities as the segmenter gives them.
On the 19 texts and 200,000 strings, for each of the two versions, the
break opportunities of the library are those of the crate.  Every rule
from LB4 to LB31 decides some of the positions.  As a control, the
default constructor of the version 2.4.0, with the rules of 15.1.0,
gives break opportunities that are not those of the library for 18.0.0
on 35,979 of the strings.  To repeat this:

```
cert.pl validation/compare-lines
(cd validation/icu4x-lines/v17.0.0 \
   && cargo run --release -- 17.0.0 200000 20261212) > /tmp/lines-17.lsp
(cd validation/icu4x-lines/v18.0.0 \
   && cargo run --release -- 18.0.0 200000 20261212) > /tmp/lines-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-lines")
(in-package "UNICODE")
(compare-lines (version-v17.0.0) "/tmp/lines-17.lsp" state)
(compare-lines (version-v18.0.0) "/tmp/lines-18.lsp" state)
```

The break opportunities and the mandatory breaks were compared on
2026-12-12 with ICU too: ICU 76.1 and 77.1 for 16.0.0, 78.3 for 17.0.0
and 79.1 for 18.0.0, by the script `validation/icu-lines.py` and the
book `validation/compare-lines`.  The script gives the boundaries of the
line break iterator of ICU (`ubrk_open` with `UBRK_LINE`, for the root
locale), and takes as mandatory the boundaries whose rule status is that
of a hard break, on the texts and the strings that the Rust program
writes for the same number of strings and the same seed.  On the 19
texts and 200,000 strings, the break opportunities and the mandatory
breaks of the library are those of ICU 77.1, 78.3 and 79.1 for their
versions, and those of ICU 76.1 on all the strings but two (see "Issues
found in the specifications and in other software").  The end of a
string is left out of the comparison of the mandatory breaks: ICU 76.1,
77.1 and 78.3 give it the status of a break that is not mandatory,
unless the string ends with a hard line break (see the same section).
To repeat this:

```
cert.pl validation/compare-lines
python3 validation/icu-lines.py 16.0.0 ICU_77_DIR/lib 200000 20261212 \
  > /tmp/icu-lines-16.lsp
python3 validation/icu-lines.py 17.0.0 ICU_78_LIB_DIR 200000 20261212 \
  > /tmp/icu-lines-17.lsp
python3 validation/icu-lines.py 18.0.0 ICU_79_LIB_DIR 200000 20261212 \
  > /tmp/icu-lines-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-lines")
(in-package "UNICODE")
(compare-lines (version-v16.0.0) "/tmp/icu-lines-16.lsp" state)
(compare-lines (version-v17.0.0) "/tmp/icu-lines-17.lsp" state)
(compare-lines (version-v18.0.0) "/tmp/icu-lines-18.lsp" state)
```

ToUnicode and ToASCII of UTS #46 were compared on 2026-12-12 with ICU 76.1
and 77.1 for 16.0.0, 78.3 for 17.0.0 and 79.1 for 18.0.0, by the script
`validation/icu-idna.py` and the book `validation/compare-idna`.  The
script calls `uidna_nameToUnicode` and `uidna_nameToASCII` of ICU with the
options `UIDNA_USE_STD3_RULES`, `UIDNA_CHECK_BIDI` and
`UIDNA_CHECK_CONTEXTJ`, and with and without the two options of
Nontransitional Processing; ICU has no options for `CheckHyphens`,
`VerifyDnsLength` and `IgnoreInvalidPunycode`, and the library takes the
options of the test file of UTS #46 (`idna-test-options`).  It writes 26
domain names, which are the examples of UTS #46, Table 2, ten other short
domain names, and labels and domain names at and over the lengths that the
DNS allows, and then 200,000 strings of one to sixteen pieces, a piece
being a code point, the prefix `xn--`, or `xn--` followed by the Punycode
of one to four code points.  The code points are drawn from 62: code
points of every Status of the IDNA Mapping Table, the four separators of
labels, the joining controls and the classes that the rules CONTEXTJ and
the Bidi Rule look at, and code points whose Status is not the same in the
three supported versions.  A result is the same if both record an error,
or if neither does and the strings are the same.  With each of the four
versions of ICU, the results are the same but for two kinds of strings
(see "Issues found in the specifications and in other software"):
ToUnicode of a string with an empty label that is not its last label after
a full stop, for which ICU records the error `UIDNA_ERROR_EMPTY_LABEL` and
the library none (2,556 strings with ICU 76.1 and 77.1, 2,683 with 78.3
and 2,827 with 79.1); and ToASCII of a domain name whose only error is
that it ends with a full stop, for which the library records `A4_2` and
ICU no error (874 and 1,089 strings without and with Transitional
Processing with ICU 76.1 and 77.1, 937 and 1,168 with 78.3, and 1,038 and
1,304 with 79.1).  The strings are compared when there is no error:
ToUnicode of 11,832 of the strings has none with ICU 76.1 and 77.1, of
12,862 with 78.3, and of 14,196 with 79.1.  To repeat this:

```
cert.pl validation/compare-idna
python3 validation/icu-idna.py 16.0.0 ICU_77_DIR/lib 200000 20261213 \
  > /tmp/icu-idna-16.lsp
python3 validation/icu-idna.py 17.0.0 ICU_78_LIB_DIR 200000 20261213 \
  > /tmp/icu-idna-17.lsp
python3 validation/icu-idna.py 18.0.0 ICU_79_LIB_DIR 200000 20261213 \
  > /tmp/icu-idna-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-idna")
(in-package "UNICODE")
(compare-idna (version-v16.0.0) "/tmp/icu-idna-16.lsp" state)
(compare-idna (version-v17.0.0) "/tmp/icu-idna-17.lsp" state)
(compare-idna (version-v18.0.0) "/tmp/icu-idna-18.lsp" state)
```

The conversions of strings to titlecase were compared on 2026-12-07 with
ICU 77.1 for 16.0.0, 78.3 for 17.0.0 and 79.1 for 18.0.0, by the script
`validation/icu-titlecase.py` and the function `compare-titlecase` of
the book `validation/compare-casing`.  The script draws strings of one
to twelve code points from 40 code points: U+03A3 GREEK CAPITAL LETTER
SIGMA, cased letters, among them some whose titlecase mapping differs
from their uppercase mapping, such as U+01C6 and U+FB03, letters that are
both cased and case-ignorable, other case-ignorable characters, spaces,
punctuation and a digit.  It converts them with `ucasemap_toTitle` of
ICU, for the root locale, with the option `U_TITLECASE_ADJUST_TO_CASED`,
with which ICU titlecases the first cased character after each word
boundary, as R3 does; without it, ICU titlecases the first letter, digit
or symbol.  On 200,000 strings for each of the three versions, the
conversions of the library (`to-titlecase`) are those of ICU.  With ICU
76.1, 8,945 of them are different, each with a colon.  To repeat this:

```
cert.pl validation/compare-casing
python3 validation/icu-titlecase.py 16.0.0 ICU_77_DIR/lib 200000 7 \
  > /tmp/icu-titlecase-16.lsp
python3 validation/icu-titlecase.py 17.0.0 ICU_78_LIB_DIR 200000 7 \
  > /tmp/icu-titlecase-17.lsp
python3 validation/icu-titlecase.py 18.0.0 ICU_79_LIB_DIR 200000 7 \
  > /tmp/icu-titlecase-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-casing")
(in-package "UNICODE")
(compare-titlecase (version-v16.0.0) "/tmp/icu-titlecase-16.lsp" state)
(compare-titlecase (version-v17.0.0) "/tmp/icu-titlecase-17.lsp" state)
(compare-titlecase (version-v18.0.0) "/tmp/icu-titlecase-18.lsp" state)
```

toNFKC_Casefold of strings was compared on 2026-12-07 with ICU 76.1 and
77.1 for 16.0.0, 78.3 for 17.0.0 and 79.1 for 18.0.0, by the script
`validation/icu-nfkc-casefold.py` and the book
`validation/compare-nfkc-casefold`.  The script draws strings of one to
eight code points from 58 code points: U+0345 COMBINING GREEK
YPOGEGRAMMENI, twice, and characters whose decompositions have it, Greek
letters, combining marks of several classes, default ignorable code
points, among them U+034F COMBINING GRAPHEME JOINER, compatibility
characters, characters whose case foldings are special, such as U+0130
and U+01F0, Hangul jamo and a syllable, and a space.  It writes each
string with what `unorm2_normalize` gives with the normalizer of
`unorm2_getNFKCCasefoldInstance`, for the string and for its NFD
(`unorm2_getNFDInstance`), which is what the identifier caseless match
compares.  On 200,000 strings for each of the four versions of ICU,
`to-nfkc-casefold` gives the same results as ICU, for the strings and
for their NFD; 1,159 of the strings have U+0345 followed, later, by
U+034F.  To repeat this:

```
cert.pl validation/compare-nfkc-casefold
python3 validation/icu-nfkc-casefold.py 16.0.0 ICU_76_LIB_DIR 200000 86 \
  > /tmp/icu-nfkc-casefold-16.lsp
python3 validation/icu-nfkc-casefold.py 17.0.0 ICU_78_LIB_DIR 200000 86 \
  > /tmp/icu-nfkc-casefold-17.lsp
python3 validation/icu-nfkc-casefold.py 18.0.0 ICU_79_LIB_DIR 200000 86 \
  > /tmp/icu-nfkc-casefold-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-nfkc-casefold")
(in-package "UNICODE")
(compare-nfkc-casefold (version-v16.0.0) "/tmp/icu-nfkc-casefold-16.lsp"
                       state)
(compare-nfkc-casefold (version-v17.0.0) "/tmp/icu-nfkc-casefold-17.lsp"
                       state)
(compare-nfkc-casefold (version-v18.0.0) "/tmp/icu-nfkc-casefold-18.lsp"
                       state)
```

The restriction levels of strings were compared on 2026-12-08 with the
spoof checker of ICU 76.1 for 16.0.0, 78.3 for 17.0.0 and 79.1 for 18.0.0,
by the script `validation/icu-restriction-levels.py` and the book
`validation/compare-restriction-levels`, and with the Rust crate
`unicode-security` 0.1.2 for 16.0.0 and 0.1.3 for 18.0.0 (it has no
release for 17.0.0), by the program in
`validation/rust-restriction-levels`.  The script and the program draw the
same strings of one to six code points from 80 code points: a letter of
each Recommended script and of twelve scripts that are not Recommended,
characters whose `Script_Extensions` has several scripts, such as U+064B
ARABIC FATHATAN (Arabic and Syriac), U+0300 COMBINING GRAVE ACCENT and
U+3001 IDEOGRAPHIC COMMA, mathematical letters, the joining controls, and
ASCII characters, among them a space.  The script gives ICU an identifier
profile as its allowed characters (`uspoof_setAllowedChars`): the General
Security Profile, or every code point for no profile.  The crate always
uses the General Security Profile.  With the General Security Profile, ICU
gives the levels of `detect-restriction-level` on all 200,000 strings in
16.0.0 and 17.0.0; in 18.0.0 it differs on 370, which are Single Script
for the library and Highly Restrictive for ICU: they mix Latin and Han,
whose augmented script sets share `Hntl` from 18.0.0 on, and ICU 79.1 does
not add `Hntl`.  With no profile, ICU also differs, in each version, on
3,321 strings that are Minimally Restrictive for the library and
Moderately Restrictive for ICU, such as U+0485 U+3001 U+0300 U+1820, whose
characters that do not have Latin have only Mongolian in common: ICU does
not check that the script that remains is Recommended.  The crate differs
on 95 strings in 16.0.0, which are Moderately Restrictive for the library
and Minimally Restrictive for the crate, such as U+064B U+0301, whose
characters that do not have Latin have Arabic and Syriac in common: the
crate requires exactly one script to remain.  In 18.0.0 it differs on the
same 95 strings and on the 370 strings of Latin and Han, as it does not
have `Hntl` either.  Every difference is of one of these kinds (see
"Issues found in the specifications and in other software").
To repeat this:

```
cert.pl validation/compare-restriction-levels
python3 validation/icu-restriction-levels.py 16.0.0 ICU_76_LIB_DIR gsp \
  200000 88 > /tmp/icu-levels-16-gsp.lsp
python3 validation/icu-restriction-levels.py 17.0.0 ICU_78_LIB_DIR gsp \
  200000 88 > /tmp/icu-levels-17-gsp.lsp
python3 validation/icu-restriction-levels.py 18.0.0 ICU_79_LIB_DIR gsp \
  200000 88 > /tmp/icu-levels-18-gsp.lsp
(cd validation/rust-restriction-levels/v16.0.0 && \
  cargo run --release -- 16.0.0 200000 88) > /tmp/rust-levels-16.lsp
(cd validation/rust-restriction-levels/v18.0.0 && \
  cargo run --release -- 18.0.0 200000 88) > /tmp/rust-levels-18.lsp
```

and the same with `all` in place of `gsp`, and then, in ACL2:

```
(include-book "validation/compare-restriction-levels")
(in-package "UNICODE")
(compare-restriction-levels (version-v16.0.0) :gsp
                            "/tmp/icu-levels-16-gsp.lsp" state)
(compare-restriction-levels (version-v16.0.0) :gsp
                            "/tmp/rust-levels-16.lsp" state)
(compare-restriction-levels (version-v16.0.0) :all
                            "/tmp/icu-levels-16-all.lsp" state)
```

and the same for the other files.

The conversions of strings to lowercase and to uppercase were compared
on 2026-12-06 by the script `validation/casing.py`, the program in
`validation/rust-casing` and the book `validation/compare-casing`.  The
script and the program draw the same strings of one to ten code points
from 38 code points: U+03A3 GREEK CAPITAL LETTER SIGMA, four times, and
characters that are cased, case-ignorable, both or neither, characters
whose full case mappings have more than one code point, and characters
whose case mappings change from a version to the next.  They write each
string with its two conversions: by `str.lower` and `str.upper` of
Python, by `u_strToLower` and `u_strToUpper` of ICU for the root locale,
or by `str::to_lowercase` and `str::to_uppercase` of the standard library
of Rust.  The book compares them with `to-lowercase` and `to-uppercase`.
Of 100,000 strings, 43,116 have a capital sigma; it is lowercased to the
final sigma in about 14,000 of them and to U+03C3 in about 35,000.  With
Python 3.14.6 and ICU 76.1 for 16.0.0, Python 3.15.0b4, ICU 78.3 and Rust
1.97.0 for 17.0.0, and ICU 79.1 for 18.0.0, the conversions of the library
are the same on all 100,000 strings.  As a control, the conversions of
the library in 17.0.0 differ from those of ICU for 16.0.0 on 24,858
strings, and from those for 18.0.0 on 34,782.  To repeat this:

```
cert.pl validation/compare-casing
python3.14 validation/casing.py 16.0.0 100000 20261206 \
  > /tmp/casing-python-16.lsp
python3 validation/casing.py 18.0.0 100000 20261206 ICU_79_LIB_DIR \
  > /tmp/casing-icu-18.lsp
(cd validation/rust-casing && cargo run --release -- 17.0.0 100000 20261206) \
  > /tmp/casing-rust-17.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-casing")
(in-package "UNICODE")
(compare-casing (version-v16.0.0) "/tmp/casing-python-16.lsp" state)
(compare-casing (version-v18.0.0) "/tmp/casing-icu-18.lsp" state)
(compare-casing (version-v17.0.0) "/tmp/casing-rust-17.lsp" state)
```

The case conversions tailored for a language and the case foldings for
Turkic languages were compared on 2026-12-10 with ICU 76.1 for 16.0.0,
78.3 for 17.0.0 and 79.1 for 18.0.0, by the script
`validation/icu-tailored-casing.py` and the function
`compare-tailored-casing` of the book `validation/compare-casing`.  The
script draws strings of one to eight code points from 41 code points,
some of them several times: the code points that have a line with a
language in `SpecialCasing.txt`; other letters with a soft dot, and
U+0131; marks of combining class 230, of other classes that are not 0,
and of class 0; other cased letters, among them U+03A3 and letters whose
full mappings have more than one code point; a space, punctuation and a
digit.  For each of the locales `lt`, `tr` and `az` it converts each
string with `u_strToLower`, `u_strToUpper` and `ucasemap_toTitle` of
ICU, the last with the option `U_TITLECASE_ADJUST_TO_CASED`, as above;
and it folds it with `u_strFoldCase`, and each of its code points with
`u_foldCase`, with the option `U_FOLD_CASE_EXCLUDE_SPECIAL_I`, which
makes ICU use the mappings with the status `T`.  On 200,000 strings for
each of the three versions, the eleven results of the library
(`to-lowercase-for-language`, `to-uppercase-for-language` and
`to-titlecase-for-language` for the three languages, `to-turkic-casefold`
and `to-turkic-simple-casefold`) are those of ICU.  Of those strings,
64,081 (65,704 for 18.0.0) have a conversion for Lithuanian that is not
the default one, 92,210 one for Turkish, and 71,881 a folding for Turkic
languages that is not the default one.  As a control, the results of the
library in 17.0.0 differ from those of ICU for 18.0.0 on 26,845 strings.
To repeat this:

```
cert.pl validation/compare-casing
python3 validation/icu-tailored-casing.py 16.0.0 ICU_76_LIB_DIR 200000 \
  20261210 > /tmp/icu-tailored-16.lsp
python3 validation/icu-tailored-casing.py 17.0.0 ICU_78_LIB_DIR 200000 \
  20261210 > /tmp/icu-tailored-17.lsp
python3 validation/icu-tailored-casing.py 18.0.0 ICU_79_LIB_DIR 200000 \
  20261210 > /tmp/icu-tailored-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-casing")
(in-package "UNICODE")
(compare-tailored-casing (version-v16.0.0) "/tmp/icu-tailored-16.lsp" state)
(compare-tailored-casing (version-v17.0.0) "/tmp/icu-tailored-17.lsp" state)
(compare-tailored-casing (version-v18.0.0) "/tmp/icu-tailored-18.lsp" state)
```

The encoders and decoders of UTF-16 and UTF-32, and the encoding
schemes, were compared on 2026-12-03 with the codecs of Python 3.13.18,
by the script `validation/python-encodings.py` and the book
`validation/compare-encodings`.  The bytes of all 1,112,064 scalar values,
in order, in UTF-16BE, UTF-16LE, UTF-32BE and UTF-32LE, as this library
writes them, are those of the codecs `utf-16-be`, `utf-16-le`,
`utf-32-be` and `utf-32-le`.  On 100,000 random sequences of one to
twelve code units of each of four kinds, the decoders of this library
give the code points that Python gives with the error handler `replace`:
UTF-16 code units, about half of them surrogates, decoded by `utf-16-be`;
UTF-32 code units, some of them surrogates or above `#x10FFFF`, decoded by
`utf-32-be`; and the bytes of such code units after a byte order mark of
either order, decoded by `utf-16` and `utf-32`, which read the byte order
mark.  89,204, 91,738, 89,467 and 91,672 of the sequences of the four
kinds are ill-formed.  Python puts one U+FFFD for each isolated surrogate
code unit of UTF-16 and for each code unit of UTF-32 that is not a scalar
value, which is the U+FFFD Substitution of Maximal Subparts that the
decoders of this library are proved to do.  Without a byte order mark,
the codecs `utf-16` and `utf-32` of Python read the bytes in the byte
order of the machine, where the Standard says big-endian (D98, D101), so
the comparison gives them a byte order mark.  Python also puts U+FFFD for
the bytes after the last whole code unit, which the deserializers here
ignore.

The UTF-8 decoder was compared on 2026-12-06 with the codec `utf-8` of
Python 3.13.18, by the same script and book, and with
`String::from_utf8_lossy` of the standard library of Rust 1.97.0, by the
crate `validation/rust-utf8`.  The byte sequences are made of one to eight
pieces: ASCII bytes, trailing bytes, bytes that are never in UTF-8, first
bytes of the rows of Table 3-7, bytes at the ends of the ranges of the
second bytes, and the encodings of scalar values, whole or without their
last bytes.  On 100,000 random byte sequences from each, of which 90,639
and 90,807 are ill-formed, `utf-8-decode` gives the code points that
Python gives with the error handler `replace`, and that Rust gives.  Both
put one U+FFFD for each maximal subpart, which is the U+FFFD Substitution
of Maximal Subparts that `utf-8-decode` is proved to do.  The script
writes these cases after those of the other four kinds.

The offsets of the first errors were compared on 2026-12-13 in the same
way, with the same versions of Python and Rust.  For the cases of UTF-16,
UTF-32 and UTF-8, the script also writes where Python, with the error
handler `strict`, finds the first error (the attribute `start` of the
exception `UnicodeDecodeError`) and how many code units it reports there
(`end` minus `start`), and the crate writes what `std::str::from_utf8`
reports (`valid_up_to` and `error_len`).  The book compares them with
`utf-8-error-offset`, `utf-16-error-offset` and `utf-32-error-offset`,
and with the length of the maximal subpart at that offset.  On the
89,204, 91,738 and 90,639 ill-formed sequences of UTF-16, UTF-32 and
UTF-8 of the script, and on the 90,807 ill-formed byte sequences of the
crate, all agree.  Rust's `error_len` is `None` in 5,793 of those, and
those are exactly the ones whose maximal subpart is the start of a row of
Table 3-7 that the bytes end before; its documentation says that it is
`None` when the end of the input was reached unexpectedly.  To repeat all
this:

```
cert.pl validation/compare-encodings
python3 validation/python-encodings.py cases 100000 7 > /tmp/encodings.lsp
(cd validation/rust-utf8 && cargo run --release -- 100000 20261206) \
  > /tmp/utf8-rust.lsp
```

then, in ACL2:

```
(include-book "validation/compare-encodings")
(in-package "UNICODE")
(compare-encodings "/tmp/encodings.lsp" state)
(compare-encodings "/tmp/utf8-rust.lsp" state)
(write-encodings "/tmp" state)
```

and then:

```
python3 validation/python-encodings.py check /tmp
```

The code point boundaries of UTF-8 were compared on 2026-12-22 with
`str::is_char_boundary` of the standard library of Rust 1.97.0, by the
same crate and book.  After the case of each byte sequence that is
well-formed, the crate writes a case with the offsets, from 0 to one more
than the length, for which that function is true, and the book compares
them with those of `utf-8-code-point-boundary-p`.  They are the same for
the 9,193 well-formed sequences of the 100,000 above.

CESU-8 was compared on 2026-12-22 with the Rust crate `cesu8` 1.1.0, by
the crate `validation/rust-cesu8` and the same book.  On 100,000 random
strings of one to eight scalar values, `cesu-8-encode` gives the bytes of
`cesu8::to_cesu8`.  On 100,000 random byte sequences, made of ASCII
bytes, bytes from `80` to `FF`, encodings of scalar values in UTF-8,
the six bytes of scalar values above U+FFFF in CESU-8, and the three
bytes of surrogate code points, `cesu-8-decode` gives what
`cesu8::from_cesu8` gives for 97,679: an error for the same 73,050
sequences, and the same scalar values for 24,629.  The other 2,321 are
the sequences that are well-formed UTF-8 with a scalar value above
U+FFFF in four bytes, which the crate accepts and UTR #26 excludes: see
"Issues found", below.  To repeat the comparison:

```
(cd validation/rust-cesu8 && cargo run --release -- 100000 20261222) \
  > /tmp/cesu8.lsp
```

and then, in ACL2, `(compare-encodings "/tmp/cesu8.lsp" state)`.

The escaped code points were compared on 2026-12-22 with
`char::escape_debug` of the standard library of Rust 1.97.0, whose
version of Unicode is 17.0.0, by the crate `validation/rust-escapes` and
the book `validation/compare-escapes`.  The crate writes the ranges of
the scalar values for which that function writes neither the character
nor a backslash and the character.  They are the 954,586 scalar values
of `escaped-code-point-ranges` for 17.0.0: every scalar value is escaped
by both or by neither.  The documentation of the function does not list
the characters that it escapes; the definition of the library was found
by this comparison.  To repeat it:

```
cert.pl validation/compare-escapes
(cd validation/rust-escapes && cargo run --release -- 17.0.0) \
  > /tmp/escapes.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-escapes")
(in-package "UNICODE")
(compare-escapes (version-v17.0.0) "/tmp/escapes.lsp" state)
```

The matching of regular expressions was compared on 2026-12-22 with the
crate `regex` 1.13.2 (with `regex-syntax` 0.8.12 and `regex-automata`
0.4.19), whose tables are those of Unicode 16.0.0, by the crate
`validation/rust-regex` and the book `validation/compare-regex-matches`.
The crate makes random regular expressions as trees, writes each tree as
a pattern, and writes the tree with the first match of the pattern
(`Regex::captures`), with the stretch of each group, in each of eight
random texts.  The book turns each tree
into a regular expression of the library and compares the result of
`regular-expression-search-captures`; its comments say how it reads each form of
the tree, so the comparison checks those readings too.  The trees have
literals; classes with ranges, properties by name, `\w`, `\d`, `\s` and
their complements, the fourteen ASCII classes such as `[[:alpha:]]`, and
the five operations; the dot in its three modes; concatenation, choice,
`*`, `+`, `?`, the repetitions with numbers `{n}`, `{n,}` and `{n,m}`,
and the lazy form of each; the start and the end of the text; the line
boundaries
with and without the CRLF mode; the six word boundaries and the ASCII
one; groups; and `(?i:...)`.  The texts have at most eight scalar values, of
thirty that were chosen for their case variants and for the boundaries.
A repetition with numbers has at most three repetitions, and is inside
at most one other.  The seeds 21, 22 and 23, with 4,000, 40,000 and
20,000 regular expressions, give 512,000 texts.  In 56,750 of the
regular expressions no repetition repeats a part that can match an empty
stretch (`regular-expression-repetitions-nonempty-p`): on their 454,000
texts the first match and the stretches of the groups are the same.  On
the 58,000 texts of the other 7,250 they are the same but for 2 texts of
one regular expression, where the first match differs.

This comparison settled three readings.  The classes `\w`, `\d` and
`\s` are the compatibility properties `word`, `digit` and `space` in
the Standard variant.  The line boundaries are not those of UTS #18,
Section 1.6: a line ends with U+000A only, or, in the CRLF mode, with
U+000D U+000A, U+000D or U+000A.  And the order of the matches of a
repetition whose repeated part can match the empty stretch is the one
of `regular-expression-match-ends`: such a match ends the repetition if
it is the first match of the repeated part and is passed over if it is a
later one.  A definition that passed over all of them differed from the
crate on 10 of 16,000 texts, and one that ended the repetition at each
of them on 2 of 160,000; in the crate, `X+` and `X X*` do not always
have the same first match.  The repetitions with numbers are read as
the crate builds them: `X{n,}` is one fewer `X` in a row and then `X+`,
and `X{n,m}` is `n` in a row and then optional parts one inside the
other.  The comparison does not cover `(?-u:...)` inside `(?i:...)`,
nor the search in bytes.

The crate does not always have the order of
`regular-expression-match-ends` for a repetition of a part that can
match the empty stretch.  The smallest example found is `(?:a*b??)+` on
`ab`: the crate finds the match from 0 to 1, and the library the one
from 0 to 2.  After `a*b??` has matched `a`, the library tries `a*b??`
again from 1, where it matches `b`, before it takes the end at 1.  The
results of the crate here and on `(?:c|a*b??)+` are those of a matcher
that does not enter a part of the regular expression twice at the same
position of the text: at 1 it is still in `a*`, does not enter it
again, and takes the end at 1 first.  The 2 texts above are of this
kind, with `(?:(?:.)*?)*a`.  A definition that agrees with
the crate on these would be a search of the automaton that the crate
builds; the library has no such definition.  To repeat the comparison:

```
cert.pl validation/compare-regex-matches
(cd validation/rust-regex && cargo run --release -- 16.0.0 21 4000) \
  > /tmp/regex-matches.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-regex-matches")
(in-package "UNICODE")
(compare-regex-matches (version-v16.0.0) "/tmp/regex-matches.lsp" state)
```

The code points that the names of properties stand for in a character
class were compared on 2026-12-23 with the same crate, by the program
`regex-properties` of `validation/rust-regex` and the book
`validation/compare-regex-properties`.  The book writes 5,151 names for
Unicode 16.0.0: every alias of every property of `PropertyAliases.txt`;
every alias of every value of `General_Category` and of `Script`, which
can be written without the name of the property; and, for every
property with values in `PropertyValueAliases.txt` and for
`Script_Extensions`, the short name of the property with every alias of
every value, and its long name with the long name of every value.  The
program writes, for each name, whether the crate accepts it in `\p{...}`
and the scalar values that it matches there.  The crate accepts 1,907 of
the names, and each of them stands for the same code points in the
library, without the surrogates, which a text of the crate cannot have.
No name that the crate accepts is unknown to the library.  The library
accepts 3,032 names that the crate does not.  Of these, 670 are a binary
property with a value, such as `\p{Alphabetic=Yes}`: the crate accepts
no binary property with a value.  Another 2,301 are the names of the
values of twenty properties that the crate does not have: `Block`,
`Canonical_Combining_Class`, `Jamo_Short_Name` and seventeen enumerated
properties, from `Bidi_Class` to `Vertical_Orientation`.
The 61 others are: the general
category `Cs` and the script `Hrkt`, which no scalar value has; the four
values of `Grapheme_Cluster_Break` and of `Word_Break` that are in the
file and that no code point has; the value `Other` of the three break
properties; the script `Unknown`; the binary properties
`Composition_Exclusion`, `Full_Composition_Exclusion` and
`Changes_When_NFKC_Casefolded`; and `\p{isc}`, which the library reads
as the group `C` of `General_Category` after an initial `is`.  Neither
accepts the other 212 names.  With the tables of 17.0.0 in place of
those of 16.0.0, 283 of the 1,907 names have different code points.
The comparison was run again on 2026-12-24, after nine properties got
names in the library.  To repeat it:

```
cert.pl validation/compare-regex-properties
```

then, in ACL2:

```
(include-book "validation/compare-regex-properties")
(in-package "UNICODE")
(write-regex-property-names (version-v16.0.0) "/tmp/regex-names.txt" state)
```

then:

```
(cd validation/rust-regex && \
 cargo run --release --bin regex-properties -- 16.0.0) \
  < /tmp/regex-names.txt > /tmp/regex-properties.lsp
```

and then, in ACL2:

```
(compare-regex-properties (version-v16.0.0) "/tmp/regex-properties.lsp" state)
```

The crate has none of the nine properties whose names were added on
2026-12-24: `Canonical_Combining_Class`, the four quick checks of
normalization, `Bidi_Paired_Bracket_Type`, `Indic_Conjunct_Break`,
`Joining_Group` and `Jamo_Short_Name`.  Their 755 names of the file
above were compared on that day with Perl 5.38.2, by the program
`validation/perl-properties.pl`, which writes its entries in the form
of the program for the crate, and the function
`compare-perl-properties` of the same book.  The tables of Perl 5.38.2
are those of Unicode 15.0.0, so the function compares only the scalar
values that were assigned in 15.0 or before it, by the `Age` of the
library.  Perl accepts 584 of the 755 names, and the library accepts
them all.  For 581 the code points are the same.  The 3 others are the
names of the joining group `Yeh`: Perl has U+0620 ARABIC LETTER
KASHMIRI YEH in it, and Unicode 16.0.0 moved that letter to a new
group, `Kashmiri_Yeh`.  The 171 names that Perl does not accept are
those of `Jamo_Short_Name` (156), which Perl does not have in a class,
of `Indic_Conjunct_Break` (12), which is newer than its tables, and of
`Kashmiri_Yeh` (3).  This comparison is of the names.  The values of
`Canonical_Combining_Class`, `Bidi_Paired_Bracket_Type`,
`Indic_Conjunct_Break` and `Joining_Group` for each code point were
compared with ICU for the three versions, and the quick checks of
sequences of code points with the crate `unicode-normalization`, as
said above.

Perl and the library do not read every number of a combining class in
the same way, where rule UAX44-LM1 has no definition (see "Issues found
in the specifications and in other software").  Both take `230` and
`0230` for the class 230, and neither takes `1 0` or `is10` for the
class 10.  Perl also accepts `+230`, a space before the number and
`2_3_0`, and does not accept `230.0` and `460/2`; the library has it
the other way.  Perl accepts only the 58 numbers that have a line in
`PropertyValueAliases.txt`, and the library every number from 0 to
254.  The program `validation/perl-numerals.pl` tries 22 numerals for
a combining class and 36 for a numeric value, and writes what Perl
does with each (`perl validation/perl-numerals.pl`).  To repeat the
comparison of the names, after the two steps in ACL2 above:

```
perl validation/perl-properties.pl ccc Canonical_Combining_Class \
  NFC_QC NFC_Quick_Check NFD_QC NFD_Quick_Check \
  NFKC_QC NFKC_Quick_Check NFKD_QC NFKD_Quick_Check \
  bpt Bidi_Paired_Bracket_Type InCB Indic_Conjunct_Break \
  jg Joining_Group JSN Jamo_Short_Name \
  < /tmp/regex-names.txt > /tmp/perl-properties.lsp
```

and then, in ACL2:

```
(compare-perl-properties "15.0" (version-v16.0.0)
                         "/tmp/perl-properties.lsp" state)
```

The values of `Numeric_Value` and the names of the code points were
compared with Perl 5.38.2 in the same way, on 2026-12-24.

For `Numeric_Value`, the function `write-numeric-value-names` of the
book `validation/compare-regex-properties` writes 145 names: `nv`
with `NaN` and with each of the 144 numbers that are the value of a
code point in 16.0.0.  Perl accepts 143 of them.  On the scalar values
that were assigned in 15.0 or before it, 135 have the same code points
and 8 do not: `NaN`, 0, 2, 7, 9, 200, 1000000 and 1000000000000.  They
differ by ideographs that have a numeric value in 16.0.0 and had none
in 15.0.0, such as U+4E24, whose value is 2, and by U+5146, whose
value went from 1000000000000 to 1000000: in the file
`extracted/DerivedNumericValues.txt` of Unicode 15.0.0 these code
points have no value, or the earlier one.  The 2 numbers that Perl
does not accept, 1000000000 and 10000000000000000, are the value of no
code point in that file.  To repeat the comparison, in ACL2, after
including the book:

```
(write-numeric-value-names (version-v16.0.0) "/tmp/nv-names.txt" state)
```

then

```
perl validation/perl-properties.pl nv < /tmp/nv-names.txt > /tmp/perl-nv.lsp
```

and, in ACL2:

```
(compare-perl-properties "15.0" (version-v16.0.0) "/tmp/perl-nv.lsp" state)
```

For `Name`, the book `validation/compare-perl-names` and the program
`validation/perl-names.pl` compare the code point that a string stands
for in `\p{na=...}`.  The function `write-perl-names` takes the code
points that were assigned in 15.0 or before it and whose names the
Unicode Character Database lists one by one, those that have aliases,
and every 199th code point, for the names that follow a pattern; for
each name and each alias it writes four strings: the name, the name in
small letters with underscores for the spaces, the name in small
letters without the spaces, and the name without its last character,
which is often not a name.  That is 136,020 strings.  For each, the
program says whether Perl accepts the class and whether the class is
the code point of this library and neither of the two next to it.
The results: 106,085 strings are the same code point here and in Perl;
29,902 are a code point neither here nor in Perl; 28 are a code point
here and Perl does not accept them; 5 are a code point here and
another one in Perl; and Perl accepts none that is no code point
here.  The 33 strings that differ all have an underscore next to a
hyphen that is not between two letters, such as `tibetan_letter_-a`:
see "Issues found in the specifications and in other software".
Perl has no class for the label of a code point, such as
`\p{na=control-0007}`, and none for `Name_Alias` as a property of its
own; this library has both, as UTS #18, Section 2.5, describes them.
To repeat the comparison, in ACL2, after including the book:

```
(write-perl-names "15.0" (version-v16.0.0) "/tmp/names.txt" state)
```

then

```
perl validation/perl-names.pl < /tmp/names.txt > /tmp/perl-names.lsp
```

and, in ACL2:

```
(compare-perl-names "15.0" (version-v16.0.0) "/tmp/perl-names.lsp" state)
```

The ranges of the twelve properties whose values are strings
(`property-string-classes`) were not compared with another engine:
Perl 5.38.2 has no classes for them.  Each is proved to be the code
points for which the function of the property, such as
`lowercase-mapping`, gives the value, and those functions were
compared as said above.

The properties of strings and the character classes with strings
(`string-classes`) were compared on 2026-12-24 with the regular
expressions of JavaScript with the flag `v`, in Node 22.23.5, which has
Unicode 17.0 (ICU 78.3), for 17.0.0, by the program
`validation/string-classes.js` and the book
`validation/compare-string-classes`.  For each of the seven properties
of strings, the code points whose string of one code point has the
property are the same: 1,193 for `Basic_Emoji` and for `RGI_Emoji`, in
80 ranges, and none for the five others.  So are 13,800 strings: each
string of two or more code points of `RGI_Emoji` and four made from it,
which are often not in the property (without its last code point,
without its first, with U+FE0F after it, and without each U+FE0F that it
has).  JavaScript and the library have the same ones in each property:
5,625 in `RGI_Emoji`, 2,267 in `RGI_Emoji_ZWJ_Sequence`, 1,492 in
`Basic_Emoji`, 1,330 in `RGI_Emoji_Modifier_Sequence`, 518 in
`RGI_Emoji_Flag_Sequence`, 12 in `Emoji_Keycap_Sequence` and 6 in
`RGI_Emoji_Tag_Sequence`.  The book has 25 classes, made with `\q{...}`,
the properties, the complement, the union, the intersection and the
difference; JavaScript has neither the full complement nor the
symmetric difference.  For 21 of them, JavaScript and the library agree
on which of 51 strings are in the class, and on the first match of the
class in each of 27 texts, which is that of the regular expression of
the class (`string-class-expression`) in each of the three named
orders.  JavaScript rejects the other four, which are valid here:
`[^\p{RGI_Emoji}]`, `[[^\p{Script=Greek}]&&[^\p{Basic_Emoji}]]`,
`[^\q{a|bc}]` and `[^[\q{ab}--\q{ab}]]`.  Each has the complement of
a class that could have strings, which UTS #18, Annex D, lets an
implementation reject; the last one is such a class by its form, and
has no string.  JavaScript accepts `[^\q{a}]` and
`[^[\p{RGI_Emoji}&&\p{Any}]]`.  To repeat the comparison, in ACL2:

```
(include-book "validation/compare-string-classes")
(write-string-class-cases (version-v17.0.0) "/tmp/cases.txt" state)
```

then

```
node validation/string-classes.js /tmp/cases.txt /tmp/results.lsp
```

and, in ACL2:

```
(compare-string-classes (version-v17.0.0) "/tmp/results.lsp" state)
```

The first match of the three named orders of the library
(`regular-expression-ordered-search`, with `:passing`, `:ending` and
`:rejecting`) was compared on 2026-12-23 with that of eight regular
expression engines: Perl 5.38.2; PCRE2 10.42, through PHP 8.3.6, without
its just-in-time compiler; the module `re` of Python 3.13.18;
`java.util.regex.Pattern` of OpenJDK 21.0.13; Ruby 3.3.6; JavaScript in
Node 22.23.5; the package `regexp` of Go 1.24.7; and the Rust crate
`regex` 1.13.2.  The script `validation/regex-orders/generate.py` makes
random regular expressions and eight random texts for each, and writes
them twice: as patterns for the engines, and as trees for the book
`validation/compare-regex-orders`.  A small program for each engine, in
the same directory, and the program `regex-first-matches` of
`validation/rust-regex` for the crate, write the first match of each
pattern in each text.  The book turns each tree into a regular
expression of the library, with a repetition with numbers of the
abstract syntax for each quantifier (`*` is the one with the numbers 0
and none, `+` the one with 1 and none, and `?` the one with 0 and 1),
and counts for each engine the texts on which its first match is that
of each order.

The patterns are in a syntax that the eight engines read in the same
way: the letters `a` and `b`, the classes `[ab]` and `[^a]`, the dot,
`\b`, `\B`, `^`, `$`, the empty group, concatenation, alternation,
non-capturing groups, `*`, `+`, `?`, the repetitions with numbers
`{n}`, `{n,}` and `{n,m}` with numbers up to 4, and the lazy form of
each but `{n}`, which Ruby reads as an option.  The texts have from one
to six characters, each `a`, `b` or a space.  There is no empty text,
because `\B` does not hold in the empty text in Python 3.13 (the
documentation of Python 3.14 says that it does from that version,
CPython issue 124130), which is not a matter of the order.  The
functions of the library list the end of every way of matching, so the
script leaves out a regular expression that has more than 2,000 ways
from one position of one of its texts, in the `:passing` order or in
the `:ending` order; it counts the ways by the definitions of the
library, without the lists.

The seed 1 gives 40,000 regular expressions and 320,000 texts, after
438 were left out.  No engine rejects a pattern.  The book counts three
kinds of regular expressions apart:

- In 18,444, no quantifier of the pattern (`*`, `+`, `?`, a repetition
  with numbers, or the lazy form of one) is on a part that can match the
  empty stretch (`regular-expression-repeated-parts-nonempty-p`).  The
  three orders are the same there, by a theorem, and on their 147,552
  texts the eight engines have the first match of the three orders.
- In 4,472, with 35,776 texts, a quantifier is on such a part, and no
  `X+` repeats one in the regular expression that the `:passing` order
  and the `:ending` order take
  (`regular-expression-repetitions-nonempty-p`), because for them `X?`
  is a choice and a repetition with numbers is made of copies.  Those
  two orders are the same there, by a theorem.  The first match of the
  `:rejecting` order is another on 1,611 of those texts.
- In the other 17,084, with 136,672 texts, an `X+` repeats such a part.
  The first matches of the `:passing` order and of the `:ending` order
  differ on 548 of those texts, those of the `:passing` order and of
  the `:rejecting` order on 7,797, and those of the `:ending` order and
  of the `:rejecting` order on 8,344.

The texts on which the first match of an engine is not that of an
order, of all the 320,000, are:

| Engine | Not `:passing` | Not `:ending` | Not `:rejecting` |
|--------|----------------|---------------|------------------|
| Perl | 548 | 0 | 9,955 |
| PCRE2 | 548 | 0 | 9,955 |
| Python | 548 | 0 | 9,955 |
| Java | 627 | 79 | 10,034 |
| Ruby | 614 | 66 | 10,021 |
| JavaScript | 9,408 | 9,955 | 0 |
| Go | 78 | 486 | 9,486 |
| The Rust crate | 78 | 486 | 9,486 |

So the `:ending` order gives the first match of Perl, of PCRE2 and of
Python on all the 320,000 texts, and the `:rejecting` order that of
JavaScript on all of them.  PCRE2 10.47, with and without its
just-in-time compiler, through version 0.7.1 of the Python package
`pcre2`, gives the results of Perl on all of them too; it was not run
through the book.  The file of the results of Go and that of the Rust
crate are the same.

The rule of the `:rejecting` order for a repetition is that of the
operation `RepeatMatcher` of the ECMAScript 2026 Language Specification
(ECMA-262, 17th edition, section 22.2.2.3.1): a repetition has a count
of the repetitions that are still to be made and of those that can
still be made, and once none is still to be made, a match of the empty
stretch by the repeated part is rejected.  So `(?:|a)?` matches `a`
from 0 to 1 in JavaScript and in that order, and the empty stretch at 0
in the seven other engines and in the two other orders.  The function
of the library lists the ends in the order in which that operation
calls the continuation of the repetition.

The 79 texts of Java are of 40 regular expressions, and the 66 texts of
Ruby are of 35; 41 of the first and 38 of the second are texts of the
second kind.  Each of them has a repetition with a least number of 2
or more of a part that can match the empty stretch.  The `:ending`
order takes such a repetition as copies (see
`regular-expression-repeat-exactly`), so that a copy that matches the
empty stretch is followed by the other copies, and Perl, PCRE2 and
Python do the same.  Java and Ruby do not always: `(?:a|^){2}b` finds
no match in `ab` in Java, and `(?:a|^){2,3}b` finds none in Ruby, where
`(?:a|^)(?:a|^)b` matches from 0 to 2 in both (see "Issues found in the
specifications and in other software").

With its just-in-time compiler, which PHP uses unless it is told not
to, PCRE2 10.42 differs from Perl on 10 texts of 5 of the regular
expressions; on 7 of them it finds no match, for example for
`(?:[^a]|(?:))a*[ab]*b?b` in `b a  a`.  PCRE2 10.47 does not.

To repeat the comparison, which takes about 20 minutes and 5 GB in
ACL2:

```
cert.pl validation/compare-regex-orders
cd validation/regex-orders
python3 generate.py 1 40000 /tmp/patterns.tsv /tmp/trees.lsp
perl first-matches.pl < /tmp/patterns.tsv > /tmp/perl.lsp
php -d pcre.jit=0 first-matches.php < /tmp/patterns.tsv > /tmp/pcre2.lsp
python3 first-matches.py < /tmp/patterns.tsv > /tmp/python.lsp
java FirstMatches.java < /tmp/patterns.tsv > /tmp/java.lsp
ruby first-matches.rb < /tmp/patterns.tsv > /tmp/ruby.lsp
node first-matches.js < /tmp/patterns.tsv > /tmp/javascript.lsp
go run first-matches.go < /tmp/patterns.tsv > /tmp/go.lsp
(cd ../rust-regex && cargo run --release --bin regex-first-matches) \
  < /tmp/patterns.tsv > /tmp/rust.lsp
```

and then, in ACL2, with as many of the files of results as wanted:

```
(include-book "validation/compare-regex-orders")
(in-package "UNICODE")
(compare-regex-orders (match-order-ending) (version-v16.0.0)
                      "/tmp/trees.lsp"
                      '("/tmp/perl.lsp" "/tmp/pcre2.lsp" "/tmp/python.lsp"
                        "/tmp/java.lsp" "/tmp/ruby.lsp"
                        "/tmp/javascript.lsp" "/tmp/go.lsp" "/tmp/rust.lsp")
                      state)
```

It prints the numbers of the texts on which two of the orders differ,
and for each file the first ten texts on which the first match is not
that of the order given, and the numbers for the three orders and for
each of the three kinds.

The stretches of the capturing groups in the named orders
(`regular-expression-ordered-search-captures`) were compared on
2026-12-24 with those of four of the engines: JavaScript in Node
22.23.5; PCRE2 10.42, through PHP 8.3.6, without its just-in-time
compiler; the module `re` of Python 3.13.18; and Perl 5.38.2.  With the
word `groups` as its last argument, `generate.py` makes about one part
in four of a regular expression a capturing group, with the numbers in
the order of the opening parentheses.  The programs `first-matches.js`,
`first-matches.php`, `first-matches.py` and `first-matches.pl` write,
after the two positions of a match, the stretch of each group, or `nil`
for a group that has none.  The book
`validation/compare-regex-captures` turns each tree into a regular
expression of the library as the book of the orders does, with the
groups, and counts for each engine the texts on which the first match
and the stretches of the groups are those of an order, those on which
the match is and the stretches are not, and the others.

The seed 11 gives 4,000 regular expressions, after 33 were left out,
and 3,014 of them have a group; the seed 12 gives 16,000, after 180
were left out, and 11,759 of them have a group.  Together they have
160,000 texts.  No engine rejects a pattern.  With the version 17.0.0
of the library:

| Engine | Order | The match and the stretches | The match alone | Another match |
|--------|-------|-----------------------------|-----------------|---------------|
| JavaScript | `:rejecting` | 160,000 | 0 | 0 |
| PCRE2 | `:ending` | 159,998 | 0 | 2 |
| Python | `:ending` | 159,993 | 7 | 0 |
| Perl | `:ending` | 158,190 | 1,810 | 0 |

So the `:rejecting` order, in which each repetition of a repeated part
starts without the captures of the groups of that part, gives the match
and the stretches of JavaScript on all the texts.

The `:ending` order, in which a capture stays until the group matches
again, gives those of PCRE2 on all the texts but two.  The two are
texts of one regular expression, `(?:b|^|a|\B){0}[ab]`, in which PCRE2
finds no match where the library finds the letter after one or two
spaces (see "Issues found in the specifications and in other
software").  PCRE2 10.47, with and without its just-in-time compiler,
through version 0.7.1 of the Python package `pcre2`, writes the file of
results of PCRE2 10.42 for each of the two seeds; it was not run
through the book.  With its just-in-time compiler PCRE2 10.42 finds no
match on 3 more texts, of 2 regular expressions.

The 7 texts of Python are of 2 regular expressions.  Each has an `X+?`
whose part can match the empty stretch by an alternative with a group.
In the `:ending` order a repetition that matches the empty stretch ends
an `X+`, also when it is the first one, and PCRE2 does the same.
Python does not end the `X+` after the first one: `(?:(^)|a)+b` in `ab`
gives the group the empty stretch at 0 in Python, which is what the
first group of `(?:(^)|a)(?:(^)|a)*b` has in Python, in PCRE2 and in
Perl.  The group of `(?:(^)|a)+b` has no capture in PCRE2, in Perl and
in JavaScript.  The tests `regular-expression-ordered-captures` have
the two forms in the `:ending` order: no capture for `X+`, and the
empty stretch at 0 for `X` followed by `X*`.

Perl has other stretches on 1,810 texts, and neither rule of the
library is its rule.  In `ab`, after the two repetitions, the group of
`(?:b|(a))*` has the letter `a` in Perl, as in PCRE2, in Python and in
the `:ending` order, and the group of `(?:(a)|b)*` has no capture in
Perl, as in JavaScript and in the `:rejecting` order.  The page
`pcre2compat` of the documentation of PCRE2 says that Perl and PCRE2
differ in the captures when a part is repeated, with the example of
`^(a(b)?)+$` in `aba`, whose second group has no capture in Perl and
the letter `b` in PCRE2.  The library has no model of the captures of
Perl.

To repeat the comparison for the seed 11, which takes about 8
minutes and 2 GB in ACL2:

```
cert.pl validation/compare-regex-captures
cd validation/regex-orders
python3 generate.py 11 4000 /tmp/patterns.tsv /tmp/trees.lsp groups
node first-matches.js < /tmp/patterns.tsv > /tmp/javascript.lsp
php -d pcre.jit=0 first-matches.php < /tmp/patterns.tsv > /tmp/pcre2.lsp
python3 first-matches.py < /tmp/patterns.tsv > /tmp/python.lsp
perl first-matches.pl < /tmp/patterns.tsv > /tmp/perl.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-regex-captures")
(in-package "UNICODE")
(compare-regex-captures (match-order-rejecting) (version-v17.0.0)
                        "/tmp/trees.lsp"
                        '("/tmp/javascript.lsp")
                        10
                        state)
(compare-regex-captures (match-order-ending) (version-v17.0.0)
                        "/tmp/trees.lsp"
                        '("/tmp/pcre2.lsp" "/tmp/python.lsp"
                          "/tmp/perl.lsp")
                        10
                        state)
```

For each file it prints the first texts on which the stretches differ
and the first on which the match differs, up to the given number of
each, and then the three numbers.  The seed 12 is the same with 12 and
16000 in the line of `generate.py`; it took about four times as long,
and more than 5 GB with the three files in one call.

The lists of the matches of the three named iterations
(`regular-expression-all-matches`, with `:retrying`, `:advancing` and
`:skipping`) were compared on 2026-12-26 with those of the eight
engines of the comparison of the orders, in the same versions.  Each
engine lists the matches of a text one after the other: Perl with the
modifier `g`; PCRE2 through the function `preg_match_all` of PHP; the
function `finditer` of Python; the method `find` of the class
`java.util.regex.Matcher`; the method `scan` of Ruby; the method
`matchAll` of JavaScript, with the flags `g` and `u`; the method
`FindAllStringIndex` of Go; and the method `find_iter` of the Rust
crate.  The programs `all-matches` of `validation/regex-orders`, and
the program `regex-all-matches` of `validation/rust-regex` for the
crate, write the list for each pattern and each text of the file that
`generate.py` makes.  The book `validation/compare-regex-iterations`
counts, for each engine, the texts on which its list is that of each
of the nine pairs of an order and an iteration.  It counts apart the
regular expressions in which no quantifier is on a part that can match
the empty stretch (`regular-expression-repeated-parts-nonempty-p`): for
those the three orders are the same, by a theorem, so that a difference
is one of the iterations.

The seed 1 gives 10,000 regular expressions, after 117 were left out,
and 80,000 texts.  No engine rejects a pattern.  In 4,593 of the
regular expressions no quantifier is on a part that can match the empty
stretch; they have 36,744 texts.  With the version 16.0.0 of the
library, the texts on which the list of an engine is that of an
iteration:

| Engine | `:retrying` | `:advancing` | `:skipping` |
|--------|-------------|--------------|-------------|
| Perl, PCRE2, Python | 36,744 | 34,312 | 30,650 |
| Java, Ruby, JavaScript | 34,312 | 36,744 | 32,616 |
| Go, the Rust crate | 30,650 | 32,616 | 36,744 |

So each engine has one of the three iterations on all those texts.  For
the 5,407 other regular expressions, with 43,256 texts, the best pair
for each engine is that iteration with the order of its first match:

| Engine | Order | Iteration | Texts with that list | Others |
|--------|-------|-----------|----------------------|--------|
| PCRE2 | `:ending` | `:retrying` | 43,256 | 0 |
| Python | `:ending` | `:retrying` | 43,246 | 10 |
| Perl | `:ending` | `:retrying` | 43,238 | 18 |
| JavaScript | `:rejecting` | `:advancing` | 43,256 | 0 |
| Ruby | `:ending` | `:advancing` | 43,239 | 17 |
| Java | `:ending` | `:advancing` | 43,237 | 19 |
| Go, the Rust crate | `:passing` | `:skipping` | 43,227 | 29 |

Go and the Rust crate write the same file of results.  They, Java and
Ruby do not have the first match of one of the three orders on every
text (see the comparison of the orders above), and a list is made of
first matches, each from the end of the one before.

The texts of Perl and of Python are of another kind.  The first match
of both is that of the `:ending` order on every text of the comparison
of the orders.  The `:retrying` iteration also uses the second match of
the order: after an empty match, the next match is the first match at
the same position that is not empty.  Perl differs from PCRE2 on 18
texts of 7 patterns, and Python on 10 texts of 4 of those; each of the
7 has a repetition with numbers of a part that can match the empty
stretch.  For `(?:a|b*?|a){0,2}` in `aba`, the three engines list the
first letter and then the empty stretch at 1.  PCRE2 and the library
then list the letter `b`, the letter `a` and the empty stretch at 3;
Perl and Python list `ba`, from 1 to 3, and the empty stretch at 3.  In
the `:ending` order, a repetition with numbers is the regular
expression that it stands for, made of copies: a first copy that
matches the empty stretch does not end the repetition, and the second
copy can match the letter `b`.  In Perl and in Python the match from 1
to 3 comes before the match from 1 to 2.  None of the three orders of
the library gives the list of Perl, or that of Python, on all the
texts.

To repeat the comparison, which takes about 10 minutes in ACL2:

```
cert.pl validation/compare-regex-iterations
cd validation/regex-orders
python3 generate.py 1 10000 /tmp/patterns.tsv /tmp/trees.lsp
perl all-matches.pl < /tmp/patterns.tsv > /tmp/perl.lsp
php -d pcre.jit=0 all-matches.php < /tmp/patterns.tsv > /tmp/pcre2.lsp
python3 all-matches.py < /tmp/patterns.tsv > /tmp/python.lsp
java AllMatches.java < /tmp/patterns.tsv > /tmp/java.lsp
ruby all-matches.rb < /tmp/patterns.tsv > /tmp/ruby.lsp
node all-matches.js < /tmp/patterns.tsv > /tmp/javascript.lsp
go run all-matches.go < /tmp/patterns.tsv > /tmp/go.lsp
(cd ../rust-regex && cargo run --release --bin regex-all-matches) \
  < /tmp/patterns.tsv > /tmp/rust.lsp
```

and then, in ACL2, with as many of the files of results as wanted:

```
(include-book "validation/compare-regex-iterations")
(in-package "UNICODE")
(compare-regex-iterations (match-order-ending)
                          (match-iteration-retrying)
                          (version-v16.0.0)
                          "/tmp/trees.lsp"
                          '("/tmp/perl.lsp" "/tmp/pcre2.lsp"
                            "/tmp/python.lsp")
                          state)
```

For each file it prints the first ten texts on which the list is not
that of the order and the iteration given, and then the counts for the
nine pairs.

The RGI emoji sets were compared on 2026-12-02 with those of ICU 76.1
(Unicode 16.0.0), 78.3 (17.0.0) and 79.1 (18.0.0), built as above, by the
script `validation/icu-emoji.py` and the book
`validation/compare-emoji`.  ICU has the seven properties of strings of
UTS #51 (`Basic_Emoji`, `Emoji_Keycap_Sequence`, the four RGI sets of
sequences, and `RGI_Emoji`), and gives the strings of each.  For each
property and each version, every string of ICU is in the set of the
library, and the two sets have the same number of strings (3,790 RGI
emoji in 16.0.0, 3,953 in 17.0.0 and 3,972 in 18.0.0).  ICU has no
property for the variation sequences, so those are checked by the
theorems alone.  To repeat this:

```
cert.pl validation/compare-emoji
python3 validation/icu-emoji.py 16.0.0 ICU_76_LIB_DIR > /tmp/emoji-16.lsp
python3 validation/icu-emoji.py 17.0.0 ICU_78_LIB_DIR > /tmp/emoji-17.lsp
python3 validation/icu-emoji.py 18.0.0 ICU_79_LIB_DIR > /tmp/emoji-18.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-emoji")
(in-package "UNICODE")
(compare-emoji (version-v16.0.0) "/tmp/emoji-16.lsp" state)
(compare-emoji (version-v17.0.0) "/tmp/emoji-17.lsp" state)
(compare-emoji (version-v18.0.0) "/tmp/emoji-18.lsp" state)
```

The sets of code points of the identifiers of UAX #31 were compared on
2026-12-10 with ICU 76.1 (Unicode 16.0.0), 78.3 (17.0.0) and 79.1
(18.0.0), built as above, by the script `validation/icu-identifiers.py`
and the book `validation/compare-identifiers`.  UAX #31 gives the
lexical classes of its kinds of identifiers as sets of code points, in
the UnicodeSet notation of UTS #35 or in words.  The script has a
pattern in that notation for each of fifteen sets, and ICU evaluates
the patterns (`uset_openPattern`) with its own data of the properties
and its own operations on sets: `Start` and `Continue` of the default
identifiers, of the `ID` identifiers, of the operators, of the
Mathematical Compatibility Notation Profile and of the Default Ignorable
Exclusion Profile; `Continue` of the hashtag identifiers, with the
pattern that UAX #31 gives; the code points of immutable identifiers;
the ignorable format controls and the horizontal space of
`Pattern_White_Space`; and the characters of syntax of the mathematical
profile.  A sixteenth set is the code points that the full case folding
of ICU (`u_strFoldCase`) changes and that do not have
`Changes_When_Casefolded` in ICU.  For each version, each of the sixteen
sets is the set of the library: for example 971,700 code points of
immutable identifiers in the three versions; 2,680, 2,681 and 2,685
code points that start an operator; 148,189, 152,199 and 165,041 code
points in `Continue` of the hashtag identifiers; and the 24 code points
of `changes-when-casefolded-exceptions`.

The identifiers of strings were compared on 2026-12-10 with Python 3.14
(Unicode 16.0.0) and Python 3.15.0b4 (17.0.0), by the script
`validation/python-identifiers.py` and the same book.  The names of
Python are the identifiers of UAX #31 for the default classes with the
underscore added to `Start`, and the parser puts each name in NFKC,
which is requirement UAX31-R4 with that form.  The script writes the
empty string and 200,000 strings of one to six code points, drawn so
that many are identifiers or almost, and for each what
`str.isidentifier` says and, when the string is an identifier, the name
that the parser gives for it (`ast.parse`).  For each of the two
versions, `identifier-syntax-p` with those classes agrees with
`str.isidentifier` on every string (67,152 of the strings are
identifiers in 16.0.0 and 67,308 in 17.0.0), and the name of each
identifier is its form in NFKC as `to-normalization-form` gives it (in
16.0.0 that form is not the string for 19,753 of the identifiers).  To
repeat the two comparisons:

```
cert.pl validation/compare-identifiers
python3 validation/icu-identifiers.py 16.0.0 ICU_76_LIB_DIR \
  > /tmp/identifiers-16.lsp
python3 validation/icu-identifiers.py 17.0.0 ICU_78_LIB_DIR \
  > /tmp/identifiers-17.lsp
python3 validation/icu-identifiers.py 18.0.0 ICU_79_LIB_DIR \
  > /tmp/identifiers-18.lsp
python3.14 validation/python-identifiers.py 16.0.0 200000 31 \
  > /tmp/strings-16.lsp
python3.15 validation/python-identifiers.py 17.0.0 200000 31 \
  > /tmp/strings-17.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-identifiers")
(in-package "UNICODE")
(compare-identifier-sets (version-v16.0.0) "/tmp/identifiers-16.lsp" state)
(compare-identifier-sets (version-v17.0.0) "/tmp/identifiers-17.lsp" state)
(compare-identifier-sets (version-v18.0.0) "/tmp/identifiers-18.lsp" state)
(compare-identifier-strings (version-v16.0.0) "/tmp/strings-16.lsp" state)
(compare-identifier-strings (version-v17.0.0) "/tmp/strings-17.lsp" state)
```

The two methods of the class `Character` of Java for the identifiers of
Unicode were compared once, on 2026-12-10, with a program that is not in
this directory.  Their documentation gives them as a profile of
UAX31-R1: `Start` is `ID_Start` with U+2E2F, and `Continue` is that,
`ID_Continue` and the characters that `isIdentifierIgnorable` takes.
OpenJDK 21.0.12 has Unicode 15.0.0, which the library does not have.  On
the 288,767 code points that it has as assigned,
`isUnicodeIdentifierStart` is that `Start` with `ID_Start` of 16.0.0, and
`isUnicodeIdentifierPart` is that `Continue` with the two properties of
16.0.0, except for U+30FB KATAKANA MIDDLE DOT and U+FF65 HALFWIDTH
KATAKANA MIDDLE DOT, which have `Other_ID_Continue` from Unicode 15.1.0
on.

The parts of UTS #18 that the library has were compared on 2026-12-10
with ICU 76.1 (Unicode 16.0.0), 78.3 (17.0.0) and 79.1 (18.0.0), built as
above, by the script `validation/icu-regular-expressions.py` and the
book `validation/compare-regular-expressions`.  The script writes
thirty-four sets of code points, of four kinds:

- Seventeen are the compatibility properties of Annex C: the thirteen of
  the Standard column and the four that differ in the POSIX Compatible
  column.  Each is the pattern of its row of the table, which ICU
  evaluates (`uset_openPattern`) with its own data of the properties
  and its own operations on sets.
- Five are the properties that ICU implements for Annex C by functions
  of its own: `[:alnum:]`, `[:blank:]`, `[:graph:]`, `[:print:]` and
  `[:xdigit:]`.
- Six are what the regular expressions of ICU (`uregex`) match: the
  classes for a word character, a digit, a white space character, a
  horizontal and a vertical white space character, and the pattern for a
  newline sequence, each matched against a text of all the code points.
- Six are closures under simple case folding (`uset_closeOver` with
  `USET_SIMPLE_CASE_INSENSITIVE`): of `lower`, of `upper`, of `alpha`,
  of ASCII, of the marks, and of the example of UTS #18, Section 1.5.

For each version, each of the thirty-four sets is the set of the
library: for example 144,667, 149,366 and 162,226 code points of `word`,
both from the pattern of Annex C and from the class of the regular
expressions; 292,447, 297,250 and 310,257 of `graph`, both from the
pattern and from the function of ICU; 9,239, 9,343 and 9,490 of `punct`
in the POSIX Compatible variant; and 4,028, 4,082 and 4,247 in the
closure of `lower`.  The script also writes the closure of each code
point alone: the code points whose closure has another code point are
those of `simple-case-variants` (2,938, 2,994 and 3,035), and each
closure has the code points of `simple-case-equivalents`.  Last, the
script writes 20,000 random texts of up to twelve code points, over two
letters, a tab, a space, the seven code points that are a newline
sequence by themselves and two information separators, with the pieces
of each text between the matches of the pattern for a newline sequence:
for every text they are the lines of `logical-lines`.  As a control,
the files of 16.0.0 and of 17.0.0 were compared with the next version of
the library: 40 of the 68 sets, and 711 and 2,542 of the closures, are
then reported as different.

Three classes of the regular expressions of Python (module `re`, for
patterns that are strings) were compared on the same day with Python
3.14 (Unicode 16.0.0) and Python 3.15.0b4 (17.0.0), by the script
`validation/python-regular-expressions.py` and the same book.  Python
does not define them by UTS #18.  The script writes the code points
that each class matches, and the book has what they are in terms of the
properties.  The class for a digit is the standard `digit` (760 and 770
code points).  The class for a white space character is `White_Space`
with the four code points from U+001C to U+001F (29 code points).  The
class for a word character is the letters, the code points whose
`Numeric_Type` is not `None`, and U+005F LOW LINE (142,940 and 147,597
code points); it has no marks, so it is not `word`.  To repeat the two
comparisons:

```
cert.pl validation/compare-regular-expressions
python3 validation/icu-regular-expressions.py 16.0.0 ICU_76_LIB_DIR \
  > /tmp/regex-16.lsp
python3 validation/icu-regular-expressions.py 17.0.0 ICU_78_LIB_DIR \
  > /tmp/regex-17.lsp
python3 validation/icu-regular-expressions.py 18.0.0 ICU_79_LIB_DIR \
  > /tmp/regex-18.lsp
python3.14 validation/python-regular-expressions.py 16.0.0 \
  > /tmp/python-regex-16.lsp
python3.15 validation/python-regular-expressions.py 17.0.0 \
  > /tmp/python-regex-17.lsp
```

and then, in ACL2:

```
(include-book "validation/compare-regular-expressions")
(in-package "UNICODE")
(compare-regular-expressions (version-v16.0.0) "/tmp/regex-16.lsp" state)
(compare-regular-expressions (version-v17.0.0) "/tmp/regex-17.lsp" state)
(compare-regular-expressions (version-v18.0.0) "/tmp/regex-18.lsp" state)
(compare-regular-expressions (version-v16.0.0) "/tmp/python-regex-16.lsp"
                             state)
(compare-regular-expressions (version-v17.0.0) "/tmp/python-regex-17.lsp"
                             state)
```

The classes of the class `java.util.regex.Pattern` of Java were compared
once, on 2026-12-10, with a program that is not in this directory, on
the 288,767 code points that OpenJDK 21.0.12 has as assigned, against
the properties of 16.0.0.  Its documentation says that, with the flag
`UNICODE_CHARACTER_CLASS`, the POSIX classes and the classes for a
digit, a white space character and a word character conform to Annex C.
With the flag, the twelve POSIX classes that are compatibility
properties and those three are the
standard compatibility properties, except that `alpha` and `alnum` do
not have U+0363 to U+036F and U+1DD3 to U+1DE6, 33 code points that
have `Other_Alphabetic` from Unicode 16.0.0 on.  Without the flag, each
is the set of `compatibility-property-ascii-ranges` for the POSIX
Compatible variant.  The class for a vertical white space character is
the seven code points of `newline-character-p`, and on 20,000 random
texts the pieces between the matches of the linebreak matcher are the
lines of `logical-lines`.  The class for a horizontal white space
character is `blank` with U+180E MONGOLIAN VOWEL SEPARATOR, which the
documentation lists.  The matching without regard to case, with the
flags `CASE_INSENSITIVE` and `UNICODE_CASE`, was compared with
`simple-case-equivalents` on the 2,888 of those code points that match
another code point in OpenJDK or in the library.  It is the same for all
but eleven.  Six of those are U+0390,
U+03B0, U+1FD3, U+1FE3, U+FB05 and U+FB06, for three lines that the file
`CaseFolding.txt` has from Unicode 15.1.0 on.  The other five are
described under "Issues found", below, with what a pattern for
`Hex_Digit` matches.

Not compared with another implementation: the relations that POSIX
requires among its classes, which are theorems about the compatibility
properties, and the class of the simple word characters of UTS #18,
RL1.4, which is a short definition on top of what is compared; the
identifier syntax with
code points in `Medial`, for which what says that the recognizer is
right is the theorem that it accepts what the grammar derives; the
name characters of XML, whose ranges are copied from the Recommendation,
and whose numbers are those of the table of UAX #31; and the comparison
of hashtag identifiers, which is toNFKC_Casefold, compared above.
Also not compared: the bidirectional skeleton as
a whole (its two parts are, above: the displayed text and the internal
skeleton; and the tests have the worked example of UTS #39); the
resolved script set of a list, the three classes of confusable strings,
and mixed-number detection, which are short definitions on top of what is
compared; the tests have the examples of UTS #39 for each.  The chunks of
an identifier are not compared with another implementation either.  The
tests have the thirteen examples of the table of UTS #55, Section
5.1.2.1, as lists of chunks and as the positions of the boundaries that
the table marks, of which three are at the start of an example; that is
all the evidence there is that the definition is the one the
specification means.  The confusing chunks are not compared with another
implementation either: of the six examples of the table of Section
5.1.2.2, the three confusing ones are theorems
(`confusing-chunk-examples`), and so are the three visibly mixed-script
ones (`visibly-mixed-script-chunk-examples`); one of the confusing ones
is confusing in 16.0.0 and 17.0.0 and visibly mixed-script in 18.0.0
(see "Issues found in the specifications and in other software").  The
file
`confusablesSummary.txt` of UTS #39 is not used as a test: its groups of
look-alike strings are not the classes of strings with the same skeleton
(by the second implementation, 73 of its 3,417 groups in 17.0.0, and 31
of its 3,138 groups in 18.0.0, have members with different skeletons).

To repeat this (it needs `acl2` and `cargo`, and for the Python part an
interpreter with the right version of Unicode; `UCD_DIR` is the directory
with the files of the version, for the skeletons and the aliases of the
Python part and for the labels):

```
cert.pl validation/dump
UCD_DIR=/tmp/ucd-16.0.0 \
  validation/run.sh 16.0.0 /tmp/unicode-validation python3.14
UCD_DIR=/tmp/ucd-17.0.0 \
  validation/run.sh 17.0.0 /tmp/unicode-validation python3.15
UCD_DIR=/tmp/ucd-18.0.0 \
  validation/run.sh 18.0.0 /tmp/unicode-validation
```

Then, for ICU and `unicodedata2`, with Docker, on the directory in which
`run.sh` has written its files:

```
docker build -t unicode-oracles -f validation/icu/Dockerfile validation
docker run --rm --user "$(id -u):$(id -g)" \
       -v /tmp/unicode-validation:/work \
       -v /tmp/ucd-18.0.0:/ucd/18.0.0:ro unicode-oracles
```

The image has ICU 76.1, 78.3 and 79.1, built from their sources at the
commits that the `Dockerfile` names, and `unicodedata2` 18.0.0; building
it takes about ten minutes.  Its script `validation/icu/compare-all.sh`
runs the two oracles for each version whose files are in the directory,
and `validation/compare.py`.  Without Docker, build one ICU with
`validation/icu/build-icu.sh` and give its directory `lib` to `run.sh` in
the environment variable `ICU_LIB_DIR`; and give `run.sh`, as its
Python, an interpreter that has `unicodedata2` installed.

The script does not report "no differences" when ACL2 fails or is cut
short.  It first removes the files that ACL2 wrote for the version in an
earlier run, and it stops if ACL2 does not write one of its five files.
The file of the pairs, the file of the Stream-Safe sequences, the file
of the quick check and the file of the named sequences end with
the line `#end`, which ACL2 writes last, and the programs that read them
stop if that line is not there.  `validation/compare.py` stops if a file
does not have a line for each of the 1,114,112 code points.

### A check of the display of source code on small lines (`tools/`)

The book `source-code-ordering-theorem` proves that, when a line meets
three conditions (`isolate-insertion-conditions-p`), the equivalent isolate
insertion of UTS #55, Section 4.1.2.1, displays the characters of the line
in the order of the basic ordering, and gives each character levels of the
same parity as the basic ordering does; the parity of the level is the
direction of the character, on which its mirroring depends.  One statement
about the two descriptions of the basic ordering is not proved: that they
give the same order and the same parities under wider conditions.  The
wider conditions allow three things that the conditions of the theorems
do not:

- an isolate initiator of an atom without its `PDI` in the atom;
- white space at the end of an atom inside an embedding, an override or
  an isolate of the atom, when rule L1 gives that white space the
  paragraph embedding level of the line and the atom displayed alone has
  the same paragraph embedding level;
- an embedding, an override or an isolate that starts at an embedding
  level above 119, when rules X1 to X8 give no level above 121 in the
  atom.

The book `tools/isolate-insertion-check` defines a check of that
statement, and of the two theorems, on small lines, which is run by hand:

```
(include-book "kestrel/unicode/tools/isolate-insertion-check" :dir :system)
(unicode::isolate-insertion-check (unicode::version-v18.0.0))
```

It evaluates the two descriptions on every line of one atom of at most
three characters, of two atoms of at most two characters each, and of
three atoms of at most one character each.  The characters are eleven: a
letter of each direction, a digit, a space, a tab, a left parenthesis,
`LRI`, `RLI`, `PDI`, `RLE` and `PDF`.  An atom can be empty and has any of
the four kinds.  That is 399,472 lines; each is taken with the atoms in
either order and with each of the three directions of the paragraph of the
line with the isolates, which makes 2,396,832 cases.  The counts are the
same in 16.0.0, 17.0.0 and 18.0.0:

| Cases | Number |
|---|---|
| All | 2,396,832 |
| That meet the conditions of the theorems | 582,031 |
| Of those, with different orders (none, by the first theorem) | 0 |
| Of those, with a character whose levels have different parities (none, by the second theorem) | 0 |
| That meet the wider conditions | 1,076,247 |
| Of those, with different orders or different parities | 0 |
| That meet the conditions of the theorems and not the wider ones | 0 |
| That do not meet the wider conditions, with the same orders and parities | 304,889 |
| That do not meet the wider conditions, with different orders or parities | 1,015,696 |

A second check of the same book is on lines with a longer atom, in which
an embedding or an isolate has room for characters and for white space
after them:

```
(unicode::isolate-insertion-check-long 5 (unicode::version-v18.0.0))
```

The first atom of a line has exactly four or five characters, among nine
(the eleven above without the tab and the parenthesis), and is of the kind
other or comment content.  The line has that atom alone or followed by one
of five atoms: a letter of either direction, a space, a tab, or a comment
that starts with a space.  Each line is taken with the atoms in either
order and with each of the three directions of the paragraph.  The counts
are again the same in 16.0.0, 17.0.0 and 18.0.0:

| Cases | First atom of 4 characters | First atom of 5 characters |
|---|---|---|
| All | 472,392 | 4,251,528 |
| That meet the conditions of the theorems | 89,004 | 606,045 |
| Of those, with different orders or different parities (none, by the theorems) | 0 | 0 |
| That meet the wider conditions | 203,640 | 1,670,592 |
| Of those, with different orders or different parities | 0 | 0 |
| That meet the conditions of the theorems and not the wider ones | 0 | 0 |
| That do not meet the wider conditions, with the same orders and parities | 76,331 | 706,089 |
| That do not meet the wider conditions, with different orders or parities | 192,421 | 1,874,847 |

The wider conditions are the function
`isolate-insertion-check-candidate-p` of that book.  Nothing is proved
about them: the two checks are evidence on these lines only.  One of the wider
conditions bounds the depth of the embeddings of an atom: rules X1 to X8
give no level above 121 in the atom displayed alone.  These small lines
cannot show that it is needed; the line with 61 nested embeddings of
`basic-ordering-with-isolates-differences` meets the other wider
conditions and its two orders differ, which the book checks when it is
certified.  A run of the first check takes about a minute for a
version, and about 0.6 GB of memory; the second check takes about twelve
seconds for four characters and about two minutes for five.  When the
book is certified, it runs the first check on 14,496 of the cases and the
second check on 5,832 cases with a first atom of two characters, in
18.0.0.

### A check of the conversion of source code to plain text (`tools/`)

UTS #55, Section 5.2, says three things of its conversion to plain text
(`plain-text-conversion-of-atoms`): that it is idempotent; that the
converted text has the same appearance as the text when both are
displayed as Section 4.1 says; and that a text converted without an error
is displayed in that order as plain text, each line as a paragraph from
left to right, but for the lines of Section 5.2.1.  The first is proved
for the lines whose atoms meet three conditions
(`plain-text-conversion-of-atoms-idempotent`, in
`source-code-plain-text-theorem`); the two others are not proved for
it, and the third does not hold.  The book
`tools/plain-text-conversion-check` defines four checks, run by hand.
The first, the second and the fourth evaluate the three statements on
small lines, with the atoms from left to right; the third is about the
lines of Section 5.2.1.  The second and the fourth are also run with
the conversion that has the changes of this library
(`corrected-plain-text-conversion-of-atoms`, in
`source-code-plain-text-corrected`).  The display of Section 4.1 is
taken in two ways: with the
equivalent isolate insertion (`basic-ordering-with-isolates-order`), and
with each atom displayed alone (`basic-ordering-order`), for which rule
L1 applies at the end of each atom.  Two displays are compared as the
characters from left to right, each with the parity of its level,
without the characters that are not seen.

```
(include-book "kestrel/unicode/tools/plain-text-conversion-check"
              :dir :system)
(unicode::plain-text-conversion-check (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-digits nil (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-digits t (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-brackets (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-long-brackets
 (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-classes nil (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-classes t (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-classes-of-three
 nil (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-classes-of-three
 t (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-classes
 :marks-only (unicode::version-v18.0.0))
(unicode::plain-text-conversion-check-classes-of-three
 :marks-only (unicode::version-v18.0.0))
```

The first check is on the 66,564 lines of two atoms among 258: whitespace
atoms, numeric atoms, comment content atoms and other atoms of one or
two characters, over the letter `a`, U+05D0, the space, the tab, the
digit `1`, the plus sign, U+200E, U+202B RIGHT-TO-LEFT EMBEDDING, U+202C,
U+2067 RIGHT-TO-LEFT ISOLATE and U+2069 (the comments of the book say
which characters each kind of atom has).  Each line is taken as ended
by U+000A, as ended by U+2028 and as the end of the text.  The counts
are the same for 16.0.0, 17.0.0 and 18.0.0:

| Cases | Count |
|-------|-------|
| All | 199,692 |
| With an error | 91,826 |
| Whose converted line a second conversion changes | 0 |
| In which an atom has a `PDI` that matches no isolate initiator of the atom | 66,129 |
| Of the others, with a different appearance after the conversion, with the isolates | 180 |
| Of those, in which no comment content atom ends with white space | 0 |
| Of the others without an error, displayed in another order as plain text than with the isolates | 0 |
| Of the others, with a different appearance after the conversion, with each atom alone | 3,771 |
| Of the others without an error, displayed in another order as plain text than with each atom alone | 846 |

The lines of the two checks meet the three conditions of the theorem,
so that a second conversion changes none of them.  On these lines a
line converted without an error is displayed as plain text in the order
of the equivalent isolate insertion.  The 180 cases are lines such as a
comment content atom with U+05D0 and a space, followed by a space to
the end of the line: before the conversion rule L1 puts the space of
the comment at the level of the paragraph, and after it the U+200E that
the algorithm puts after the comment is in the way.  With each atom
displayed alone the appearance changes more often, because the comment
is then a paragraph from right to left before the conversion and one
from left to right, with an isolate, after it, and rule L1 puts the
white space at its end at another level: the tests have a block
comment for which this moves a space.  A line in which an atom has a
`PDI` that matches no isolate initiator of the atom is one that the
equivalent isolate insertion does not display in the basic ordering
(`basic-ordering-with-isolates-differences`); of those 66,129 cases, the
appearance with the isolates changes in 123, and 69 are displayed in
another order as plain text.

The second check is on the 24,389 lines of three atoms among 29, ended
by U+000A, with two more kinds of characters: U+0661 ARABIC-INDIC DIGIT
ONE, of the class `AN`, and the overrides U+202D and U+202E.  With `nil`
the algorithm is that of UTS #55; with `t` it is the loop over the
atoms of the conversion with the changes, in which the test of the end
of an atom also stops at a character of the class `AN`, and the test of
the start of an atom before which no mark can be put also stops at an
override.  The counts are the same for the three versions:

| Cases | UTS #55 | With the changes |
|-------|---------|------------------|
| All | 24,389 | 24,389 |
| With an error | 8,470 | 12,350 |
| Whose converted line a second conversion changes | 0 | 0 |
| With a different appearance after the conversion | 0 | 0 |
| Without an error, displayed in another order as plain text | 2,603 | 0 |

The 2,603 lines are converted without an error and are not displayed
in the basic ordering as plain text; with the changes there is no
such line, and 3,880 more lines are reported as errors.

The third check is about UTS #55, Section 5.2.1.  That section says
that a line in which a delimiter has a closing bracket can be converted
without an error and be displayed in another order as plain text, and
that an implementation may signal an error for such a line: after the
conversion, the two brackets of every bracket pair that rule N0 of the
Unicode Bidirectional Algorithm sets to `R` are to be in the same atom
(`plain-text-bracket-warning-p`).  The check is on the 600,625 lines of
two atoms among 775, ended by U+000A: a space, and the other atoms and
the comment content atoms of one to three characters among the letter
`a`, U+05D0, the parentheses and the square brackets.  The counts are
the same for the three versions:

| Lines | Count |
|-------|-------|
| All | 600,625 |
| With an error | 48,024 |
| Without an error, displayed in another order as plain text than with the isolates | 1,674 |
| Without an error, for which the test of Section 5.2.1 fails | 392 |
| Of those, displayed in the same order | 0 |
| Displayed in another order, for which that test passes | 1,282 |
| Without an error, with a bracket pair in two atoms whose direction is not that of one of its brackets in its atom alone | 1,674 |
| Of those, displayed in the same order | 0 |
| Displayed in another order, without such a pair | 0 |
| Without an error, for which the conversion with the changes reports a bracket pair | 45,892 |
| Of those, displayed in the same order | 44,218 |
| Displayed in another order, not reported | 0 |

The test of Section 5.2.1 fails for no line that is displayed in the
basic ordering, and it passes 1,282 of the 1,674 lines that are not.
In each of those 1,282 lines rule N0 pairs two brackets that are in two
atoms and sets them to `L`, and one of the two is displayed from right
to left when its atom is displayed alone.  The smallest are an opening
parenthesis followed by an atom that is U+05D0, a closing parenthesis
and U+05D0.  The three rows before the last three are for a condition
that is not in UTS #55: a bracket pair to which rule N0 gives a
direction has its two brackets in two atoms, and one of the two is at a
level of the other direction in the basic ordering
(`basic-ordering-levels`).  On these lines it holds of the lines that
are displayed in another order and of no other.  The last three rows
are for the check of the conversion with the changes
(`plain-text-bracket-error-p`): a bracket of an atom with a character
from right to left is paired with a bracket of another atom.  It
reports every line that is displayed in another order, and 44,218
lines that are not.

With longer atoms the first of those two conditions does not hold of
every line that is displayed in another order.
`plain-text-conversion-check-long-brackets` takes the same counts on
the 312,400 lines of a first atom of one or two characters among the
letter `a`, U+05D0 and the two opening brackets, and a second atom of
one to five characters among U+05D0 and the four brackets, each before
which a mark can be put or not.  The counts are the same for the three
versions:

| Lines | Count |
|-------|-------|
| All | 312,400 |
| With an error | 35,574 |
| Without an error, displayed in another order as plain text than with the isolates | 7,736 |
| Of those, for which the test of Section 5.2.1 fails | 0 |
| Of those, with a bracket pair in two atoms whose direction is not that of one of its brackets in its atom alone | 7,688 |
| Of those, for which the conversion with the changes reports a bracket pair | 7,736 |
| Displayed in the same order, for which the conversion with the changes reports a bracket pair | 66,432 |

The 48 lines are those of an opening parenthesis followed by an atom
such as an opening square bracket, a closing parenthesis, U+05D0, a
closing square bracket and U+05D0.  Alone, the two square brackets of
the second atom are a pair, which rule N0 sets to `L`.  In the line the
two parentheses are a pair, which keeps the square brackets from being
one [UAX #9, BD16]; rule N0 gives that pair no direction, and the
closing square bracket is displayed from right to left with the
letters around it.

The fourth check has a character of each bidirectional class but `B`,
and no bracket: the letter `a`, U+05D0, U+0627 ARABIC LETTER ALEF, the
digit `1`, U+0661, the plus sign, the percent sign, the comma, U+0300
COMBINING GRAVE ACCENT, U+200D ZERO WIDTH JOINER, the tab, the space,
the exclamation mark, and the nine explicit directional formatting
characters.  The lines are the 2,313,441 of two atoms among 1,521,
ended by U+000A: a whitespace atom that is a space, a tab or U+200E,
and the other atoms (before which a mark can be put or not) and the
comment content atoms of one or two of those 22 characters.  With `nil`
the algorithm is that of UTS #55 and with `t` the conversion with the
changes.  The counts are the same for the three versions:

| Lines | UTS #55 | With the changes |
|-------|---------|------------------|
| All | 2,313,441 | 2,313,441 |
| With an error | 1,162,098 | 1,301,652 |
| Whose converted line a second conversion changes | 0 | 0 |
| Without an error, displayed in another order as plain text than with the isolates | 18,594 | 134 |
| Of those, in which no atom has a `PDI` that matches no isolate initiator of the atom | 17,032 | 0 |
| Without an error, displayed in another order as plain text than with each atom alone | 22,239 | 3,335 |
| Of those, in which no comment content atom ends with white space | 17,986 | 0 |
| Without an error, displayed in another order than both | 18,460 | 0 |
| Without an error, without such a `PDI` or such a comment, with a different appearance after the conversion | 0 | 0 |

The algorithm of UTS #55 converts 18,460 lines without an error that
are displayed, as plain text, in another order than both descriptions
of the basic ordering.  With the changes there is no such line, and
139,554 more lines are errors.  The 134 and the 3,335 lines that
remain are lines that the two descriptions of the basic ordering
display differently themselves: an atom has a `PDI` that matches no
isolate initiator of the atom, or a comment content atom ends with
white space (see `basic-ordering-with-isolates-differences`).  The
same counts on the 328,509 lines of three atoms of one character
(`plain-text-conversion-check-classes-of-three`), where the variable
`Needs_LRM` goes across an atom without a letter:

| Lines | UTS #55 | With the changes |
|-------|---------|------------------|
| All | 328,509 | 328,509 |
| With an error | 158,715 | 180,658 |
| Whose converted line a second conversion changes | 0 | 0 |
| Without an error, displayed in another order as plain text than with the isolates | 2,309 | 0 |
| Without an error, displayed in another order as plain text than with each atom alone | 2,309 | 0 |
| Without an error, displayed in another order than both | 2,309 | 0 |

The lines of the fourth check have no bracket, so the fourth change,
the check of the bracket pairs, plays no part in it.  The tests
`source-code-plain-text-corrected` have, for each of the three other
changes, a line that needs it.  The test of the start of a comment
content atom is that of UTS #55 in both columns.

With `:marks-only`, the fourth check takes the conversion that puts
only marks into the text (`source-code-plain-text-marks-only`), which
leaves each comment as it is.  The converted line as plain text is
compared with the two descriptions of the basic ordering in which each
comment content atom of the converted line is displayed from left to
right, and, for the lines without a note, with the two descriptions of
the basic ordering itself.  The counts are the same for the three
versions:

| Lines | Two atoms | Three atoms of one character |
|-------|-----------|------------------------------|
| All | 2,313,441 | 328,509 |
| With an error | 1,491,489 | 203,793 |
| Whose converted line a second conversion changes | 0 | 0 |
| Without an error, displayed in another order as plain text than with the isolates and each comment from left to right | 144 | 0 |
| Of those, in which no atom has a `PDI` that matches no isolate initiator of the atom | 0 | 0 |
| Without an error, displayed in another order as plain text than with each atom alone and each comment from left to right | 0 | 0 |
| Without an error, displayed in another order than both | 0 | 0 |
| Without an error, with a note | 69,936 | 9,126 |
| Without an error and without a note, displayed in another order than both descriptions of the basic ordering | 0 | 0 |
| Without an error, without such a `PDI` or a comment that ends with white space, with a different appearance after the conversion | 0 | 0 |

So the conversion that puts only marks converts none of these lines
without an error that is displayed, as plain text, in another order
than the basic ordering with each comment from left to right, and none
without a note that is displayed in another order than the basic
ordering.  The two theorems of `source-code-plain-text-marks-only`
say this under conditions, and the check has all the lines, with
and without those conditions.  Of the lines of two atoms, 189,837 more
are errors than with the changes: without the isolates, nothing can be
put into a comment.

A run of the first check takes about five seconds for a version, a
run of the second about two, a run of the third about twenty and ten
for its two sets of lines, and a run of the fourth about forty-five
and fifteen.  When the book is certified, it runs the first check on
the 3,072 cases whose atoms have one character, the second on the 841
lines of two atoms, with `nil` and with `t`, the third on the 13,924
lines whose atoms have U+05D0 and the parentheses only, and the fourth
on the 4,761 lines of two atoms of one character, with `nil`, with
`t` and with `:marks-only`, in 18.0.0.

## Issues found in the specifications and in other software

The proofs, the checks of the tables and the comparisons with other
implementations found statements of specifications that the data does not
bear out, gaps in what the specifications say, and differences in other
software.  They are gathered here.  Each item that the library has
evidence for says where that evidence is.
The Unicode documents are the revisions for Unicode 18.0.0, which were the
current ones when the items were last checked, between 2026-11-30 and
2026-12-12: UAX #9 revision 52, UAX #14 revision 57, UAX #15 revision 58,
UAX #29 revision 49, UAX #31 revision 45, UAX #44 revision 38, UTS #39
revision 34, UTS #46 revision 36 and UTS #51 revision 31.
UTS #55 is at revision 5, of 2024, which has no proposed update.
UTS #18 is at revision 25, of 2025-01-16, which was the latest one on
2026-12-24; its items were checked on 2026-12-10, and the item about
its Annex D on 2026-12-24.
The item about Section 5.4 of UTS #39 was checked on 2027-01-01.

### In the documents and the data of Unicode

- The core specification, Section 3.13.3, says that two strings that are
  case variants of each other under toUppercase, toLowercase or
  toTitlecase fold to the same string under toCasefold, and the header of
  `CaseFolding.txt` says that folding with its full mappings eliminates
  the differences of case of `UnicodeData.txt` and `SpecialCasing.txt`.
  That fails for U+0131 LATIN SMALL LETTER DOTLESS I, in 16.0.0, 17.0.0
  and 18.0.0: its uppercase and titlecase mapping is U+0049 LATIN CAPITAL
  LETTER I, which folds to U+0069 LATIN SMALL LETTER I, and U+0131
  folds to itself.  Only the mapping with the status `T`, for Turkic
  languages, folds U+0049 to U+0131.  It is the only code point for which
  a case mapping folds differently from the code point; these facts are
  theorems (see the documentation topic `case-folding-theorems`).
- `SpecialCasing.txt` has a line for Lithuanian that gives U+0307
  COMBINING DOT ABOVE, in the casing context `After_Soft_Dotted`, an
  empty uppercase mapping and an empty titlecase mapping, under a comment
  that says that the dot above is removed after i in upper case or
  title case.  The conversion toTitlecase of the core specification
  (Section 3.13.2, R3) cannot use that titlecase mapping, in 16.0.0,
  17.0.0 and 18.0.0: it maps to its titlecase mapping only the first
  cased character after a word boundary, and U+0307 is not cased
  (`not-cased-p-of-u+0307`); a character after that one is mapped to its
  lowercase mapping, which in that line is U+0307.  So in Lithuanian
  U+0069 U+0307 U+0301 is uppercased to U+0049 U+0301, without the dot,
  and titlecased to U+0049 U+0307 U+0301, with it
  (`lithuanian-case-conversion-examples`).  ICU 76.1, 78.3 and 79.1 give
  the same two results.  R3 does not use the titlecase mapping of the
  line for U+0307 in Turkish and Azerbaijani either; it applies the
  lowercase mapping of that line, which is empty, and so removes the dot
  after a capital I that starts a word (see the item on ICU and ICU4X
  below).
- UAX #31, Section 2.3, says that an implementation that compares
  identifiers with the identifier caseless match of the core
  specification (D147) ignores the default ignorable code points, and the
  core specification, before D147, says that these code points, which
  `NFKC_Casefold` maps away, should not make a difference when comparing
  identifiers.  They can, in 16.0.0, 17.0.0 and 18.0.0:
  U+03B1 GREEK SMALL LETTER ALPHA, U+0345 COMBINING GREEK YPOGEGRAMMENI,
  U+034F COMBINING GRAPHEME JOINER and U+0301 COMBINING ACUTE ACCENT form
  an identifier, and so do the same code points without U+034F, which is
  default ignorable; the two are not an identifier caseless match.  NFD
  puts U+0301 before U+0345 unless a starter such as U+034F is between
  them, and `NFKC_Casefold` maps U+0345 to U+03B9 GREEK SMALL LETTER
  IOTA, a starter, so the accent ends on the alpha in one case and on the
  iota in the other.  U+0345 is the only non-starter whose mapping starts
  with a starter.  ICU gives the same results.  These facts are theorems,
  in the documentation topics `caseless-matching-examples` and
  `nfkc-case-folding-theorems`.
- `DerivedNormalizationProps.txt` says that `NFKC_Casefold` is
  constructed by applying NFKC, case folding and the removal of the
  default ignorable code points, repeated until a stable result is
  produced.  It does not say that the result is put in NFC, and the
  mapping needs that: the three steps take U+01F0 LATIN SMALL LETTER J
  WITH CARON, whose case folding is U+006A U+030C, to these two code
  points, which they leave unchanged, while the file maps U+01F0 to
  itself, their NFC.  With NFC at the end of each round, the mapping of
  every code point is the result of one round from the code point, and
  the same holds for `NFKC_Simple_Casefold`, in each supported version
  (see the documentation topic `nfkc-casefold-derivation`).
- UAX #15, Section 9, Table 9, says that a code point whose quick check
  value is Yes is a starter.  That does not hold in the data, for any of
  the four quick check properties.  Of the 934, 968 and 1,002
  non-starters of 16.0.0, 17.0.0 and 18.0.0, 891, 925 and 959 have the
  value Yes for `NFC_Quick_Check` and for `NFKC_Quick_Check`, and 930, 964
  and 998 have it for `NFD_Quick_Check` and `NFKD_Quick_Check` (counted
  from `DerivedNormalizationProps.txt` and `DerivedCombiningClass.txt`).
  An example is U+0316 COMBINING GRAVE ACCENT BELOW, whose canonical
  combining class is 220; the tests check it.  Two other things that
  Table 9 says of the value Yes for NFC and NFKC are theorems: the code
  point never composes with a code point before it, and when its
  `Decomposition_Mapping` has more than one code point, the first of them
  has the value Yes too.  See the documentation topic
  `quick-check-values-of-composed-forms`.
- UTS #39, Section 4, says that the internal skeleton is idempotent:
  taking the internal skeleton of an internal skeleton changes nothing.
  A note in the same section says that the data of the versions before
  7.0 did not keep that.  It fails in 16.0.0 and in 17.0.0 for thirteen
  code points: U+01C4, U+01C5, U+01C6, U+048B, U+321D, U+FBA4, U+FBA5,
  U+FBB0, U+FBB1, U+FE81, U+FE82, U+FEF5 and U+FEF6.  The canonical
  decompositions of their prototypes have code points that have
  prototypes of their own.  It holds in 18.0.0.  These facts are
  theorems, and the documentation topic `skeleton-idempotence` has an
  example.  The Rust crate `unicode-security` 0.1.2 gives the same
  skeletons for 16.0.0.
- UTS #39, Section 4, says that for a string with no character of class
  `R` or `AL`, the bidirectional skeleton for a paragraph from left to
  right is the internal skeleton.  That fails for strings with a
  character of class `AN`, `RLE`, `RLO` or `RLI`.  For example, the
  Arabic-Indic digits one and two, U+0661 and U+0662, which are of class
  `AN`, are displayed with U+0662 first when a space is between them.
  The tests have, for each of the four classes, a string that is
  displayed in another order than the stored one.  The library leaves
  out those four classes too, and proves that the bidirectional
  skeleton is then the internal skeleton
  (`bidi-skeleton-when-right-to-left-free-p`): see the documentation
  topic `right-to-left-free`.
- UTS #39, Section 6.1, says that the data of the confusables was closed
  under substrings, so that if X and Y are confusable, so are AXB and
  AYB.  That fails in 16.0.0, 17.0.0 and 18.0.0.  U+05C2 HEBREW POINT SIN
  DOT and U+0307 COMBINING DOT ABOVE are confusable: the skeleton of each
  is U+0307.  After U+00E1 LATIN SMALL LETTER A WITH ACUTE they are not:
  the skeletons are U+0061, U+0307, U+0301 and U+0061, U+0301, U+0307.
  The first step of the skeleton, NFD, puts the sin dot (canonical
  combining class 25) before the acute accent (class 230); its prototype
  U+0307 has class 230 too, so the last step leaves it there, while
  U+0307 itself stays after the accent.  This is a theorem
  (`confusable-p-in-context-counterexample`), and the documentation topic
  `confusable-p-in-context` explains it.
- UTS #39, Section 7, describes the file `confusablesSummary.txt` as
  grouping each set of confusables together, and Section 4 defines two
  strings as confusable when they have the same skeleton.  But some
  groups have members with different skeletons: 73 of the 3,318 groups of
  16.0.0, 73 of the 3,417 groups of 17.0.0 and 31 of the 3,138 groups of
  18.0.0.  For example, in 17.0.0, U+00C5 LATIN CAPITAL LETTER A WITH
  RING ABOVE and U+0226 LATIN CAPITAL LETTER A WITH DOT ABOVE are in one
  group, and their skeletons are U+0041, U+030A and U+0041, U+0307.  So
  the library does not use the file as a test.
- UAX #29, Table 2, describes the values of `Grapheme_Cluster_Break`
  with other properties.  Its descriptions of `Control` and of `Extend`
  overlap: `Control` has every format character except U+000D, U+000A,
  U+200C, U+200D and those with `Prepended_Concatenation_Mark`, and
  `Extend` has every character with `Grapheme_Extend`.  The 96 tag
  characters U+E0020..U+E007F are format characters with
  `Grapheme_Extend` (through `Other_Grapheme_Extend`), so they fit both;
  `GraphemeBreakProperty.txt` gives them `Extend`, in 16.0.0, 17.0.0 and
  18.0.0.  Table 2 calls its lists of characters illustrative and the
  file normative, so the data is not wrong, but the descriptions do not
  define the property.  The library proves that the code points of
  `Control` are those of the description without those of
  `Grapheme_Extend` (`grapheme-cluster-break-ranges-of-control`), and
  that the other descriptions it can check hold as written.
- UAX #29, Section 3, says that grapheme clusters, legacy and extended,
  remain unchanged across all canonically equivalent forms of a text, so
  that the boundaries are the same whether the text is in NFC or in NFD.
  For both variants, that fails in 16.0.0, 17.0.0 and 18.0.0 because of
  one character, U+21AE LEFT RIGHT ARROW WITH STROKE.
  Its canonical decomposition is U+2194 LEFT RIGHT ARROW followed by
  U+0338 COMBINING LONG SOLIDUS OVERLAY, and U+2194 has
  `Extended_Pictographic`, which U+21AE does not have.  Rule GB11 keeps a
  zero width joiner with a pictograph after it, so U+1F468 MAN, U+200D
  ZERO WIDTH JOINER, U+21AE is two grapheme clusters, extended or
  legacy, and its NFD form, U+1F468, U+200D, U+2194, U+0338, is one
  (`grapheme-clusters-of-nfd-counterexample`).  U+21AE, U+200D, U+1F468
  is two clusters too, and its NFD form one.  ICU 76.1, 77.1, 78.3 and
  79.1 give the same clusters as the library for these four strings.
  U+21AE is the only exception: the library proves that for a text
  without U+21AE, the grapheme clusters of its NFD form are the NFD forms
  of its clusters, for the extended clusters (`grapheme-clusters-of-nfd`)
  and the legacy ones (`legacy-grapheme-clusters-of-nfd`), so that two
  canonically equivalent texts without U+21AE have clusters that are
  canonically equivalent one by one.  The fix could be to give U+21AE
  `Extended_Pictographic`, or to state the exception.
- UAX #29, Section 2, says that boundaries never occur within a
  combining character sequence or a conjoining sequence, so that the
  boundaries of a text can be found from those of its NFD form.  The
  extended grapheme clusters do have boundaries inside some combining
  character sequences: U+1000 MYANMAR LETTER KA followed by U+102B
  MYANMAR VOWEL SIGN TALL AA, whose general category is `Mc`, is a
  combining character sequence (the Unicode Standard, D56) and two
  extended grapheme clusters, in 16.0.0, 17.0.0 and 18.0.0, because
  Table 2 leaves U+102B and a few other spacing marks out of
  `SpacingMark` (`grapheme-clusters-of-combining-character-sequence-example`).
  Those spacing marks are starters, which canonical equivalence does not
  move, so the conclusion holds anyway, but for U+21AE (above).
- UAX #29, Section 6.1, says that the other default boundary
  specifications never break within grapheme clusters, so that
  canonically equivalent texts get the same boundaries.  For the word
  boundaries, that fails in 16.0.0, 17.0.0 and 18.0.0, and the test files
  of UAX #29 show it: U+0061, U+1F1E6, U+200D, U+1F1E7, U+1F1E8, U+0062
  (a letter, three regional indicators with a zero width joiner after the
  first, and a letter) is in both `GraphemeBreakTest.txt` and
  `WordBreakTest.txt`.  The first gives U+1F1E7 U+1F1E8 as one grapheme
  cluster, by rule GB13, and the second a word boundary between the two,
  by rule WB999.  Rules GB12 and GB13 count the regional indicators right
  before a position, and rules WB15 and WB16 count them over the code
  points that rule WB4 ignores, here the joiner, so that the words pair
  U+1F1E6 with U+1F1E7.  This is so for the legacy grapheme clusters and
  for the extended ones.  The extended grapheme clusters also keep
  together code points that the word boundaries separate: a `SpacingMark`
  after a letter whose `Word_Break` is `Other`, such as U+0E01 U+0E33
  (THAI CHARACTER KO KAI, THAI CHARACTER SARA AM), by rule GB9a; a
  `Prepend` and the code point after it, such as U+0600 ARABIC NUMBER
  SIGN and a space, by rule GB9b; and, from 17.0.0 on, a conjunct of
  Myanmar such as U+1000 U+1039 U+1001 (MYANMAR LETTER KA, MYANMAR SIGN
  VIRAMA, MYANMAR LETTER KHA), by rule GB9c.  The library proves that the
  statement holds everywhere else: a word boundary is a boundary of the
  legacy grapheme clusters unless rule GB12 or GB13 applies there, and of
  the extended ones unless rule GB9a, GB9b, GB9c, GB12 or GB13 applies
  (`legacy-grapheme-boundary-p-when-word-boundary-p`,
  `grapheme-boundary-p-when-word-boundary-p`; the texts are in
  `word-boundaries-and-grapheme-clusters-examples`).  Canonically
  equivalent texts can have different words too, because of U+21AE (see
  the item on UAX #29, Section 3, above): U+1F468 MAN, U+200D ZERO WIDTH
  JOINER, U+21AE is two words, and its NFD form one, by rule WB3c.  ICU
  77.1, 78.3 and 79.1 give the words of the library for the texts with
  regional indicators, with U+0600 and with U+21AE; they find the words
  of Thai and of Myanmar with dictionaries.
- The same statement of UAX #29, Section 6.1, does not hold of the
  sentence boundaries either, in any supported version.  Rule GB9 keeps
  an emoji modifier with the code point before it, and the
  `Sentence_Break` of the five emoji modifiers is `Other`, so that rule
  SB5 does not ignore them: U+0021 EXCLAMATION MARK and U+1F3FB EMOJI
  MODIFIER FITZPATRICK TYPE-1-2 are one grapheme cluster, of each
  variant, and two sentences.  Rule GB11 keeps a zero width joiner with
  the pictographic characters around it, and U+203C DOUBLE EXCLAMATION
  MARK has `Extended_Pictographic` and the `Sentence_Break` `STerm`:
  U+203C, U+200D, U+1F600 GRINNING FACE are one grapheme cluster, of
  each variant, and two sentences.  The extended grapheme clusters also
  keep together U+0021 and U+0E33 THAI CHARACTER SARA AM, a
  `SpacingMark` whose `Sentence_Break` is `OLetter`, by rule GB9a;
  U+070F SYRIAC ABBREVIATION MARK, a `Prepend` whose `Sentence_Break` is
  `Format`, and the code point after it, by rule GB9b, while in U+0021,
  U+070F, U+0061 the sentence boundary is after U+070F; and, in 18.0.0,
  U+0021, U+094D DEVANAGARI SIGN VIRAMA and U+0915 DEVANAGARI LETTER KA,
  by rule GB9c, while the sentence boundary is after the virama.  The
  library proves that the statement holds everywhere else, and at which
  code points the exceptions of GB9, GB9a and GB9b happen
  (`legacy-grapheme-boundary-p-when-sentence-boundary-p`,
  `grapheme-boundary-p-when-sentence-boundary-p`,
  `sentence-boundary-p-inside-grapheme-cluster`; the texts are in
  `sentence-boundaries-and-other-segments-examples`).  ICU 76.1, 77.1,
  78.3 and 79.1 and the crate `unicode-segmentation` 1.12.0 and 1.13.3
  give the sentences of the library for these texts (see "Validation").
- UAX #29 says that Table 4 summarizes the values of `Sentence_Break`
  and that its lists of characters are illustrative.  Three of its rows
  are not what `SentenceBreakProperty.txt` has, in any supported
  version.  The row of `Format` is `General_Category=Format` without
  U+200C and U+200D; the file gives `Numeric` to twelve such code
  points, among them U+0600 ARABIC NUMBER SIGN, and `Extend` to the
  tag characters from U+E0020 to U+E007F.  The row of `OLetter` lists
  U+00A0 NO-BREAK SPACE; the file gives it `Sp`, as the row of `Sp`
  does.  The row of `Numeric` is `Line_Break=Numeric`; the file also
  gives `Numeric` to the code points whose `General_Category` is
  `Decimal_Number` and whose `Line_Break` is not `Numeric`, such as
  U+FF11 FULLWIDTH DIGIT ONE.  The library proves what the file has for
  each value, in terms of other properties
  (`sentence-break-ranges-of-format`, `sentence-break-ranges-of-oletter`,
  `sentence-break-ranges-of-numeric`, and `sentence-break-and-table-4`
  for the code points named here).
- UAX #29, Figure 4, divides the text `She said "See spot run." John
  shook his head.`, whose quotation marks are U+201C and U+201D, before
  the space that follows the closing quotation mark.  By rule SB9 there
  is no boundary there: the boundary that the rules make is after that
  space (`sentence-boundaries-examples`).
- UTS #51, ED-17, says that all emoji sequences are single grapheme
  clusters.  That holds for the emoji core sequences and the emoji tag
  sequences, which the library proves, and for the RGI emoji ZWJ
  sequences, but not for every emoji ZWJ sequence.  By ED-16, an emoji
  ZWJ sequence joins any emoji ZWJ elements, and rule GB11 of UAX #29
  keeps a joiner with what follows it only when that is a pictograph and
  the element before the joiner ends with one.  The flags of the United
  States and of the United Kingdom joined by U+200D, and U+0031 DIGIT ONE
  and U+0032 DIGIT TWO joined by U+200D (digits are emoji characters), are
  emoji ZWJ sequences of two grapheme clusters each, in 16.0.0, 17.0.0
  and 18.0.0 (`emoji-zwj-sequences-of-two-grapheme-clusters`).  The note
  is the same in the revisions of UTS #51 for the three versions.
- `emoji-test.txt` of UTS #51 gives the status `unqualified` to the
  twelve emoji keycap sequences without U+FE0F, such as U+0031 U+20E3, in
  16.0.0, 17.0.0 and 18.0.0.  ED-19 defines an unqualified emoji as an
  emoji that is neither fully qualified nor minimally qualified, and in
  text an emoji is an emoji character or an emoji sequence (ED-1).  These
  twelve are neither: an emoji keycap sequence has U+FE0F (ED-14c).  ED-28
  defines the property `RGI_Emoji_Qualification` by the file, as a value
  for each RGI emoji and for the related sequences without some variation
  selectors, which takes the twelve in, and says that the value
  `Unqualified` is ED-19.  `unqualified-emoji-p` follows ED-19 and does
  not hold of them; the test `emoji-test` checks the other lines of the
  file against the definitions (see "Tests").  The definitions are the
  same in the revisions of UTS #51 for the three versions.
- UAX #29, Section 8.2, Figure 6, gives the rules that insert the
  fillers into a syllable of jamo, such as the one by which `L [^V]`
  becomes `L Vf [^V]`, where `[^V]` is a character that is not `V`, or
  no character.  Read as
  applying wherever the pattern matches, the rules would insert a filler
  after each `L` of the syllable `LL`, giving `LVfLVf`; Table 7 shows
  `LLVf`, and `LfVV` and `LfVfTT` for `VV` and `TT`.  So the rules apply
  at the syllable breaks only, which the figure does not say.  The
  library inserts the fillers that way (`hangul-syllable-with-fillers`),
  checks the examples of Table 7, and proves that every syllable then
  has the form `L+ V+ T*`.  This is a gap, not an error.
- UAX #31 and UAX #44 do not say what the X of `XID_Start` and
  `XID_Continue` stands for (see "Abbreviations", above).  This is a gap,
  not an error.
- UTS #39, Section 3.1.1.1, says in revision 34 that its conditions A1,
  A2 and B on the joining controls in identifiers are more restrictive
  than the rules CONTEXTJ of IDNA2008 (RFC 5892, Appendix A), so that an
  identifier that satisfies them also satisfies the rules CONTEXTJ;
  revisions 30 and 32 said that they are similar.  A2 and B allow
  nonspacing marks whose class is not 0 between the virama and the
  joining control, and NFC keeps such a mark there when its class is 9 or
  more; the rules CONTEXTJ require the code point right before the
  joining control to have the class Virama (9).  U+0915 U+094D U+0301
  U+200D (DEVANAGARI LETTER KA, DEVANAGARI SIGN VIRAMA, COMBINING ACUTE
  ACCENT, ZERO WIDTH JOINER) is in NFC, has one script once the
  characters of `Common` and `Inherited` are ignored, and satisfies B;
  U+0915 U+094D U+0301 U+200C U+0915 satisfies A2; neither satisfies the
  rules CONTEXTJ, in 16.0.0, 17.0.0 and 18.0.0, and the
  `Identifier_Status` of their code points other than the joining
  controls is `Allowed`.  The statement holds for A1, and for A2 and B
  when the joining control comes right after the virama.  See the
  theorems `joining-controls-allowed-p-and-not-contextj-p` and
  `contextj-zwnj-p-when-zwnj-rule-a1-p` in `joining-control-contexts`,
  and the comparison of the rules CONTEXTJ with ICU in "Comparison with
  independent implementations", above.
- UTS #39, Section 5.1, defines when a set of scripts covers a string in
  two forms that it says are the same: the intersection of the set with
  the augmented script sets of all the characters is not empty, and every
  character shares a script with the set.  Read alone, the first form says
  that the set meets the resolved script set of the string; the second,
  and the example that `{Latn, Cyrl}` covers U+0421 U+0069 U+0072 U+0441
  U+006C U+0435 ("Circle" with three Cyrillic letters), whose resolved
  script set is empty, say that the set meets each augmented script set,
  which is the definition of the library (`scripts-cover-p`).  The section
  then says that `{Hira}` covers U+3006 U+5207 (IDEOGRAPHIC CLOSING MARK
  and a Han character) and is not minimal.  `{Hira}` does not cover it, by
  either reading, in 16.0.0, 17.0.0 and 18.0.0: the augmented script set
  of U+5207 has no Hiragana.  `{Hani}` covers it.  See the theorem
  `restriction-level-examples` in `restriction-levels`.
- UTS #39, Section 5.2: step 7 of the logical process returns Moderately
  Restrictive if the intersection of the entries of the SOSS "contains any
  single Recommended script except Cyrillic or Greek".  The definition of
  Moderately Restrictive, which asks for Latin and any one other
  Recommended script that cover the string, says that "single" means one
  script, and not that the intersection has exactly one; with that reading
  the process computes the levels as they are defined
  (`detect-restriction-level-by-process-correct`).  `unicode-security`
  takes the other reading (see below).  This is a gap, not an error.
- UTS #55, Section 5.1.2.2, says that an identifier chunk X is confusing
  when, among other conditions, a string Y that is confusable with X has
  a resolved script set that is a subset of the union of the
  `Script_Extensions` of the characters of X.  That union has only
  scripts.  From 18.0.0 on, UTS #39 adds `Hntl` to the augmented script
  set of every character whose `Script_Extensions` has Latin, so a
  resolved script set that has Latin also has `Hntl`
  (`traditional-han-with-latin-in-resolved-script-set-when-latin` in
  `restriction-levels`), and no Y whose resolved script set has Latin
  meets the condition.  The resolved script set of `microb`, which
  UTS #55 gives as the string that makes `micro` followed by U+15AF
  CANADIAN SYLLABICS AIVILIK B confusing, is `{Latn}` in 16.0.0 and
  17.0.0 and `{Latn, Hntl}` in 18.0.0 (`resolved-script-set-of-microb`).
  The same holds for `MIKPA`, which UTS #55 gives, with an all-Greek
  string, for Greek `MIKR` followed by Latin `A`.  By the definition of
  the augmented script set, the same holds in every version for a Y
  whose resolved script set has Han, Hiragana, Katakana, Hangul or
  Bopomofo, because it also has `Hanb`, `Jpan` or `Kore`.  The library
  has the definition as it is written, and proves these consequences of
  it (`not-chunk-script-witness-p-when-latin-from-v18.0.0` and
  `not-chunk-script-witness-p-when-writing-system-in-resolved-script-set`
  in `confusing-chunks`): `microb` and `MIKPA` satisfy the conditions for
  their chunks in 16.0.0 and 17.0.0 and not in 18.0.0
  (`confusing-chunk-examples`).  For `MIKR` followed by `A` the
  all-Greek string still satisfies them, so that chunk is confusing in
  each version.  For `micro` followed by U+15AF no string satisfies them
  in 18.0.0: the chunk is confusing in 16.0.0 and 17.0.0, and by the
  definition as it is written it is visibly mixed-script in 18.0.0
  (`visibly-mixed-script-chunk-examples` in
  `visibly-mixed-script-chunks`), which is not what the table of
  UTS #55 says of it.  The scripts of the chunk are Latin and Canadian
  Aboriginal.  Latin is excluded as above.  The skeleton of the chunk is
  `rnicrob`, and its first letter is in the internal skeleton of no code
  point that has Canadian Aboriginal in its augmented script set and
  whose canonical decomposition satisfies `allowed-decomposition-listp`
  (`skeleton-code-point-out-of-reach-p`; the tests have this case).
  The six chunks of the table of UTS #55 all have a restriction
  level above Highly Restrictive, as it says
  (`restriction-level-examples`).

- UAX #9, Section 3.2 (revision 52), says that the bidirectional classes
  of a few characters were set so that the algorithm preserves canonical
  equivalence: two canonically equivalent strings come out of it in
  equivalent orders, and the invariant will be maintained.  The texts
  U+05D0 U+05D1 U+1D165 U+0323 and U+05D0 U+05D1 U+0323 U+1D165 are
  canonically equivalent: they differ in the order of two combining
  marks with the combining classes 216 and 220.  U+1D165 MUSICAL SYMBOL
  COMBINING STEM has the class `L`, and U+0323 COMBINING DOT BELOW the
  class `NSM`.  In a paragraph from left to right, the first text gets
  the levels 1 1 0 0 and the second 1 1 1 0, because by rule W1 the dot
  takes the direction of what is before it: the stem in the first text,
  the Hebrew letter in the second.  The first is displayed as U+05D1
  U+05D0 U+1D165 U+0323 and the second as U+05D1 U+0323 U+05D0 U+1D165,
  which are not canonically equivalent; the same holds in a paragraph
  from right to left (`bidi-display-of-canonical-equivalents-example` in
  `bidi-canonical-equivalence`).  What holds is a relation between the
  class of a code point and the classes of its canonical decomposition
  (`bidi-class-of-canonical-decomposition`); it says nothing of two
  marks that canonical ordering exchanges.  In 18.0.0, 34 code points
  have a combining class other than 0 and a class other than `NSM`,
  which is `L` for all of them (28 in 16.0.0 and in 17.0.0): signs with
  the combining classes 6, 9 and 224, and musical symbols with 216 and
  226.  Rule L2 breaks the statement too, without marks: after U+202E
  RIGHT-TO-LEFT OVERRIDE, U+AC00 HANGUL SYLLABLE GA and its canonical
  decomposition U+1100 U+1161 get level 1, and rule L2 reverses the two
  jamo, which are not combining marks, so that U+202E U+AC00 and U+202E
  U+1100 U+1161 are displayed as U+202E U+AC00 and U+202E U+1161 U+1100
  (`bidi-hangul-canonical-equivalents-example`).
  The canonical decompositions of the vowel signs U+16D68, U+16D69 and
  U+16D6A of Kirat Rai are not combining marks either
  (`bidi-right-to-left-decomposition-p-in-terms-of-exceptions`).  Under
  three conditions, each of which is needed, the algorithm does display
  canonically equivalent texts in canonically equivalent ways
  (`bidi-display-of-canonical-equivalents` in `bidi-canonical-theorem`).
- The Unicode Character Encoding Stability Policies, in the table of
  Property Value Stability, say that from Unicode 4.0.0 on the values of
  `Bidi_Class` preserve canonical equivalence.  In 16.0.0 and 17.0.0 the
  Balinese vowel signs U+1B3B, U+1B3D and U+1B43 have the class `L`, and
  the first code points of their canonical decompositions, U+1B3A, U+1B3C
  and U+1B42, have the class `NSM`.  Unicode 18.0.0 gives those three
  the class `L`.  The three are the only code points of 16.0.0 and
  17.0.0 whose class is not that of the first code point of their
  canonical decomposition, and 18.0.0 has none
  (`code-point-bidi-class-of-car-of-canonical-decomposition`,
  `bidi-class-of-balinese-vowel-signs`).
- The same row of that table says the same of `Bidi_Mirrored`, and
  rule L4 of UAX #9 goes by that property.  In 16.0.0, 17.0.0 and
  18.0.0, six code points have `Bidi_Mirrored` and a canonical
  decomposition of which no code point has it: U+2224 DOES NOT DIVIDE,
  U+2226 NOT PARALLEL TO, U+2260 NOT EQUAL TO, U+2262 NOT IDENTICAL TO,
  U+226D NOT EQUIVALENT TO and U+2ADC FORKING, each canonically
  equivalent to a symbol followed by U+0338 COMBINING LONG SOLIDUS
  OVERLAY (`bidi-mirrored-of-negated-symbols` in
  `bidi-canonical-equivalence`).  So at a right-to-left level rule L4
  mirrors each of the six and not the text that is canonically
  equivalent to it.  The six are the only code points that do not have
  `Bidi_Mirrored` exactly when the first code point of their canonical
  decomposition has it
  (`bidi-mirrored-p-of-car-of-canonical-decomposition`).  With the
  mirroring glyphs it is the same: the `Bidi_Mirroring_Glyph` of U+2224
  is U+2AEE DOES NOT DIVIDE WITH REVERSED NEGATION SLASH, which has no
  decomposition, and U+2223 and U+0338 have no mirroring glyph; so at
  an odd level `bidi-display`, which applies rule L4 with the mirroring
  glyphs, replaces U+2224 by U+2AEE and leaves U+2223 U+0338 as it is,
  and the two displayed texts are not canonically equivalent
  (`bidi-mirroring-of-canonical-equivalents-example`).  Seven more code
  points have no mirroring glyph while the first code point of their
  canonical decomposition has one, so that rule L4 with the mirroring glyphs
  leaves each of them as it is and changes its decomposition: U+2241 NOT
  TILDE, U+2244 NOT ASYMPTOTICALLY EQUAL TO, U+2247 NEITHER APPROXIMATELY
  NOR ACTUALLY EQUAL TO, U+22AC DOES NOT PROVE, U+22AD NOT TRUE, U+22AE DOES
  NOT FORCE and U+22AF NEGATED DOUBLE VERTICAL BAR DOUBLE RIGHT TURNSTILE
  (`code-point-bidi-mirroring-glyph-of-car-of-decomposition`).  For example,
  U+2241 is canonically equivalent to U+223C TILDE OPERATOR followed by
  U+0338, and the mirroring glyph of U+223C is U+223D REVERSED TILDE
  (`bidi-mirror-code-points-of-not-tilde`).  For every other code point,
  replacing it by its mirroring glyph commutes with canonical decomposition
  (`decomposition-of-bidi-mirror-code-point`).
- UAX #44, Section 5.9.3, gives, as the existing cases of note of
  aliases that start with `is`, `Iso`, of `Decomposition_Type`, and
  `IS`, of `Line_Break`, and says that the second is the whole alias and
  must not be taken for an empty value (revision 38, for 18.0.0).
  `PropertyValueAliases.txt` has a third, in 16.0.0, 17.0.0 and 18.0.0:
  `IS`, for the value 240, `Iota_Subscript`, of
  `Canonical_Combining_Class`, which is a whole alias in the same way
  (`value-aliases-with-initial-is-of-property-value-alias-lines`).  The
  library removes an initial `is` only when more follows, so that the
  two aliases `IS` are found and the empty name finds nothing
  (`symbolic-value-loose-key`, `property-alias-examples`).
- UAX #44, Table 9, and `DerivedCoreProperties.txt` give two derivations
  of `Default_Ignorable_Code_Point` that differ in one range.  Both take
  away the format characters of the Egyptian hieroglyphs: the table has
  U+13430 to U+1343F, in revisions 34, 36 and 38, which are those for
  16.0.0, 17.0.0 and 18.0.0, and the file has U+13430 to U+13440 in the
  three versions.  The two give the same set.  U+13440 EGYPTIAN
  HIEROGLYPH MIRROR HORIZONTALLY has the category `Mn`, is not a
  variation selector and does not have
  `Other_Default_Ignorable_Code_Point`, so it is not among the code
  points from which the range is taken away
  (`default-ignorable-derivation-of-u+13440`); the library proves the
  derivation with each range
  (`default-ignorable-p-in-terms-of-other-properties` and
  `default-ignorable-p-in-terms-of-other-properties-as-in-uax44` in
  `property-relations`).  In both, the part that takes `White_Space`
  away removes nothing in the three versions
  (`default-ignorable-derivation-without-white-space`).
- UAX #31, Section 2.4, has the optional characters for `Medial` in
  Table 3a, which has eleven rows, and then gives the characters of its
  three tables in UnicodeSet notation.  The set for Table 3a has twelve
  characters: the eleven of the rows and U+30FB KATAKANA MIDDLE DOT.  It
  is so in revisions 41, 43 and 45, which are those for 16.0.0, 17.0.0
  and 18.0.0.  The library has the eleven of the rows
  (`optional-medial-ranges`).  U+30FB has `XID_Continue` in the three
  versions (`optional-medial-p-of-u+30fb-example` in
  `identifier-profiles`), so with the default classes it is in
  `Continue`, and a note of UAX31-R1-2 says that `Medial` must not
  overlap `Continue`; none of the eleven has `XID_Continue`
  (`not-xid-continue-p-when-optional-medial-p`).
- UAX #31, Section 4.2.1, says that its definition of operators
  (UAX31-R3c-1) avoids interactions with default identifiers: an
  operator should not have a character that can be at the start of an
  identifier.  The definition puts the nonspacing marks in `Continue`
  of the operators.  U+1885 MONGOLIAN LETTER ALI GALI BALUDA and U+1886
  MONGOLIAN LETTER ALI GALI THREE BALUDA are nonspacing marks and have
  `XID_Start`, in the three versions: the plus sign followed by U+1885
  is an operator, and U+1885 alone is a default identifier
  (`operator-identifier-p-of-u+1885-example` in `whitespace-and-syntax`).
  They are the only two code points that can continue an operator and
  start a default identifier (`operator-continue-and-xid-start`); no
  code point that can start an operator has `XID_Continue`
  (`operator-start-and-xid-continue`).
- UAX #31, Section 5, has a note under UAX31-R7 that says that, with
  full case folding, the filtering involves disallowing the characters
  of `Changes_When_Casefolded`.  A string without such a character can
  differ from its full case folding.  In 16.0.0, 17.0.0 and 18.0.0, full
  case folding changes 24 code points that do not have the property
  (`full-case-folding-unchanged-in-terms-of-changes-when-casefolded` in
  `identifier-comparison`, checked on every code point; ICU 76.1, 78.3
  and 79.1 give the same 24).  For example U+01F0 LATIN SMALL LETTER J
  WITH CARON is a default identifier in NFC, does not have the property,
  and its full case folding is the letter `j` followed by U+030C
  COMBINING CARON (`filtered-case-insensitive-identifier-p-examples`).
  The property is defined on the NFD form of a character (the core
  specification, D142), and for a string in NFD the note is exact
  (`in-case-folded-form-p-when-nfd-memberp`).  The note under UAX31-R6
  is of the same kind: it says to disallow the characters whose
  `NFKC_Quick_Check` is `No`, and the letter `a` followed by U+0301
  COMBINING ACUTE ACCENT has none and is not in NFKC
  (`filtered-normalized-identifier-p-examples`); there the value `Maybe`
  of the property says that more is needed.
- UAX #31, Section 5.1.3, says that the three implications of its
  Figure 6, from a string that is an identifier to its lowercase, its
  uppercase and its case folding, hold with exceptions that involve one
  character, U+0345 COMBINING GREEK YPOGEGRAMMENI at the start of a
  string.  The implications hold without exception, in 16.0.0, 17.0.0
  and 18.0.0 (`xid-identifier-p-of-to-lowercase`,
  `xid-identifier-p-of-to-uppercase`, `xid-identifier-p-of-to-casefold`
  in `identifier-case-closure`): a string that starts with U+0345 is not
  an identifier, so they say nothing of it.  What U+0345 is the one
  exception to is the reverse of two of them: it is not an identifier,
  and its uppercase and its case folding are
  (`identifier-case-closure-of-u+0345-example`,
  `xid-start-p-when-xid-identifier-p-of-case-mapping`).
- UTS #18, Annex C, says that POSIX does not allow more than 20
  characters to be categorized as digits.  The edition of POSIX that
  UTS #18 refers to (The Open Group Base Specifications Issue 6, IEEE
  Std 1003.1, 2004 Edition, Base Definitions, Section 7.3.1) allows
  ten: for the class `digit` it says that only the digits from zero to
  nine are specified.  The POSIX Compatible column of the table of
  Annex C has those ten (`compatibility-property-ascii-ranges` in
  `compatibility-properties`; the sizes in `tests/regular-expressions`).
- UTS #18, Section 2.7, lists `ID_Compat_Math_Start` twice in the table
  of the properties of RL2.7, in the column for identifiers.  The second
  of the two cells links to `Indic_Conjunct_Break`, which the table also
  has in its column for shaping and rendering.  This is in the text of
  the document; the library has both properties (`id-compat-math`,
  `indic-conjunct-break`).
- The numbers of the start of the text in `LineBreakTest.txt`.  In
  16.0.0 and 17.0.0, the chart of the test, `LineBreakTest.html`, lists
  the rule for the start of the text, which never breaks, as 0.2, and
  the rule for the end, which always breaks, as 0.3; the comment of
  every line of `LineBreakTest.txt` gives 0.3 to both.  In 18.0.0 the
  chart and the file number them 2.0 and 3.0, after rules LB2 and LB3.
  The generator takes 0.2, 0.3 and 2.0 for the start
  (`book_line_break_test` in `tools/generate-ucd-books.py`).
- `IdnaTestV2.txt` gives the code `X4_2` to ToUnicode of a domain name
  whose string for ToUnicode has an empty label that is not its last
  label after a full stop, such as `a..c`, `.` and the empty string: 271
  lines of the file of each supported version, 50 of which have no other
  code for ToUnicode.  So for these 50 lines the file says that
  ToUnicode fails, and the text of UTS #46 says that it does not: no
  step of its Section 4 records an error for an empty label, since the
  validity criteria of Section 4.1 apply to the labels that are not
  empty.  The header of the file describes the code as an error of
  ToUnicode for an empty label.  The library follows the text; the test
  checks that the code is given exactly to these lines
  (`idna-x4_2-p`, in `tests/idna-test`).  ICU 76.1 to 79.1 agree with
  the file (see below).
- `IdnaTestV2.txt` gives the code `V4` to `xn--xn--a--gua.pt` and
  `xn--xn---epa`, whose labels decode to labels that begin with `xn--`.
  Criterion 4 of UTS #46, Section 4.1, applies only without the option
  `CheckHyphens`, and the results of the file are with it (the header
  lists `V2` and `V3` as the codes to ignore without `CheckHyphens`).
  The same lines have the code `V2`, which is the error of these labels
  with `CheckHyphens`, so whether there is an error is the same; the
  library records `V2` only (`tests/idna-test`).
- The list of modifications of revision 31 of UTS #46, for Unicode
  15.1.0, says that the option `IgnoreInvalidPunycode` makes labels such
  as `xn--a.com` valid.  With the text of Section 4 it does not.  First,
  `a` is Punycode: it decodes to U+0080, a control character whose Status
  is `disallowed`, so the label fails criterion 7 with or without the
  option.  Second, the option only matters for a label that begins with
  `xn--`, has only code points of ASCII, and whose rest is not Punycode.
  With the option, the step replaces the label by the results of the
  conversion, which failed, so that there are none, and the library
  leaves the label as it is; then the next part of the step records an
  error for a label with only code points of ASCII.
  So the option changes neither the string that the processing outputs
  nor whether it records an error; only the codes of the errors may
  differ.  The library proves this for any input, for the processing,
  ToUnicode and ToASCII (`idna-process-of-ignore-invalid-punycode` and
  `idna-to-ascii-of-ignore-invalid-punycode`), and has the example of
  `xn--a.com` (`idna-ignore-invalid-punycode-example`).  The code of the
  npm package `tr46` 7.0.0 reads the step the same way: with the option,
  a label that is not Punycode is left as it is, and then the check of a
  label with only code points of ASCII records an error (the function
  `processing` of its `index.js`).
- UTS #46, Section 4, says that the processing is idempotent: processing
  its output again makes no further changes.  It is so on the strings of
  `IdnaTestV2.txt` whose ToUnicode records no error, which the test
  checks (706, 711 and 720 lines), but not for an input with an error:
  ToUnicode of `xn--u-ccb.com` is `u` followed by U+0308 COMBINING
  DIAERESIS and `.com`, with the error `V1`, and ToUnicode of that is
  U+00FC LATIN SMALL LETTER U WITH DIAERESIS followed by `.com`, without
  error (`idna-examples`).
- UTS #10, Section 7.3, says to append the identical level, which is the
  NFD of the string, after the weights of the other levels (S3.10), and
  does not say to put a level separator before it, as S3.2 does before
  each level of weights after the first.  The conformance test needs one:
  without it, 4,737 lines of `CollationTest_SHIFTED_SHORT.txt` of 16.0.0
  sort below the line before them, 4,814 of 17.0.0 and 58 of 18.0.0,
  while no line of the files for the option Non-ignorable does
  (`tests/collation-test`).  The library puts the level separator 0
  before the identical level (`collation-sort-key`).
- UTS #55, Section 4.1.2.1, says that a document displayed in the basic
  ordering of Section 4.1.2 must display in the same order as the
  document with the isolates that its procedure inserts, displayed by the
  Unicode Bidirectional Algorithm with each line as a paragraph.  The
  procedure puts an isolate initiator before each atom, after it one
  `PDI` and one more for each isolate initiator of the atom that has no
  matching `PDI`, and puts the whole line in an isolate that has the
  direction of the atoms.  For seven kinds of lines the two orders
  differ, in 16.0.0, 17.0.0 and 18.0.0
  (`basic-ordering-with-isolates-differences`, in `source-code-ordering`,
  which has one line of each kind and the two orders of its characters).
  In the basic ordering each atom is a paragraph of its own; Section
  4.1.2 does not say where rule L1 of the algorithm applies then, and
  the library takes each atom as a line of its own.
  - A tab in a comment written from right to left.  In the atom alone,
    rule L1 puts the tab at the level of the paragraph of the atom, which
    is 1.  With the isolates, the paragraph is the line, and rule L1 puts
    the tab at its level, 0: the parts of the comment before and after
    the tab are displayed in the opposite order.  This happens with the
    atoms from left to right, the order that UTS #55 asks every editor
    to support.  The `Bidi_Class` of the tab is `S`; the other code
    point of that class that is not a hard line break is U+001F
    (`bidi-separators-and-newline-characters`).
  - White space at the end of a line, in a comment written from right to
    left: rule L1 puts it at the level of the line and not at the level
    of the atom, with the `PDI` after it.
  - With the atoms from right to left, a tab at the start of a line, or
    white space at its end.  Every strong character of the line
    with the isolates is inside an isolate, so rules P2 and P3 give the
    paragraph the level 0, and rule L1 puts that white space at level 0,
    on the other side of the line.  The two orders are the same for the
    line of the theorem when the paragraph is given the direction of the
    atoms, as the note on HTML of Section 4.1.2 does with the attribute
    `dir` of the element of the line; the procedure does not say to.
  - A `PDI` in an atom without an isolate initiator before it in the
    atom.  The procedure counts the isolate initiators without a
    matching `PDI`, and not the opposite: such a `PDI` ends the isolate
    of its atom, and a second one that of the line.
  - U+001C, U+001D or U+001E in an atom.  Their `Bidi_Class` is `B`,
    so the algorithm ends the paragraph and every isolate there, and
    they are not hard line breaks of UAX #14, so they do not end an
    atom (same theorem).
  - White space at the end of an atom that is not the last one of its
    line, inside an embedding or an override of the atom.  In the atom
    alone it is at the end of a line, and rule L1 puts it at the level
    of the paragraph; with the isolates it stays at the level of the
    embedding.  This one depends on taking each atom as a line of its
    own.
  - Embeddings nested deeply in an atom.  The isolates put the atom two
    or four levels above the level that it has alone, and the algorithm
    has no level above 125: an embedding at level 122 in the atom alone
    can have no effect with the isolates.
  The library proves that the two orders are the same for every line
  that meets three conditions (`isolate-insertion-conditions-p`, in
  `source-code-ordering-theorem`).  The first two are on each atom
  displayed alone.  The embeddings, the overrides and the isolates of
  the atom end in it: an isolate has its `PDI` in the atom, each `PDI`
  of the atom closes an isolate of the atom, the atom has no character
  of the class `B`, and no character that starts an embedding, an
  override or an isolate is at an embedding level above 119.  And the
  white space and the isolate formatting characters at the end of the
  atom are in no embedding, override or isolate of the atom.  An atom
  may have characters that rule X9 of the algorithm removes: those that
  start or end an embedding or an override, and those of the class
  `BN`, such as U+200D ZERO WIDTH JOINER.  The third condition: for each
  atom in which rule L1 gives the paragraph embedding level of the line
  to a character, that level is the paragraph embedding level of the
  atom displayed alone, and it is the level of the order of the atoms.
  The two lines that UTS #55 gives as examples meet the conditions, and
  so do two lines whose comment has two Hebrew letters in an embedding,
  from U+202B RIGHT-TO-LEFT EMBEDDING to U+202C POP DIRECTIONAL
  FORMATTING, or in an isolate, from U+2067 RIGHT-TO-LEFT ISOLATE to
  U+2069 POP DIRECTIONAL ISOLATE; none of the seven lines above does
  (`isolate-insertion-conditions-of-examples`).  The theorem does not
  cover every line whose two orders are the same: a line whose comment
  has an isolate without its `PDI` does not meet the first condition,
  and its two orders are the same.  Under the same three conditions the
  library also proves that each character has, with the isolates and in
  the basic ordering, levels that are both even or both odd: it is
  displayed in the same direction, and with a mirrored glyph in both or
  in neither (`basic-ordering-with-isolates-levels-when-conditions`).

- UTS #18 does not say which match a regular expression engine
  reports, nor which stretches its groups have.  It gives the
  characters of the classes and the positions of the boundaries; when a
  regular expression matches several stretches of a text, the choice is
  left to the engine, and nothing says that there is a choice.  Its
  only words on the matter are in Section 2.2.1, which notes that some
  engines try the leftmost matching alternative first.  Engines differ,
  among them engines whose documentation says that they implement
  Level 1.  Eight engines were run on 2026-12-23: Perl 5.38.2, PCRE2
  10.42 (through PHP 8.3.6), Python 3.13.18, OpenJDK 21.0.13, Ruby
  3.3.6, JavaScript in Node 22.23.5, the package `regexp` of Go 1.24.7,
  and the Rust crate `regex` 1.13.2.  The first match is:
  - `(?:\B|.)*` in `aaa`: from 0 to 1 for Perl, PCRE2, Python, Java
    and Ruby; from 0 to 3 for JavaScript, Go and the Rust crate.
  - `(?:|a)+` in `a`: from 0 to 1 for JavaScript; the empty stretch at
    0 for the seven others.
  - `(?:a*b??)+` in `ab`: from 0 to 2 for JavaScript; from 0 to 1 for
    the seven others.
  - `(?:(?:.)*?)*a` in a space followed by `aa`: from 0 to 3 for
    JavaScript; from 0 to 2 for the seven others.

  These are three behaviors: that of Perl, PCRE2, Python, Java and
  Ruby; that of JavaScript; and that of Go and the Rust crate.  Each
  pattern repeats a part that can match the empty string; in the
  comparison of this library with the Rust crate, no difference was
  found without such a repetition (see "Comparison with independent
  implementations").  On 40,000 random patterns, each in eight texts,
  the eight engines have five behaviors: Perl, PCRE2 and Python find
  the same match on all the 320,000 texts, and so do Go and the Rust
  crate; Java and Ruby differ from Perl on 79 and on 66 of the texts,
  and from each other, all for repetitions with numbers, where they
  also miss matches (see the items on OpenJDK and on Ruby below);
  JavaScript differs from Perl on 9,955 of the texts.  The eight find
  the same match on all the texts of the 18,444 patterns in which no
  quantifier is on a part that can match the empty string.
  An implementation can so conform to UTS #18 and
  find another match than a second conforming implementation, for the
  same pattern and text.  UTS #18 would be complete on this point if it
  chose a behavior, or if it listed the behaviors that it permits, each
  with a name, and asked an implementation to say which one it has, as
  RL1.2a does for the two variants of the compatibility properties.
  The library has three orders, as unspecified behaviors, each with a
  name (`regular-expression-match-orders`).  The `:ending` order gives
  what Perl, PCRE2 and Python give, on the four lines and on all the
  texts of the comparison, and the `:rejecting` order what JavaScript
  gives, on the four lines and on all the texts; its rule for a
  repetition is that of the specification of JavaScript (ECMA-262).
  The `:passing` order is not that of any of the eight engines on all
  four lines: it gives 0 to 3, the empty stretch at 0, 0 to 2, and 0 to
  3.

- UAX #44, Section 5.9.1, has one rule for comparing the values of
  the numeric properties, UAX44-LM1, and UTS #18, Section 1.2.5, applies
  it to the names in character classes.  The rule is to apply numeric
  equivalences, and the rest of it is two examples: `01.00` is
  equivalent to `1`, and `1.666667`, as a repeating fraction of the
  UCD (the Unicode Character Database), to `10/6` and to `5/3`.
  The rule does not define the strings that are numerals: nothing says
  whether a plus sign, a space, an underscore between digits, an
  exponent, or a full stop with no digit on one side of it may be
  there.  Its second example is not an equivalence of numbers, as
  1.666667 is not 5/3, and the rule does not say with how many digits a
  decimal stands for a fraction.  The example is not in the data: in
  16.0.0, 17.0.0 and 18.0.0 no code point has the value 5/3 (the tests
  `numeric`), neither `UnicodeData.txt` nor
  `extracted/DerivedNumericValues.txt` has `1.666667`, and the second
  file writes the ten fractions that do not end with eight digits after
  the full stop, such as `0.66666667` for 2/3.  Nor does anything say
  whether a number is a value of `Canonical_Combining_Class` when
  `PropertyValueAliases.txt` has no line for it: the file has 58 lines
  for that property, and UAX #44, Section 5.7.4, says that the classes
  in use are in the range from 0 to 254.  An implementation has to
  choose, and Perl 5.38.2 and this library choose differently (the
  program `validation/perl-numerals.pl` shows what Perl does).  For
  `Canonical_Combining_Class`, Perl accepts `\p{ccc=+230}`, a space
  before the number and `\p{ccc=2_3_0}`, and not `\p{ccc=230.0}`; it
  accepts the numbers of the 58 lines, such as 133, which no character
  has, and not 2 or 254.  For `Numeric_Value`, Perl accepts `01.00`,
  `+1`, `10.`, `1e1` and `5e-1`, and not `.5`; it takes `0.6667` and
  `0.666667` for 2/3 and does not accept `0.667`; it takes `4/6`
  for 2/3 and `2/4` for 1/2, and does not accept `2/2` for 1 or `20/2`
  for 10; and it does not accept the three strings of the second
  example, `1.666667`, `10/6` and `5/3`, as no character has that
  value.  The library takes a numeral to be decimal digits, alone, with
  a full stop and more digits, or with a slash and more digits, each
  with or without a hyphen-minus before it, and two numerals to match
  when they stand for the same number (`numeral-value`,
  `numerals-match-p`), as an unspecified behavior (topic
  `numeric-value-matching`); every number from 0 to 254 is a combining
  class (`canonical-combining-class-with-name`), so that `\p{ccc=2}` is
  the empty set.  For `Numeric_Value` the library takes a decimal as
  the number that it writes (`numeric-value-value-ranges`), so that
  `\p{nv=0.5}` is the code points with the value 1/2 and
  `\p{nv=0.66666667}` is the empty set.  The rule would be
  complete with a syntax of the numerals, with a statement of which
  decimals stand for a fraction that does not end, and with an example
  that is in the data.

- UTS #18, Annex D, which resolves a character class that has strings
  and full complements, has four passages that do not agree with the
  rest of the document (revision 25, read on 2026-12-24).
  - In its table of the operations on two enhanced sets, the four rows
    of the symmetric difference (`A ~~ B`) have, in the columns for the
    set and the flag of the result, what the four rows of the
    difference (`A -- B`) have: the difference of the two sets, their
    intersection, their union with the flag of the full complement, and
    the difference the other way.  The examples of those rows are the
    symmetric differences.  For the two sets of the table, which have
    alpha and beta, and beta and gamma, the example of the first row is
    alpha and gamma, and the difference of the sets is alpha alone.
    The symmetric difference of two enhanced sets is the symmetric
    difference of their sets, full-complemented if exactly one of the
    two is: this is `enhanced-string-set-symmetric-difference`, and the
    theorem `enhanced-string-set-contains-p-of-symmetric-difference`
    says that it has the strings that are in exactly one of the two.
  - In the same table, the example result of the intersection of two
    full-complemented sets is written as the set of alpha, beta and
    gamma, without the sign of the complement.  The columns for the set
    and the flag are right: the union, with the flag of the full
    complement.
  - The list of the unary operations has `\P{expression}` with
    `[!!expression]`, as making a full-complemented set.  Section 1.2
    defines `\P{X}` as `[^\p{X}]`, the complement in the set of the code
    points, and Section 1.3 says that
    `[\P{Script=Greek}&&\P{Basic_Emoji}]` matches the code points that
    are neither Greek nor in `Basic_Emoji`.  With the full complement
    for `\P`, that class resolves to the full complement of a set with
    strings, which the annex does not allow.
  - The annex says that a full complement can be allowed inside a class
    if the outermost class does not resolve to infinitely many strings.
    It then lists "a full-complemented Character Class with only
    characters" among the three results of the resolution, and calls
    `[!!C--S]` allowable, where `C` has no strings and `S` has some.
    That class has every string but some code points, which is
    infinitely many, and nothing says what it matches.

  The library takes `\P{...}` and `[^...]` as the complement in the set
  of the code points, and a class as valid if it resolves to a finite
  set (`string-class-valid-p`); `string-class-outcome` tells apart the
  three results of the annex and the fourth, the full complement of a
  set with strings.  The theorem `string-class-resolve-correct` says
  that the resolution, with the symmetric difference as above, gives
  the strings that the operations mean.  The tests `string-classes`
  have the sixteen rows of the table with their examples, the example
  of Section 1.3 with each of the two complements, and `[!!C--S]`.
  Also, in Section 2.2.1, the example with `RGI_Emoji` is written
  `[p\{RGI_Emoji}--...]`, with the backslash after the `p`.

- UTS #55, Section 5.2, says that a text that its conversion to plain
  text converts without an error is displayed in the order of Section
  4.1 as plain text, each line as a paragraph from left to right, but
  for the strings with brackets of Section 5.2.1.  Three kinds of
  lines without brackets are converted without an error and are
  displayed in another order (revision 5).
  - A line with a character of the bidirectional class `AN`, Arabic
    Number.  The algorithm asks for a U+200E LEFT-TO-RIGHT MARK after an
    atom when the last character of the atom of the classes `L`, `R`,
    `AL`, `PDF` and `PDI` is not of the class `L`; `AN` is not in the
    list.  In the line that is `a`, U+0661 ARABIC-INDIC DIGIT ONE, a
    space, `=`, a space, U+05D0 and `;`, where the identifier is the
    letter `a` and the digit, that character is the letter, and no
    mark is put after the identifier.  As plain text, the digit, the
    spaces and the equals sign are then displayed from right to left
    with the Hebrew letter: the line is displayed as `a`, U+05D0, `=`,
    U+0661, `;`, with the digit of the first identifier after the
    second.  U+0661 has `XID_Continue`, so it can end an identifier of
    a language that follows UAX #31.
  - A line with an override at the start of an atom before which no
    mark can be put.  When a mark is needed and cannot be put, the
    algorithm reports an error if the first character of the atom of
    ten classes is not of the class `L`; the ten have `LRE` and `RLE`,
    of the embeddings, and not `LRO` and `RLO`, of the overrides.  For
    an atom that is U+202E RIGHT-TO-LEFT OVERRIDE, `a` and U+202C after
    U+05D0, that character is the letter `a`: there is no error, and
    as plain text the letter `a` is displayed before the Hebrew
    letter.  The list of the test of the start of a comment has no
    override either; on the lines of the checks that makes no
    difference.
  - A line in which an atom before which no mark can be put starts
    with a nonspacing mark or with a European terminator.  Those two
    classes, `NSM` and `ET`, are not in the list of ten.  For U+05D0
    followed by such an atom that is U+0300 COMBINING GRAVE ACCENT and
    the letter `a`, the first character of the ten classes is the
    letter: there is no error.  As plain text rule W1 gives the mark
    the class of the Hebrew letter, and the mark is displayed with
    that letter, from right to left; in its own atom it is displayed
    from left to right.  For U+05D0 and the digit `1` followed by such
    an atom that is a percent sign and the letter `a`, rule W5 makes
    the percent sign a part of the number, and it is displayed with
    the digit, before the Hebrew letter.

  With `AN` in the first list, the two overrides in the list of the
  test of an atom before which no mark can be put, and an error when
  such an atom starts with a nonspacing mark or a European terminator,
  no line of the second and the fourth checks of
  `tools/plain-text-conversion-check` is converted without an error
  and displayed in another order than both descriptions of the basic
  ordering (see "A check of the conversion of source code to plain
  text").  The fourth check has a character of each bidirectional
  class but `B`; the algorithm as it is published converts 18,460 of
  its 2,313,441 lines without an error that are displayed in another
  order.  Those three changes, and a check of the bracket pairs for
  the item about Section 5.2.1 below, are the conversion of
  `source-code-plain-text-corrected`, which is this library's own; its
  tests have the lines above, and
  `source-code-plain-text-corrected-theorem` proves, for the lines
  of regular atoms without explicit directional formatting that meet
  two more conditions (on the last letter of an atom with a character
  from right to left, and on the comments), that a line that it
  converts without an error is displayed as plain text in the basic
  ordering.  Three more
  things about the same section.  Its listing has thirteen `if` and
  twelve `end if`: the test of whether a mark can be put before the
  atom is not closed, and the lines after its `else` are indented as
  if they were outside it.  It says that the characters `PDI` and
  `PDF` are put after a comment content atom, and then tests whether
  the atom has an isolate initiator without its `PDI`: the test is an
  error for every comment that leaves an isolate open unless the
  characters just put are part of the atom, which is how the library
  takes them (`plain-text-conversion-of-atoms`).  And it says that the
  converted text has the same appearance as the text when both are
  displayed as Section 4.1 says: on the lines of the first check this
  holds with the equivalent isolate insertion, but for white space at
  the end of a comment, and it does not hold with each atom displayed
  alone, where rule L1 applies at the end of each atom, for a comment
  written from right to left that ends with white space, such as a
  block comment with a space before its closing delimiter (the item
  above about Section 4.1.2.1 says that UTS #55 does not say where
  rule L1 applies).  The statement that the algorithm is idempotent is
  proved for the lines each of whose atoms has a code point and no
  paragraph separator, and whose whitespace atoms can have a mark put
  before them (`plain-text-conversion-of-atoms-idempotent`, in
  `source-code-plain-text-theorem`).  The tests of that book have lists
  of atoms outside those conditions that a second conversion changes;
  they are lists such as a comment content atom right after an
  identifier, without a delimiter between the two.

- UTS #55, Sections 4.1.2.1, 4.1.4 and 4.1.4.1, about the nested computer
  languages and the literal text with interspersed syntax (revision 5).
  Four things.
  - The count of the isolate initiators without a matching `PDI`.  The
    procedure of Section 4.1.2.1 has a step for an atom in a nested
    computer language, which applies a procedure to the text of the
    atom and so inserts characters into it; the next step counts the
    isolate initiators of the text of the atom that have no matching
    `PDI` in it, and puts one `PDI` more than that after the atom.  The
    procedure of Section 4.1.4.1 counts the same in a line after it has
    inserted characters into the syntactic elements of the line.
    Neither says whether the count is taken in the text as it was or in
    the text with the inserted characters.  The library takes the
    second (`nested-atom-with-isolates`, `nested-text-with-isolates`).
    With the first, an isolate initiator that an inner step has closed
    is counted again, and the `PDI` put for it ends the isolate around.
    The tests `source-code-nested-ordering` have a comment whose nested
    text is the letter `a` and U+2066 LEFT-TO-RIGHT ISOLATE, followed
    by the atoms `x` and `y`, with the atoms from right to left: the
    library displays `y`, `x` and the comment, from the left; with one
    more U+2069 after the comment, `x` and `y` are displayed after it,
    from left to right.
  - The step for a nested language is inside the loop over the atoms
    of a line.  It gathers the consecutive atoms in that language, with
    the line breaks between them, and applies a procedure to their
    text: as it is written, it does so once for each of those atoms.
  - Section 4.1.4 goes through the ordering of the regular expression
    `a[bc]d(e|f[g]h)i|j` in five steps.  The second and the third name
    the syntactic element `(e|f[g]h)?` and the atom `?`; the regular
    expression has no `?`.
  - The note of Section 4.1.4.1 says that the insertion of the
    characters is not necessary to implement the basic ordering; the
    section is about the ordering for literal text with interspersed
    syntax.

  With the reading above, the library displays the examples of
  Sections 4.1.3 and 4.1.4 in the order in which the HTML of the
  specification displays them, each element with the attribute `dir`
  being an isolate (the tests `source-code-nested-ordering`).

- UTS #55, Section 5.2.1 (revision 5), is about the lines that the
  conversion to plain text of Section 5.2 converts without an error and
  that are displayed in another order because of a bracket.  It
  describes them as the lines in which a delimiter has a closing
  bracket, such as a string delimited by a quotation mark and a
  parenthesis, and it says that an implementation can find them by
  checking, after the conversion, that the two brackets of every
  bracket pair that rule N0 sets to `R` are in the same atom.  Both are
  too narrow.  Take the call `f("<U+05D0>)<U+05D1>")`, whose argument
  is a string literal with a closing parenthesis between two Hebrew
  letters.  No delimiter has a bracket, and the conversion emits no
  error: it puts U+200E after the string.  As plain text, rule N0 pairs
  the parenthesis that opens the arguments with the one of the string,
  and sets the two to `L`, since the letter `f` before them is `L`.
  The parenthesis of the string is then at an even level between the
  two letters, which are displayed in the opposite order; in the basic
  ordering the text of the string is displayed from right to left as a
  whole.  The pair is not set to `R`, so that the check passes.  Among
  the 600,625 lines of the third check of
  `tools/plain-text-conversion-check` (see "A check of the conversion
  of source code to plain text"), 1,674 are converted without an error
  and are displayed in another order as plain text: the check of
  Section 5.2.1 fails for 392 of them and passes the 1,282 others.  A
  condition that holds of those 1,674 lines and of no other line of
  that check: a bracket pair to which rule N0 gives a direction, `L` or
  `R`, has its two brackets in two atoms, and one of the two does not
  have that direction when its atom is displayed alone.  It is not
  enough for longer atoms.  Take an opening parenthesis followed by an
  atom that is an opening square bracket, a closing parenthesis,
  U+05D0, a closing square bracket and U+05D0.  The two parentheses are
  a pair, to which rule N0 gives no direction, and that pair keeps the
  two square brackets from being one: the closing square bracket,
  which is `L` when its atom is alone, is displayed from right to left
  between the two letters.  Of 312,400 lines with such atoms, 7,736 are
  converted without an error and displayed in another order; the check
  of Section 5.2.1 passes them all, and the condition above holds of
  7,688 of them.  A check that reports every such line of the two
  sets, and that needs only the bracket pairs: no bracket of an atom
  that has a character of the class `R`, `AL`, `AN`, `RLE`, `RLO` or
  `RLI` is paired with a bracket of another atom
  (`plain-text-bracket-error-p`, the fourth change of
  `source-code-plain-text-corrected`).  It also reports lines that are
  displayed in the basic ordering, 44,218 and 66,432 in the two sets:
  a call whose string ends with a closing parenthesis after a Hebrew
  letter is one.  The tests `source-code-plain-text-brackets` have the
  call above and the example of the section.

- UTS #18 does not say how the matches of a regular expression in a
  text are listed, one after the other, which is what a replacement of
  all the matches and a splitting of a text are built on.  It does not
  say which match an engine finds either (see the item above on UTS
  #18 and the first match).  A match of the empty stretch needs a
  rule, and the engines have three.  For `a*` in `baaac`, Perl, PCRE2,
  Python, Java, Ruby and JavaScript list the empty stretch at 0, the
  three letters, the empty stretch at 4 and the empty stretch at 5; Go
  and the Rust crate do not list the one at 4, which is where the
  match before it ends, so that replacing each match by a hyphen gives
  `-b--c-` in the first six and `-b-c-` in the two others.  For
  `|a` in `a`, Perl, PCRE2 and Python list the empty stretch at 0, the
  letter and the empty stretch at 1; the five others do not list the
  letter.  For `a*|b` in `aab` there are three lists: the two letters
  `a`, the empty stretch at 2, the letter `b` and the empty stretch at
  3 for the first three engines; the same without the letter `b` for
  Java, Ruby and JavaScript; and the two letters `a` and the empty
  stretch at 3 for Go and the Rust crate.  So two implementations that
  conform to UTS #18 can replace all the matches of the same pattern
  in the same text and give two results.  As for the first match,
  UTS #18 would be complete on this point if it chose a behavior, or
  if it named the behaviors that it permits and asked an
  implementation to say which one it has.  The library has the three,
  as unspecified behaviors, each with a name
  (`regular-expression-match-iterations`): `:retrying`, `:advancing`
  and `:skipping`.  On the 36,744 texts of the comparison whose
  regular expression has no quantifier on a part that can match the
  empty stretch, each of the eight engines has the list of one of the
  three (see "Comparison with independent implementations").
- UTS #39, Section 5.4, lists among its optional checks one for unlikely
  sequences of combining marks, which forbids sequences of the same
  nonspacing mark and sequences of more than four nonspacing marks.  It
  does not say in which normalization form the text is checked, and the
  answer depends on the form.  U+00E9 U+0301 is in NFC and has one
  nonspacing mark; its NFD, U+0065 U+0301 U+0301, has the same mark
  twice.  U+1EAD U+0304 U+0306 U+0308 is in NFC and has three nonspacing
  marks in a row; its NFD has five.  The other way, U+0344 U+0344 is the
  same mark twice, and in its NFD, U+0308 U+0301 U+0308 U+0301, no mark
  is directly followed by itself.  So a check of the text as it is given,
  or of its NFC, lets through a doubled accent, which is what the check
  is there to forbid; the security profile for email addresses of
  Section 3.3 states the same two conditions for a part of an address
  that it requires to be in NFC.  The first check can also be read in two
  ways.  Section 3.3 words it as two of the same nonspacing marks in a
  sequence, that is, a mark directly followed by the same mark.  The
  words of Section 5.4 also fit a sequence of nonspacing marks in which
  some mark is there more than once, such as U+0301 U+0300 U+0301.  The
  library has both readings, on a list of code points as it is given
  (`doubled-nonspacing-mark-p`, `repeated-nonspacing-mark-p`), and the
  second check (`long-nonspacing-mark-run-p`); the examples are tests in
  `tests/properties`.

### In RFC 5893, which UTS #46 applies

RFC 5893 is a document of the IETF (the Internet Engineering Task Force),
not of Unicode.  Its Bidi Rule is part of IDNA2008 (the 2008 revision of
Internationalized Domain Names for Applications), and UTS #46 applies the
rule to each label that is not empty of a Bidi domain name when its
option `CheckBidi` is on.

- RFC 5893, Section 3, says that the rule is meant to give label
  uniqueness: two different labels are not displayed alike in the same
  paragraph.  The rule as Section 2 states it does not give that.  The
  labels U+05D0, `1`, `-`, `%`, `1` and U+05D0, `%`, `1`, `-`, `1`, where
  U+05D0 is the Hebrew letter alef and `%` is of class `ET`, satisfy the
  rule and are displayed alike.  So are U+05D0, `1`, U+200C, U+05D0 and
  U+05D0, U+200C, `1`, U+05D0, where U+200C ZERO WIDTH NON-JOINER is of
  class `BN`.  The tests have both pairs.  The library proves that two
  labels that satisfy the rule and have no character of class `ET` or
  `BN` are not displayed alike
  (`bidi-display-is-one-to-one-when-bidi-rule-strict-p`): see the
  documentation topic `bidi-rule`.  In the tables of IDNA2008 of the
  Python package `idna` (Unicode 15.1.0), no character of class `ET` is
  permitted in a label, so the first pair cannot occur there.  But five
  implementations of UTS #46 accept both labels of that pair, with
  U+00B0, U+20AC or U+066A in place of `%`, as two different names: see
  "Comparison with independent implementations", above.

### Outside the documents of Unicode: other software and its documentation

Nothing in this part is in the documents of Unicode, and nothing in it is
a statement of the Unicode Standard.  ICU, ICU4X, CPython, the Rust crates
`unicode-security`, `unicode-segmentation`, `unicode-width`,
`unicode-bidi`, `cesu8` and `regex`,
OpenJDK, Ruby, PCRE2 and Perl are implementations, and
the Python Language Reference documents the language Python.

- ICU and the empty labels of UTS #46.  ICU 76.1, 77.1, 78.3 and 79.1
  record the error `UIDNA_ERROR_EMPTY_LABEL` for ToUnicode of a domain
  name with an empty label that is not its last label after a full
  stop, as `IdnaTestV2.txt` does with its code `X4_2`, and the text of
  UTS #46 does not (see above).  For ToASCII, they record no error for a
  domain name whose only error is that it ends with a full stop: they
  allow the empty root label of the DNS.  UTS #46, Section 4.2, says
  that with `VerifyDnsLength` the empty root label is not allowed, and
  `IdnaTestV2.txt` gives these domain names the code `A4_2`.  ICU has no
  option `VerifyDnsLength`, and it checks the other lengths as that
  option does.  On the 200,026 strings of the comparison, these are the
  only differences between ICU and the library (see "Comparison with
  independent implementations").

- ICU and the levels of the bidirectional algorithm.  ICU 74.2, 76.1,
  78.3 and 79.1, called as the comparison of the displayed text calls
  them (see "Comparison with independent implementations", above), give
  for some strings levels that are not those of the conformance files of
  UAX #9: for 52 of 30,000 random strings with no character that rule X9
  removes, and for 64 of 20,000 random strings that can have such
  characters.  For example, for line 86 of `BidiCharacterTest.txt`,
  `05D0 0028 05D1 0029 0331` in a paragraph from left to right, ICU gives
  the levels 1 1 1 1 0, and the file has 1 1 1 1 1.  The Rust crate
  `unicode-bidi` 0.3.18 gives the levels of the files for this string and
  for the other example of that section, and the levels of the library
  for 650,000 random strings of at most twelve characters (see
  "Comparison with independent implementations"; the item on
  `unicode-bidi` below has a text for which it gives other levels).
  The same section
  describes two other differences: ICU puts each character that rule X9
  removes at the level of the character after it, where UAX #9 says that
  the place of those characters is not specified; and ICU orders a text
  of several paragraphs as one line.
- ICU and rule GB9c.  The character break iterator of ICU 76.1, which
  has Unicode 16.0.0, does not have rule GB9c of UAX #29, but an earlier
  rule of CLDR (issue CLDR-10994), which its file of rules, `char.txt`,
  calls GB 9.3.  That rule defines a conjunct with other sets: the
  consonants and the viramas of six scripts, by
  `Indic_Syllabic_Category`, and between them only the characters whose
  `Grapheme_Cluster_Break` is `Extend` and whose
  `Canonical_Combining_Class` is not 0, and U+200D ZERO WIDTH JOINER.  So
  ICU 76.1 puts a boundary before the second consonant when a character
  between the two has `Indic_Conjunct_Break` `Extend` and class 0, such
  as U+FE0F VARIATION SELECTOR-16, a tag character or an emoji modifier.
  For example, U+0915, U+094D, U+FE0F, U+0915 (two Devanagari letters ka
  joined by a virama, with the selector after the virama) is one extended
  grapheme cluster in 16.0.0, and two for ICU 76.1.  That is the case in
  each of the 73 strings of the comparison of the clusters with ICU whose
  clusters ICU 76.1 gives otherwise (see "Comparison with independent
  implementations", above).  ICU 77.1, which also has Unicode 16.0.0, has
  rule GB9c, written with `Indic_Conjunct_Break`, and gives the clusters
  of the library on those strings.
- ICU and the colon.  The word break iterator of ICU 76.1, which has
  Unicode 16.0.0, takes U+003A COLON, U+FE55 SMALL COLON and U+FF1A
  FULLWIDTH COLON out of `MidLetter` in the rules of its root locale
  (`word.txt`), so that a colon between two letters ends a word, where
  rules WB6 and WB7 keep the letters and the colon together.  Each of the
  378 strings of the comparison of the words with ICU whose words ICU
  76.1 gives otherwise has a colon, and so has each of the 8,945 strings
  whose conversion to titlecase it gives otherwise (see "Comparison with
  independent implementations", above).  The rules of ICU 77.1, which
  also has Unicode 16.0.0, keep the colon in `MidLetter`.
- ICU and names.  ICU 79.1 gives no name for 12,242 code points of 18.0.0
  whose name comes from rule NR2: the 914 Jurchen characters, U+18E00 to
  U+19191, and the 11,328 small seal characters, U+3D000 to U+3FC3F.  See
  "Comparison with independent implementations", above.
- ICU and the restriction levels.  The spoof checker of ICU 79.1, which
  has Unicode 18.0.0, does not add `Hntl` to the augmented script sets,
  as UTS #39 does from 18.0.0 on, and neither do ICU4C and ICU4J on the
  main branch of ICU on 2026-12-08: for a string of Latin and Han, such
  as U+00E9 U+6F22, ICU 79.1 gives the restriction level Highly
  Restrictive, and the specification gives Single Script.  And at step 7
  of the logical process of UTS #39, Section 5.2, ICU 76.1, 78.3 and
  79.1 return Moderately Restrictive when the intersection of the entries
  of the SOSS that do not contain Latin is not empty and has neither
  Cyrillic, Greek nor Cherokee, without checking that it has a
  Recommended script.  With allowed characters outside the General
  Security Profile, such as every code point, which is what
  `uspoof_open` allows, U+0485 U+3001 U+0300 U+1820, whose intersection
  is Mongolian, is Moderately Restrictive for ICU and Minimally
  Restrictive by the specification.  See "Comparison with independent
  implementations", above.
- ICU and the repeated nonspacing marks.  The check `USPOOF_INVISIBLE`
  of the spoof checker of ICU, which its header describes as finding
  several occurrences of the same nonspacing mark, is not the check of
  UTS #39, Section 5.4, as that section words it, in three ways: it
  checks the NFD of the text; it counts as nonspacing marks the
  characters whose `General_Category` is `Mn`, and not the ones of `Me`,
  which the specification includes; and it finds a mark that is there
  again anywhere among the nonspacing marks in a row, not only directly
  after itself.  ICU has no check for more than four nonspacing marks in
  a row.  With ICU 74.2, which has Unicode 15.1.0, the check finds
  U+00E9 U+0301, U+0061 U+0301 U+0300 U+0301, U+0061 U+0301 U+0341 and
  U+0061 U+0344 U+0344; it does not find U+0031 U+20DD U+20DD, two
  enclosing circles, nor U+0061 followed by the twelve marks from U+0300
  to U+030B.  The code is the same in `icu4c/source/i18n/uspoof.cpp` on
  the main branch of ICU on 2026-12-22 (commit 37111b8).  By that code, apart
  from the characters of `Me`, what ICU finds is what
  `repeated-nonspacing-mark-p` finds in the NFD of the text.
- The Python Language Reference, in the documentation of Python 3.15.2,
  Section 2.5.4.5, "Named Unicode character", says that `\N{name}` in a
  string literal denotes the character with that name, and that the
  aliases of names are accepted.  It does not say whether the letter case
  of the name matters.
- The Python Language Reference, in the documentation of Python 3.15.3,
  "Lexical analysis", gives formulas for the characters of names: a set
  `id_start` made of the letters, the letter numbers, the underscore and
  `Other_ID_Start`; a set `id_continue` that adds the nonspacing and
  spacing marks, the decimal digits, the connector punctuation and
  `Other_ID_Continue`; and the sets `xid_start` and `xid_continue`, which
  are those two without the characters whose NFKC form is not of the
  form `id_start id_continue*`.  It says that they are based on
  `XID_Start` and `XID_Continue`.  With `ID_Start` and `ID_Continue` in
  place of the first two sets, the formulas give `XID_Start` and
  `XID_Continue` exactly (`xid-derivation` in `identifier-closure`).  But
  `ID_Start` is without the code points of `Pattern_Syntax` and
  `Pattern_White_Space`, which the formulas of the reference do not take
  out; that makes a difference of one code point, U+2E2F VERTICAL TILDE
  (`id-start-p-in-terms-of-general-category-and-u+2e2f` in
  `property-relations`), whose NFKC form is itself.  So the formulas put
  U+2E2F in `xid_start` and `xid_continue`, and it has neither
  `XID_Start` nor `XID_Continue`.  CPython 3.13.18 does not take it in a
  name: `'\u2e2f'.isidentifier()` is false.
- CPython 3.13.18, 3.14.6 and 3.15.0b4 take a name or an alias in
  `\N{...}` in any letter case, and otherwise only as the UCD writes it:
  `\N{latin small letter a}` is U+0061, but `\N{LATIN SMALL LETTERA}`,
  which the loose matching of UAX44-LM2 accepts, is an error.  The
  documentation topic `unicode-coverage` says how a model of CPython can
  use the library for this.
- CPython 3.13.18 and 3.14.6: `unicodedata.name` gives no name for the
  Tangut ideographs, although `unicodedata.lookup` finds U+17000 by the
  name `TANGUT IDEOGRAPH-17000` (CPython issue 80667).  CPython 3.15.0b4
  gives the names.  See "Comparison with independent implementations",
  above.
- `unicode-security` and the prototypes with no rule.  The program that
  generates the tables of `unicode-security` 0.1.2 and 0.1.3
  (`scripts/unicode.py`) decides by rules whether a character whose
  prototype has two or more characters is a potential mixed-script
  confusable.  A comment in it says that a character that no rule
  decides raises an exception, so that rules are added for new data; the
  exception is raised only when the variable `debug` of the program is
  true, and it is false.  So such a character is left out of the set
  without a message.  In the data of 17.0.0 and 18.0.0 there are two:
  U+0A07 GURMUKHI LETTER I and U+10D7 GEORGIAN LETTER TAN.  U+10D7 is in
  the set by the other rule, and U+0A07 is not.  The library computes the
  same set: see the documentation topic
  `potential-mixed-script-confusables`.
- `unicode-security` and the restriction levels.  The function
  `detect_restriction_level` of the Rust crate `unicode-security`,
  versions 0.1.2 and 0.1.3, returns Moderately Restrictive at step 7 only
  when the intersection has exactly one script, apart from the writing
  systems, and that script is Recommended and is neither Cyrillic nor
  Greek: U+064B U+0301 (ARABIC FATHATAN, COMBINING ACUTE ACCENT), whose
  intersection is Arabic and Syriac, is Minimally Restrictive for the
  crate and Moderately Restrictive by the definition of the level (see
  the item on step 7 above).  Version 0.1.3, which has Unicode 18.0.0,
  does not have `Hntl`, and so gives Highly Restrictive, as ICU does, to
  strings of Latin and Han.  The function `is_recommended` of the crate
  `unicode-script` 0.5.8 and 0.5.9 (Unicode 17.0.0 and 18.0.0), which
  `unicode-security` uses, counts Bopomofo as Recommended, although UAX
  #31 moved it to the Limited Use scripts in its revision for 17.0.0;
  that changes no level with the General Security Profile of 17.0.0 or
  18.0.0, which has no Bopomofo character.  See "Comparison with
  independent implementations", above.
- `unicode-width` and the characters between a sign and U+0338.  In an
  East Asian context, the crate gives U+003C, U+003D and U+003E two
  columns before U+0338 COMBINING LONG SOLIDUS OVERLAY, also when other
  characters are between them; its documentation says which: those
  whose canonical decomposition has only characters whose
  `Canonical_Combining_Class` is greater than 1 or that are combining
  marks with `Default_Ignorable_Code_Point`.  The tables of the versions
  0.2.1, 0.2.2 and 0.2.3 let seven more code points pass: U+1011B,
  U+1016B, U+102F5, U+109D4, U+10E74, U+1EC85 and U+1ED15, each a number
  three hundred of a script, of which the rule does not hold
  (`not-solidus-transparent-p-of-seven-code-points`).  So U+003C U+1011B
  U+0338 takes three columns for the crate in an East Asian context; by
  the rule of the documentation, which the library follows, it takes two
  (`solidus-transparent-p`; the string is in
  `string-display-width-examples`, and the comparison with the crate has
  the seven strings, see "Validation").
- ICU4X and the case closure of a code point.  The documentation of
  `add_case_closure_to` of the crate `icu_casemap` (versions 2.0.1,
  2.3.0 and 2.4.0) says that the character itself is not added to the
  set.  For 50 code points the crate adds it: U+01C5, U+01C8, U+01CB and
  U+01F2, which are four digraphs in titlecase, and the Georgian letters
  U+10D0 to U+10FA and U+10FD to U+10FF.  The closure of the library
  does not have the code point
  (`member-equal-of-icu-case-closure-code-points`;
  `tests/icu-case-conversions` has U+01C5 and U+10D0, each of which is
  its own simple titlecase mapping; the comparison counts the 50, see
  "Validation").
- ICU4X and the case closure of a string.  The documentation of
  `add_string_case_closure_to` of the same crate says that the string
  itself is not added to the set.  When the string is the full case
  folding of some code point, the crate adds it: for the string of the
  two letters f, the set gets U+FB00 LATIN SMALL LIGATURE FF and that
  string.  It does so for each of the 73 strings that are full case
  foldings.  The string comes with the case closure of each code point
  that folds to it, which has that folding
  (`icu-case-closure-string`).  A set of code points alone, such as the
  one of the examples of that documentation, does not keep strings and
  does not show this.  The closure of the library has code points only
  (`icu-string-case-closure`).
- ICU and ICU4X differ on the Turkish titlecase of a capital I with a
  dot above.  U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE is
  canonically equivalent to U+0049 LATIN CAPITAL LETTER I followed by
  U+0307 COMBINING DOT ABOVE, so the Turkish name of Istanbul can be
  written either way.  In Turkish and in Azerbaijani, the line of
  `SpecialCasing.txt` for U+0307 with the condition `After_I` removes
  the dot in the conversion to lowercase, and so in the conversion to
  titlecase of the Unicode Standard, in which each character of a word
  after the first cased one gets its lowercase mapping; the titlecase
  field of that line is not used, since U+0307 is not cased.  That
  conversion leaves the name written with U+0130 as it is, and turns the
  other spelling into a word that starts with U+0049 without the dot,
  which in Turkish is the capital of U+0131 LATIN SMALL LETTER DOTLESS
  I: the two results are not canonically equivalent
  (`to-titlecase-for-language`).  ICU 76.1, 77.1, 78.3 and 79.1 give
  that (`ucasemap_toTitle`).  `icu_casemap` 2.0.1, 2.3.0 and 2.4.0 keep
  the dot when the U+0049 starts the segment, and so leave both
  spellings as they are; their source code says that this is meant, and
  their documentation does not say it.  The Go package
  `golang.org/x/text/cases` keeps the dot too, by its tests: one of them
  expects the Turkish and Azerbaijani titlecase of a word that starts
  with U+0049 U+0307 to start with them too (`map_test.go`), and its
  comparison with ICU skips this case, with a comment that ICU seems to
  remove the dot by mistake, also where the I is not made lowercase
  (`icu_test.go`; the package was not run here).  Section 5.18 of the
  Unicode Standard notes that its case operations do not always keep a
  string in a normalization form, and that the Turkic case foldings do
  not keep canonical equivalence; it does not discuss this case.  The
  library has both (`turkish-titlecase-dot-above-examples`,
  `turkish-titlecase-canonical-equivalence-examples`; the two spellings
  are in `tests/icu-case-conversions`).
- `unicode-bidi` and rule N0.  When the characters inside a pair of
  brackets have a strong direction opposite to the embedding direction,
  rule N0 of UAX #9 looks backwards from the opening bracket for the
  first strong character before it in the isolating run sequence, or sos.
  The Rust crate `unicode-bidi` 0.3.18 does so in the level run of the
  bracket; when the sequence has a level run before that one, which is
  when an isolate comes before the bracket, the levels that it gives are
  those of taking the first strong character of that earlier run instead
  of the last.  For U+0061, U+05D0, U+2066 LEFT-TO-RIGHT ISOLATE, U+0078,
  U+2069 POP DIRECTIONAL ISOLATE, U+005B, U+0062, U+005D in a paragraph
  from right to left, the crate gives the levels 2 1 1 2 1 2 2 2, with
  the brackets at the level 2; the library gives 2 1 1 2 1 1 2 1, and so
  does ICU 74.2.  With the first two characters in the other order, the
  crate gives 1 2 1 2 1 1 2 1, and the library and ICU 74.2 give
  1 2 2 2 2 2 2 2.  Without the isolate (U+0061, U+05D0, U+005B, U+0062,
  U+005D) all three give 2 1 1 2 1.  One of 200,000 random strings of at
  most twenty-four characters shows the difference (see "Comparison with
  independent implementations", above).  The searches made on 2026-12-22
  in the issues of the crate found no report of it.
- `cesu8` and the four-byte sequences of UTF-8.  UTR #26, Section 2.2,
  says that a CESU-8 byte sequence has no byte of the form `1111xxxx`:
  a scalar value above U+FFFF is six bytes.  The function
  `cesu8::from_cesu8` of the Rust crate `cesu8` 1.1.0 gives no error for
  a byte sequence that is well-formed UTF-8, with such scalar values in
  four bytes: `F0 90 80 80` gives U+10000.  Its documentation says that
  it gives an error if the data cannot be represented as valid UTF-8.
  It gives an error when a sequence has both forms.  The function
  `cesu-8-decode` of the library gives an error for the four-byte form.
- `regex`: `X+` and `X X*` do not always find the same match.  The
  Rust crate `regex` 1.13.2 calls the match that it reports the
  leftmost-first match, and the documentation of the crate
  `regex-automata` 0.4.19, on which it is built, says what that is: the
  match that a backtracking engine such as Perl finds, where the order
  of the alternatives in the pattern decides.  In the text `aa`, the
  crate finds the match from 0 to 2 for `(?:\B|a)+` and the one from 0
  to 1 for `(?:\B|a)(?:\B|a)*`.  In the text of `a`, U+000A and `a`,
  it finds the match from 0 to 3 for `(?m)(?:$|a|\n)+` and the one
  from 0 to 1 for `(?m)(?:$|a|\n)(?:$|a|\n)*`.  Perl 5.38.2, PCRE2
  10.42 and Python 3.13.18 find the second match of each pair for both
  of its patterns, and JavaScript in Node 22.23.5 the first match for
  both: each of these engines has one result for a pair, and the crate
  has two.  In each pattern the first alternative is an assertion that
  does not hold where the match starts and holds after a character.
  Each matcher of `regex-automata` that can be built for a pattern
  gives the result of the crate for it (the PikeVM, the bounded
  backtracker, the lazy and the dense DFA), and the package `regexp` of
  Go 1.24.7 gives the same four results.  Issue 779 of the crate, of
  2021, is about this property, for `(|a)*`: it takes the result of
  PCRE2 as the expected one, and the changelog of the crate lists it as
  fixed in 1.9.0.  The searches made on 2026-12-23 in the issues of the
  crate found no report of the patterns above.  This is also why the
  crate finds the match from 0 to 3 for `(?:\B|.)*` in `aaa`, where
  Perl finds the one from 0 to 1 (see the item on UTS #18 above).  The
  order of this library (`regular-expression-match-order`) was made to
  give the results of the crate and has the same property: the tests
  of `regular-expression-matching` have a pair of this kind.  If the
  results are the intended ones, the documentation of the crate could
  state the rule for a repetition of a part that can match the empty
  string; its file `UNICODE.md`, which goes through the requirements of
  UTS #18 one by one, has nothing on which match is reported, and could
  say that UTS #18 leaves the match open and point to that rule.  A
  specification of the crate needs the rule (see `crates/regex` in the
  Rust library of the community books, `kestrel/rust`).  Two open
  issues of the
  crate are related: number 497, of 2018, asks for a document on the
  differences with other engines, and number 1432, of 2026-12-11, is
  about the captures of a nested lazy repetition.
- `regex` and the properties that its documentation lists.  The file
  `UNICODE.md` of the crate `regex` 1.13.2 has a list that it calls the
  list of all the properties that the crate supports.  The crate also
  accepts sixteen binary properties that are not in the list:
  `Bidi_Mirrored`, `Grapheme_Link`, `Hyphen`, `Ideographic`,
  `IDS_Unary_Operator`, `ID_Compat_Math_Start`,
  `ID_Compat_Math_Continue`, `Modifier_Combining_Mark`, and the eight
  contributory properties from `Other_Alphabetic` to `Other_Uppercase`.
  The same file says that the syntax of properties is fully supported;
  the crate does not accept a binary property with a value, such as
  `\p{Alphabetic=Yes}`, which the syntax of UTS #18, Section 1.2.4,
  allows, nor the value `Other` of `Grapheme_Cluster_Break`,
  `Word_Break` and `Sentence_Break`, nor the script `Unknown`.  This is
  about the documentation: the code points of every name that the crate
  accepts are those of the library (see "Comparison with independent
  implementations").
- `regex` and the matching of the names of properties.  The file
  `UNICODE.md` of the crate `regex` 1.13.2 says that the names of
  properties and of their values are matched loosely, without regard
  for case, white space or underscores.  The crate also disregards the
  hyphens and an `is` at the start of a name, as rule UAX44-LM3 of
  UAX #44, Section 5.9.3, does, which the file does not say: it accepts
  `\p{g-r-e-e-k}`, `\p{IsGreek}` and `\p{isAlphabetic}`.  In two
  things it does not do what the file says, nor what the rule says.  Of
  the white space it disregards the space only: it rejects a name with
  a tab, unless the flag `x` is set, with which its parser takes all
  white space out of a name first.  And it disregards every character
  that is not ASCII: it accepts `\p{Gre` followed by U+00E9 and `ek}`
  as `\p{Greek}`.  It
  disregards an `is` only if the name starts with it as it is written:
  it rejects `\p{ isGreek}`, where a space comes first, which this
  library reads as `\p{Greek}`, since it drops the white space before it
  looks for the `is`.  The crate also rejects `\p{isC}`, though it
  accepts `\p{C}`; `isc` is an alias of the property `ISO_Comment`, so
  here the rule gives a name two readings.  The source agrees: the
  function `symbolic_name_normalize_bytes` of the file `src/unicode.rs`
  of `regex-syntax` 0.8.12, on which the crate is built, looks for `is`
  in the first two bytes of the name, drops the spaces, the low lines,
  the hyphens and every byte that is not ASCII, and has `isc` as a
  special case; its comment says that it normalizes a name according to
  UAX44-LM3.  This was found while writing a specification of the crate
  (see `crates/regex` in the Rust library of the community books,
  `kestrel/rust`).  Its comparison gives the crate 15,573 classes: the
  5,151 names of the alias files of Unicode 16.0.0 (see "Comparison
  with independent implementations") and 40 other names, each as it is
  and in two other spellings.  The crate accepts 4,617 of the classes,
  and they are those that the specification accepts, with the same
  scalar values; so are the classes of every key of the crate's own
  tables of names.  The searches made on 2026-12-27 in the issues of
  the crate found no report of this.
- `regex` and the Unicode version of the names of groups.  The
  documentation of the crate `regex` 1.13.2 says that the name of a
  capture group starts with a low line or an alphabetic code point and
  goes on with those, full stops, square brackets and numeric code
  points; that alphabetic is the property `Alphabetic`; and that
  numeric is the general categories `Decimal_Number`, `Letter_Number`
  and `Other_Number`.  It does not say of which version of Unicode.
  The parser of the crate asks the Rust standard library: the function
  `is_capture_char` of the file `src/ast/parse.rs` of `regex-syntax`
  0.8.12 calls `char::is_alphabetic` and `char::is_alphanumeric`.  So
  the version is that of the toolchain that compiles the program,
  while a class in a pattern, such as `\p{Alphabetic}` or `\w`, has
  the code points of the crate's own tables, which are of Unicode
  16.0.0.  With Rust 1.97.0, whose standard library has Unicode
  17.0.0, the crate accepts a group name with U+10940 (SIDETIC LETTER
  N01), which is new in 17.0.0, and the same program finds that
  U+10940 is not in `\p{Alphabetic}` and is in `\p{Cn}`.  In this
  library, `alphabetic-p` is false of U+10940 in 16.0.0 and true in
  17.0.0 and 18.0.0.  So which patterns one release of the crate
  accepts depends on the toolchain.  This was found while writing a
  specification of the crate (see `crates/regex` in the Rust library
  of the community books, `kestrel/rust`), whose functions
  `regex-group-name-p` and `regex-new` take the two versions as two
  arguments; its comparison with the crate has the case.  The searches
  made on 2026-12-28 in the issues and the pull requests of the crate
  found no report of this.
- `unicode-segmentation` and rule WB3c.  The function
  `split_word_bounds` of the Rust crate `unicode-segmentation`, versions
  1.12.0 and 1.13.3, departs from the rules of UAX #29 after a zero width
  joiner followed by a character with `Extended_Pictographic`, which rule
  WB3c keeps together.  It does not apply the rules of letters to that
  character: U+200D U+24C2 U+0061 (ZERO WIDTH JOINER, CIRCLED LATIN
  CAPITAL LETTER M, LATIN SMALL LETTER A) is two words for the crate, and
  one by rules WB3c and WB5, because U+24C2 is `ALetter`.  And it keeps
  the joiner and that character in the word before a `MidLetter`,
  `MidNum`, `MidNumLet`, `Single_Quote` or `Double_Quote` that comes
  before the joiner: U+0061 U+0027 U+200D U+1F466 (LATIN SMALL LETTER A,
  APOSTROPHE, ZERO WIDTH JOINER, BOY) is one word for the crate, and two
  by the rules, because rule WB6 needs a letter after the apostrophe once
  the joiner is ignored.  ICU 77.1, 78.3 and 79.1 give the words of the
  library for both.  Each of the 143 and 153 strings of the comparison of
  the words with the crate whose words the crate gives otherwise has a
  joiner followed by a character with `Extended_Pictographic` (see
  "Comparison with independent implementations", above).
  `WordBreakTest.txt` has one line with U+24C2 after a joiner, and
  nothing after U+24C2.
- OpenJDK and `Hex_Digit`.  The documentation of the class
  `java.util.regex.Pattern` lists `Hex_Digit` among the binary
  properties that a pattern can name.  In OpenJDK 21.0.12, which has
  Unicode 15.0.0, the pattern `\p{IsHex_Digit}` matches 704 code points,
  and the property has 44: the pattern also matches the other 660
  code points that the pattern `\p{IsDigit}` matches, which are the
  decimal digits, such as U+0660 ARABIC-INDIC DIGIT ZERO.  U+0660 does
  not have `Hex_Digit` (`hex-digit-p-examples` in `hex-digits`), and the
  44 code points are the same in the supported versions
  (`hex-digit-ranges-alt-def`).  This was seen on 2026-12-10 with a
  program that compiles each pattern and matches it against every
  scalar value, one at a time; the program is not in this directory.
  ICU gives the 44 code points for each supported version (see
  "Comparison with independent implementations", above).  What the
  pattern matches is what the pattern `\p{XDigit}` matches with the
  flag `UNICODE_CHARACTER_CLASS`, code point for code point: the
  compatibility property `xdigit` of UTS #18, Annex C, which is the
  decimal digits and the code points of `Hex_Digit`
  (`has-compatibility-property-p` in `compatibility-properties`).
- OpenJDK and the matching without regard to case.  The documentation
  of the class `java.util.regex.Pattern` says that the class conforms to
  Level 1 of UTS #18, whose requirement RL1.5 is that two code points
  match when they have the same simple case folding.  In OpenJDK
  21.0.12, with the flags `CASE_INSENSITIVE` and `UNICODE_CASE`, the
  matching differs from that for five code points.  The letters `I` and
  `i`, U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE and U+0131 LATIN
  SMALL LETTER DOTLESS I all match one another; U+0130 and U+0131 are
  each their own simple case folding, so under RL1.5 each matches only
  itself.  And the pattern U+00DF LATIN SMALL LETTER SHARP S does not
  match the text U+1E9E LATIN CAPITAL LETTER SHARP S, although the
  pattern U+1E9E matches the text U+00DF; the two have the same simple
  case folding, U+00DF.  Both hold in the supported versions
  (`simple-loose-match-examples` in `simple-loose-matches`), and the
  file `CaseFolding.txt` of Unicode 15.0.0, which that OpenJDK has, has
  the same lines for these code points.  This was seen on 2026-12-10
  with a program that is not in this directory, for a pattern that is
  the code point, quoted or not, and for the code point in a character
  class; see "Comparison with independent implementations", above.
- OpenJDK and a repetition with numbers after an empty repetition.  In
  OpenJDK 21.0.13, a pattern of the class `java.util.regex.Pattern`
  with a quantifier `{n}`, `{n,}` or `{n,m}`, for `n` of 2 or more, does
  not always match what its part matches `n` times in a row.  In the
  text `ab`, `(?:a|^)(?:a|^)b` matches from 0 to 2: the first group
  matches the empty string at the start of the text, and the second
  matches `a`.  `(?:a|^){2}b`, `(?:a|^){2,}b` and `(?:a|^){2,3}b` find
  no match in `ab`; `(?:a|^){1,2}b` finds it.  After a repetition that
  matched the empty string the class tries no further repetition, also
  when fewer than `n` have been made.  Where a match is found it can be
  another one: `(?:\ba|\b){2}(?:a?)` matches from 0 to 1 in `aaaa`, and
  the same with two copies of the group matches from 0 to 2.  Perl
  5.38.2, PCRE2 10.42, Python 3.13.18, JavaScript in Node 22.23.5, the
  package `regexp` of Go 1.24.7 and the Rust crate `regex` 1.13.2 find
  the match from 0 to 2 for each of these patterns in `ab`, and so does
  the library in its three orders (the tests
  `regular-expression-match-orders`).  This is not about UTS #18, which
  says nothing of the repetitions with numbers; it was found in the
  comparison of the named orders with eight engines, where all the 79
  texts on which Java differs from Perl, among 320,000, are of patterns
  with such a repetition of a part that can match the empty string (see
  "Comparison with independent implementations").  The searches made on
  2026-12-23, on the web and in the JDK Bug System, found no report of
  it.
- Ruby and a repetition with numbers after an empty repetition.  In
  Ruby 3.3.6, `(?:a|^){2,3}b` finds no match in the text `ab`, where
  `(?:a|^){2}b`, `(?:a|^){2,}b` and `(?:a|^)(?:a|^)(?:a|^)?b` match from
  0 to 2.  In the same comparison, all the 66 texts on which Ruby
  differs from Perl are of patterns with a repetition with a least
  number of 2 or more of a part that can match the empty string; Ruby
  and Java differ from each other on 5 of the 40,000 patterns.  Three
  open reports of Ruby are about repetitions with numbers of a group
  that matches the empty string: bugs 17774, 20097 and 20315 of
  bugs.ruby-lang.org.  They were not checked against this pattern.
- PCRE2 10.42 and its just-in-time compiler.  Through PHP 8.3.6, which
  uses the just-in-time compiler of PCRE2 unless the setting `pcre.jit`
  is 0, PCRE2 10.42 finds no match for `(?:[^a]|(?:))a*[ab]*b?b` in the
  text `b a  a`; without that compiler it finds the match from 0 to 1,
  as Perl does.  In the same comparison this happens on 7 of the
  320,000 texts, and the first match is another one on 3 more.  PCRE2
  10.47 gives the results of Perl on all the texts, with and without
  its just-in-time compiler, so this is fixed, and there is nothing to
  report.
- PCRE2 and a group that is repeated zero times.  A part with the
  quantifier `{0}` takes no part in a match, so `(?:b|^){0}a` should
  match what `a` matches.  In the text of a space and the letter `a`,
  PCRE2 10.42 finds no match for it, where it finds the match from 1 to
  2 for `(?:^|b){0}a` and for `(?:b|^)?a`.  The function `pcre2_compile`
  gives the compiled pattern the option `PCRE2_ANCHORED`, which
  `pcre2_pattern_info` reports, so that a match is found at the start
  of the text only.  This happens when the second alternative of the
  group starts with `^`, `\A` or `\G`: for `(?:b|^|c){0}a`, and not for
  `(?:b|c|^){0}a`.  PCRE2 10.47 finds no match either, with and without
  its just-in-time compiler (through version 0.7.1 of the Python
  package `pcre2`).  Perl 5.38.2, Python 3.13.18 and JavaScript in Node
  22.23.5 find the match from 1 to 2, and so does the library in its
  three orders (the tests `regular-expression-ordered-captures`).  This
  is not about UTS #18, which says nothing of the repetitions with
  numbers; it was found in the comparison of the stretches of the
  groups with four engines, where the only texts on which PCRE2 without
  its just-in-time compiler does not have the match of the `:ending`
  order, among 160,000, are two texts of `(?:b|^|a|\B){0}[ab]` (see
  "Comparison with independent implementations").  The searches made on
  2026-12-24 in the issues of the repository of PCRE2 found no report
  of it.
- Perl 5.38.2 and a repetition of a class that no code point is in.
  `\p{ccc=133}` is a class of Perl, and no character has the combining
  class 133.  With a `+` after the class, Perl 5.38.2 stops with an
  internal error, `panic: regrepeat() called with unrecognized node
  type`, where it should find no match.  This is Perl issue 22094, which
  was closed on 2024-03-21, and there is nothing to report.  The program
  `validation/perl-properties.pl` so matches a class against one
  character at a time, without a repetition.
- Perl 5.38.2 and an underscore next to a hyphen in the name of a
  character.  Rule UAX44-LM2 of UAX #44 has a name matched without
  regard to case, white space, underscores and medial hyphens.  The
  hyphen of U+0F60 TIBETAN LETTER -A is not a medial one, and the name
  differs by it from that of U+0F68 TIBETAN LETTER A.  Perl takes
  `\p{na=TIBETAN LETTER -A}` for U+0F60, and `\p{na=TIBETAN_LETTER_-A}`
  for U+0F68; it accepts `\p{na=TIBETAN MARK TSA -PHRU}`, the name of
  U+0F39, and not `\p{na=TIBETAN_MARK_TSA_-PHRU}`.  The function
  `charnames::vianame` with the option `:loose` does the same.  The
  module `_charnames.pm` of Perl 5.38.2 takes the underscores out
  first, then the hyphens that are between two characters other than
  spaces, then the spaces, so that a hyphen after an underscore counts
  as a medial one.  This library keeps a hyphen that is next to a space
  or to an underscore (`name-loose-key`).  In the comparison of
  136,020 strings (see "Comparison with independent implementations"),
  the 33 on which Perl and the library differ are all of this kind: 28
  that Perl does not accept and 5 that it takes for another character.
  Two searches of the issues of Perl on 2026-12-24 found no report of
  it.  Later versions of Perl were not tried.
- Python and the empty text.  In Python 3.13.18, the assertion `\B` of
  the module `re`, for a position that is not a word boundary, does not
  hold in the empty text, where `\b` does not hold either.  This is
  CPython issue 124130; the documentation of Python 3.14 says that `\B`
  holds there from that version, and there is nothing to report.  In the
  library the negation of a boundary holds in the empty text (the tests
  `regular-expression-match-orders`).
- ICU and the white space of its regular expressions.  The ICU User
  Guide, on the page Regular Expressions, defines the class for a white
  space character as the tab, the line feed, the form feed, the
  carriage return and the separators (`[\t\n\f\r\p{Z}]`), which is 23
  code points.  In ICU 76.1, 78.3 and 79.1 the class matches 25: those
  and U+000B LINE TABULATION and U+0085 NEXT LINE, which are the code
  points of `White_Space`, the compatibility property `space` of
  UTS #18, Annex C.  The set that the class matches is the set of the
  library for each version (the set named "regular expression white
  space" of the comparison above), and the two code points are control
  characters that have the property
  (`white-space-p-in-terms-of-general-category` in
  `property-relations`).  The page was read on 2026-12-10.
- ICU and the aliases of the names of characters.  The same page says
  that the regular expressions of ICU conform to Level 1 of version 19
  of UTS #18 and also have the Name Properties of Level 2.  Revision 19
  of UTS #18 says, of that requirement, that the names come from the
  `Name` and the `Name_Alias` properties, and that both are used in the
  notation `\N{...}`.  In ICU 76.1, 78.3 and 79.1, a regular expression
  (`uregex_open`) and a set (`uset_openPattern`) with
  `\N{CHARACTER TABULATION}` are errors, and so are those with
  `\N{LINE FEED}`, `\N{NEXT LINE}` and `\N{BYTE ORDER MARK}`; the table
  of UTS #18, Annex C, writes the property `blank` with the first of
  them.  U+0009 has no name, and `CHARACTER TABULATION` is an alias of
  it (`tests/name-aliases`).  The script
  `validation/icu-regular-expressions.py` writes that code point by its
  number for this reason.
- ICU 76.1 and a hyphen after a no-break space with a combining mark.
  On U+00A0 NO-BREAK SPACE, U+0301 COMBINING ACUTE ACCENT, U+002D
  HYPHEN-MINUS and `A`, the line break iterator of ICU 76.1 allows a
  break between the hyphen and the letter, and that of ICU 77.1 does
  not.  Rule LB9 of UAX #14 makes the space and the accent one unit of
  the class `GL` of the space, and rule LB20a, which is new in 16.0.0,
  keeps a hyphen after `GL` with the letter that follows it.  Without
  the accent, ICU 76.1 does not break there either.  The library does
  not break there (`line-breaking-examples`).  The comparison of the
  break opportunities finds this on two strings: that text, and one of
  the 200,000 strings, with U+034F COMBINING GRAPHEME JOINER, whose
  class is also `GL`, in place of the space (see "Comparison with
  independent implementations", above).
- ICU and the mandatory break at the end of a text.  Rule LB3 of UAX #14
  makes the break at the end of a text mandatory.  The line break
  iterator of ICU 76.1, 77.1 and 78.3 gives that break the rule status
  of a break that is not mandatory (`UBRK_LINE_SOFT`), unless the text
  ends with a hard line break, after which rules LB4 and LB5 make a
  mandatory break anyway; the iterator of ICU 79.1 gives it the status
  of a mandatory break (`UBRK_LINE_HARD`) on every string of the
  comparison of the break opportunities.  The library has it mandatory
  (`mandatory-line-breaks`, `line-breaking-examples`).

## Documentation topics

The documentation is in XDOC, under the topic `unicode::unicode`.  Most of
its topics are written next to the definitions that they document.  The
macros that define types also generate topics, and for a type with many
values those are many topics that say nothing: `fty::deftagsum` generates
three for each value, which have only the name of the value in them.

Each topic says where its definitions come from: a document of Unicode, a
Request for Comments, the Recommendation of XML or the chapter of POSIX
on locales, cited as the references of the topic
`unicode::unicode` say, such as `[UAX #11]`; one of the Rust crates
`unicode-width` and `unicode-security`, cited as `[unicode-width]` and
`[unicode-security]`, for the widths of characters and the potential
mixed-script confusables, which Unicode does not define; the
documentation of the ICU library, cited as `[ICU]`, for six properties
that Unicode does not define; an implementation that the topic
`unicode-coverage` names, for the escaped code points, which Unicode
does not define either; or the library
itself, for a notion of its own, and then the topic says so.  A function,
a type, or a section of theorems or examples that cites nothing has the
source of the topic that it is under.

The rule of this library: when one form generates more than 50
documentation topics, and they say nothing that one written topic could
not say, the form goes inside `xdoc::without-xdoc` (book `xdoc/alter`),
and one topic is written for it.  Thirteen types are over the line:

| Type | Values | Generated topics, turned off |
|---|---|---|
| `script` | 179 | 543 |
| `joining-group` | 116 | 354 |
| `line-break` | 49 | 153 |
| `line-break-rule` | 40 | 126 |
| `indic-syllabic-category` | 37 | 117 |
| `general-category` | 30 | 96 |
| `age` | 30 | 96 |
| `bidi-class` | 23 | 75 |
| `word-boundary-rule` | 23 | 75 |
| `word-break` | 19 | 63 |
| `decomposition-type` | 18 | 60 |
| `indic-positional-category` | 16 | 54 |
| `sentence-break` | 15 | 51 |

The written topic of each of these types lists the values, says how the
constructors are named, and names the recognizer, the fixer, the
equivalence, the `-kind` function and the `-case` macro of the type.
Those are the ones that `fty::deftagsum` always introduces, and they are
used in the same way; they only have no topics of their own.  The
exception is the recognizer, which has a topic of one line, so that a
signature such as `(code-point-script cp ver)` returning a `script-p`
links to the type.
For `script`, the list of the values in the topic is generated from
`*script-table*`, and has the constructor of each value; and likewise
for `joining-group` and `line-break`, from `*joining-group-table*` and
`*line-break-table*`.

The rule is about topics without content.  It does not turn off topics
that show a definition: the functions that `defruns` introduces for each
table of runs (22 topics for each of twenty properties) keep theirs, because
the macro writes their definitions, and their topics are where those and
their theorems can be read.  The smaller types of the same kind
(`identifier-type`, with 12 values and 42 topics; `grapheme-cluster-break`
and `grapheme-boundary-rule`, with 14 values and 48 topics each;
and the ones with fewer values) are under the line and keep the generated
topics.

With this, the library has about 5,200 topics.  The books of the
bidirectional algorithm have some 451 of them: their functions, and
twenty-seven small types whose generated topics, about fifteen at most for
one type, are under the line.  The book of the Bidi Rule has 29, the
books of the display of names 39, the books of the grapheme clusters,
of their regular expressions, of the state machine of their rules, of
the Hangul syllables and of the five properties that they use 461 (94 of
them for the regular expressions, whose two types have constructors with
fields, and 61 for the state machine and for the proof about the regular
expressions), the books of the emoji
sequences, of their qualification and of the variation sequences 47,
the books of UTF-8,
UTF-16, UTF-32, the encoding schemes and the conversions between the
encoding forms 108, the books of `Alphabetic`,
`Lowercase`, `Uppercase`, `Cased`, `Case_Ignorable` and `Word_Break` 72,
and the books of the case mappings, of the case conversions, of case
folding with and without NFKC, of case detection, of caseless matching
and of the case foldings across versions 87, with 37 more in `maps` for
the types of their tables, the books of the case conversions tailored
for a language, of their casing contexts, of the properties of the
conversions, of the foldings for Turkic languages, of the comparison by
the simple case mappings and of the case detection of strings 61, with
65 more in `special-casing-tables` for the types of the lines with a
language, the books of `Soft_Dotted`, `Ideographic` and
`Unified_Ideograph` 13, the eight books of the other binary properties
of `PropList.txt`, of `Math` and of `Grapheme_Base` 68, and the books of
`East_Asian_Width`, of the class `AI` of `Line_Break` and of the widths of
characters 66, of which 49 are for the type of the values of
`East_Asian_Width` and its runs, the book of the widths of strings 33,
the book of the groups `Alef` and `Lam` of `Joining_Group` 5, the books
of `Joining_Group`, `Line_Break` and `Vertical_Orientation` 125, of
which 102 are for the types of their values and their runs, the book of
`Grapheme_Link` 5, the three books of the six properties of ICU 31, the
books of `Joining_Type` and of the
joining controls in identifiers 127, of which 49 are for the type of the
values of `Joining_Type` and its runs and 72 for the conditions on the
joining controls and the rules CONTEXTJ, the books of the word
boundaries 24, the books of the sentence boundaries 101, of which 39
are for the type of the rules and 27 for the type of the values of
`Sentence_Break` and its runs, the book of the classes `NU` and `QU` of
`Line_Break` 7, the book of the restriction levels 54, of which 24 are
for the type of the levels, the books of `Numeric_Type` and
`Numeric_Value` 53, of which 43 are for the type of the values of
`Numeric_Type` and its runs, the books of `Decomposition_Type` 37, of
which 28 are for the runs and for the functions of the type that are not
turned off, the books of the named sequences, of the case pairs, of
the expansion factors and of the constraints on the decomposition
mappings 23, the two books of the confusing chunks 40, and the seven
books of the identifier syntax of UAX #31, of its profiles and of the
comparison of identifiers 136, of which 66 are for five small types,
the three books of the regular expressions of UTS #18 93, of which 57
are for two small types, the seven books of the character classes and
of the regular expressions over code points 279, of which 72 are for
two types whose constructors
have fields, the four books of the composition
exclusions, of the binary order and of the two diagnostics of UTS #55
22, the book of the display order of source code of UTS #55 76, of
which 48 are for five small types, and the two books of the theorems
about its isolate insertion and of their conditions 18.

## Performance

Lookups in the maps (combining classes, decompositions, compositions) take
time logarithmic in the size of the map, and so do membership tests in the
sets of code points (the code points that compose with others).
The functions of the properties with long tables look up search trees of
the tables in execution, in time logarithmic in the length of the table
(`range-trees`).  These are the binary properties `XID_Start`,
`XID_Continue`, `ID_Start`, `ID_Continue`, `Alphabetic`, `Lowercase`,
`Uppercase`, `Cased`, `Case_Ignorable`, `Changes_When_Lowercased`,
`Changes_When_Uppercased`, `Changes_When_Titlecased`,
`Changes_When_Casemapped`, `Changes_When_Casefolded`, the
`NF*_Quick_Check` properties,
`Full_Composition_Exclusion`, `Emoji`, `Emoji_Presentation`,
`Extended_Pictographic`, `Identifier_Status`, `Grapheme_Extend`,
`Grapheme_Base`, `Math`, `Diacritic`, `Terminal_Punctuation` and
`Sentence_Terminal`, whose
lists have from 49 to about 1,600 ranges; the values `Consonant` and
`Extend` of `Indic_Conjunct_Break`; and the properties with many values:
`General_Category` (about 4,200 runs), `Script` (1,700),
`Script_Extensions` (1,900), `Grapheme_Cluster_Break` (1,700),
`Word_Break` (1,900), `Indic_Syllabic_Category` (1,200),
`Hangul_Syllable_Type` (800), `Bidi_Class` (1,300), `Block` (400),
`Identifier_Type` (2,400 in 16.0.0, and 5,200 in the later versions) and
the Status of the IDNA Mapping Table (2,900).
For example, going through every code point in 18.0.0 takes about a
tenth of a second for `General_Category`, and about 28 seconds with the
lookup in the list of runs that defines it; 0.06 seconds for
`XID_Continue`, and 6 with the list; 0.09 seconds for `NFKC_Quick_Check`,
and 2.3 with the lists.
Membership in the lists of the other binary properties takes time linear
in the number of ranges; they have at most 52 ranges, apart from two
of the properties from which others are derived: `Other_Alphabetic`,
which has up to 260, and `Other_Math`, which has up to 136.  The functions
that give the ranges of a value of a property with many values, such as
`general-category-ranges`, go through the whole list of runs.
The value of a decimal digit is a lookup in a tree map, and so is the
prototype of a code point.  The name of a code point is a test for the
Hangul syllables, a search in the list of the patterns, which has about
twenty, and a lookup in a tree map; the code point with a name is a
lookup in a tree map whose keys are strings, and then the name of the
code point found, to compare.  The aliases of a code point are a lookup
in a tree map.  The basic type and the label of a code point need its
`General_Category`.  The skeleton of a list normalizes it twice.
The simple and the full case mappings of a code point are lookups in
tree maps, and so are its case foldings and its `NFKC_Casefold` and
`NFKC_Simple_Casefold`; toNFKC_Casefold of a list maps each code point
and normalizes the result.  The conversions of a list of code points to
uppercase and to lowercase go through the list once, and for a capital
sigma the conversion to lowercase looks back and forward past the
case-ignorable characters; they are not tail recursive.
The sort key of a string with the Unicode Collation Algorithm puts the
string in NFD; then, where each match starts, it looks up the tree map of
the DUCET once for each length of a mapping, up to three code points, and
once more for each non-starter that follows, up to the next starter.  The
conformance test computes the sort keys of its 1,296,209 lines three
times, for the comparison and its two variants, in about eight seconds
with the reading of its files from the archive.
The collation elements of 32,000 code points of ordinary text take 0.02
seconds: what is executed counts the code points after a code point only
up to the longest mapping (`collation-length-up-to`), where the definition
takes the length of the rest of the text, which took 1.3 seconds.
In a run of *m* non-starters, each of them starts a match that looks at
all the non-starters after it, and checks each against those between, so
the run takes time cubic in *m*: a letter with 1,000 combining acute
accents takes 0.8 seconds, and with 2,000 of them 6 seconds.
The operations on lists of ranges take time proportional to the product of
the lengths of the two lists; `general-category-changes`, which uses them
on the ranges of each of the thirty values, takes well under a second.
The normalization functions are meant for identifiers and the like: they are
not tail recursive, and reordering a run of *n* combining marks takes time
quadratic in *n*: 12,000 marks that alternate between two combining
classes take 2 seconds.
`to-uppercase-greek` takes time quadratic in the length of a run of
combining marks after a Greek letter: 0.6 seconds for 12,000 marks.
`punycode-decode` puts each code point that it decodes at its position in
the output by going through the output [RFC 3492, Section 6.2], so it
takes time quadratic in the length of a label: 1.3 seconds for 12,000
code points.
`identifier-chunks` is executed in another form, which is proved to give
the same result, and which keeps the code points beyond the marks from
each position to the next (`identifier-chunks-exec`): the chunks of
24,000 code points take 0.02 seconds; with the definition, those of a
letter with 3,000 combining marks took 0.8 seconds.
The matchers of regular expressions take a code point by its position in
the text (`character-class-at-p`), and a search tries each position as a
start, so `regular-expression-search` takes time quadratic in the length
of the text: 0.8 seconds for 8,000 code points, for a literal of six code
points that is not in the text.
The quick check of a list goes through the list once, and it is tail
recursive: for each code point it looks up the combining class in a map
and one or two search trees of ranges.
The restriction level of a list tests the levels in order, and each test
goes through the list; the test of a code point against an identifier
profile goes through the list of the ranges of the profile, of which the
General Security Profile has 391 in 16.0.0 and about 1,600 in the later
versions.  For a list of twenty code points that is Moderately
Restrictive in 18.0.0, with that profile, `detect-restriction-level`
takes about 90 microseconds, and `detect-restriction-level-by-process`,
which goes through the list fewer times, about 20.
The functions of the bidirectional algorithm, and those of the display
and of the conversion of source code (UTS #55), are written to be read
next to the specifications, not for speed: they find a character by its
position by going through the list, or look at the rest of a list at each
of its elements, which takes time quadratic in the number *n* of
characters of a paragraph or of a line, and they are not tail recursive.
The 770,241 tests of `BidiTest.txt`, on sequences of a few characters, run
in about a second and a half.
Some of these functions are executed in another form, which is proved to
give the same result (with `mbe`, so the definitions and their theorems
are as they were), and which takes time linear in *n*, but for the bracket
pairs (the third case below).
In the algorithm:
rule X10 on a paragraph whose characters all have the same explicit level
after rule X9 is one call of `bidi-resolve-sequence`
(`bidi-resolve-sequences`, by the theorem
`bidi-resolve-sequences-from-when-one-level`), and the bracket pairs of
such a paragraph, and the check that the search for them gives up, are
those of one sequence (`bidi-directed-pairs`, `bidi-bracket-overflow-p`);
rules N1 and N2 look for the character after a sequence of neutral
characters once, not at each character of the sequence
(`bidi-n1-n2-exec`);
when no level is odd, `bidi-arrange-with-levels` leaves the characters in
their order;
`bidi-arrange` finds the end of each paragraph without turning the rest
of the text into characters (`code-points-paragraph-length`);
and `bidi-white-end-at-level-p` goes through its list once
(`bidi-white-end-at-level-exec`).
For source code:
`source-atom-display` returns an atom as it is if the atom satisfies
`right-to-left-free-p` and its direction is not from right to left;
`atom-ends-right-to-left-p`, `atom-needs-mark-after-p` and
`bidi-reset-by-rule-l1-p` go through their lists once
(`atom-ends-right-to-left-exec`, `atom-needs-mark-after-exec`,
`bidi-reset-by-rule-l1-exec`);
and `isolate-insertion-conditions-p` and
`isolate-insertion-reset-condition-p` look at the text after each atom
without putting the code points of the rest of the line in one list
(`source-atoms-white-to-separator-p`).
With these, `bidi-display` takes 0.4 seconds for 400,000 Latin letters,
0.01 seconds for 16,000 spaces, and 0.02 seconds for 32,000 code points in
8,000 lines; without them, 16,000 Latin letters took 3.5 seconds and those
lines 13 seconds.
The three conversions of source code to plain text
(`plain-text-conversion-of-lines`,
`corrected-plain-text-conversion-of-lines`,
`marks-only-plain-text-conversion-of-lines`) take 0.01 seconds or less for
a line with an indentation of 8,000 spaces, and for a line of 4,000
identifiers of one letter, each followed by a space; without them, the
corrected conversion took 2.6 seconds for the first line and 1.5 seconds
for the other.
Three cases still take time quadratic in *n*, in what is executed as in
the definitions:

- A paragraph whose characters have more than one explicit level, because
  of embeddings, overrides or isolates.  Rule X10, and the search for the
  bracket pairs, then find each isolating run sequence by positions in the
  list: 8,000 code points with 2,000 isolates take one second.  A line of
  source code after the equivalent isolate insertion is such a paragraph:
  `basic-ordering-with-isolates-order` takes one second for a line with an
  indentation of 8,000 spaces, and about 12 seconds for the line of 4,000
  identifiers.  For a line that satisfies the conditions of the theorems
  `basic-ordering-with-isolates-order-when-conditions` and
  `basic-ordering-with-isolates-order-when-unformatted`, that order is
  `basic-ordering-order`, which runs the algorithm on each atom alone.  A
  line in which a conversion has put an isolate initiator before a comment
  is such a paragraph too: the corrected conversion takes 2 seconds for a
  comment of 8,000 Hebrew letters, in its check of the bracket pairs
  (`plain-text-bracket-error-p`).
- A paragraph with an odd level, in which rule L2 takes each character by
  its position: 0.2 seconds for 16,000 Hebrew letters.
- Bracket pairs.  Rule N0, and the functions that give the bracket pairs
  of a paragraph or of a line, go through the list for each pair: one
  second for 16,000 code points with 4,000 pairs, and 0.6 seconds for the
  corrected conversion of a line of 2,000 calls `f ( )`.

The rule for a position between two grapheme clusters looks back over
the code points before it only as far as rules GB9c, GB11, GB12 and GB13
need, which is to the first code point that does not fit their patterns,
so the clusters of a list of *n* code points take time linear in *n* for
ordinary text; but `grapheme-clusters` is not tail recursive.  In a run
of *m* regional indicators, rules GB12 and GB13 look back to the start
of the run at each position, which takes time quadratic in *m*: the
clusters of 20,000 regional indicators take 19 seconds.
`grapheme-clusters-from-state`, which is proved to give the same
clusters, keeps a state and does not look back: it takes 0.02 seconds
for those regional indicators, and 0.06 seconds for 90,000 code points
of ordinary text, for which `grapheme-clusters` takes 0.04 seconds.  It
is not tail recursive either.
`words` is not tail recursive, and has no form with a state.  At each
position it looks back over the code points that rule WB4 ignores, and,
in a run of regional indicators, to the start of the run, as rules WB15
and WB16 require: the words of 20,000 regional indicators take 40
seconds, and those of 92,000 code points of ordinary text 0.07 seconds.
`to-titlecase` of the same text takes 0.10 seconds.
The rules SB8 to SB11 of the sentence boundaries have `Close*` and `Sp*`
on their left side, and rule SB8 looks ahead for a lowercase letter:
`sentence-boundary-rule-at` goes back over the spaces and the closing
punctuation before a position, and forward from it, so `sentences-from`
and `sentence-boundary-rules-from` take time quadratic in the length of a
run of such characters.
`sentences` and `sentence-boundary-rules` are executed in another form,
which is proved to give the same result, and which keeps what those rules
look for from each position to the next (`sentences-exec`,
`sentence-boundary-rules-exec`): the sentences of 26,000 spaces take 0.02
seconds, and 51 seconds with the definition; those of 26,000 code points
of ordinary text take 0.02 seconds.  They are not tail recursive.
`line-break-decision-at` turns all the text before a position and all the
text after it into the units of rules LB9 and LB10, where none of the
rules LB4 to LB9 decides, so `line-break-decisions-from` takes time
quadratic in the length of the text.
`line-break-decisions`, and so `line-break-opportunities` and
`mandatory-line-breaks`, are executed in another form, which is proved to
give the same result, and which makes the units of each position from
those of the positions next to it (`line-break-decisions-exec`): 26,000
code points of ordinary text take 0.09 seconds, and 169 seconds with the
definition.  They are not tail recursive.
In a run of regional indicators, rule LB30a counts them back from each
position, and that still takes time quadratic in the length of the run:
26,000 regional indicators take 38 seconds.
Whether a list of code points is an RGI emoji, or an assigned variation
sequence, is a search in lists of up to 1,614 sequences (the RGI emoji
ZWJ sequences), in time linear in their length.  The predicates of the
kinds of emoji sequences look at each code point a few times at most.
The encoders, decoders, serializers and deserializers of UTF-16 and
UTF-32, the decoder of UTF-8, and the checks of well-formedness, go
through their input once and are tail recursive in execution: decoding
three million UTF-16 code units takes about a fifth of a second, and
decoding three million UTF-8 bytes about a quarter of a second.
The check `chunk-scripts-blocked-p` goes through all the code points
once for each script of the chunk that it blocks with a code point of
the skeleton, which takes about a third of a second each time.
Whether a code point has a compatibility property of UTS #18 is a few
lookups of the properties of its definition.  The ranges of a
compatibility property are computed at each call, with the operations
on lists of ranges, which takes from 20 to 90 milliseconds.  The code
points that match a code point without regard to case are a lookup of
its simple case folding and a lookup in a tree map.  The closure of a
set under case tests each of the about 3,000 code points that match
another one against the ranges of the set: for `print` of 18.0.0, which
has 737 ranges, `simple-case-closed-p` takes about a tenth of a second.
The checks for unlikely sequences of combining marks look at each code
point a few times at most, but for `repeated-nonspacing-mark-p`, which
compares each nonspacing mark with the earlier ones of its sequence up to
the first one that it finds again: these are all different, so they are
at most the 2,072 nonspacing marks of 17.0.0.  A text of 26,949 code
points that has the 2,072 marks, each once, after each of 13 letters
takes 0.09 seconds.

In short, these are the known cases in which a function takes time
quadratic in the length of its input, or more; each is described above:

- the bidirectional algorithm on a paragraph with more than one explicit
  level, with an odd level, or with many bracket pairs, and the functions
  for source code that run it on such a paragraph;
- `grapheme-clusters`, `words` and the line breaking functions, in a run
  of regional indicators (`grapheme-clusters-from-state` takes linear
  time);
- the normalization functions and `to-uppercase-greek`, in a run of
  combining marks;
- the collation elements of a text, and so its sort key, in a run of
  non-starters (cubic);
- `punycode-decode`, in the length of a label;
- the search for a match of a regular expression, in the length of the
  text.

This list comes from timing: each of the 211 functions that take a list
of code points, or a list and a version, on seventeen kinds of text at two
lengths, and the other main functions on a few kinds at three lengths.

The tables of the later versions that are written as changes (see "The
data") are computed when their books are included: computing the 135
constants of 17.0.0 and 18.0.0 that are written that way takes 0.09
seconds and allocates 61 MB.  Including `top` takes about 10 seconds, of
which about 4 go to the data books, and the certificates of the 504 books
of the library, the tests included, take about 82 MB.

Certifying all the 504 books from scratch, the tests and the generated
tables included, takes about seventeen minutes with two jobs
(`cert.pl -j 2`, SBCL).  The slowest books, apart from the tests, take
about fifteen to thirty seconds each: `nfkc-case-folding` (which checks
the derivations of the two mappings on every code point),
`script-tables` (the type of the scripts is a tagged sum with 179 cases),
`code-point-labels`, `names`, `quick-check-theorems`,
`bidi-rule-display-levels`, `bidi-insertion-display`,
`string-display-width` and `grapheme-clusters-normalization`.
`normalization-form-inert`, `normalization-stable` and
`bidi-insertion-paragraph` take about forty seconds each.  The first
checks on every code point how the four inert properties relate, and for
a Hangul syllable or a precomposed character that takes the NFC and NFKC
forms of some 130 strings.  The second finds, for every code point that
is not inert under a form, a short text in which the form changes the
code point or reaches across it.  The third goes through rules X1 to X8
with a mark inserted after any position, from any state of the explicit
embeddings.  `property-classes` takes about thirty-five seconds: it
defines the functions and the theorems of the names of twenty
properties, and it goes through every line of `PropertyValueAliases.txt`
in each version.

## License

The books and tools are under the 3-clause BSD license of ACL2.  The tables
in `data/` are derived from the Unicode Character Database, from data files
of UTS #46 and UTS #10, and from data
files of UTS #39 and UTS #51, which are Copyright © Unicode, Inc. and are
distributed under the Unicode License V3 (`Unicode-3.0`), a permissive
license that requires its notice to accompany copies of the data; the
notice is in the file `LICENSE-UNICODE`.  The archives of `data/tests/`
hold copies of three files of the Unicode Character Database and of two
data files of UTS #10, under the same license.
