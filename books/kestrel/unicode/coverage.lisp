; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book has documentation only.
; It is the one place in this library that names programming languages.

(defxdoc+ unicode-coverage
  :parents (unicode)
  :short "What this library models of the Unicode specifications,
          what it does not model,
          and for which programming languages that is enough."
  :long
  (xdoc::topstring
   (xdoc::p
    "This library models Unicode, not any programming language:
     its definitions and theorems do not refer to one.
     This topic is the exception.
     Its third part lists some programming languages
     and says, for each,
     whether the library has everything of Unicode
     that the language relies on:
     in its lexical rules,
     in its operations on characters and strings,
     and in its library for Unicode.")
   (xdoc::p
    "A language or a library that follows the specifications
     can be verified against the definitions of this library
     that formalize them.
     One that does something else than a specification asks for,
     or something that the specifications do not address,
     needs definitions of what it does.
     The library keeps the few that it has of those apart
     (see @(see nonconforming-behavior)
     and @(see unspecified-behavior)),
     and this topic says, for each language,
     where the language does such things.")
   (xdoc::p
    "The specifications are cited as in the rest of the library:
     [Unicode] is the core specification of the Unicode Standard,
     [UAX #n] is Unicode Standard Annex number n,
     and [UTS #n] is Unicode Technical Standard number n.")

   (xdoc::h3 "What is modeled")
   (xdoc::p
    "From [Unicode], Chapters 2, 3 and 5:")
   (xdoc::ul
    (xdoc::li
     "Code points, surrogates and scalar values
      [Unicode, D9, D10, D71, D73, D76]:
      see @(see code-points).")
    (xdoc::li
     "Noncharacters [Unicode, D14]: see @(see noncharacters).")
    (xdoc::li
     "The seven basic types of code points
      [Unicode, Section 2.4, Table 2-3, and D10a]:
      see @(see code-point-types).")
    (xdoc::li
     "The boundaries of code points in a UTF-8 byte sequence
      [Unicode, Section 2.5]:
      the offsets at which the encoding of a scalar value starts,
      with the proof that in a well-formed sequence
      they are the offsets of the bytes
      that are not from @('80') to @('BF'):
      see @(see utf-8-code-point-boundaries).
      The offsets of the positions of a text
      in the code units of each of the three encoding forms,
      which in UTF-8 are those boundaries:
      see @(see code-unit-offsets).")
    (xdoc::li
     "Canonical and compatibility decomposition [Unicode, D65, D68],
      the arithmetic for Hangul syllables [Unicode, Section 3.12],
      canonical ordering [Unicode, D108, D109]
      and canonical composition [Unicode, D113 to D117]:
      see @(see normalization).")
    (xdoc::li
     "Canonical equivalence and compatibility equivalence
      [Unicode, D70, D67]:
      see @(tsee canonical-equivalent-p)
      and @(tsee compatibility-equivalent-p).")
    (xdoc::li
     "Variation sequences [Unicode, D57a to D57f]:
      the variation bases, the variation sequences,
      and the standardized and emoji variation sequences
      that the Unicode Character Database lists:
      see @(see variation-sequences).
      The ideographic variation sequences [Unicode, D57g]
      are not modeled: they are in the Ideographic Variation Database,
      not in the Unicode Character Database.")
    (xdoc::li
     "The encoding forms UTF-16 and UTF-32
      [Unicode, D77 to D85a, D87 to D91]:
      the code units of each scalar value,
      well-formed code unit sequences, decoding,
      and U+FFFD Substitution of Maximal Subparts
      [Unicode, Section 3.9.6, D93a, D93b]:
      see @(see utf-16) and @(see utf-32).")
    (xdoc::li
     "The conversions between the encoding forms UTF-8, UTF-16 and UTF-32
      [Unicode, D93], of two kinds:
      one replaces each maximal subpart by U+FFFD,
      and the other treats an ill-formed code unit sequence as an error
      [Unicode, C10] and stops at the first error,
      whose offset other functions give;
      with the proofs that each conversion
      gives what decoding and then encoding gives:
      see @(see encoding-form-conversions).")
    (xdoc::li
     "The encoding schemes UTF-16BE, UTF-16LE, UTF-16,
      UTF-32BE, UTF-32LE and UTF-32
      [Unicode, D94, D96 to D101],
      with their byte order marks:
      see @(see encoding-schemes).")
    (xdoc::li
     "The encoding form UTF-8 [Unicode, D86, D92, Table 3-7]:
      well-formed byte sequences,
      and decoding with U+FFFD Substitution of Maximal Subparts
      [Unicode, Section 3.9.6, D93a, D93b, Tables 3-8 to 3-11]:
      see @(see utf-8-substitution).
      The bytes of each scalar value are those of
      the verified encoder of another library,
      whose decoder fails on ill-formed byte sequences;
      the book @('utf-8') connects the code points of this library
      to that library: see @(see utf-8).")
    (xdoc::li
     "Binary order [Unicode, Section 5.17]:
      the proofs that UTF-8 and UTF-32 order strings
      as their code points are ordered,
      and that UTF-16 does so for strings with no code point
      above U+FFFF, with two strings that it orders otherwise:
      see @(see binary-order).")
    (xdoc::li
     "CESU-8, the Compatibility Encoding Scheme for UTF-16: 8-Bit
      [UTR #26], which is not an encoding form of the standard:
      the encoder, the decoder, the proofs that each undoes the other,
      that the bytes are those of UTF-8
      exactly for the texts with no code point above U+FFFF,
      and that the bytes are in the order of the UTF-16 code units:
      see @(see cesu-8).
      The variant of the Java language,
      which writes U+0000 as two bytes, is not modeled.")
    (xdoc::li
     "The cased characters [Unicode, D135]
      and the case-ignorable characters [Unicode, D136],
      with the proofs that the properties @('Cased') and @('Case_Ignorable')
      are what these definitions say,
      and that some characters, such as U+0345,
      are both, as the note on [Unicode, Table 3-17] says:
      see @(see cased) and @(see case-ignorable).")
    (xdoc::li
     "The simple and full case mappings
      [Unicode, Section 3.13.1, and UAX #44, Section 5.3],
      with the proof that they agree:
      see @(see case-mappings).
      The default case conversions toUppercase and toLowercase
      of a string, with the casing context @('Final_Sigma'),
      and toTitlecase of a string, at its word boundaries
      [Unicode, Section 3.13.2, R1 to R3, and Table 3-17]:
      see @(see case-conversions).
      The proofs that the case mappings and foldings
      change only cased characters,
      and that toLowercase and toUppercase do not change their results,
      with a string that toTitlecase changes twice:
      see @(see case-conversion-properties).
      The properties @('Changes_When_Lowercased'),
      @('Changes_When_Uppercased'), @('Changes_When_Titlecased')
      and @('Changes_When_Casemapped'),
      with the proofs that they are what
      [Unicode, Section 3.13.4, D139 to D141 and D143] defines:
      see @(see case-detection).
      The predicates isLowercase, isUppercase, isTitlecase,
      isCasefolded and isCased of a string
      [Unicode, Section 3.13.4, D139 to D143],
      with the examples of [Unicode, Table 3-18]
      and the proofs of how those properties decide them:
      see @(see string-case-detection).")
    (xdoc::li
     "The case conversions of a string
      tailored for Lithuanian, Turkish and Azerbaijani,
      which are the lines of @('SpecialCasing.txt') with a language,
      and the four casing contexts of those lines,
      @('After_Soft_Dotted'), @('More_Above'),
      @('Before_Dot') and @('After_I')
      [Unicode, Section 3.13, and Table 3-17],
      with the proofs that each conversion is the default one
      on a string without the code points
      that have a line for the language,
      and that the conversions for Azerbaijani are those for Turkish:
      see @(see tailored-case-conversions) and @(see casing-contexts).")
    (xdoc::li
     "The case conversions of [ICU4X]
      that are not in the Unicode Standard:
      the uppercase for Greek, the titlecase of the Dutch IJ,
      the uppercase and the titlecase for Armenian
      of U+0587 ARMENIAN SMALL LIGATURE ECH YIWN,
      the titlecase of one segment of text with its two options,
      which in Turkish and Azerbaijani keeps the dot above a capital I
      at the start of the segment where the Unicode Standard removes it,
      and the case closure of a code point and of a string,
      with the proofs that the uppercase for Greek
      of a string without Greek letters is its default uppercase,
      and that the case closure of a code point
      has the other code points with the same simple case folding:
      see @(see icu-case-conversions).")
    (xdoc::li
     "The aliases of the properties and of their values,
      which are the lines of @('PropertyAliases.txt')
      and @('PropertyValueAliases.txt') [UAX #44, Section 5.8],
      and the loose matching of symbolic values
      [UAX #44, Section 5.9.3, rule UAX44-LM3],
      with the proofs that every alias of a property,
      and every alias of a value of a property,
      finds its own line under the loose matching,
      and that five aliases of values start with @('is'):
      see @(see property-aliases).")
    (xdoc::li
     "The simple and full case foldings,
      @('Simple_Case_Folding') and @('Case_Folding'),
      and the case foldings of a string, among them toCasefold
      [Unicode, Section 3.13.3, R4],
      with the proofs that the two foldings agree,
      that folding a folded string does not change it,
      and that the case mappings of a character fold as the character does,
      except for U+0131:
      see @(see case-folding).
      The case foldings for Turkic languages,
      which are the lines of @('CaseFolding.txt') with the status @('T'),
      with the proofs that they are the default ones
      but for U+0049 and U+0130,
      and that folding a folded string does not change it:
      see @(see turkic-case-folding).
      The comparison of strings by the simple uppercase mapping
      followed by the simple lowercase mapping,
      which is not in the Unicode Standard,
      with the proof that it makes the same strings equal
      as the simple case folding
      when the strings have none of five code points,
      or of six in Unicode 18.0.0:
      see @(see case-folding-by-case-mappings).
      The property @('Changes_When_Casefolded'),
      with the proof that it is what
      [Unicode, Section 3.13.4, D142] defines:
      see @(see case-detection).
      The caseless match, the canonical caseless match,
      the compatibility caseless match and the identifier caseless match
      [Unicode, Section 3.13.5, D144 to D147],
      with the proof that the last two agree
      on code points alone that are not default ignorable,
      and two identifiers that differ only by
      U+034F COMBINING GRAPHEME JOINER
      and are not an identifier caseless match,
      although [UAX #31, Section 2.3] says that
      the identifier caseless match ignores
      the default ignorable code points:
      see @(see caseless-matching).")
    (xdoc::li
     "The mappings @('NFKC_Casefold') and @('NFKC_Simple_Casefold'),
      with the proof that each is the stable result
      of its derivation in @('DerivedNormalizationProps.txt')
      once the result is put in NFC,
      which that file does not mention;
      the property @('Changes_When_NFKC_Casefolded'),
      with the proof that it is what that file defines;
      and toNFKC_Casefold of a string
      [Unicode, Section 3.13.3, R5]:
      see @(see nfkc-case-folding)."))
   (xdoc::p
    "From [UAX #15], Unicode Normalization Forms:")
   (xdoc::ul
    (xdoc::li
     "The four normalization forms, NFD, NFC, NFKD and NFKC,
      as functions and as predicates,
      with the theorems that relate them to each other.
      Each passes the conformance test of every supported version.")
    (xdoc::li
     "The proof that every part of a text in one of the four forms
      is in that form, which is to say that the forms
      are closed under substringing [UAX #15, Section 1.4]:
      see @(see normalization-substrings).")
    (xdoc::li
     "The four quick check properties [UAX #15, Section 9],
      the proof that the quick check is exact
      for the two decomposed forms, NFD and NFKD,
      and the proof that the code points that NFC and NFKC change
      are those whose quick check value is `no':
      see @(see quick-check) and @(see quick-check-theorems).")
    (xdoc::li
     "The quick check of a text, which is the algorithm @('quickCheck')
      of [UAX #15, Section 9], for each of the four forms,
      with the proof that its answers `yes' and `no' are right:
      see @(see quick-check-algorithm)
      and @(see quick-check-algorithm-theorems).")
    (xdoc::li
     "A condition for a code point to be stable
      under all four forms [UAX #15, Section 9.1],
      with the theorems that the forms
      normalize separately what is before and what is after such a code point:
      see @(see normalization-inert-code-points).")
    (xdoc::li
     "The code points that are stable under each of the four forms
      [UAX #15, Section 9.1],
      defined as those that the form leaves as they are
      and around which it normalizes the text apart,
      with the proof that they are exactly
      those that are inert under the form in the sense of [ICU]:
      see @(see normalization-stable-code-points).")
    (xdoc::li
     "The Stream-Safe Text Format and the Stream-Safe Text Process
      [UAX #15, Section 13],
      with the proof that the process gives text in that format,
      leaves text in that format unchanged
      and keeps text in each of the four forms in its form,
      and that the four forms do not change
      whether text is in that format:
      see @(see stream-safe)."))
   (xdoc::p
    "From [UAX #9], the Unicode Bidirectional Algorithm:")
   (xdoc::ul
    (xdoc::li
     "The rules that give each character of a text
      its embedding level and its place on the display
      [UAX #9, Section 3]:
      P1 to P3, X1 to X10, W1 to W7, N0 to N2, I1 and I2, L1 and L2.
      See @(see bidirectional-algorithm).
      The two conformance files of the Unicode Character Database
      for this algorithm are checked in full
      when the library is certified.")
    (xdoc::li
     "A paragraph that is displayed on several lines
      [UAX #9, Section 3.4]:
      rules L1 and L2 on a line that is given by the positions
      at which it starts and ends in its paragraph,
      with the proofs that the line that is the whole paragraph
      gives the levels and the order of the paragraph on one line,
      and that the lines change only the levels
      of the separators, the white space
      and the isolate formatting characters.
      See @(see bidi-lines).")
    (xdoc::li
     "The whole text as it is displayed:
      the levels of the characters that rule X9 removes,
      as [UAX #9, Section 5.2] describes them,
      rule L3, which puts combining marks after their base characters,
      and rule L4, as the replacement of a character
      by its @('Bidi_Mirroring_Glyph').
      See @(see bidi-displayed-text),
      which states how the rules are read where they leave room.")
    (xdoc::li
     "Theorems about the algorithm:
      that it only rearranges the text;
      that a text with no character of the classes
      @('R'), @('AL'), @('AN'), @('RLE'), @('RLO') and @('RLI')
      is displayed as it is stored
      unless the paragraph is set from right to left;
      and that, in a paragraph from left to right,
      it does not move a character across a place of the text
      where the character on one side has level 0,
      so that a text cut into segments at such places
      is displayed segment by segment.
      See @(see bidi-rearrangement), @(see bidi-display-theorems),
      @(see bidi-left-to-right) and @(see bidi-confinement).
      For a plain text (see @(tsee bidi-plain-p)),
      conditions on the bidirectional classes of the characters
      and on the bracket pairs of the text
      are proved to make the cuts between the segments such places:
      see @(see bidi-guarded-segments)
      and @(see bidi-guarded-segments-theorem).
      With two more conditions on the bracket pairs,
      each segment is proved to be displayed as it is alone:
      see @(see bidi-self-contained-segments)
      and @(see bidi-self-contained-segments-theorem).")
    (xdoc::li
     "The statement of [UAX #9, Section 3.2]
      that the algorithm preserves canonical equivalence:
      the relation between the bidirectional class of a code point
      and the classes of its canonical decomposition,
      proved for every code point from Unicode 18.0.0 on
      and for all but three before;
      the same relation for @('Bidi_Mirrored'),
      proved for all but six code points;
      and four pairs of canonically equivalent texts
      that are not displayed in canonically equivalent ways,
      two by the levels (one of them only before Unicode 18.0.0),
      one by rule L2 and one by rule L4;
      and the proof that the replacement of a code point
      by its @('Bidi_Mirroring_Glyph') commutes with
      canonical decomposition, but for nine code points:
      see @(see bidi-canonical-equivalence).
      The proof that, under three conditions,
      each of which is needed,
      the algorithm displays canonically equivalent texts
      in canonically equivalent ways:
      see @(see bidi-canonical-equivalence-theorem).")
    (xdoc::li
     "The proof that a nonspacing mark inserted after a character
      of the class @('L'), @('R'), @('AL'), @('ON') or @('NSM')
      that is not a paired bracket
      gets the level of that character,
      and that the other characters keep their levels:
      see @(see bidi-mark-insertion)."))
   (xdoc::p
    "From [UAX #31], Unicode Identifiers and Syntax:")
   (xdoc::ul
    (xdoc::li
     "The @('XID_Start') and @('XID_Continue') properties
      and the default identifiers that they define,
      with the two optional start characters
      [UAX #31, UAX31-D1, UAX31-R1-1, UAX31-R1-2]:
      see @(see xid).
      The proof that the two properties are
      @('ID_Start') and @('ID_Continue')
      less the code points whose form in NFKC
      is not made of code points that have those
      [UAX #31, Section 5.1.3]:
      see @(see xid-derivation).")
    (xdoc::li
     "The closure of those identifiers under the four normalization forms
      [UAX #31, Section 5.1.3]: see @(see identifier-closure).")
    (xdoc::li
     "The @('ID_Start') and @('ID_Continue') properties,
      with @('Other_ID_Start') and @('Other_ID_Continue'),
      the proof that they are what [UAX #31, Table 2] derives them from,
      with the one code point, U+2E2F, that its exception
      for @('Pattern_Syntax') and @('Pattern_White_Space') takes out,
      and the list of the code points
      in which they differ from @('XID_Start') and @('XID_Continue'):
      see @(see id-properties) and @(see id-relations).")
    (xdoc::li
     "The two properties of the profile for mathematical notation
      [UAX #31, Section 7.1],
      @('ID_Compat_Math_Start') and @('ID_Compat_Math_Continue'):
      see @(see id-compat-math).")
    (xdoc::li
     "The @('Pattern_White_Space') and @('Pattern_Syntax') properties:
      see @(see pattern-white-space) and @(see pattern-syntax).")
    (xdoc::li
     "The identifier syntax with its three lexical classes,
      @('Start'), @('Continue') and @('Medial') [UAX #31, UAX31-D1],
      for any classes,
      with the proof that the recognizer accepts
      exactly what the grammar derives;
      the default classes and those of
      @('ID_Start') and @('ID_Continue'),
      with the identifiers that these two properties define;
      profiles as additions to the classes and removals from them
      [UAX #31, UAX31-R1-1 and UAX31-R1-2];
      the optional characters [UAX #31, Tables 3, 3a and 3b];
      the Mathematical Compatibility Notation Profile
      and the Default Ignorable Exclusion Profile
      [UAX #31, Sections 7.1 and 7.3]:
      see @(see identifier-syntax) and @(see identifier-profiles).")
    (xdoc::li
     "Immutable identifiers [UAX #31, UAX31-R2-1],
      with the proof that they are the same in every supported version,
      and the numbers of the table of [UAX #31, Section 3]
      that compares them with the default identifiers
      and with the names of XML:
      see @(see immutable-identifiers).")
    (xdoc::li
     "The three classes of the characters of white space
      [UAX #31, UAX31-R3a-1];
      the check that the characters of identifiers, of white space
      and of syntax are disjoint [UAX #31, UAX31-R3b-1],
      with the profile for the syntax
      that goes with the mathematical profile;
      and operators as identifiers [UAX #31, UAX31-R3c-1]:
      see @(see whitespace-and-syntax).")
    (xdoc::li
     "The comparison of identifiers:
      equivalent identifiers under a normalization form
      and under case folding [UAX #31, UAX31-R4 and UAX31-R5],
      and the identifiers that are allowed
      when the others are filtered out
      [UAX #31, UAX31-R6 and UAX31-R7],
      with what the notes of the last two requirements
      give and do not give:
      see @(see identifier-comparison).")
    (xdoc::li
     "The closure of the default identifiers under the case operations
      [UAX #31, Section 5.1.3, Figure 6],
      and the examples of code points for which
      the reverse of the closure under normalization fails
      [UAX #31, Section 5.1.3, Figure 7 and Table 8]:
      see @(see identifier-case-closure)
      and @(see reverse-normalization-closure).")
    (xdoc::li
     "Hashtag identifiers and their comparison
      [UAX #31, UAX31-D2 and UAX31-R8-1]:
      see @(see hashtag-identifiers).")
    (xdoc::li
     "The Recommended scripts [UAX #31, Table 5],
      which the restriction levels of [UTS #39] use:
      see @(tsee recommended-scripts)."))
   (xdoc::p
    "From [UAX #29], Unicode Text Segmentation:")
   (xdoc::ul
    (xdoc::li
     "The @('Word_Break') property [UAX #29, Table 3],
      with the proof that its values
      @('Single_Quote'), @('MidLetter') and @('MidNumLet'),
      which the definition of the case-ignorable characters uses,
      have the code points that the table lists for them:
      see @(see word-break-property).")
    (xdoc::li
     "The rules for the word boundaries [UAX #29, Section 4.1.1],
      and the words of a text,
      with the proofs that no word is empty,
      that the words put together are the text,
      and that the words are the pieces
      between the positions whose rules make a boundary:
      see @(see word-boundaries).
      The sample sentence of [UAX #29, Figure 1] is an example.")
    (xdoc::li
     "The statement of [UAX #29, Section 6.1]
      that the other default boundary specifications
      never break within grapheme clusters,
      for the word boundaries:
      proved for the legacy grapheme clusters
      except where rule GB12 or GB13 applies,
      and for the extended ones
      except where rule GB9a, GB9b, GB9c, GB12 or GB13 applies,
      with texts where it does not hold;
      and a text whose words are not those of its NFD:
      see @(see word-boundaries-and-grapheme-clusters).")
    (xdoc::li
     "The @('Sentence_Break') property [UAX #29, Table 4],
      with the proofs that give the code points of each of its values
      in terms of other properties:
      for eleven values, as the table describes them;
      for @('Format'), @('OLetter') and @('Numeric'),
      with the differences from the table that the file
      of the Unicode Character Database has:
      see @(see sentence-break-property)
      and @(see sentence-break-derivation).")
    (xdoc::li
     "The rules for the sentence boundaries [UAX #29, Section 5.1.1],
      and the sentences of a text,
      with the proofs that no sentence is empty,
      that the sentences put together are the text,
      that the sentences are the pieces
      between the positions whose rules make a boundary,
      and that a text without paragraph separators
      and sentence terminators is one sentence:
      see @(see sentence-boundaries).
      The texts of [UAX #29, Figures 3 and 4] are examples.")
    (xdoc::li
     "The statement of [UAX #29, Section 6.1]
      that the other default boundary specifications
      never break within grapheme clusters,
      for the sentence boundaries:
      proved for the legacy grapheme clusters
      except where rule GB9 or GB11 applies,
      and for the extended ones
      except where rule GB9, GB9a, GB9b or GB11 applies,
      or rule GB9c in Unicode 18.0.0,
      with texts where it does not hold;
      and a text with a sentence boundary inside a word,
      which a note of [UAX #29, Section 5.1.1] says can happen:
      see @(see sentence-boundaries-and-other-segments).")
    (xdoc::li
     "The rules of the Unicode Line Breaking Algorithm
      [UAX #14, Section 6], LB1 to LB31, without tailoring,
      in the form of each supported version,
      and the break opportunities and the mandatory breaks of a text,
      with the proofs that the mandatory breaks inside a text
      are after the hard line breaks,
      that the rules treat the combining marks
      as rules LB9 and LB10 say,
      and that, as [UAX #14, Section 6.1] requires of all implementations,
      no break is allowed after @('WJ'), @('GL') and @('ZWJ'),
      nor before @('SP') and @('ZW') except after a hard line break:
      see @(see line-breaking).
      The texts of [UAX #14, rules LB25 and LB30] are examples,
      and so are texts with a break opportunity
      inside a grapheme cluster,
      which [UAX #14, Section 8.2, Example 6] says the rules allow:
      see @(see line-breaks-and-grapheme-clusters).")
    (xdoc::li
     "The @('Grapheme_Cluster_Break') property [UAX #29, Table 2],
      checked against the descriptions of that table,
      including those that use @('Hangul_Syllable_Type')
      and @('Indic_Syllabic_Category'):
      see @(see grapheme-cluster-break-property),
      @(see hangul-syllable-type-theorems)
      and @(see indic-syllabic-category-theorems).")
    (xdoc::li
     "The rules for the boundaries of grapheme clusters
      [UAX #29, Section 3.1.1],
      with the form of rule GB9c of each version,
      and the extended grapheme clusters of a text,
      with the proofs that no cluster is empty,
      that the clusters put together are the text,
      and that the clusters are the pieces
      between the positions whose rules make a boundary:
      see @(see grapheme-cluster-boundaries).
      The legacy grapheme clusters,
      whose rules leave out GB9a, GB9b and GB9c,
      with the proof that every boundary of the extended clusters
      is one of the legacy clusters:
      see @(see legacy-grapheme-cluster-boundaries).
      The sample grapheme clusters of [UAX #29, Table 1a]
      are tests of both variants.")
    (xdoc::li
     "The statement of [UAX #29, Section 3]
      that grapheme clusters remain unchanged
      across all canonically equivalent forms of a text,
      proved for the extended and the legacy grapheme clusters
      of every text without U+21AE,
      the one character for which it does not hold;
      and the features of [UAX #29, Section 6.1]:
      no boundary within a sequence of nonspacing marks,
      nor between a base character and a nonspacing mark after it:
      see @(see grapheme-clusters-of-canonical-equivalents).")
    (xdoc::li
     "The regular expressions of the grapheme clusters
      [UAX #29, Tables 1b and 1c],
      with the semantics in which the first match is taken:
      see @(see grapheme-cluster-regular-expressions).
      That they determine the same boundaries as the rules
      [UAX #29, Section 6.3] is proved,
      for the extended and the legacy grapheme clusters
      of every text:
      see @(see grapheme-cluster-regex-equivalence).
      The rules as a state machine,
      which finds the boundaries in one pass over a text
      [UAX #29, Section 6.3]:
      see @(see grapheme-cluster-states).")
    (xdoc::li
     "The boundaries of the Hangul syllable blocks
      [UAX #29, Section 8, Table 6],
      which are those of the grapheme clusters between two jamo;
      the standard Korean syllable blocks [UAX #29, Section 8.1],
      with the proof of the form that Section 8.1 gives for them;
      and the fillers that make the syllables of a sequence of jamo
      into standard Korean syllable blocks [UAX #29, Section 8.2],
      with the examples of [UAX #29, Table 7]:
      see @(see hangul-syllable-boundaries)."))
   (xdoc::p
    "From [UAX #11], East Asian Width:")
   (xdoc::ul
    (xdoc::li
     "The property @('East_Asian_Width'), for every supported version,
      with the proof of what [UAX #11] says of the values
      of the characters that have @('Emoji_Presentation') (ED4),
      of the private-use characters, of U+FFFD REPLACEMENT CHARACTER
      and of the unassigned code points (Sections 4.2 and 6.1):
      see @(see east-asian-width-property).")
    (xdoc::li
     "The widths of characters in the columns of a display,
      which [UAX #11] does not define,
      as the library @('unicode-width') computes them
      from @('East_Asian_Width'),
      the class @('AI') of @('Line_Break') [UAX #14]
      and other properties:
      see @(see display-width) and @(see line-break-ambiguous).
      The widths of strings, which that library computes
      with rules of its own for some sequences of characters,
      such as emoji sequences and the ligatures of seven scripts,
      and which use the groups @('Alef') and @('Lam')
      of @('Joining_Group'):
      see @(see display-width-of-strings)
      and @(see joining-group-alef-and-lam).
      The classes @('NU') and @('QU') of @('Line_Break'),
      with which [UAX #29, Table 4] describes
      two values of @('Sentence_Break'):
      see @(see line-break-numeric-and-quotation)."))
   (xdoc::p
    "From [UAX #44], the Unicode Character Database,
     the following properties, each for every supported version:")
   (xdoc::ul
    (xdoc::li
     "@('General_Category') [UAX #44, Table 12]:
      see @(see general-category-property).")
    (xdoc::li
     "@('White_Space') [UAX #44, Table 9]:
      see @(see white-space).")
    (xdoc::li
     "@('Canonical_Combining_Class'),
      @('Decomposition_Mapping'),
      @('Full_Composition_Exclusion'),
      and the four quick check properties,
      which are part of @(see normalization) and @(see quick-check).")
    (xdoc::li
     "@('Composition_Exclusion') [UAX #44, Table 9],
      with the proof that @('Full_Composition_Exclusion')
      is derived from it as [UAX #44, Section 5.1] says:
      see @(see composition-exclusions).")
    (xdoc::li
     "@('Decomposition_Type') [UAX #44, Table 14],
      with its eighteen values,
      of which sixteen are the kinds of compatibility mapping.
      It is proved to tell whether a code point has a mapping
      and whether the mapping is canonical:
      see @(see decomposition-type-property)
      and @(see decomposition-type-theorems).")
    (xdoc::li
     "@('Default_Ignorable_Code_Point'), @('Variation_Selector'),
      @('Join_Control'), @('Noncharacter_Code_Point'),
      @('Deprecated') and @('Prepended_Concatenation_Mark'):
      see @(see default-ignorable), @(see variation-selectors),
      @(see join-controls), @(see noncharacters),
      @(see deprecated) and @(see prepended-concatenation-marks).
      @('Other_Default_Ignorable_Code_Point'),
      with the proof that @('Default_Ignorable_Code_Point')
      is what @('DerivedCoreProperties.txt') derives it from:
      see @(see default-ignorable-derivation).")
    (xdoc::li
     "@('Bidi_Control') and @('Bidi_Class') [UAX #9, Table 4]:
      see @(see bidi-controls), which has the explicit directional
      formatting characters [UAX #9, Sections 2.1 to 2.5],
      and @(see bidi-class-property), which has the whole property.")
    (xdoc::li
     "@('Bidi_Paired_Bracket_Type') and @('Bidi_Paired_Bracket')
      [UAX #9, Section 3.1.3], @('Bidi_Mirrored')
      [Unicode, Section 4.7] and @('Bidi_Mirroring_Glyph')
      [UAX #9, Section 7]:
      see @(see bidi-paired-brackets) and @(see bidi-mirroring).")
    (xdoc::li
     "@('Script') and @('Script_Extensions') [UAX #24]:
      see @(see scripts).")
    (xdoc::li
     "@('Block'): see @(see blocks).")
    (xdoc::li
     "@('Name') [Unicode, Section 4.8], with @('Jamo_Short_Name'),
      from which the names of the Hangul syllables are made;
      the function from a name to its code point;
      and the loose matching of names
      [UAX #44, Section 5.9.2, rule UAX44-LM2].
      The two functions between code points and names
      are proved to undo each other,
      and the code points without a name are proved to be
      those of four general categories:
      see @(see names) and @(see names-theorems).")
    (xdoc::li
     "@('Name_Alias') [Unicode, Section 4.8]:
      the aliases of the names, with their five types,
      and the functions from an alias, or from a name or an alias,
      to its code point, exactly and by loose matching.
      No alias is proved to match a name or another alias:
      see @(see name-aliases) and @(see name-aliases-theorems).")
    (xdoc::li
     "The named sequences [Unicode, Section 4.8],
      which are not a property,
      with the functions from a name to its sequence,
      exactly and by loose matching,
      and from a sequence to its name.
      No name of a sequence is proved to match
      a name or an alias of a character or the name of another sequence:
      see @(see named-sequences) and @(see named-sequences-theorems).")
    (xdoc::li
     "The labels of the code points that have no name
      [Unicode, Section 4.8.2],
      which are not a property,
      with the function from a label to its code point.
      Every code point is proved to have a name or a label and not both,
      and no label is proved to match a name or an alias:
      see @(see code-point-labels) and @(see code-point-labels-theorems).")
    (xdoc::li
     "@('Numeric_Type') and @('Numeric_Value')
      [Unicode, Section 4.6] [UAX #44, Table 9],
      for every character that stands for a number;
      the value is a rational number:
      see @(see numeric-properties).
      The decimal digits, which are the characters
      whose numeric type is @('Decimal'),
      with the theorems about their systems of ten digits:
      see @(see decimal-digits).")
    (xdoc::li
     "@('XID_Start'), @('XID_Continue'),
      @('ID_Start'), @('ID_Continue'),
      @('Other_ID_Start'), @('Other_ID_Continue'),
      @('ID_Compat_Math_Start'), @('ID_Compat_Math_Continue'),
      @('Pattern_White_Space') and @('Pattern_Syntax'), as said above;
      and @('Regional_Indicator'), with the emoji properties below.")
    (xdoc::li
     "@('Grapheme_Extend'), with @('Other_Grapheme_Extend')
      and the proof that it is what @('DerivedCoreProperties.txt')
      derives it from: see @(see grapheme-extend).
      @('Grapheme_Base'), with the proof that it is
      what that file derives it from: see @(see grapheme-base).
      @('Indic_Conjunct_Break'),
      with the proof that it is what [UAX #44] derives it from
      in each supported version:
      see @(see indic-conjunct-break-property)
      and @(see indic-conjunct-break-derivation).")
    (xdoc::li
     "@('Hangul_Syllable_Type') and @('Indic_Syllabic_Category'):
      see @(see hangul-syllable-type-property)
      and @(see indic-syllabic-category-property).
      @('Indic_Positional_Category'),
      with the proof that its value @('Visual_Order_Left')
      is the @('Logical_Order_Exception') property
      [Unicode, Section 4.3.1]:
      see @(see indic-positional-category-property).")
    (xdoc::li
     "@('Age') [UAX #44, Section 5.14],
      with the code points that were assigned
      in a version or before it [UTS #18, Section 1.2.7],
      and the proofs that an age does not change
      from a version to a later one
      and that the code points with the age of a version
      are those that the version assigns:
      see @(see age-property).")
    (xdoc::li
     "@('Alphabetic'), @('Lowercase') and @('Uppercase'),
      with @('Other_Alphabetic'), @('Other_Lowercase')
      and @('Other_Uppercase'),
      and the proofs that they are what @('DerivedCoreProperties.txt')
      derives them from,
      that no code point is both lowercase and uppercase,
      and that every cased character is alphabetic:
      see @(see alphabetic), @(see lowercase) and @(see uppercase).
      @('Cased') and @('Case_Ignorable'), as said above.")
    (xdoc::li
     "@('Soft_Dotted'), which the casing context
      @('After_Soft_Dotted') uses,
      with the proofs that a character that has it
      has the combining class 0 and has @('Lowercase'):
      see @(see soft-dotted).
      @('Ideographic'), with the proof that, in the supported versions,
      a code point that is assigned keeps or lacks the property
      in the later versions:
      see @(see ideographic).")
    (xdoc::li
     "@('Unified_Ideograph'), with the proofs that
      a character that has it has @('Ideographic')
      and has no decomposition mapping,
      and that an ideographic character that has a mapping
      is mapped to one character that has it:
      see @(see ideographic) and @(see ideograph-decompositions).
      @('Radical'), @('IDS_Unary_Operator'), @('IDS_Binary_Operator')
      and @('IDS_Trinary_Operator'),
      with the proof that no code point has two of the four,
      or one of them and @('Ideographic'):
      see @(see ideographic-description).")
    (xdoc::li
     "@('ASCII_Hex_Digit') and @('Hex_Digit'),
      with the proof that the second is the first
      and the code points whose @('Decomposition_Type') is @('Wide')
      and whose mapping is a code point of the first:
      see @(see hex-digits) and @(see hex-digit-relations).")
    (xdoc::li
     "@('Dash'), @('Hyphen'), @('Quotation_Mark'),
      @('Terminal_Punctuation') and @('Sentence_Terminal'),
      with the proofs of how they relate
      to each other and to the @('General_Category'):
      see @(see punctuation-properties).
      @('Diacritic') and @('Extender'):
      see @(see diacritics-and-extenders).")
    (xdoc::li
     "@('Math'), with @('Other_Math')
      and the proof that it is what @('DerivedCoreProperties.txt')
      derives it from: see @(see math).")
    (xdoc::li
     "@('Logical_Order_Exception'),
      with the proof that its code points are letters of four scripts:
      see @(see logical-order-exception).
      @('Modifier_Combining_Mark'),
      with the proofs that its code points are nonspacing marks
      whose combining class is 220 or 230
      and whose script is @('Arabic') or @('Inherited'):
      see @(see modifier-combining-marks).")
    (xdoc::li
     "@('Joining_Group') [UAX #44, Table 9],
      with the proof that a code point
      that is join-causing or transparent is in no joining group:
      see @(see joining-group-property).")
    (xdoc::li
     "@('Line_Break') [UAX #44, Table 9],
      which gives the classes of [UAX #14]:
      see @(see line-break-property),
      and @(see line-breaking) for the algorithm.")
    (xdoc::li
     "@('Vertical_Orientation') [UAX #44, Table 9],
      with the orientation of a grapheme cluster
      [UAX #50, Section 3.2.1]:
      see @(see vertical-orientation-property).")
    (xdoc::li
     "@('Grapheme_Link') [UAX #44, Table 9], which is deprecated,
      with the proof that its code points are those
      whose @('Canonical_Combining_Class') is 9:
      see @(see grapheme-link)."))
   (xdoc::p
    "With the properties of case, which are listed above,
     and the emoji properties, which are listed with [UTS #51] below,
     the library has every binary property of [UAX #44, Table 9],
     in its revision for Unicode 18.0.0, except six:
     @('kEH_NoMirror') and @('kEH_NoRotate'),
     which are properties of the Egyptian hieroglyphs;
     and four that are deprecated,
     @('Expands_On_NFC'), @('Expands_On_NFD'),
     @('Expands_On_NFKC') and @('Expands_On_NFKD').")
   (xdoc::p
    "From [ICU], six properties of the ICU library
     that are not properties of Unicode,
     each for every supported version:")
   (xdoc::ul
    (xdoc::li
     "@('Case_Sensitive'),
      with the proof that its code points are those that a case mapping
      or a case folding changes
      and those that such a mapping maps a code point to:
      see @(see case-sensitive).")
    (xdoc::li
     "@('Segment_Starter'),
      with the proof that its code points are the starters
      that no canonical decomposition has after its first code point,
      and that none of them composes with a code point before it:
      see @(see segment-starters).")
    (xdoc::li
     "@('NFD_Inert'), @('NFC_Inert'), @('NFKD_Inert') and @('NFKC_Inert'),
      with the proofs that NFD and NFKD normalize apart
      what is before and what is after a code point
      that is inert under them,
      that NFC and NFKC normalize apart what is before one,
      and that the code points that are inert under NFKD and NFKC
      are the inert code points of this library:
      see @(see inert-under-normalization-forms)."))
   (xdoc::p
    "From [UTS #18], Unicode Regular Expressions,
     the sets of characters and the relations on text
     that its requirements are about,
     and an abstract syntax of regular expressions over code points
     with their matching; not the syntax of an engine:")
   (xdoc::ul
    (xdoc::li
     "The properties that [UTS #18, RL1.2] asks for at least.
      The @('General_Category'), @('Script'), @('Script_Extensions'),
      @('Alphabetic'), @('Uppercase'), @('Lowercase'), @('White_Space'),
      @('Noncharacter_Code_Point')
      and @('Default_Ignorable_Code_Point') properties
      are properties of this library.
      Of the three that [UTS #18, Section 1.2.5] defines,
      @('Assigned') is @(tsee assigned-p),
      @('Any') is every code point,
      and @('ASCII') is the code points from U+0000 to U+007F.")
    (xdoc::li
     "The compatibility properties [UTS #18, RL1.2a and Annex C],
      in the Standard and in the POSIX Compatible variants,
      with the proofs that both variants have the relations
      that [POSIX] requires among its classes,
      and that among the ASCII characters the second variant
      is the classes of the POSIX locale:
      see @(see compatibility-properties),
      @(see compatibility-property-relations)
      and @(tsee compatibility-property-ascii-ranges).
      How the property @('word') differs from @('ID_Continue'):
      see @(see compatibility-properties-and-other-properties).")
    (xdoc::li
     "The union, the intersection and the difference
      of sets of code points [UTS #18, RL1.3],
      and the complement:
      see @(see range-operations).
      The character classes that are built with these operations
      from lists of ranges and from properties given by name,
      with the loose matching of the names
      [UTS #18, Section 1.2.4]:
      see @(see character-classes) and @(see property-classes).
      A class can name the properties of [UTS #18, RL1.2],
      and, of the others of [UTS #18, Section 2.7],
      @('Age') [UTS #18, Section 1.2.7],
      @('Block') [UTS #18, Section 1.2.8],
      the binary properties,
      the enumerated properties,
      such as @('Line_Break') and @('Word_Break'),
      and @('Canonical_Combining_Class'),
      whose values can be written as numbers
      [UAX #44, Section 5.9.1]:
      every property that has values in @('PropertyValueAliases.txt')
      but six binary ones
      (see @(see property-values-of-the-file)).
      A class can also name @('Numeric_Value') with a number,
      @('Name') and @('Name_Alias') [UTS #18, Section 2.5],
      the two properties @('Identifier_Status') and @('Identifier_Type')
      of [UTS #39],
      and twelve properties whose values are strings or code points,
      such as @('Simple_Lowercase_Mapping') and @('NFKC_Casefold')
      (see @(see property-string-classes)).")
    (xdoc::li
     "The character classes with strings [UTS #18, Section 2.2.1],
      such as @('[a-z\\q{ch|ll|rr}]'),
      and the seven properties of strings of [UTS #18, Section 2.7]
      that are sets of emoji, such as @('RGI_Emoji')
      [UTS #18, Section 1.2.1 and Annex E]:
      an abstract syntax, the set of the strings of a class,
      and the regular expression that tries the longer strings first.
      The two complements of [UTS #18, Annex D]:
      the complement in the set of the code points,
      and the full complement, with the enhanced sets
      that resolve a class that has it,
      and the proof that the resolution gives the strings
      that the operations of the class mean:
      see @(see string-classes).")
    (xdoc::li
     "Regular expressions over code points:
      the concatenation, the choice and the repetition
      of character classes,
      with the start and the end of the text
      and tests of the code points around a position;
      the stretches of a text that a regular expression matches;
      a matcher that lists the matches that start at a position,
      in the order in which a backtracking matcher finds them,
      with the proof that it agrees with the definition;
      and the search for the first match:
      see @(see regular-expressions).")
    (xdoc::li
     "The class of the word characters
      of the simple word boundaries [UTS #18, RL1.4]:
      see @(tsee simple-word-character-p).
      The boundaries of a class as a regular expression:
      see @(tsee regular-expression-class-boundary).")
    (xdoc::li
     "The simple loose matches [UTS #18, RL1.5]:
      the code points that match a code point without regard to case,
      the strings that match, the closure of a set under case,
      and which of the compatibility properties are closed:
      see @(see simple-loose-matches)
      and @(see simple-case-closed-properties).
      The example of [UTS #18, Section 1.5],
      a set of 133 code points whose closure has 140,
      is a theorem for the supported versions.
      The matching of a regular expression without regard to case,
      by the closures of its classes,
      with the proofs that it does not tell apart two texts
      that have the same simple case folding,
      and that a literal matches the strings
      that have the same simple case folding as its own:
      see @(see case-insensitive-matching).")
    (xdoc::li
     "The newline sequences and the logical lines
      [UTS #18, Section 1.6]:
      see @(see line-boundaries).
      The start and the end of a line as regular expressions:
      see @(tsee regular-expression-start-of-line)
      and @(tsee regular-expression-end-of-line).")
    (xdoc::li
     "What the requirements of Level 2 refer to in the Unicode Standard:
      canonical equivalence [UTS #18, RL2.1]
      (see @(tsee canonical-equivalent-p));
      the extended grapheme clusters and their boundaries
      [UTS #18, RL2.2]
      (see @(see grapheme-cluster-boundaries));
      the default word boundaries [UTS #18, RL2.3]
      (see @(see word-boundaries));
      the full default case folding [UTS #18, RL2.4]
      (see @(tsee to-casefold));
      the names of the characters, their aliases
      and the named sequences, with the loose matching of names
      [UTS #18, RL2.5]
      (see @(see names), @(see name-aliases) and @(see named-sequences));
      and the properties of [UTS #18, RL2.7] except two,
      which are listed under `What is not modeled' below."))
   (xdoc::p
    "From [UTS #39], Unicode Security Mechanisms:")
   (xdoc::ul
    (xdoc::li
     "@('Identifier_Status') and @('Identifier_Type')
      [UTS #39, Section 3.1 and Table 1],
      with the proof that the two agree,
      and that Normalization Form KC changes no allowed character:
      see @(see identifier-status), @(see identifier-type-relations)
      and @(see identifier-status-and-normalization).")
    (xdoc::li
     "The prototypes of confusable characters
      and the internal skeleton of a string [UTS #39, Section 4],
      with the proof of when taking the internal skeleton twice
      is the same as taking it once:
      see @(see confusables), @(tsee internal-skeleton)
      and @(see skeleton-idempotence).")
    (xdoc::li
     "The bidirectional skeleton of a string,
      for the three directions of a paragraph,
      and the strings that are confusable for a direction
      [UTS #39, Section 4], for every string:
      see @(see bidirectional-skeleton).
      The skeleton and the confusable strings of that section
      are the case of the direction from left to right.
      The three classes of confusable strings
      (single-script, mixed-script and whole-script confusables),
      for every string and each direction:
      see @(see bidi-confusable-kinds).")
    (xdoc::li
     "The skeleton of a string and the confusable strings
      [UTS #39, Section 4], without the bidirectional algorithm,
      for the strings that have no right-to-left character,
      no Arabic-Indic digit or other character of class @('AN'),
      and no explicit formatting character that starts right-to-left text,
      with the proof that this is the bidirectional skeleton
      for those strings;
      and, for those strings, the three classes of confusable strings:
      see @(see confusable-detection) and @(see confusable-kinds).")
    (xdoc::li
     "Mixed-script detection [UTS #39, Section 5.1]:
      augmented script sets, resolved script sets,
      and single-script and mixed-script strings:
      see @(see mixed-script-detection).
      The sets of scripts that cover a string
      [UTS #39, Section 5.1]: see @(tsee scripts-cover-p).")
    (xdoc::li
     "The restriction levels [UTS #39, Section 5.2],
      with the identifier profile as a parameter,
      and the proof that the logical process of that section
      computes them:
      see @(see restriction-level-detection).")
    (xdoc::li
     "Mixed-number detection [UTS #39, Section 5.3]:
      see @(see mixed-number-detection).")
    (xdoc::li
     "Of the optional check for unlikely sequences of combining marks
      [UTS #39, Section 5.4],
      the same nonspacing mark twice, in two readings,
      and more than four nonspacing marks in a row:
      see @(see unlikely-mark-sequences).")
    (xdoc::li
     "The conditions A1, A2 and B on the joining controls in identifiers
      [UTS #39, Section 3.1.1.1],
      with the property @('Joining_Type') that A1 uses,
      and how they compare with the rules CONTEXTJ of domain names:
      see @(see joining-control-contexts)."))
   (xdoc::p
    "From [UTS #55], Unicode Source Code Handling:")
   (xdoc::ul
    (xdoc::li
     "The identifier word boundaries and the chunks of an identifier
      [UTS #55, Section 5.1.2.1]:
      see @(see identifier-word-boundaries).")
    (xdoc::li
     "The definition of a confusing identifier chunk
      and of a visibly mixed-script one [UTS #55, Section 5.1.2.2],
      with the General Security Profile for a string,
      in which canonical equivalence applies [UTS #39, Section 3.1].
      These are predicates with a quantifier, which are not executable.
      A string that satisfies the conditions of the definition
      is proved to make a chunk confusing,
      and the three chunks that the specification gives as confusing
      are proved to be so,
      one of them in Unicode 16.0.0 and 17.0.0 only:
      see @(see confusing-identifier-chunks).
      A condition that can be evaluated
      is proved to be enough for a chunk to be visibly mixed-script,
      and the three chunks that the specification gives
      as visibly mixed-script are proved to be so:
      see @(see visibly-mixed-script-chunks).")
    (xdoc::li
     "The General Security Profile for the identifiers of source code
      [UTS #55, Section 5.1.3],
      which allows the join controls where the conditions of
      [UTS #39, Section 3.1.1] allow them.
      It is a predicate with a quantifier, which is not executable,
      with conditions that can be evaluated and are enough,
      the proof that it has every string
      of the General Security Profile for Identifiers,
      and the examples of the specification:
      see @(see source-code-security-profile).")
    (xdoc::li
     "The check of the extent of block comments
      [UTS #55, Section 5.1.5],
      with the two examples of the specification:
      see @(see block-comment-extent).")
    (xdoc::li
     "The order in which a line of source code is displayed
      [UTS #55, Sections 4.1.1 and 4.1.2]:
      the atoms of a line, which are given and not computed,
      since each computer language cuts its text in its own way,
      and the basic ordering;
      and the equivalent isolate insertion
      [UTS #55, Section 4.1.2.1],
      with the two lines that the specification gives as examples,
      with seven lines for which the insertion
      does not give the basic ordering,
      and with the proofs that it gives the basic ordering,
      and each character the same direction,
      for every line that meets three conditions:
      see @(see source-code-ordering)
      and @(see isolate-insertion-theorem).")
    (xdoc::li
     "The order of display of a line with nested computer languages
      [UTS #55, Section 4.1.3]
      and the ordering for literal text with interspersed syntax
      [UTS #55, Section 4.1.4]:
      the text of a line as atoms, runs of literal text
      and syntactic elements, which are given and not computed;
      the equivalent isolate insertion
      with its step for an atom in a nested language
      [UTS #55, Sections 4.1.2.1 and 4.1.4.1];
      and the order described without isolates
      where the specification does so.
      The examples of the two sections are displayed
      in the order in which the HTML of the specification displays them.
      Nothing is proved about when the two descriptions give
      the same order:
      see @(see source-code-nested-ordering).")
    (xdoc::li
     "The conversion of source code to plain text
      [UTS #55, Section 5.2]:
      the algorithm, over lines given as atoms,
      with what depends on the computer language given with the atoms,
      and the diagnostic for the explicit directional formatting characters
      whose effect goes on after their atom
      [UTS #55, Section 5.1.6].
      The algorithm is proved to be idempotent,
      and to leave no such character in a line
      that it converts without an error,
      for the lines whose atoms meet three conditions
      (see @(see plain-text-conversion-idempotence) and
      @(see plain-text-conversion-formatting-diagnostic)).
      What the specification says of the display of the converted text
      does not hold for four kinds of lines:
      see @(see source-code-plain-text)
      for what checks on small lines show.")
    (xdoc::li
     "A variant of that conversion with four changes,
      which is this library's own and is not in [UTS #55]:
      on the lines of the checks,
      a line that it converts without an error
      is displayed as plain text in the order of the specification.
      That is proved for the lines without explicit directional
      formatting that meet two more conditions:
      see @(see corrected-plain-text-conversion) and
      @(see corrected-plain-text-conversion-display).")
    (xdoc::li
     "The check of the bracket pairs of a converted line
      that are in two atoms [UTS #55, Section 5.2.1],
      with the example of the specification
      and a line that the check passes
      and that is displayed in another order as plain text:
      see @(see plain-text-bracket-check).")
    (xdoc::li
     "The check for an entity that is referred to
      by identifiers of several visual forms
      [UTS #55, Section 5.1.4],
      for the references to one entity, which are given:
      see @(see multiple-visual-forms)."))
   (xdoc::p
    "From [UTS #51], Unicode Emoji:")
   (xdoc::ul
    (xdoc::li
     "The six emoji properties of characters [UTS #51, Annex A]:
      @('Emoji'), @('Emoji_Presentation'), @('Emoji_Modifier'),
      @('Emoji_Modifier_Base'), @('Emoji_Component')
      and @('Extended_Pictographic'):
      see @(see emoji).")
    (xdoc::li
     "The emoji sequences [UTS #51, ED-9a to ED-17]
      and the sets of emoji that are recommended for general interchange
      [UTS #51, ED-20 to ED-27], checked against each other,
      with the proofs that every emoji core sequence,
      every emoji tag sequence and every RGI emoji
      is one extended grapheme cluster:
      see @(see emoji-sequences).")
    (xdoc::li
     "The emoji that are fully qualified, minimally qualified
      and unqualified [UTS #51, ED-17a to ED-19],
      with the proof that every RGI emoji is fully qualified,
      checked against every line of the file @('emoji-test.txt')
      of each supported version:
      see @(see emoji-qualification)."))
   (xdoc::p
    "From [UTS #46], Unicode IDNA Compatibility Processing,
     and from [RFC 3492], [RFC 5892] and [RFC 5893], to which it refers:")
   (xdoc::ul
    (xdoc::li
     "The IDNA Mapping Table [UTS #46, Section 5],
      whose Mapping is the base mapping of [UTS #46, Section 6, Step 1],
      which the generator of the data books checks on the data files,
      with the proof that only the code points
      whose Status is @('disallowed')
      change Status or Mapping from one supported version to a later one:
      see @(see idna-mapping-table).")
    (xdoc::li
     "Punycode [RFC 3492], with integers of any size:
      see @(see punycode).")
    (xdoc::li
     "The processing of [UTS #46, Section 4],
      with all its options and its validity criteria [Section 4.1],
      ToASCII [Section 4.2] and ToUnicode [Section 4.3],
      which Section 4.4 also makes the preprocessing for IDNA2008,
      the version of IDNA of [RFC 5892] and [RFC 5893],
      checked against every line of the test file @('IdnaTestV2.txt')
      of each supported version, but two codes of some lines,
      which Section 4 does not give them
      (see @(see idna-test-file)),
      with the proof that the option @('IgnoreInvalidPunycode')
      changes neither the output nor whether there is an error
      (see @(see idna-ignore-invalid-punycode)):
      see @(see idna-processing).")
    (xdoc::li
     "The Bidi Rule for a label of a domain name
      [RFC 5893, Section 2],
      and the check of it for a domain name
      that goes with the option @('CheckBidi')
      [UTS #46, Section 4.1]:
      see @(see bidi-rule).
      That topic also has two rules that are of this library,
      a strict one and a wide one,
      under which no two labels are displayed alike,
      and the examples that show that the Bidi Rule alone
      does not prevent that.
      The two rules are not in a specification.
      For the wide one, in a paragraph from left to right,
      it is proved that no two names are displayed alike:
      how a name is displayed is computed without the rules
      of the algorithm, that display is proved to be different
      for different names, and the algorithm is proved to give it
      (see @(see bidi-rule-display)
      and @(see bidi-rule-display-theorem)).
      For the strict one the same is proved
      for paragraphs of any direction
      (see @(see bidi-rule-display-strict-theorem)).")
    (xdoc::li
     "The rules CONTEXTJ for the joining controls in a label
      [RFC 5892, Appendix A.1 and A.2]:
      see @(see contextj)."))
   (xdoc::p
    "From [UTS #10], the Unicode Collation Algorithm:")
   (xdoc::ul
    (xdoc::li
     "The Default Unicode Collation Element Table (DUCET)
      [UTS #10, Sections 6 and 12.1],
      with the checks of the well-formedness conditions
      of [UTS #10, Section 5] on it,
      and of its consistency with canonical equivalence:
      see @(see ducet).")
    (xdoc::li
     "The main algorithm [UTS #10, Section 7]:
      the collation elements of a string,
      with the longest contiguous and the discontiguous matches
      of the contractions [UTS #10, Section 7.2]
      and the implicit weights [UTS #10, Section 10.1];
      the options Non-ignorable, Blanked and Shifted
      for the variable collation elements [UTS #10, Section 4];
      the sort keys, with a maximum level,
      the identical level [UTS #10, Section 7.3, S3.10]
      and the backward secondary weights [UTS #10, Section 3.8.1];
      and the comparison of sort keys [UTS #10, Section 7.4];
      checked against every line of the conformance test
      of each supported version [UTS #10, Section 12.2],
      with the proofs that the comparison of sort keys is a total order,
      that canonical equivalents compare as equal,
      and that with the identical level only they do:
      see @(see collation)."))
   (xdoc::p
    "Relations between these properties
     are proved in @(see property-relations).")
   (xdoc::p
    "From [Stability], the Unicode Character Encoding Stability Policies,
     the following, as theorems about the supported versions
     (see @(see versions)):")
   (xdoc::ul
    (xdoc::li
     "Encoding Stability, as far as this:
      a code point that is assigned in a version
      is assigned in every later version.
      See @(see assigned-across-versions).")
    (xdoc::li
     "Normalization Stability:
      the four normalization forms of text
      whose characters are assigned in a version
      are the same in every later version,
      and so are the combining class and the decompositions
      of an assigned character,
      and the result of the Stream-Safe Text Process.
      See @(see normalization-across-versions).
      So are its decomposition mapping, not expanded,
      and its @('Decomposition_Type'):
      see @(see decomposition-type-across-versions).")
    (xdoc::li
     "Property Value Stability, for these rows of its table:
      the code points of @('Noncharacter_Code_Point'),
      of @('Pattern_Syntax') and of @('Pattern_White_Space')
      are the same in every version;
      a code point that has @('XID_Start') or @('XID_Continue') keeps it
      (see @(see xid-across-versions)),
      and so does one that has @('ID_Start') or @('ID_Continue')
      (see @(see id-across-versions));
      a code point that has one of the two start properties
      has the continue property
      (see @(see xid-theorems) and @(see id-theorems));
      the two properties of the profile for mathematical notation
      are the same in every version,
      and the code points of the first have the second
      (see @(see id-compat-math));
      no code point of @('Pattern_Syntax') or of @('Pattern_White_Space')
      has @('XID_Continue')
      (see @(see pattern-syntax-relations));
      the code points whose @('General_Category') is
      @('Control'), @('Private_Use') or @('Surrogate')
      are the same in every version
      (see @(see general-category-stability));
      a character that has @('Lowercase') or @('Uppercase')
      has @('Alphabetic') (see @(see cased-and-alphabetic));
      the combining classes are at most 254
      (see @(see combining-classes)),
      and a code point whose combining class is not 0
      is a nonspacing mark or a spacing mark
      (see @(see combining-class-and-general-category));
      the decomposition mappings and the full decompositions
      are in canonical order,
      a canonical mapping has one or two code points,
      the second of two has no canonical mapping,
      and the first of two has the combining class 0,
      with the four exceptions that the table lists
      (see @(see decomposition-mapping-constraints));
      case folding makes no text more than three times as long,
      in code points, in UTF-8 and in UTF-16
      (see @(see case-folding-expansion)),
      and Normalization Form C makes no text
      more than three times as long,
      in code points, in UTF-8 and in UTF-16
      (see @(see normalization-expansion)
      and @(see nfc-text-expansion));
      the decimal digits, which are the code points
      whose @('Numeric_Type') is @('Decimal'),
      are those whose @('General_Category') is @('Decimal_Number'),
      and they come in runs of ten with the values 0 to 9
      (see @(see numeric-theorems), @(see decimal-digit-relations)
      and @(see decimal-digit-theorems));
      a code point whose @('General_Category') is
      @('Decimal_Number'), @('Letter_Number') or @('Other_Number')
      has a @('Numeric_Type') other than @('None'),
      and the code points whose @('Numeric_Type') is @('Digit')
      are the same in every version
      (see @(see numeric-theorems));
      the @('Jamo_Short_Name') of every code point
      is the same in every version
      (see @(tsee jamo-short-names));
      the script of a character, if it is not
      @('Common') or @('Inherited'), is among its script extensions
      (see @(see script-theorems));
      a paired bracket has the bidirectional class @('ON')
      (see @(see bidi-brackets-are-neutral))
      and @('Bidi_Mirrored')
      (see @(see bidi-mirroring-theorems));
      the bidirectional class of a code point
      is that of the first code point of its canonical decomposition,
      from Unicode 18.0.0 on
      (see @(see bidi-class-of-canonical-decomposition));
      and a code point has @('Bidi_Mirrored') exactly when
      the first code point of its canonical decomposition has it,
      but for six symbols, for which the row does not hold
      (see @(see bidi-mirrored-of-canonical-decomposition)).")
    (xdoc::li
     "Identifier Stability, for the identifiers of @(see xid):
      an identifier of a version is an identifier of every later version.
      The same is proved for the identifiers of
      @('ID_Start') and @('ID_Continue') (see @(tsee id-identifier-p)),
      for those of three profiles
      (see @(see identifier-profiles-across-versions))
      and for the operators (see @(see operator-identifier-theorems));
      immutable identifiers are the same in every supported version
      (see @(see immutable-identifiers-across-versions)).
      It does not hold for hashtag identifiers:
      see @(see hashtag-identifiers-across-versions).")
    (xdoc::li
     "Case Folding Stability:
      toCasefold of the NFKC form of a string of assigned characters,
      and toNFKC_Casefold of a string of characters
      that have @('XID_Continue'),
      are the same in every later version.
      In the supported versions,
      toCasefold, its simple variant and toNFKC_Casefold
      of every string of assigned characters are,
      and so are the four caseless matches.
      See @(see case-folding-across-versions).")
    (xdoc::li
     "Name Stability:
      a code point that has a name in a version
      has the same name in every later version.
      See @(see names-theorems).")
    (xdoc::li
     "Formal Name Alias Stability:
      an alias of a code point in a version
      is an alias of that code point in every later version.
      See @(see name-aliases-theorems).")
    (xdoc::li
     "Named Character Sequence Stability:
      a name of a sequence in a version
      is the name of the same sequence in every later version.
      See @(see named-sequences-theorems).")
    (xdoc::li
     "Name Uniqueness, for the names of the characters, their aliases
      and the names of the sequences taken together:
      no two of them match loosely.
      See @(see names-theorems), @(see name-aliases-theorems)
      and @(see named-sequences-theorems).")
    (xdoc::li
     "Case Pair Stability:
      two code points that are assigned in a version
      form a case pair in a later version
      exactly when they form one in that version.
      See @(see case-pairs)."))
   (xdoc::p
    "The @('General_Category') of other characters is not stable.
     The library computes its changes between two versions:
     see @(see general-category-across-versions).
     Scripts, bidirectional classes, the emoji properties,
     and the identifier status and type are not stable either,
     and the library has no theorems about them across versions.
     Nor are @('Alphabetic'), @('Lowercase'), @('Uppercase'),
     @('Cased') and @('Case_Ignorable'); in the supported versions,
     a code point that has @('Alphabetic'), @('Uppercase')
     or @('Case_Ignorable') keeps it,
     and one that has @('Lowercase') or @('Cased') keeps it
     unless its @('General_Category') changes,
     as that of U+0295 does from 16.0.0 to 17.0.0:
     see @(see alphabetic-across-versions)
     and the similar topics of the other four properties.
     Nor are the case mappings:
     the uppercase mapping of U+A7D3 changes from 16.0.0 to 17.0.0
     (see @(see case-mappings-examples)).
     Nor are the numeric properties:
     the @('Numeric_Value') of the ideograph U+5146
     changes from 16.0.0 to 17.0.0,
     and some characters whose @('Numeric_Type') is @('None')
     are given the type @('Numeric') in a later version;
     in the supported versions, a code point
     whose @('Numeric_Type') is not @('None') keeps its type,
     and its value but for that ideograph
     (see @(see numeric-across-versions)).
     In the supported versions, an assigned code point
     has @('Bidi_Mirrored') in a later version
     exactly when it has it in the earlier one
     (see @(see bidi-mirrored-across-versions)).")

   (xdoc::h3 "What is not modeled")
   (xdoc::p
    "Nothing in this list is in the library.
     A model that needs one of these has to get it elsewhere.")
   (xdoc::ul
    (xdoc::li
     "From [Unicode] and [UAX #44]:
      the named sequences whose names are provisional
      (file @('NamedSequencesProv.txt'));
      the tailorings of the case conversions
      that are not in @('SpecialCasing.txt'),
      such as the uppercase of Greek without its accents,
      for which [Unicode, Section 3.13] refers
      to the Common Locale Data Repository;
      the Ideographic Description Sequences
      [Unicode, Section 18.2],
      of which the library has the properties of their characters
      and not the sequences;
      the Arabic Mark Transient Reordering Algorithm [UAX #53],
      of which the library has
      the property @('Modifier_Combining_Mark');
      and every property that is not named
      under `What is modeled' above.")
    (xdoc::li
     "From [Unicode], Chapter 5:
      the two routines of [Unicode, Sections 5.17.1 and 5.17.2],
      which compare UTF-8 strings in the order of UTF-16
      and UTF-16 strings in the order of the code points,
      and which encoding schemes sort byte by byte
      in the order of the code points [Unicode, Section 5.17].")
    (xdoc::li
     "From [UAX #31]:
      the Emoji Profile [UAX #31, Section 7.2],
      whose classes have sequences of code points
      where the classes of this library have code points
      (the library has the set of emoji that the profile adds:
      see @(tsee rgi-emoji-p));
      the places where a language should allow
      the ignorable format controls
      [UAX #31, Section 4.1.3, UAX31-I1 to UAX31-I3]
      and the advice on required spaces [UAX #31, Section 4.1.2],
      which are about the syntax of a language;
      the syntax of patterns [UAX #31, Section 4.3];
      the test that tells variables from atoms by the case
      of the first character [UAX #31, Section 5.2];
      the recognition of hashtags in running text [UAX #31, Section 6];
      the Excluded and Limited Use scripts as tables
      [UAX #31, Tables 4 and 7]
      (the library has the identifier types of [UTS #39]
      that are made from them: see @(see identifier-status));
      and the requirements whose content
      is a profile that a language declares,
      which are UAX31-R1-2, UAX31-R2-2, UAX31-R3a-2, UAX31-R3b-2,
      UAX31-R3c-2 and UAX31-R8-2:
      the library has the operations on the classes
      with which such a profile is written.")
    (xdoc::li
     "From [Stability]:
      the policies about the names and aliases of properties,
      which the library does not have;
      one row of the table of Property Value Stability
      for a text of more than one code point:
      that Normalization Form C makes no text
      more than three times as long
      is proved for each code point alone;
      and the policies as promises about versions to come,
      which are not something a theorem about the tables can say:
      the theorems are about the supported versions,
      and are checked again for each version that is added.")
    (xdoc::li
     "From [UAX #9]:
      where a paragraph breaks into lines,
      which depends on the display;
      rules L3 and L4 for a paragraph on several lines;
      the shaping of Arabic letters [UAX #9, Section 3.5];
      and the higher-level protocols [UAX #9, Section 4.3]
      other than giving the direction of a paragraph.")
    (xdoc::li
     "From [UAX #29]:
      the tailorings of the word boundaries
      that [UAX #29, Section 4.2] describes, such as rule WB5a,
      and those of the sentence boundaries,
      which [UAX #29, Section 5] allows;
      and how the words and the sentences
      of canonically equivalent texts correspond,
      apart from the text whose words are not those of its NFD
      (see @(see word-boundaries-and-grapheme-clusters)).")
    (xdoc::li
     "From [UAX #14]:
      the tailorings of the line breaking rules
      that [UAX #14, Section 8] describes;
      and the criteria that rule LB1 leaves to the implementation,
      such as the dictionaries that break the lines
      of the scripts of the class @('SA'), such as Thai,
      which are broken here as rule LB1 says without such criteria.")
    (xdoc::li
     "From [UTS #39]:
      a function that decides whether a string is in
      the General Security Profile for Identifiers,
      in which canonical equivalence applies [UTS #39, Section 3.1]:
      the library has the definition, which has a quantifier,
      and three conditions that are each enough
      (see @(tsee general-security-profile-p));
      the security profile for email addresses [UTS #39, Section 3.3];
      whether a string has a whole-script confusable,
      which scripts its whole-script confusables are in,
      and whether it has a mixed-script confusable
      [UTS #39, Sections 4.1 and 4.2];
      the minimal sets of scripts that cover a string
      [UTS #39, Section 5.1];
      of the optional checks [UTS #39, Section 5.4],
      the check against the exemplar characters of the languages
      of the Unicode Common Locale Data Repository,
      the check for a base character with a nonspacing mark
      that looks like the base character alone,
      and the detection of two sequences
      that have identical representations;
      and the intentional confusables of the file @('intentional.txt')
      [UTS #39, Section 7].")
    (xdoc::li
     "From [UTS #55]:
      a function that decides whether a chunk of an identifier
      is confusing [UTS #55, Section 5.1.2.2]:
      the library has the definition,
      a condition that is enough for a chunk to be confusing
      and one that is enough for it to be visibly mixed-script;
      deciding it needs a search among the strings
      that are confusable with the chunk
      that is proved to miss none;
      the cutting of a text into atoms [UTS #55, Section 4.1.1],
      which depends on the computer language;
      conditions that hold exactly of the lines for which
      the equivalent isolate insertion gives the basic ordering
      [UTS #55, Section 4.1.2.1]:
      the three conditions of the theorem are enough,
      and a line that does not meet them
      can be displayed in the basic ordering too;
      conditions under which the two descriptions of the display
      of a line with nested computer languages give the same order
      [UTS #55, Sections 4.1.3 and 4.1.4];
      the cutting of a text into runs of literal text
      and syntactic elements [UTS #55, Section 4.1.4.1],
      and the finding of the references to one entity
      [UTS #55, Section 5.1.4],
      which depend on the computer language;
      a proof of what [UTS #55, Section 5.2] says
      of the display of the text that its conversion gives,
      for the conversion with the changes of this library,
      on the lines with explicit directional formatting characters,
      such as those with a comment written from right to left;
      and the rest of that specification,
      which is guidance for the design of programming languages
      and of the tools that show their source code.")
    (xdoc::li
     "From [UTS #51]: the emoji presentation of text
      [UTS #51, Section 4], beyond the sequences that ask for it;
      and the property @('RGI_Emoji_Qualification') [UTS #51, ED-28],
      which the file @('emoji-test.txt') defines,
      and whose values a test of the library checks
      against the definitions of @(see emoji-qualification).")
    (xdoc::li
     "From [UTS #46]: the derivation of the Status
      in the IDNA Mapping Table [UTS #46, Section 6, Steps 2 to 7],
      which the library takes from its data file,
      and the IDNA2008 Status of that file, which is not normative.
      From [RFC 5892]: the rules CONTEXTO, which [UTS #46] does not use,
      and the categories of the code points for IDNA2008,
      which the directory of the data of [UTS #46] has
      in the file @('Idna2008.txt') from 17.0.0 on.")
    (xdoc::li
     "From [UTS #18]:
      the syntax of regular expressions as an engine reads them
      (the library has an abstract syntax:
      see @(see regular-expressions)).
      That is, the notation for code points [UTS #18, RL1.1],
      and the syntax of properties and of the operations on sets
      [UTS #18, Sections 1.2.4 and 1.3].
      Also not modeled:
      the requirement that a simple word boundary
      not divide a nonspacing mark from its base character
      [UTS #18, RL1.4];
      the end of a line that is only at the end of the text
      or before a last newline sequence [UTS #18, Section 1.6];
      the matching of canonically equivalent texts [UTS #18, RL2.1];
      and the wildcards in the values of properties [UTS #18, RL2.6].
      Of the properties of [UTS #18, RL2.7], the library does not have
      @('Equivalent_Unified_Ideograph')
      and @('RGI_Emoji_Qualification').")
    (xdoc::li
     "From [UTS #10]: tailoring [UTS #10, Section 8],
      which includes the root collation
      of the Common Locale Data Repository,
      on which ICU and ICU4X build their collation;
      searching and matching [UTS #10, Section 11];
      the option Shift-Trimmed, which UCA 18.0 removed;
      and the data file @('decomps.txt'),
      which lists the decompositions from which the DUCET is built."))

   (xdoc::h3 "Programming languages")
   (xdoc::p
    "For each language below there are three questions,
     each answered from the specification named:")
   (xdoc::ol
    (xdoc::li
     "The lexical rules:
      what the rules for the text of a program take from Unicode.")
    (xdoc::li
     "The operations:
      what the characters and the strings of the language,
      and its own operations on them, take from Unicode.
      The conversion of a string to upper case is one.")
    (xdoc::li
     "The Unicode library:
      what the library that the language gives its programmers
      for Unicode has, when there is one."))
   (xdoc::p
    "To each we say whether this library models all of it.
     `Sufficient' means that what is taken from Unicode
     can be defined from the functions of this library, with nothing added;
     where that is not so, we say what is missing.
     It does not mean that the library has a lexer for the language,
     or a model of its operations or of its Unicode library.
     The second and the third answer say how far this library
     can be the specification against which
     an implementation of those operations, or of that library,
     is proved correct.
     The specifications were read in November and December 2026.")
   (xdoc::p
    "An implementation of a language
     uses one version of Unicode.
     The library has the versions listed in @(see versions);
     an implementation that uses an earlier version
     is not covered, whatever properties it uses.")
   (xdoc::p
    "[UAX #44, Section 5.9.1] does not say which strings are numerals
     for the values of the numeric properties
     (see @(see numeric-value-matching)).
     Perl 5.38 does not read them as this library does:
     for the class of the code points with a combining class,
     it accepts a plus sign, a space before the number
     and an underscore between digits, which are not numerals here,
     and it does not accept @('230.0') or @('460/2') for the class 230,
     which are numerals here;
     it accepts the numbers of the lines of @('PropertyValueAliases.txt')
     only, where this library has every number from 0 to 254.
     The file @('README.md') has the comparison.")
   (xdoc::p
    "Perl 5.38 has the class of a name, @('\\p{na=...}'),
     for the names and their aliases,
     and not for the labels of the code points without names
     nor for @('Name_Alias') as a property of its own,
     which [UTS #18, Section 2.5] and this library have.
     It reads a name loosely as this library does,
     but where an underscore is next to a hyphen
     that is not between two letters:
     it takes @('TIBETAN_LETTER_-A') for U+0F68 TIBETAN LETTER A,
     and this library, like Perl when the name is written with spaces,
     for U+0F60 TIBETAN LETTER -A.
     The file @('README.md') has the comparison.")
   (xdoc::p
    "[UTS #18] does not say which match a regular expression finds
     when it matches several stretches of a text.
     For this the library has three orders of the matches,
     each with a name (see @(see regular-expression-match-orders)).
     Their first match was compared with that of eight implementations,
     of languages that are assessed below and of others,
     on the random regular expressions and texts
     that the file @('README.md') describes.
     The first match of Perl 5.38, of PCRE2 10.42 and 10.47,
     and of the module @('re') of Python 3.13,
     is that of the @(':ending') order on every text of the comparison.
     That of the class @('java.util.regex.Pattern') in OpenJDK 21
     and that of Ruby 3.3 are that of the @(':ending') order too,
     but for some repetitions with a least number of two or more
     of a part that can match the empty stretch.
     The first match of JavaScript, in Node 22,
     is that of the @(':rejecting') order on every text of the comparison.
     The rule of that order for a repetition is from [ECMA-262],
     the specification of that language:
     once the least number of repetitions is made,
     a repetition that matches the empty stretch is not taken,
     and this holds of an optional part too.
     The first match of the package @('regexp') of Go 1.24
     and that of the Rust crate @('regex')
     are that of the @(':passing') order on more of the texts
     than that of either of the two others,
     and on all of them for none.
     Where no repetition, with numbers or not, is on a part
     that can match the empty stretch,
     the three orders are the same order, by a theorem
     (see @(tsee regular-expression-repeated-parts-nonempty-p)),
     and the eight implementations have the first match of that order
     on every such text of the comparison.")
   (xdoc::p
    "[UTS #18] does not say either how a matcher goes
     from a match to the next one when it lists the matches of a text.
     For this the library has three iterations, each with a name
     (see @(see regular-expression-match-iterations)),
     which differ where a match is empty.
     The lists of the same eight implementations were compared with them,
     on random regular expressions and texts
     that the file @('README.md') describes.
     Where no repetition is on a part that can match the empty stretch,
     so that the three orders are the same,
     Perl, PCRE2 through the function @('preg_match_all') of PHP,
     and the function @('finditer') of Python
     have the list of the @(':retrying') iteration on every text;
     the method @('find') of Java, the method @('scan') of Ruby
     and the method @('matchAll') of JavaScript
     have that of the @(':advancing') iteration;
     and the method @('FindAllStringIndex') of Go
     and the method @('find_iter') of the Rust crate @('regex')
     have that of the @(':skipping') iteration.
     For the other regular expressions each has the list
     of that iteration in the order of its first match,
     on every text for PCRE2 and for JavaScript
     and on all but a few for the others.
     The @(':retrying') iteration uses the order of the matches
     beyond the first match, which the comparison of the first matches
     does not see: for a few repetitions with numbers of a part
     that can match the empty stretch,
     Perl and Python do not have the second match
     of the @(':ending') order.")
   (xdoc::p
    "[UTS #18] says nothing about the groups of a regular expression.
     For each of the three orders the library has the stretches
     that the groups match
     (see @(see regular-expression-ordered-captures)),
     with two rules for a group in a repeated part:
     the capture of the group stays until the group matches again,
     or each repetition starts without it.
     The stretches were compared with those of four implementations,
     on random regular expressions with groups
     that the file @('README.md') describes.
     JavaScript, in Node 22, has the first match
     and the stretches of the @(':rejecting') order,
     whose rule is the second one and is from [ECMA-262],
     on every text of the comparison.
     PCRE2 10.42 and 10.47 have those of the @(':ending') order,
     whose rule is the first one, on every text but two,
     in which PCRE2 finds no match:
     it takes a regular expression that starts with a choice
     repeated zero times as one that matches at the start of the text only,
     when the second alternative of the choice
     starts with the start of the text.
     The module @('re') of Python 3.13 has those of the @(':ending') order
     on all but 7 of the 160,000 texts.
     In those, the first repetition of a part
     that is repeated once or more matches the empty stretch:
     the repetition goes on in Python,
     and it ends in PCRE2 and in the @(':ending') order.
     Perl 5.38 has the first match of the @(':ending') order
     on every text, and other stretches on about one text in a hundred:
     it keeps the capture of a group across the repetitions
     in some regular expressions and not in others,
     and the library has no model of that.")

   (xdoc::h4 "C")
   (xdoc::ul
    (xdoc::li
     (xdoc::b "Lexical rules: sufficient.")
     " In C23 [ISO/IEC 9899:2024, Section 6.4.3.1],
      the first character of an identifier
      has @('XID_Start') or is the underscore,
      the other characters have @('XID_Continue'),
      and an identifier must be in Normalization Form C;
      whether the dollar sign is allowed
      is left to the implementation.
      See @(tsee xid-start-p), @(tsee xid-continue-p),
      @(tsee optional-start-p) and @(tsee nfc-memberp).
      These are the identifiers that are allowed
      under requirement UAX31-R6 of [UAX #31] with that form,
      for the default classes with the underscore added to @('Start'):
      see @(tsee filtered-normalized-identifier-p)
      and @(tsee identifier-classes-add).
      The character constants and string literals
      with the prefix @('u') are made of code units of type @('char16_t'),
      encoded in UTF-16,
      and those with the prefix @('U') of code units of type @('char32_t'),
      encoded in UTF-32
      [ISO/IEC 9899:2024, Sections 6.4.5.5 and 6.4.6].
      The macros @('__STDC_UTF_16__') and @('__STDC_UTF_32__')
      are always defined, as 1, to indicate
      that values of type @('char16_t') are encoded in UTF-16
      and values of type @('char32_t') in UTF-32
      [ISO/IEC 9899:2024, Section 6.10.10.2].
      These requirements are the ones proposed in WG14 N2728.
      See @(see utf-16) and @(see utf-32).")
    (xdoc::li
     (xdoc::b "Operations: sufficient.")
     " What the standard takes from Unicode
      for its characters and strings is the three encoding forms.
      Besides the literals above,
      those with the prefix @('u8') are made of
      code units of type @('char8_t'), encoded in UTF-8;
      and the header @('<uchar.h>') has six functions
      that convert between the multibyte characters of the current locale
      and UTF-8, UTF-16 and UTF-32:
      @('mbrtoc8'), @('c8rtomb'), @('mbrtoc16'), @('c16rtomb'),
      @('mbrtoc32') and @('c32rtomb')
      [ISO/IEC 9899:2024, `Unicode utilities'].
      See @(see utf-8-substitution), @(see utf-16) and @(see utf-32).
      The standard defines no operation by a property of Unicode.
      Its functions that classify wide characters
      and that convert their case,
      such as @('iswalpha') and @('towupper') of the header @('<wctype.h>'),
      go by the current locale,
      and the standard does not relate the sets of characters of a locale
      to the properties of Unicode.")
    (xdoc::li
     (xdoc::b "Unicode library: the standard has none;
               not sufficient for ICU.")
     " A program in C that needs more of Unicode
      uses a library that is not part of the language.
      The one of the Unicode Consortium is ICU,
      whose part for C and C++ is called ICU4C.
      Of what ICU takes from the Unicode specifications, this library has
      the four normalization forms and @('NFKC_Casefold');
      the case mappings, case conversions and case foldings,
      with those that the Unicode Character Database
      tailors for Lithuanian, Turkish and Azerbaijani
      (see @(see tailored-case-conversions)
      and @(see turkic-case-folding));
      the bidirectional algorithm;
      the grapheme clusters, the words and the sentences of [UAX #29];
      the break opportunities of [UAX #14]
      that its line break iterator gives for the root locale,
      apart from the scripts of the class @('SA'),
      whose characters the rules of ICU hand to a dictionary;
      the names of the characters and their aliases;
      ToUnicode and ToASCII of [UTS #46],
      with the options of its test file,
      except that ICU records an error for ToUnicode
      of a domain name with an empty label
      that is not its last label after a full stop,
      as the test file does (see @(tsee idna-x4_2-p)),
      and none for ToASCII of a domain name
      whose only error is that it ends with a full stop,
      for which the test file records one;
      the three encoding forms;
      of its checks for strings that look alike [UTS #39],
      the skeleton, the restriction levels
      and the detection of mixed numbers;
      the properties that are listed under `What is modeled',
      with the six properties of its own that are listed there;
      and, of its regular expressions,
      the classes for a word character, a digit and a white space
      character, which are the compatibility properties
      @('word'), @('digit') and @('space') of [UTS #18, Annex C],
      the class for a horizontal white space character,
      which is @('blank'),
      the newline sequences of [UTS #18, Section 1.6],
      and the closure of a set of characters
      under simple case folding
      (see @(see compatibility-properties),
      @(see line-boundaries) and @(tsee ranges-simple-case-closure)).
      It does not have the collation of ICU,
      which is the root collation of the Common Locale Data Repository,
      a tailoring of the DUCET [UTS #10, Section 6.5],
      with the tailorings of the locales
      (the library has the Unicode Collation Algorithm with the DUCET:
      see @(see collation)),
      the syntax of its regular expressions
      (the library has an abstract syntax and the matching:
      see @(see regular-expressions)),
      the case conversions that ICU tailors for other languages
      (ICU 78.3 does for Greek, Dutch and Armenian),
      nor the other properties.
      ICU and ICU4X differ on the conversion to titlecase,
      in Turkish and Azerbaijani, of a word that starts with
      U+0049 LATIN CAPITAL LETTER I and U+0307 COMBINING DOT ABOVE,
      which is canonically equivalent to the same word written with
      U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE:
      ICU 76.1, 77.1, 78.3 and 79.1 remove the dot,
      as the rule of [Unicode, Section 3.13.2] does
      (see @(tsee to-titlecase-for-language)),
      and ICU4X keeps it (see @(tsee icu-titlecase-segment)).
      This library has both.
      On the Turkish name of Istanbul,
      the titlecases of the two spellings are canonically equivalent
      by the rule of ICU4X and not by that of [Unicode]
      (see @(see icu-case-conversion-examples)).
      ICU takes its rules for boundaries, and much else,
      such as the formats of dates and of numbers,
      from the Common Locale Data Repository
      and not from the Unicode Standard;
      none of that is in this library."))

   (xdoc::h4 "Java")
   (xdoc::ul
    (xdoc::li
     (xdoc::b "Lexical rules: sufficient.")
     " The Java Language Specification, Java SE 25 Edition,
      represents the text of a program
      as a sequence of UTF-16 code units [Section 3.1],
      and a Unicode escape @('\\uXXXX') denotes one code unit
      [Sections 3.2 and 3.3],
      so a supplementary character in an identifier
      is written as two escapes,
      a high surrogate followed by a low surrogate [Section 3.8],
      and a character literal is one code unit [Section 3.10.4].
      See @(see utf-16):
      @(tsee utf-16-decode) gives the code points of code units,
      combining each surrogate pair.
      The specification [Section 3.8]
      defines the characters of identifiers
      by two methods of the class @('Character'),
      which are defined by the general category of a character:
      letters, letter numbers, currency symbols
      and connector punctuation can start an identifier,
      and decimal digits, combining marks
      and certain control and format characters, which are ignored,
      can also be in the rest of it.
      Identifiers are not normalized.
      See @(tsee code-point-general-category).")
    (xdoc::li
     (xdoc::b "Operations: sufficient.")
     " The classes @('Character') and @('String')
      of the package @('java.lang')
      [Java SE 25 API Specification]
      are based on Unicode 16.0.
      A string is a sequence of UTF-16 code units,
      in which a surrogate need not be paired,
      and strings are compared code unit by code unit:
      see @(see utf-16).
      The tests of a character are defined
      by its general category
      (@('isLetter'), @('isDigit'), @('isTitleCase'),
      @('isSpaceChar'), and @('isWhitespace') with a list of code points);
      by its general category with the properties
      @('Other_Lowercase'), @('Other_Uppercase') and @('Other_Alphabetic')
      (@('isLowerCase'), @('isUpperCase') and @('isAlphabetic'));
      by its general category with the properties
      @('Other_ID_Start') and @('Other_ID_Continue')
      (@('isUnicodeIdentifierStart') and @('isUnicodeIdentifierPart'),
      whose documentation gives them as a profile of [UAX #31]:
      @('Start') is @('ID_Start') with U+2E2F VERTICAL TILDE,
      which @('ID_Start') leaves out (see @(see id-relations)),
      and @('Continue') is that, @('ID_Continue')
      and the characters that @('isIdentifierIgnorable') takes;
      see @(tsee id-identifier-classes)
      and @(tsee identifier-classes-add));
      and by the six emoji properties.
      See @(tsee code-point-general-category),
      @(see lowercase), @(see uppercase), @(see alphabetic),
      @(see id-properties) and @(see emoji).
      The conversions of the case of a character
      are the simple case mappings
      (see @(tsee simple-lowercase-mapping),
      @(tsee simple-uppercase-mapping)
      and @(tsee simple-titlecase-mapping)),
      and two strings are equal ignoring case
      (@('equalsIgnoreCase')) when their code points are equal
      after the simple uppercase mapping
      followed by the simple lowercase mapping:
      see @(tsee to-simple-lowercase-of-uppercase),
      and @(see case-folding-by-case-mappings-theorems)
      for the strings on which that is
      the simple caseless match of Unicode.
      Other methods give the general category, the bidirectional class,
      the script and the block of a character,
      its name, the value of a decimal digit,
      and whether it is mirrored (@('isMirrored')):
      see @(tsee code-point-bidi-class), @(tsee code-point-script),
      @(tsee code-point-block), @(tsee code-point-name),
      @(tsee decimal-digit-value) and @(tsee bidi-mirrored-p).
      The method @('getNumericValue') gives the @('Numeric_Value')
      of a character when it is a whole number that is not negative
      (see @(tsee code-point-numeric-value)),
      and values of its own, from 10 to 35,
      to the Latin letters and to their fullwidth forms.
      The method @('isIdeographic') gives the property @('Ideographic')
      (see @(tsee ideographic-p)).
      The conversions of a string to upper and to lower case
      follow the rules of a locale,
      and the documentation says that the case mapping
      is based on the Unicode Standard;
      it gives examples for Turkish.
      The library has the conversions that are not tailored
      (see @(tsee to-uppercase) and @(tsee to-lowercase))
      and those of the three languages
      for which the Unicode Character Database has rules,
      Lithuanian, Turkish and Azerbaijani
      (see @(tsee to-uppercase-for-language)
      and @(tsee to-lowercase-for-language)).")
    (xdoc::li
     (xdoc::b "Unicode library: sufficient for normalization,
               for grapheme clusters and for the bidirectional algorithm;
               not for the collation of a locale, for domain names
               and for regular expressions.")
     " The platform has classes for some algorithms of Unicode
      [Java SE 25 API Specification].
      The class @('java.text.Normalizer') has
      the four normalization forms of [UAX #15]
      and the test that a text is in a form:
      see @(see normalization).
      The character instance of @('java.text.BreakIterator')
      finds the extended grapheme clusters of [UAX #29]
      (see @(tsee grapheme-clusters));
      its instances for words, sentences and lines depend on a locale,
      and the documentation does not relate them
      to [UAX #29] or to [UAX #14].
      The class @('java.text.Bidi') implements
      the Unicode Bidirectional Algorithm:
      it gives the levels of the characters of a paragraph,
      and reorders by levels
      (see @(tsee bidi-levels) and @(tsee bidi-display-order)).
      The class @('java.text.Collator') compares strings
      by the rules of a locale, which are not modeled;
      the library has the Unicode Collation Algorithm with the DUCET
      (see @(see collation)).
      The class @('java.net.IDN') converts domain names
      by RFC 3490 on Unicode 3.2,
      which is neither modeled nor a supported version.
      The class @('java.util.regex.Pattern') says that it conforms
      to Level 1 of [UTS #18] and to two requirements of its Level 2;
      the library has an abstract syntax of regular expressions
      and their matching (see @(see regular-expressions)),
      and not the syntax of the patterns of this class.
      It has what the patterns can name:
      the general categories, the scripts, the blocks,
      the names of the characters,
      the binary properties that the documentation lists,
      the extended grapheme clusters,
      and canonical equivalence (see @(tsee canonical-equivalent-p)).
      It also has the classes of characters of the patterns.
      With the flag @('UNICODE_CHARACTER_CLASS'),
      the documentation defines the POSIX classes
      and the classes for a digit, a white space character
      and a word character
      as the compatibility properties of [UTS #18, Annex C],
      in the Standard variant
      (see @(tsee has-compatibility-property-p));
      without the flag, they are the ASCII characters
      of the POSIX Compatible variant
      (see @(tsee compatibility-property-ascii-ranges)).
      The linebreak matcher matches
      the newline sequences of [UTS #18, Section 1.6]
      (see @(tsee newline-sequence-length)).
      The class for a horizontal white space character
      is @('blank') with U+180E MONGOLIAN VOWEL SEPARATOR.
      One of the binary properties is named @('Hex_Digit');
      in OpenJDK 21 a pattern for it matches every decimal digit
      as well as the characters of the property
      (see @(tsee hex-digit-p)):
      what it matches is the compatibility property @('xdigit').
      And in OpenJDK 21 the matching without regard to case,
      with the flags @('CASE_INSENSITIVE') and @('UNICODE_CASE'),
      is not that of [UTS #18, RL1.5]
      (see @(tsee simple-case-equivalent-p)) for six code points:
      the letters I and i match U+0130 and U+0131,
      and the pattern U+00DF does not match U+1E9E,
      although the pattern U+1E9E matches U+00DF.
      And in OpenJDK 21 a repetition with a least number of two or more
      tries no further repetition after one
      that matched the empty stretch:
      @('(?:a|^){2}b') finds no match in the text @('ab'),
      where @('(?:a|^)(?:a|^)b') finds one.
      The repetitions with numbers of this library are made of copies
      (see @(see regular-expression-repetitions)),
      and find it.
      The file @('README.md') describes the three."))

   (xdoc::h4 "Python")
   (xdoc::ul
    (xdoc::li
     (xdoc::b "Lexical rules: sufficient.")
     " In Python 3 [The Python Language Reference, `Lexical analysis'],
      a name starts with a character that has @('XID_Start')
      or with the underscore,
      and continues with characters that have @('XID_Continue');
      names are converted to Normalization Form KC
      and compared in that form.
      See @(tsee xid-start-p), @(tsee xid-continue-p) and @(tsee nfkc).
      The names are the identifiers of [UAX #31]
      for the default classes with the underscore added to @('Start')
      (see @(tsee identifier-syntax-p) and @(tsee identifier-classes-add)),
      and their comparison is requirement UAX31-R4 with that form
      (see @(tsee equivalent-normalized-identifiers-p)).
      The reference also gives formulas for the two sets:
      from the letters, the letter numbers
      and the characters of @('Other_ID_Start'),
      and for the second set also the nonspacing and spacing marks,
      the decimal digits, the connector punctuation
      and @('Other_ID_Continue'),
      it removes the characters whose form in NFKC
      is not made of such characters.
      That is how @('XID_Start') and @('XID_Continue')
      come from @('ID_Start') and @('ID_Continue')
      (see @(see xid-derivation)).
      But the formulas of the reference do not leave out
      the characters of @('Pattern_Syntax'), as @('ID_Start') does,
      and so they keep U+2E2F VERTICAL TILDE
      (see @(see id-relations)),
      which does not have @('XID_Start');
      the implementation CPython 3.13 does not take it in a name.
      In a string literal, the escape sequence @('\\N{name}')
      denotes the character with that name,
      and the name can be an alias of the name of the character.
      See @(tsee name-or-alias-code-point).
      The reference does not say
      if the case of the letters of the name matters.
      The implementation CPython (versions 3.13 to 3.15)
      takes the name with its letters in either case,
      and otherwise only as it is written
      in the Unicode Character Database, with every space and hyphen.
      So a model of that implementation
      puts the letters of the name in upper case
      before it calls that function.
      The loose matching of @(tsee loose-name-or-alias-code-point)
      accepts more names than that implementation does.")
    (xdoc::li
     (xdoc::b "Operations: sufficient.")
     " A string is a sequence of code points,
      surrogates among them
      [The Python Standard Library, version 3.15, `Built-in Types'].
      Its conversions to lower and to upper case
      are the default case conversions of [Unicode, Section 3.13.2],
      and @('str.casefold') is the default case folding
      of [Unicode, Section 3.13.3]:
      see @(tsee to-lowercase), @(tsee to-uppercase)
      and @(tsee to-casefold).
      The methods @('capitalize'), @('title') and @('swapcase'),
      with the tests @('islower'), @('isupper') and @('istitle'),
      go by the cased characters and by the case mappings,
      with words that are runs of letters and not those of [UAX #29]:
      see @(see cased), @(see lowercase), @(see uppercase)
      and @(see case-mappings).
      The tests @('isalpha'), @('isdecimal') and @('isprintable')
      are defined by the general category,
      and @('isspace') by the general category
      and three bidirectional classes:
      see @(tsee code-point-general-category)
      and @(tsee code-point-bidi-class).
      The test @('isidentifier') is that of the names above.
      The codecs for UTF-8, UTF-16 and UTF-32
      are the three encoding forms and the encoding schemes:
      see @(see utf-8-substitution), @(see utf-16), @(see utf-32)
      and @(see encoding-schemes).
      Two tests are defined by the @('Numeric_Type'):
      @('isdigit') takes the values @('Decimal') and @('Digit'),
      and @('isnumeric') takes those two and @('Numeric');
      @('isalnum') is defined from them,
      from @('isalpha') and from @('isdecimal').
      See @(tsee code-point-numeric-type).
      The module @('re') has three classes of characters
      for the patterns that are strings.
      The class for a digit matches the decimal digits,
      which are the compatibility property @('digit')
      of [UTS #18, Annex C] in its Standard variant
      (see @(tsee has-compatibility-property-p)).
      The class for a white space character
      matches the characters of @('isspace'),
      which are those that have @('White_Space')
      and the four from U+001C to U+001F.
      The class for a word character
      matches the characters of @('isalnum') and the underscore:
      the letters and the characters
      whose @('Numeric_Type') is not @('None').
      It is not the compatibility property @('word'),
      which has the marks.
      In Python 3.13 the assertion for a position
      that is not a word boundary does not hold in the empty text;
      the documentation of Python 3.14 says
      that it holds there from that version,
      as it does in this library
      (see @(tsee regular-expression-not-class-boundary)).")
    (xdoc::li
     (xdoc::b "Unicode library: sufficient,
               but for the database of an earlier version.")
     " The module @('unicodedata')
      [The Python Standard Library, version 3.15]
      has the Unicode Character Database of Unicode 17.0.0.
      The library has what these functions of the module give:
      @('name') and @('lookup'), for the names, their aliases
      and the names of sequences
      (see @(tsee code-point-name), @(tsee name-or-alias-code-point)
      and @(tsee named-sequence-code-points));
      @('category'), @('bidirectional'), @('combining'),
      @('east_asian_width') and @('block')
      (see @(tsee code-point-general-category),
      @(tsee code-point-bidi-class), @(tsee canonical-combining-class),
      @(tsee code-point-east-asian-width) and @(tsee code-point-block));
      @('decimal'), @('digit') and @('numeric')
      (see @(tsee decimal-digit-value)
      and @(tsee code-point-numeric-value):
      the second gives the value of a character
      whose @('Numeric_Type') is @('Decimal') or @('Digit'),
      and the third gives the value as a floating-point number,
      where the library has the rational number);
      @('mirrored') (see @(tsee bidi-mirrored-p));
      @('decomposition'), which gives the decomposition mapping
      after the tag of a compatibility mapping, such as @('<font>')
      (see @(tsee decomposition-mapping),
      @(tsee code-point-decomposition-type)
      and @(tsee decomposition-type-tag));
      @('isxidstart') and @('isxidcontinue');
      @('grapheme_cluster_break'), @('indic_conjunct_break')
      and @('extended_pictographic')
      (see @(tsee code-point-grapheme-cluster-break),
      @(tsee code-point-indic-conjunct-break)
      and @(tsee extended-pictographic-p));
      @('normalize') and @('is_normalized') (see @(see normalization));
      and @('iter_graphemes'), which gives
      the extended grapheme clusters of [UAX #29]
      (see @(tsee grapheme-clusters)).
      The object @('ucd_3_2_0') of the module
      has the database of Unicode 3.2,
      which is not a supported version."))

   (xdoc::h4 "Rust")
   (xdoc::ul
    (xdoc::li
     (xdoc::b "Lexical rules: sufficient,
               also for the warnings about identifiers.")
     " In Rust [The Rust Reference, `Identifiers' and `Whitespace'],
      an identifier starts with a character that has @('XID_Start')
      or with the underscore,
      and continues with characters that have @('XID_Continue'),
      except that the two join controls are not allowed;
      identifiers are converted to Normalization Form C
      and compared in that form;
      and white space is the characters
      that have @('Pattern_White_Space').
      See @(tsee xid-start-p), @(tsee xid-continue-p),
      @(tsee join-control-p), @(tsee nfc)
      and @(tsee pattern-white-space-p).
      The reference states the profile of [UAX #31]
      that adds the underscore to @('Start');
      that profile and the removal of the two join controls
      are written with @(tsee identifier-classes-add)
      and @(tsee identifier-classes-remove),
      and the comparison is requirement UAX31-R4 with that form
      (see @(tsee equivalent-normalized-identifiers-p)).
      The warnings of the Rust compiler
      about uncommon characters in identifiers
      and about identifiers that can be confused with each other
      rely on the identifier status and type and on the skeleton
      of [UTS #39]:
      see @(see identifier-status) and @(see confusable-detection).
      Its warning about identifiers that mix scripts
      relies on the augmented script sets of [UTS #39]
      (see @(see mixed-script-detection)),
      as the crate @('unicode-security') computes them,
      without the writing system @('Hntl'),
      which the specification adds from Unicode 18.0.0 on;
      and on a set of characters that the crate
      derives from the confusables, the identifier status and the scripts
      by rules of its own,
      which is here (see @(see potential-mixed-script-confusables)).
      The compiler lays out its error messages
      by the widths of characters in columns
      (the function @('char_width') of its crate @('rustc_span')):
      a tab takes four columns, some control characters one,
      and every other character the width that
      the crate @('unicode-width') gives outside an East Asian context,
      or one column if that crate gives none,
      and those widths are here (see @(tsee code-point-display-width)).")
    (xdoc::li
     (xdoc::b "Operations: sufficient.")
     " A character is a Unicode scalar value,
      and a string is well-formed UTF-8
      [The Rust Standard Library, `char' and `str']:
      see @(tsee scalar-value-p) and @(tsee utf-8-well-formed-p).
      The test for white space in a character
      is the property @('White_Space')
      [The Rust Standard Library, `char::is_whitespace'],
      which is here (see @(tsee white-space-p)).
      The tests for letters and for letter case
      are the properties @('Alphabetic'), @('Lowercase')
      and @('Uppercase')
      [The Rust Standard Library, `char::is_alphabetic',
      `char::is_lowercase' and `char::is_uppercase'],
      which are here (see @(tsee alphabetic-p), @(tsee lowercase-p)
      and @(tsee uppercase-p)),
      and so are the general categories of numbers and of controls
      that the tests @('char::is_numeric') and @('char::is_control') use.
      The conversions of the case of a character
      are the full case mappings, without tailoring
      [The Rust Standard Library, `char::to_lowercase'
      and `char::to_uppercase'],
      which are here (see @(tsee lowercase-mapping)
      and @(tsee uppercase-mapping)),
      and the conversions of the case of a string
      are toLowercase, with the casing context @('Final_Sigma'),
      and toUppercase
      [The Rust Standard Library, `str::to_lowercase'
      and `str::to_uppercase'],
      which are here (see @(tsee to-lowercase) and @(tsee to-uppercase)).
      The lossy decoding of UTF-8
      [The Rust Standard Library, `String::from_utf8_lossy']
      replaces each maximal subpart of an ill-formed sequence by U+FFFD
      [Unicode, Section 3.9.6], which is here
      (see @(tsee utf-8-decode));
      and the conversions to and from UTF-16 are here
      (see @(see utf-16)).
      The test for an offset at which a string can be cut
      [The Rust Standard Library, `str::is_char_boundary']
      is here (see @(tsee utf-8-code-point-boundary-p)).
      The characters that the debugging form of a string or of a character
      writes as escapes
      [The Rust Standard Library, `char::escape_debug']
      are not listed in that documentation;
      the ones that the standard library of Rust 1.97.0 escapes
      are those of @(tsee escaped-code-point-p)
      in Unicode 17.0.0, the version of that release
      (see @(see escaped-code-points)).
      The same holds of what is only in the nightly builds:
      the titlecase mapping of a character
      [The Rust Standard Library, `char::to_titlecase']
      (see @(tsee titlecase-mapping));
      its case folding
      [The Rust Standard Library, `char::to_casefold_unnormalized'],
      which is @('Case_Folding'), without normalization
      (see @(tsee full-case-folding));
      and the tests for the properties
      @('Cased'), @('Case_Ignorable')
      and @('Default_Ignorable_Code_Point')
      (see @(tsee cased-p), @(tsee case-ignorable-p)
      and @(tsee default-ignorable-p)).")
    (xdoc::li
     (xdoc::b "Unicode library: the standard library has no more;
               sufficient for some crates, not for others.")
     " The standard library says that it does not provide
      the grapheme clusters, and refers to other crates
      [The Rust Standard Library, `str'].
      The crates of the organization @('unicode-rs') are among them.
      The library has what these take from Unicode:
      @('unicode-normalization') [UAX #15]
      (see @(see normalization) and @(see stream-safe));
      the grapheme clusters, the words and the sentences of
      @('unicode-segmentation') [UAX #29]
      (see @(tsee grapheme-clusters), @(tsee words)
      and @(tsee sentences));
      @('unicode-xid'); @('unicode-script') (see @(see scripts));
      @('unicode-security') [UTS #39], with the remarks above;
      the general category and the emoji properties
      of @('unicode-properties');
      @('unicode-charname') (see @(see names));
      and @('caseless') (see @(see caseless-matching)).
      The crate @('unicode-bidi') gives the levels of a line
      of a paragraph, which are here
      (see @(tsee bidi-levels-of-line));
      the crate @('regex') has classes for names of properties
      and of their values:
      the general categories, the scripts, the ages,
      binary properties,
      and the values of @('Grapheme_Cluster_Break'), @('Word_Break')
      and @('Sentence_Break').
      Every such name that the crate accepts,
      among the names of the files of aliases,
      is a name here with the same code points,
      in the comparison that the file @('README.md') describes
      (see @(see property-classes));
      the library accepts more names than the crate.
      For its regular expressions the library has
      an abstract syntax and the matching
      (see @(see regular-expressions)), not the syntax of the crate.
      The crate does not follow [UTS #18] in everything,
      so the definitions of this library that formalize [UTS #18]
      are not, alone, what it can be verified against.
      Its documentation says that it meets
      most of the requirements of Level 1;
      its lines end with U+000A only, or with U+000D U+000A,
      U+000D or U+000A, which is fewer line terminators
      than [UTS #18, Section 1.6] has
      (see @(see regular-expression-line-variants)).
      Its classes for a word character, a digit
      and a white space character
      are the compatibility properties @('word'), @('digit')
      and @('space') in the Standard variant,
      and its classes such as @('[[:alpha:]]')
      are among the ASCII characters only.
      Where [UTS #18] says nothing, the crate has to choose:
      which match a search finds,
      and which stretches its groups have.
      The definitions of this library for these
      (see @(see regular-expression-match-order)
      and @(see regular-expression-captures))
      give what the crate gives,
      on the random regular expressions and texts of the comparison
      that the file @('README.md') describes,
      when no repetition repeats a part
      that can match the empty stretch
      (see @(tsee regular-expression-repetitions-nonempty-p)).
      For the other regular expressions they are not
      a sufficient model of the crate:
      the two agree on most of the texts of the comparison
      and not on all.
      The two other orders of the library,
      which have the names @(':ending') and @(':rejecting')
      (see @(see regular-expression-match-orders)),
      agree with the crate on fewer of those texts.
      In the text @('ab'), the crate finds the match from 0 to 1
      of @('(?:a*b??)+'), and this library the one from 0 to 2.
      A model of the crate for those would follow
      the automaton that the crate builds;
      the library does not have one.
      The method @('find_iter') of the crate lists the matches
      of a text as the @(':skipping') iteration does
      (see @(see regular-expression-match-iterations)).
      The repetitions of the crate, greedy and lazy,
      with and without numbers,
      are built as those of @(see regular-expression-repetitions);
      and the crate @('cesu8') converts to and from CESU-8,
      which is here (see @(see cesu-8)),
      without the variant of the Java language
      that the crate also has.
      It has the widths of characters and of strings
      of @('unicode-width')
      (see @(see display-width) and @(see display-width-of-strings)),
      by the second of which the formatter @('rustfmt')
      measures its lines.
      The crate @('icu') of the project ICU4X
      has normalization, case mappings, properties,
      the segmentation of text and collation,
      and components that follow
      the Common Locale Data Repository.
      This library has every property
      of its component @('properties'), in its version 2.4.0,
      with the names of the values of the properties
      and their matching, exact and loose
      (see @(see property-aliases)).
      The loose matching of that component has no rule
      for an initial @('is'): it is
      @(tsee property-value-with-alias-key).
      It has every operation of its component @('casemap'),
      in its versions 2.3.0 and 2.4.0:
      the conversions of strings to uppercase and to lowercase
      for a language, the titlecase of a segment,
      the case foldings, the simple case mappings
      and the case closures
      (see @(see icu-case-conversions), @(see case-folding)
      and @(see turkic-case-folding)).
      Its conversion to titlecase differs from that of ICU
      in Turkish and Azerbaijani, as said under C.
      The constructors of its line segmenter that its feature
      @('unstable') provides give the break opportunities
      of [UAX #14] for the version of Unicode of its data,
      17.0.0 in its version 2.3.0 and 18.0.0 in its version 2.4.0,
      apart from the scripts of the class @('SA'),
      for which it has dictionaries and models;
      this library has them (see @(see line-breaking)).
      Its other constructors follow the rules
      of the revision of [UAX #14] for Unicode 15.1.0,
      as its documentation says.
      For the rest, what is said of ICU under C holds of it."))

   (xdoc::h4 "Scheme")
   (xdoc::ul
    (xdoc::li
     (xdoc::b "Lexical rules: sufficient.")
     " In Scheme as its sixth revised report defines it
      [R6RS, Section 4.2],
      the characters above U+007F that can be in an identifier,
      and the characters that are white space,
      are defined by lists of general categories.
      Identifiers are not normalized.
      See @(tsee code-point-general-category).")
    (xdoc::li
     (xdoc::b "Operations: sufficient.")
     " A character is a Unicode scalar value
      and a string is a sequence of characters;
      characters are compared by their scalar values,
      and strings character by character
      [R6RS, Sections 11.11 and 11.12].
      See @(tsee scalar-value-p).")
    (xdoc::li
     (xdoc::b "Unicode library: sufficient.")
     " The library @('(rnrs unicode (6))')
      [R6RS, Standard Libraries, Chapter 1]
      converts the case of a character by the simple case mappings,
      and folds it by the simple uppercase mapping
      followed by the simple lowercase mapping,
      except for U+0130 and U+0131, which it leaves as they are:
      see @(tsee simple-uppercase-mapping),
      @(tsee simple-lowercase-mapping)
      and @(tsee simple-lowercase-of-uppercase).
      Those two code points are the first two
      of the code points on which the two mappings in a row
      and the simple case folding do not agree:
      see @(tsee simple-lowercase-of-uppercase-exceptions).
      Its tests of a character are the properties
      @('Alphabetic'), @('White_Space'),
      @('Uppercase') and @('Lowercase'),
      and the general category:
      see @(tsee alphabetic-p), @(tsee white-space-p),
      @(tsee uppercase-p), @(tsee lowercase-p)
      and @(tsee code-point-general-category).
      Its conversions of the case of a string
      are those of Unicode that are not tailored,
      with the lowercase of a final sigma,
      with the words of [UAX #29] for the conversion to title case,
      and with the full case folding:
      see @(see case-conversions), @(tsee words) and @(tsee to-casefold).
      It has the four normalization forms (see @(see normalization)).
      The report says that @('char-numeric?') holds of a character
      that has the Unicode property `Numeric'.
      No property has that name.
      The library has what it can mean:
      a @('Numeric_Type') other than @('None'),
      the value @('Numeric') of that property,
      or a general category of numbers
      (see @(tsee code-point-numeric-type)).
      The library @('(rnrs bytevectors (6))')
      [R6RS, Standard Libraries, Chapter 2]
      converts strings to and from UTF-8, UTF-16 and UTF-32,
      with a byte order mark for the last two:
      see @(see utf-8-substitution), @(see utf-16), @(see utf-32)
      and @(see encoding-schemes)."))

   (xdoc::h4 "Remora")
   (xdoc::ul
    (xdoc::li
     (xdoc::b "Lexical rules: sufficient.")
     " The lexical syntax of Remora,
      as specified in the document
      `Unicode in the lexical syntax of Remora',
      takes from Unicode, among other things,
      the general category, the default ignorable code points,
      the variation selectors, the join controls,
      the bidirectional controls and classes, Normalization Form C,
      the identifier status and type of [UTS #39],
      the emoji properties of [UTS #51],
      the scripts of characters, a block,
      the values of the decimal digits,
      and, of [UTS #39], the skeleton
      and the bidirectional skeleton of a string,
      mixed-script detection and mixed-number detection,
      the names of characters, the aliases of the names
      and the labels of the code points without a name,
      the extended grapheme clusters of [UAX #29],
      and the emoji sequences and variation sequences,
      which are modeled.
      So are the conditions on the joining controls in identifiers
      of [UTS #39, Section 3.1.1.1],
      which an open question of that document considers,
      and the rules CONTEXTJ of domain names,
      with which that section compares them:
      see @(see joining-control-contexts).")
    (xdoc::li
     (xdoc::b "Operations and Unicode library: nothing to assess.")
     " That document specifies the lexical syntax only.
      It defines no operation on characters or strings
      for a program that runs, and no library.")))
  :order-subtopics t)
