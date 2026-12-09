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
     that the lexical rules of the language rely on.")
   (xdoc::p
    "The specifications are cited as in the rest of the library:
     [Unicode] is the core specification of the Unicode Standard,
     [UAX #n] is Unicode Standard Annex number n,
     and [UTS #n] is Unicode Technical Standard number n.")

   (xdoc::h3 "What is modeled")
   (xdoc::p
    "From [Unicode], Chapters 2 and 3:")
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
      The properties @('Changes_When_Lowercased'),
      @('Changes_When_Uppercased'), @('Changes_When_Titlecased')
      and @('Changes_When_Casemapped'),
      with the proofs that they are what
      [Unicode, Section 3.13.4, D139 to D141 and D143] defines:
      see @(see case-detection).")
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
      and @(see bidi-self-contained-segments-theorem)."))
   (xdoc::p
    "From [UAX #31], Unicode Identifiers and Syntax:")
   (xdoc::ul
    (xdoc::li
     "The @('XID_Start') and @('XID_Continue') properties
      and the default identifiers that they define,
      with the two optional start characters
      [UAX #31, UAX31-D1, UAX31-R1-1, UAX31-R1-2]:
      see @(see xid).")
    (xdoc::li
     "The closure of those identifiers under the four normalization forms
      [UAX #31, Section 5.1.3]: see @(see identifier-closure).")
    (xdoc::li
     "The @('ID_Start') and @('ID_Continue') properties,
      with @('Other_ID_Start') and @('Other_ID_Continue'),
      the proof that they are what [UAX #31, Table 2] derives them from,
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
      see @(see display-width) and @(see line-break-ambiguous)."))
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
      @('Decomposition_Type') and @('Decomposition_Mapping'),
      @('Full_Composition_Exclusion'),
      and the four quick check properties,
      which are part of @(see normalization) and @(see quick-check).")
    (xdoc::li
     "@('Default_Ignorable_Code_Point'), @('Variation_Selector'),
      @('Join_Control'), @('Noncharacter_Code_Point'),
      @('Deprecated') and @('Prepended_Concatenation_Mark'):
      see @(see default-ignorable), @(see variation-selectors),
      @(see join-controls), @(see noncharacters),
      @(see deprecated) and @(see prepended-concatenation-marks).")
    (xdoc::li
     "@('Bidi_Control') and @('Bidi_Class') [UAX #9, Table 4]:
      see @(see bidi-controls), which has the explicit directional
      formatting characters [UAX #9, Sections 2.1 to 2.5],
      and @(see bidi-class-property), which has the whole property.")
    (xdoc::li
     "@('Bidi_Paired_Bracket_Type') and @('Bidi_Paired_Bracket')
      [UAX #9, Section 3.1.3], and @('Bidi_Mirroring_Glyph')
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
     "The labels of the code points that have no name
      [Unicode, Section 4.8.2],
      which are not a property,
      with the function from a label to its code point.
      Every code point is proved to have a name or a label and not both,
      and no label is proved to match a name or an alias:
      see @(see code-point-labels) and @(see code-point-labels-theorems).")
    (xdoc::li
     "The decimal digits and their values,
      which is the part of @('Numeric_Type') and @('Numeric_Value')
      for the characters whose numeric type is @('Decimal'):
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
      @('Indic_Conjunct_Break'),
      with the proof that it is what [UAX #44] derives it from
      in each supported version:
      see @(see indic-conjunct-break-property)
      and @(see indic-conjunct-break-derivation).")
    (xdoc::li
     "@('Hangul_Syllable_Type') and @('Indic_Syllabic_Category'):
      see @(see hangul-syllable-type-property)
      and @(see indic-syllabic-category-property).")
    (xdoc::li
     "@('Alphabetic'), @('Lowercase') and @('Uppercase'),
      with @('Other_Alphabetic'), @('Other_Lowercase')
      and @('Other_Uppercase'),
      and the proofs that they are what @('DerivedCoreProperties.txt')
      derives them from,
      that no code point is both lowercase and uppercase,
      and that every cased character is alphabetic:
      see @(see alphabetic), @(see lowercase) and @(see uppercase).
      @('Cased') and @('Case_Ignorable'), as said above."))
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
      see @(see identifier-word-boundaries)."))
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
      see @(see emoji-sequences)."))
   (xdoc::p
    "From [UTS #46], Unicode IDNA Compatibility Processing,
     and from [RFC 5892] and [RFC 5893], to which it refers:")
   (xdoc::ul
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
      See @(see normalization-across-versions).")
    (xdoc::li
     "Property Value Stability, for the properties that the library has:
      the code points of @('Noncharacter_Code_Point'),
      of @('Pattern_Syntax') and of @('Pattern_White_Space')
      are the same in every version;
      a code point that has @('XID_Start') or @('XID_Continue') keeps it
      (see @(see xid-across-versions)),
      and so does one that has @('ID_Start') or @('ID_Continue')
      (see @(see id-across-versions));
      no code point of @('Pattern_Syntax') or of @('Pattern_White_Space')
      has @('XID_Continue')
      (see @(see pattern-syntax-relations));
      and the code points whose @('General_Category') is
      @('Control'), @('Private_Use') or @('Surrogate')
      are the same in every version
      (see @(see general-category-stability)).")
    (xdoc::li
     "Identifier Stability, for the identifiers of @(see xid):
      an identifier of a version is an identifier of every later version.")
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
     "Name Uniqueness, for the names of the characters and their aliases:
      no two of them match loosely.
      The policy is about the names, the aliases
      and the named sequences taken together,
      and the library does not have the named sequences.
      See @(see names-theorems) and @(see name-aliases-theorems)."))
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
     (see @(see case-mappings-examples)).")

   (xdoc::h3 "What is not modeled")
   (xdoc::p
    "Nothing in this list is in the library.
     A model that needs one of these has to get it elsewhere.")
   (xdoc::ul
    (xdoc::li
     "From [Unicode] and [UAX #44]:
      the named sequences [Unicode, Section 4.8];
      the case foldings for Turkic languages,
      which are the lines of @('CaseFolding.txt') with the status @('T');
      the predicates on strings of [Unicode, Section 3.13.4],
      of which the library has the properties of code points;
      the case mappings tailored for a language,
      which are the lines of @('SpecialCasing.txt') with a language;
      numeric values other than those of the decimal digits;
      the property @('Bidi_Mirrored');
      the properties other than @('Joining_Type')
      that describe how characters join, such as @('Joining_Group');
      and every property that is not named
      under `What is modeled' above.")
    (xdoc::li
     "From [Unicode], Chapter 3:
      the conversion between two encoding forms
      directly from code units to code units [Unicode, D93].")
    (xdoc::li
     "From [UAX #15]:
      the sets of the code points that are stable under each form
      [UAX #15, Section 9.1],
      of which the library has a subset that is common to the four.")
    (xdoc::li
     "From [UAX #31]:
      predicates for the identifiers
      that @('ID_Start') and @('ID_Continue') define,
      and for those of the profile for mathematical notation:
      the library has the properties,
      and a predicate only for the identifiers
      of @('XID_Start') and @('XID_Continue');
      and the other profiles and requirements of that annex.")
    (xdoc::li
     "From [Stability]:
      the policies about the named sequences,
      about case folding and case pairs,
      and about the names and aliases of properties,
      none of which the library has;
      and the policies as promises about versions to come,
      which are not something a theorem about the tables can say:
      the theorems are about the supported versions,
      and are checked again for each version that is added.")
    (xdoc::li
     "From [UAX #9]:
      the breaking of a paragraph into lines,
      so that each paragraph is taken to be on one line;
      the shaping of Arabic letters [UAX #9, Section 3.5];
      and the higher-level protocols [UAX #9, Section 4.3]
      other than giving the direction of a paragraph.")
    (xdoc::li
     "From [UAX #29]:
      the boundaries of sentences,
      with what [UAX #29, Section 6.1] says of them;
      the tailorings of the word boundaries
      that [UAX #29, Section 4.2] describes, such as rule WB5a;
      and how the words of canonically equivalent texts correspond,
      apart from the text whose words are not those of its NFD
      (see @(see word-boundaries-and-grapheme-clusters)).
      Also [UAX #14], line breaking,
      of which the library has only the class @('AI')
      of @('Line_Break').")
    (xdoc::li
     "From [UTS #39]:
      the check of a string against
      the General Security Profile for Identifiers,
      in which canonical equivalence applies [UTS #39, Section 3.1],
      of which the library has the properties of the code points;
      the security profile for email addresses [UTS #39, Section 3.3],
      whose part for the domain needs [UTS #46];
      whether a string has a whole-script confusable,
      which scripts its whole-script confusables are in,
      and whether it has a mixed-script confusable
      [UTS #39, Sections 4.1 and 4.2];
      the minimal sets of scripts that cover a string
      [UTS #39, Section 5.1];
      the optional checks [UTS #39, Section 5.4];
      and the intentional confusables of the file @('intentional.txt')
      [UTS #39, Section 7].")
    (xdoc::li
     "From [UTS #55]:
      whether a chunk of an identifier is confusing
      [UTS #55, Section 5.1.2.2],
      which needs a search among the strings
      that are confusable with the chunk,
      and the check of a string against
      the General Security Profile for Identifiers
      up to canonical equivalence;
      and the rest of that specification,
      which is guidance for the design of programming languages
      and of the tools that show their source code.")
    (xdoc::li
     "From [UTS #51]: the emoji presentation of text
      [UTS #51, Section 4], beyond the sequences that ask for it,
      and the emoji that are qualified and unqualified
      [UTS #51, ED-17a to ED-19].")
    (xdoc::li
     "From [UTS #46]: the mapping of the characters of a domain name,
      the other validity criteria,
      and the conversions to and from the ASCII form of a label.
      Only its check of the Bidi Rule is modeled.")
    (xdoc::li
     "The widths of strings in the columns of a display,
      which the library @('unicode-width') computes
      with rules of its own for some sequences of characters,
      such as emoji sequences and some ligatures;
      the library has the widths of characters
      (see @(see display-width)).")
    (xdoc::li
     "UTS #10, collation; UTS #18, regular expressions."))

   (xdoc::h3 "Programming languages")
   (xdoc::p
    "For each language below we say what its lexical rules
     take from Unicode, according to the specification named,
     and whether this library models all of it.
     `Sufficient' means that the sets of characters
     that those rules mention can be defined
     from the functions of this library, with nothing added.
     It does not mean that the library has a lexer for the language.
     The specifications were read in November and December 2026.")
   (xdoc::p
    "An implementation of a language
     uses one version of Unicode.
     The library has the versions listed in @(see versions);
     an implementation that uses an earlier version
     is not covered, whatever properties it uses.")
   (xdoc::ul
    (xdoc::li
     (xdoc::b "C: sufficient.")
     " In C23 [ISO/IEC 9899:2024, Section 6.4.3.1],
      the first character of an identifier
      has @('XID_Start') or is the underscore,
      the other characters have @('XID_Continue'),
      and an identifier must be in Normalization Form C;
      whether the dollar sign is allowed
      is left to the implementation.
      See @(tsee xid-start-p), @(tsee xid-continue-p),
      @(tsee optional-start-p) and @(tsee nfc-memberp).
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
     (xdoc::b "Java: sufficient.")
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
     (xdoc::b "Python: sufficient.")
     " In Python 3 [The Python Language Reference, `Lexical analysis'],
      a name starts with a character that has @('XID_Start')
      or with the underscore,
      and continues with characters that have @('XID_Continue');
      names are converted to Normalization Form KC
      and compared in that form.
      See @(tsee xid-start-p), @(tsee xid-continue-p) and @(tsee nfkc).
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
     (xdoc::b "Rust: sufficient for the lexer
              and for the warnings about identifiers.")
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
      The standard library of Rust is another matter.
      Its test for white space in a character
      is the property @('White_Space')
      [The Rust Standard Library, `char::is_whitespace'],
      which is here (see @(tsee white-space-p)).
      Its tests for letters and for letter case
      are the properties @('Alphabetic'), @('Lowercase')
      and @('Uppercase')
      [The Rust Standard Library, `char::is_alphabetic',
      `char::is_lowercase' and `char::is_uppercase'],
      which are here (see @(tsee alphabetic-p), @(tsee lowercase-p)
      and @(tsee uppercase-p)),
      and so are the general categories of numbers and of controls
      that its tests @('char::is_numeric') and @('char::is_control') use.
      Its conversions of the case of a character
      are the full case mappings, without tailoring
      [The Rust Standard Library, `char::to_lowercase'
      and `char::to_uppercase'],
      which are here (see @(tsee lowercase-mapping)
      and @(tsee uppercase-mapping)),
      and its conversions of the case of a string
      are toLowercase, with the casing context @('Final_Sigma'),
      and toUppercase
      [The Rust Standard Library, `str::to_lowercase'
      and `str::to_uppercase'],
      which are here (see @(tsee to-lowercase) and @(tsee to-uppercase)).
      So this library is sufficient for a model
      of these tests and conversions of the standard library.
      Its titlecase mapping of a character,
      which is only in the nightly builds
      [The Rust Standard Library, `char::to_titlecase'],
      is here too (see @(tsee titlecase-mapping));
      and so is its case folding of a character,
      which is also only in the nightly builds
      [The Rust Standard Library, `char::to_casefold_unnormalized']:
      it is @('Case_Folding'), without normalization
      (see @(tsee full-case-folding)).
      Its lossy decoding of UTF-8
      [The Rust Standard Library, `String::from_utf8_lossy']
      replaces each maximal subpart of an ill-formed sequence by U+FFFD
      [Unicode, Section 3.9.6], which is here
      (see @(tsee utf-8-decode)).
      The compiler lays out its error messages
      by the widths of characters in columns
      (the function @('char_width') of its crate @('rustc_span')):
      a tab takes four columns, some control characters one,
      and every other character the width that
      the crate @('unicode-width') gives outside an East Asian context,
      or one column if that crate gives none,
      and those widths are here (see @(tsee code-point-display-width)).
      The formatter @('rustfmt') measures its lines
      by the widths of strings,
      whose rules for sequences of characters are not here.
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
      which is here (see @(see potential-mixed-script-confusables)).")
    (xdoc::li
     (xdoc::b "Scheme: sufficient.")
     " In Scheme as its sixth revised report defines it
      [R6RS, Section 4.2],
      the characters above U+007F that can be in an identifier,
      and the characters that are white space,
      are defined by lists of general categories.
      Identifiers are not normalized.
      See @(tsee code-point-general-category).")
    (xdoc::li
     (xdoc::b "Remora: sufficient.")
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
      see @(see joining-control-contexts).")))
  :order-subtopics t)
