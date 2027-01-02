; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "code-points")
(include-book "versions")
(include-book "ranges")
(include-book "range-operations")
(include-book "runs")
(include-book "range-trees")
(include-book "maps")
(include-book "map-value-ranges")
(include-book "general-category-tables")
(include-book "general-category")
(include-book "general-category-changes")
(include-book "xid")
(include-book "id")
(include-book "id-compat-math")
(include-book "script-tables")
(include-book "scripts")
(include-book "bidi-class-tables")
(include-book "bidi-class")
(include-book "block-tables")
(include-book "blocks")
(include-book "emoji")
(include-book "decimal-digits")
(include-book "numeric-type-tables")
(include-book "numeric")
(include-book "identifier-type-tables")
(include-book "identifier-status")
(include-book "pattern-white-space")
(include-book "white-space")
(include-book "pattern-syntax")
(include-book "bidi-controls")
(include-book "bidirectional-algorithm")
(include-book "default-ignorable")
(include-book "variation-selectors")
(include-book "join-controls")
(include-book "noncharacters")
(include-book "deprecated")
(include-book "prepended-concatenation-marks")
(include-book "hangul")
(include-book "combining-classes")
(include-book "decompositions")
(include-book "decomposition-type-tables")
(include-book "decomposition-type")
(include-book "compositions")
(include-book "composition-exclusions")
(include-book "normalization")
(include-book "composing-pairs")
(include-book "normalization-inert")
(include-book "normalization-members")
(include-book "normalization-substrings")
(include-book "stream-safe")
(include-book "normalization-across-versions")
(include-book "decomposition-constraints")
(include-book "expansion-factors")
(include-book "nfc-text-expansion")
(include-book "identifier-closure")
(include-book "identifier-syntax")
(include-book "identifier-profiles")
(include-book "immutable-identifiers")
(include-book "whitespace-and-syntax")
(include-book "quick-check")
(include-book "quick-check-theorems")
(include-book "quick-check-algorithm")
(include-book "quick-check-algorithm-theorems")
(include-book "utf-8")
(include-book "utf-8-substitution")
(include-book "utf-16")
(include-book "utf-32")
(include-book "encoding-schemes")
(include-book "encoding-form-conversions")
(include-book "code-unit-offsets")
(include-book "binary-order")
(include-book "cesu-8")
(include-book "property-relations")
(include-book "identifier-status-normalization")
(include-book "confusables")
(include-book "skeleton")
(include-book "bidi-skeleton")
(include-book "bidi-insertion-theorem")
(include-book "bidi-canonical-equivalence")
(include-book "bidi-canonical-theorem")
(include-book "bidi-reordering-pairs")
(include-book "bidi-lines")
(include-book "bidi-boundary-neutrals")
(include-book "bidi-bracket-pair-directions")
(include-book "bidi-plain-bracket-pairs")
(include-book "mixed-scripts")
(include-book "confusable-kinds")
(include-book "bidi-confusable-kinds")
(include-book "mixed-numbers")
(include-book "unlikely-mark-sequences")
(include-book "restriction-levels")
(include-book "potential-mixed-script-confusables")
(include-book "identifier-chunks")
(include-book "confusing-chunks")
(include-book "visibly-mixed-script-chunks")
(include-book "source-code-security-profile")
(include-book "block-comments")
(include-book "source-code-ordering")
(include-book "source-code-ordering-theorem")
(include-book "source-code-nested-ordering")
(include-book "source-code-plain-text")
(include-book "source-code-plain-text-theorem")
(include-book "source-code-plain-text-brackets")
(include-book "source-code-plain-text-corrected")
(include-book "source-code-plain-text-corrected-theorem")
(include-book "source-code-plain-text-marks-only")
(include-book "multiple-visual-forms")
(include-book "name-tables")
(include-book "jamo-short-names")
(include-book "names")
(include-book "name-aliases")
(include-book "named-sequences")
(include-book "code-point-types")
(include-book "code-point-labels")
(include-book "grapheme-cluster-break-tables")
(include-book "grapheme-extend")
(include-book "escaped-code-points")
(include-book "indic-conjunct-break")
(include-book "grapheme-cluster-break")
(include-book "grapheme-clusters")
(include-book "grapheme-clusters-normalization")
(include-book "grapheme-cluster-regexes")
(include-book "grapheme-cluster-states")
(include-book "grapheme-cluster-regex-equivalence")
(include-book "hangul-syllable-type-tables")
(include-book "hangul-syllable-type")
(include-book "indic-syllabic-category-tables")
(include-book "indic-syllabic-category")
(include-book "indic-positional-category-tables")
(include-book "indic-positional-category")
(include-book "age-tables")
(include-book "age")
(include-book "indic-conjunct-break-derivation")
(include-book "hangul-syllable-boundaries")
(include-book "word-break-tables")
(include-book "word-break")
(include-book "word-boundaries")
(include-book "word-boundaries-grapheme-clusters")
(include-book "sentence-break-tables")
(include-book "sentence-break")
(include-book "line-break-numeric-quotation")
(include-book "sentence-break-derivation")
(include-book "sentence-boundaries")
(include-book "sentence-boundaries-grapheme-clusters")
(include-book "lowercase")
(include-book "uppercase")
(include-book "alphabetic")
(include-book "soft-dotted")
(include-book "ideographic")
(include-book "ideographic-description")
(include-book "hex-digits")
(include-book "punctuation-properties")
(include-book "diacritics-and-extenders")
(include-book "math")
(include-book "grapheme-base")
(include-book "logical-order-exception")
(include-book "modifier-combining-marks")
(include-book "cased")
(include-book "case-ignorable")
(include-book "case-mappings")
(include-book "case-pairs")
(include-book "case-conversions")
(include-book "case-conversion-properties")
(include-book "special-casing-tables")
(include-book "casing-contexts")
(include-book "tailored-case-conversions")
(include-book "case-folding")
(include-book "turkic-case-folding")
(include-book "case-folding-by-case-mappings")
(include-book "nfkc-case-folding")
(include-book "case-detection")
(include-book "string-case-detection")
(include-book "caseless-matching")
(include-book "case-folding-across-versions")
(include-book "identifier-comparison")
(include-book "identifier-case-closure")
(include-book "hashtag-identifiers")
(include-book "compatibility-properties")
(include-book "simple-loose-matches")
(include-book "line-boundaries")
(include-book "property-classes")
(include-book "property-string-classes")
(include-book "character-classes")
(include-book "regular-expressions")
(include-book "string-classes")
(include-book "case-insensitive-matching")
(include-book "regular-expression-line-variants")
(include-book "regular-expression-captures")
(include-book "regular-expression-match-orders")
(include-book "regular-expression-ordered-captures")
(include-book "regular-expression-match-iterations")
(include-book "variation-sequences")
(include-book "emoji-sequences")
(include-book "emoji-qualification")
(include-book "east-asian-width-tables")
(include-book "east-asian-width")
(include-book "line-break-ambiguous")
(include-book "display-width")
(include-book "joining-group-alef-lam")
(include-book "string-display-width")
(include-book "joining-type-tables")
(include-book "joining-type")
(include-book "joining-control-contexts")
(include-book "joining-group-tables")
(include-book "joining-group")
(include-book "line-break-tables")
(include-book "line-break")
(include-book "line-breaking")
(include-book "line-breaking-grapheme-clusters")
(include-book "idna-status-tables")
(include-book "idna-mapping-table")
(include-book "punycode")
(include-book "idna")
(include-book "collation-element-tables")
(include-book "ducet")
(include-book "collation")
(include-book "vertical-orientation-tables")
(include-book "vertical-orientation")
(include-book "grapheme-link")
(include-book "case-sensitive")
(include-book "segment-starter")
(include-book "normalization-form-inert")
(include-book "normalization-stable")
(include-book "icu-case-conversions")
(include-book "property-aliases")
(include-book "coverage")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ unicode
  :parents (acl2::kestrel-books)
  :short "An ACL2 library for the Unicode Standard:
          code points, character properties, and normalization."
  :long
  (xdoc::topstring
   (xdoc::p
    "This library models the parts of the "
    (xdoc::ahref "https://www.unicode.org/versions/latest/"
                 "Unicode Standard")
    " and of the "
    (xdoc::ahref "https://www.unicode.org/reports/tr44/"
                 "Unicode Character Database")
    " that programming languages rely on:
     in their lexical rules,
     in their operations on characters and strings,
     such as changing the case of a string,
     and in the libraries for Unicode that they give to programs.
     It is a specification
     against which an implementation of those can be verified,
     and it is meant to be shared by the models of those languages:
     nothing in it is specific to one language.
     The one topic that names programming languages
     is @(see unicode-coverage),
     which says, for each of them and for each of the three,
     whether the library has enough.
     Currently it has:")
   (xdoc::ul
    (xdoc::li
     "Code points and scalar values:
      see @(see code-points).")
    (xdoc::li
     "The encoding forms UTF-16 and UTF-32,
      where UTF is short for Unicode Transformation Format,
      each with a definition that follows the Standard
      and faster executable code proved equal to it,
      the proofs that decoding undoes encoding,
      and the proof that the decoders replace
      what is not well-formed by U+FFFD
      as Section 3.9.6 of the Standard describes;
      and the encoding schemes that write their code units as bytes,
      with the byte order marks:
      see @(see utf-16), @(see utf-32) and @(see encoding-schemes).")
    (xdoc::li
     "The binary order of strings:
      the proof that UTF-8 and UTF-32 order strings
      as their code points are ordered,
      and that UTF-16 does not:
      see @(see binary-order).")
    (xdoc::li
     "The offsets of a UTF-8 byte sequence
      at which the encoding of a scalar value starts,
      which are where the sequence can be cut:
      see @(see utf-8-code-point-boundaries).")
    (xdoc::li
     "CESU-8, the compatibility encoding scheme
      that writes each UTF-16 code unit as UTF-8 writes a code point,
      with the proofs that decoding undoes encoding
      and that its bytes are in the order of the UTF-16 code units:
      see @(see cesu-8).")
    (xdoc::li
     "A decoder of UTF-8
      that replaces what is not well-formed by U+FFFD
      as Section 3.9.6 of the Standard describes,
      with the proof that it does so
      and that it is the decoder of @('[books]/unicode')
      on well-formed byte sequences:
      see @(see utf-8-substitution).")
    (xdoc::li
     "The conversions between UTF-8, UTF-16 and UTF-32,
      of two kinds:
      one replaces what is not well-formed by U+FFFD,
      and the other stops at the first part that is not well-formed,
      whose offset other functions give,
      with the proofs that the code units before that offset
      are the longest prefix that is well-formed;
      between UTF-8 and UTF-16,
      the code units of each character are computed
      from those of the other form;
      with the proofs that each conversion
      gives what decoding and then encoding gives:
      see @(see encoding-form-conversions).")
    (xdoc::li
     "The number of code units of a text in each encoding form,
      and the offsets, in code units, of the positions of a text,
      which count code points, with the position of an offset,
      the proofs that the two are inverses of each other,
      and the proof that in UTF-8 these offsets
      are the code point boundaries of the encoding of the text:
      see @(see code-unit-offsets).")
    (xdoc::li
     "The @('General_Category') property,
      which says whether a code point is a letter, a mark, a number,
      punctuation, a symbol, a separator or something else,
      and whether it is assigned at all:
      see @(see general-category-property).")
    (xdoc::li
     "The @('XID_Start') and @('XID_Continue') properties,
      where @('ID') is short for `identifier',
      and the identifiers that they define:
      see @(see xid).")
    (xdoc::li
     "The @('ID_Start') and @('ID_Continue') properties,
      from which those two are derived,
      with the exact difference between them,
      and the two properties of the mathematical notation profile:
      see @(see id-properties) and @(see id-compat-math).")
    (xdoc::li
     "The identifier syntax of [UAX #31] for any lexical classes,
      which can have characters that stand only in the middle of an identifier,
      with the proof that the recognizer accepts what the grammar derives;
      the default classes, the optional characters and
      two of the standard profiles:
      see @(see identifier-syntax) and @(see identifier-profiles).")
    (xdoc::li
     "Immutable identifiers, which are the same in every version of Unicode,
      with their relation to the default identifiers
      and to the names of XML:
      see @(see immutable-identifiers).")
    (xdoc::li
     "The classes of the characters of white space,
      the check that the characters of identifiers, of white space
      and of syntax are disjoint, and operators as identifiers:
      see @(see whitespace-and-syntax).")
    (xdoc::li
     "Hashtag identifiers and their comparison:
      see @(see hashtag-identifiers).")
    (xdoc::li
     "The @('Script') and @('Script_Extensions') properties,
      which say which writing system a character belongs to:
      see @(see scripts).")
    (xdoc::li
     "The @('Identifier_Status') and @('Identifier_Type') properties
      of Unicode Security Mechanisms,
      which say which characters are safe to allow in identifiers,
      and why the others are not:
      see @(see identifier-status).")
    (xdoc::li
     "Confusable strings, that is, strings that look alike:
      the prototypes of characters,
      the skeleton and the bidirectional skeleton of a string,
      and the three classes of confusable strings,
      of Unicode Security Mechanisms:
      see @(see confusables), @(see confusable-detection),
      @(see bidirectional-skeleton), @(see confusable-kinds)
      and @(see bidi-confusable-kinds).")
    (xdoc::li
     "Mixed-script detection and mixed-number detection,
      of the same specification:
      whether the characters of a string have a script in common,
      and whether its digits are of one system:
      see @(see mixed-script-detection)
      and @(see mixed-number-detection).")
    (xdoc::li
     "Two of the optional checks of the same specification
      for unlikely sequences of combining marks:
      the same nonspacing mark twice,
      and more than four nonspacing marks in a row:
      see @(see unlikely-mark-sequences).")
    (xdoc::li
     "The restriction levels of the same specification,
      from ASCII-Only to Unrestricted,
      which say how far the scripts of a string are mixed,
      with the sets of scripts that cover a string
      and the Recommended scripts of Unicode Identifiers and Syntax;
      and the proof that the logical process of the specification
      computes them:
      see @(see restriction-level-detection).")
    (xdoc::li
     "The characters that [unicode-security]
      calls potential mixed-script confusables,
      which it derives by rules of its own
      from the prototypes, the identifier status and the scripts:
      see @(see potential-mixed-script-confusables).")
    (xdoc::li
     "The chunks of an identifier,
      which are the words that its letter case and its punctuation
      make visible, of Unicode Source Code Handling:
      see @(see identifier-word-boundaries).
      The definition of the chunks that are confusing,
      which mix scripts in a way that a reader does not see,
      with the proof that the chunks
      that the specification gives as confusing are so,
      one of them in Unicode 16.0.0 and 17.0.0 only,
      and the General Security Profile for a string,
      in which canonical equivalence applies:
      see @(see confusing-identifier-chunks).
      A condition that can be evaluated
      and that is enough for a chunk to be visibly mixed-script,
      with the proof that the chunks
      that the specification gives as visibly mixed-script are so:
      see @(see visibly-mixed-script-chunks).")
    (xdoc::li
     "The General Security Profile for the identifiers of source code,
      which allows the join controls where their contexts allow them,
      with the proof that it has every identifier
      of the General Security Profile,
      the check of the extent of block comments,
      and the check for an entity that is referred to
      by identifiers of several visual forms,
      of Unicode Source Code Handling:
      see @(see source-code-security-profile),
      @(see block-comment-extent)
      and @(see multiple-visual-forms).")
    (xdoc::li
     "The order in which a line of source code is displayed,
      of Unicode Source Code Handling:
      the atoms into which a computer language cuts a line,
      the basic ordering,
      and the insertion of isolates that the specification
      gives as equivalent to it,
      with the examples of the specification,
      with lines for which the two differ,
      and with the proof that the two are the same
      for every line that meets three conditions:
      see @(see source-code-ordering).
      The same for an atom whose text is in a nested computer language,
      and the ordering for literal text with interspersed syntax,
      with the examples of the specification:
      see @(see source-code-nested-ordering).
      The conversion of source code to plain text,
      which puts formatting characters between the atoms
      and in the comments,
      with the proof that it is idempotent
      on the lines whose atoms meet three conditions,
      and the check of the bracket pairs of the converted lines:
      see @(see source-code-plain-text).
      That conversion with four changes of this library,
      for which a line converted without an error
      is displayed as the specification says
      on the lines of a check,
      which is proved for a part of the lines:
      see @(see corrected-plain-text-conversion).")
    (xdoc::li
     "The four normalization forms, which are
      Normalization Forms D, C, KD and KC (NFD, NFC, NFKD and NFKC),
      with what they are made of:
      decompositions, combining classes, composition exclusions,
      and the algorithms for Hangul syllables:
      see @(see normalization).
      The @('Composition_Exclusion') property,
      with the proof that @('Full_Composition_Exclusion')
      is derived from it as the Unicode Character Database says:
      see @(see composition-exclusions).
      The @('Decomposition_Type') property,
      which says of what kind a decomposition mapping is:
      see @(see decomposition-type-property).
      The proofs of what the Standard promises
      of the decomposition mappings and of the combining classes:
      see @(see decomposition-constraints).")
    (xdoc::li
     "How much longer case folding can make a text,
      and each normalization form a code point,
      in code points, in UTF-8 and in UTF-16:
      see @(see expansion-factors);
      and the proof that Normalization Form C
      makes no text more than three times as long:
      see @(see nfc-text-expansion).")
    (xdoc::li
     "Canonical equivalence and compatibility equivalence,
      which are defined by the normalization forms:
      see @(tsee canonical-equivalent-p)
      and @(tsee compatibility-equivalent-p).")
    (xdoc::li
     "The proof that normalizing an identifier gives an identifier,
      and the proof of how @('XID_Start') and @('XID_Continue')
      are derived from @('ID_Start') and @('ID_Continue'):
      see @(see identifier-closure) and @(see xid-derivation).")
    (xdoc::li
     "The comparison of identifiers under a normalization form
      and under case folding,
      as equivalent identifiers or as identifiers that are filtered,
      with the code points that full case folding changes
      and that do not have @('Changes_When_Casefolded');
      and the proof that the lowercase, the uppercase and the case folding
      of an identifier are identifiers:
      see @(see identifier-comparison)
      and @(see identifier-case-closure).")
    (xdoc::li
     "The code points that the normalization forms leave alone
      and across which they do not reach,
      which is what a language needs to know about its delimiters:
      see @(see normalization-inert-code-points);
      the code points that are stable under each form,
      which are exactly those that are inert under it
      in the sense of [ICU]:
      see @(see normalization-stable-code-points);
      and where certain code points of a normalized text come from:
      see @(see normalization-members).")
    (xdoc::li
     "The proof that every part of a text in a normalization form
      is in that form:
      see @(see normalization-substrings).")
    (xdoc::li
     "The Stream-Safe Text Format,
      which bounds the number of combining marks in a row,
      and the process that puts text in that format,
      with the proof that the process
      keeps text in its normalization form:
      see @(see stream-safe).")
    (xdoc::li
     "The quick check properties of the normalization forms,
      the proof that the quick check is exact
      for the two decomposed forms,
      and the proof that the code points that the two composed forms change
      are those whose quick check value is `no':
      see @(see quick-check) and @(see quick-check-theorems).")
    (xdoc::li
     "The quick check of a text, which answers yes, no or maybe
      to whether the text is in a normalization form
      without normalizing it,
      and the proof that its answers `yes' and `no' are right
      for each of the four forms:
      see @(see quick-check-algorithm)
      and @(see quick-check-algorithm-theorems).")
    (xdoc::li
     "The @('Pattern_White_Space') property,
      which defines white space:
      see @(see pattern-white-space).")
    (xdoc::li
     "The @('White_Space') property,
      which has the spaces of ordinary text,
      and is not the same as @('Pattern_White_Space'):
      see @(see white-space).")
    (xdoc::li
     "The @('Pattern_Syntax') property,
      which defines the characters of syntax:
      see @(see pattern-syntax).")
    (xdoc::li
     "The @('Alphabetic'), @('Lowercase') and @('Uppercase') properties,
      which say whether a character is a letter
      and whether it is lowercase or uppercase in form,
      and the @('Cased') and @('Case_Ignorable') properties
      of the definitions of the Standard
      that the operations on case use,
      with the proofs that they are what they are derived from:
      see @(see alphabetic), @(see lowercase), @(see uppercase),
      @(see cased) and @(see case-ignorable).
      The @('Word_Break') property,
      which the definition of the case-ignorable characters
      and the word boundaries use:
      see @(see word-break-property).")
    (xdoc::li
     "The simple and full case mappings of the characters,
      the conversions of a string to uppercase and to lowercase,
      in which the capital sigma at the end of a word
      becomes the final small sigma,
      the conversion of a string to titlecase, word by word,
      and the properties that say whether these conversions
      change a character,
      with the proofs that the two kinds of mappings agree
      and that the properties are what the Standard defines:
      see @(see case-mappings), @(see case-conversions)
      and @(see case-detection).
      The proofs that these conversions change only cased characters
      and that converting twice to lowercase or to uppercase
      is converting once,
      with a string that the conversion to titlecase changes twice:
      see @(see case-conversion-properties).
      The predicates that say whether a string as a whole
      is lowercase, uppercase, titlecase, case-folded or cased,
      with the proofs of how the properties decide them:
      see @(see string-case-detection).
      The case pairs, with the proof that they are stable
      from a version to the next:
      see @(see case-pairs).")
    (xdoc::li
     "The conversions of a string to lowercase, to uppercase
      and to titlecase tailored for Lithuanian, Turkish and Azerbaijani,
      with the four casing contexts that they use
      and the @('Soft_Dotted') property,
      which says which letters, such as i and j,
      have a dot that an accent above replaces,
      and with the proofs that each conversion is the default one
      on a string without the few characters
      that have mappings for the language,
      and that the conversions for Azerbaijani are those for Turkish:
      see @(see tailored-case-conversions), @(see casing-contexts)
      and @(see soft-dotted).")
    (xdoc::li
     "The @('East_Asian_Width') property of East Asian Width,
      which says how wide characters are in East Asian legacy sets,
      and the widths of characters and of strings
      in the columns of a display,
      as [unicode-width] computes them:
      see @(see east-asian-width-property),
      @(see display-width) and @(see display-width-of-strings).
      The code points whose @('Joining_Group') is @('Alef') or @('Lam'),
      which the widths of strings use:
      see @(see joining-group-alef-and-lam).")
    (xdoc::li
     "The @('Joining_Group') property,
      which puts the letters of the Arabic script,
      and of a few scripts written like it,
      into groups of letters that join in the same way;
      the @('Line_Break') property,
      which gives the classes of the Unicode Line Breaking Algorithm;
      the @('Vertical_Orientation') property,
      which gives the orientation of a character,
      and of a grapheme cluster, in vertical text;
      and the @('Grapheme_Link') property, which is deprecated,
      with the proof that it is a value
      of @('Canonical_Combining_Class'):
      see @(see joining-group-property), @(see line-break-property),
      @(see vertical-orientation-property) and @(see grapheme-link).")
    (xdoc::li
     "The Unicode Line Breaking Algorithm [UAX #14], without tailoring:
      the break opportunities and the mandatory breaks of a text,
      with the rules of each supported version;
      the theorems that the mandatory breaks inside a text
      are after the hard line breaks,
      that no break is allowed after @('WJ'), @('GL') and @('ZWJ'),
      nor before @('SP') and @('ZW') except after a hard line break,
      and that the rules treat the combining marks
      as rules LB9 and LB10 say;
      and texts with a break opportunity inside a grapheme cluster:
      see @(see line-breaking)
      and @(see line-breaks-and-grapheme-clusters).")
    (xdoc::li
     "Six properties that [ICU] defines and Unicode does not:
      the code points that are case sensitive,
      with the proof that they are the sources and the targets
      of the case mappings and case foldings;
      the segment starters,
      with the proof that they are the starters
      that no canonical decomposition has after its first code point;
      and the code points that are inert
      under each of the four normalization forms,
      with the proofs of what each form does around them
      and of how they relate to the inert code points above:
      see @(see case-sensitive), @(see segment-starters)
      and @(see inert-under-normalization-forms).")
    (xdoc::li
     "The case conversions that [ICU4X] has
      and the Unicode Standard does not define:
      the uppercase for Greek, which removes the accents
      and keeps or adds a dialytika between two vowels,
      with the proof that it is the default uppercase
      on a string without Greek letters;
      the titlecase of the Dutch IJ;
      the uppercase and the titlecase for Armenian
      of the ligature ech yiwn;
      the titlecase of one segment of text, with its options
      for where the segment starts
      and for whether the rest is made lowercase,
      which in Turkish and Azerbaijani keeps the dot above
      a capital I at the start of the segment
      where the rule of [Unicode] removes it,
      with an example theorem on the two spellings
      of the Turkish name of Istanbul,
      which are canonically equivalent:
      their titlecases of a segment are too,
      and their titlecases by the rule of [Unicode] are not;
      and the case closure of a code point and of a string,
      with the proof that a code point is in the closure of another
      exactly when the two are different
      and have the same simple case folding:
      see @(see icu-case-conversions).")
    (xdoc::li
     "The aliases of the properties and of the values
      of the enumerated, catalog and binary properties:
      their short names, their long names and their other aliases,
      for each supported version,
      with the loose matching of symbolic values
      [UAX #44, Section 5.9.3, rule UAX44-LM3],
      which ignores case, white space, underscores, hyphens
      and an initial @('is'),
      and the proof that under it every alias of a property
      finds that property, and every alias of a value finds that value:
      see @(see property-aliases).")
    (xdoc::li
     "The @('Joining_Type') property,
      which says how characters join with their neighbors
      in scripts such as Arabic,
      and the contexts in which an identifier may have
      the joining controls ZWNJ and ZWJ
      [UTS #39, Section 3.1.1],
      with the rules CONTEXTJ of domain names [RFC 5892, Appendix A],
      the proof that the condition A1 implies them,
      and identifiers that satisfy A2 or B and not the rules CONTEXTJ,
      although the revision of [UTS #39] for Unicode 18.0.0 says
      that every identifier that satisfies the conditions
      satisfies them:
      see @(see joining-type-property)
      and @(see joining-control-contexts).")
    (xdoc::li
     "The simple and full case foldings of the characters and of strings,
      with the proofs that folding a folded string does not change it,
      that the lowercase mapping of a character folds as the character does,
      and that so do its uppercase and titlecase mappings
      except for U+0131 LATIN SMALL LETTER DOTLESS I;
      and the four kinds of caseless matching of strings:
      see @(see case-folding) and @(see caseless-matching).
      The case foldings for Turkic languages,
      with the proof that they are the default ones
      but for two letters:
      see @(see turkic-case-folding).
      The comparison of strings by the simple uppercase mapping
      followed by the simple lowercase mapping,
      with the proof that it makes the same strings equal
      as the simple case folding,
      apart from five characters, and six in Unicode 18.0.0:
      see @(see case-folding-by-case-mappings).")
    (xdoc::li
     "The case folding with normalization of identifiers:
      the mappings @('NFKC_Casefold') and @('NFKC_Simple_Casefold'),
      with the proof, on every code point,
      that each is the stable result of its derivation
      once the result is put in NFC,
      which the file @('DerivedNormalizationProps.txt')
      does not mention,
      and toNFKC_Casefold of strings;
      the identifier caseless match,
      with identifiers that differ only by
      U+034F COMBINING GRAPHEME JOINER
      and are not an identifier caseless match,
      although [UAX #31, Section 2.3] says that the match ignores
      the default ignorable code points, such as U+034F;
      and the proof that the case foldings,
      toNFKC_Casefold and the four caseless matches
      of text whose characters are assigned in a version
      are the same in every later version,
      which is more than the Standard promises:
      see @(see nfkc-case-folding), @(see caseless-matching)
      and @(see case-folding-across-versions).")
    (xdoc::li
     "The compatibility properties of regular expressions,
      which are the classes such as @('alpha'), @('digit'),
      @('space') and @('word'),
      in the two variants of [UTS #18, Annex C],
      as predicates and as sets of code points,
      with the proofs of the relations that [POSIX] requires among them,
      of what they are among the ASCII characters,
      and of how the word characters differ
      from the characters of identifiers:
      see @(see compatibility-properties).")
    (xdoc::li
     "The code points and the strings that match
      without regard to case in regular expressions [UTS #18],
      the closure of a set of code points under case,
      with the proof of which compatibility properties are closed;
      and the newline sequences and the logical lines of a text:
      see @(see simple-loose-matches) and @(see line-boundaries).")
    (xdoc::li
     "Regular expressions over code points [UTS #18]:
      character classes given by lists of ranges,
      by properties whose names match loosely,
      and by the operations on sets;
      the stretches of a text that a regular expression matches,
      and a matcher that lists them
      in the order in which a backtracking matcher finds them,
      with the proof that the two agree;
      the boundaries of words and of lines as regular expressions;
      the search for the first match;
      and matching without regard to case,
      with the proofs that it does not tell apart two texts
      that have the same simple case folding,
      and that a literal matches the strings
      that have the same simple case folding as its own:
      see @(see regular-expressions).")
    (xdoc::li
     "The character classes with strings of regular expressions
      and the properties of strings, such as @('RGI_Emoji'),
      with the complement in the set of the code points
      and the full complement:
      see @(see string-classes).")
    (xdoc::li
     "The bidirectional control characters,
      which a lexer may have to reject or report:
      see @(see bidi-controls).")
    (xdoc::li
     "The @('Bidi_Class') property,
      which says whether a character is written
      from left to right or from right to left:
      see @(see bidi-class-property).")
    (xdoc::li
     "The paired brackets, the @('Bidi_Mirrored') property,
      which says which characters are drawn as their mirror image
      in text from right to left, and the mirroring glyphs:
      see @(see bidi-paired-brackets) and @(see bidi-mirroring).")
    (xdoc::li
     "The Unicode Bidirectional Algorithm,
      which says in what order a text is displayed
      when it has characters written from right to left,
      with the theorems that it only rearranges the text,
      that it leaves a text as it is stored
      when no character of the text can start text from right to left,
      that it displays a text segment by segment
      when the text is cut where the levels allow it,
      and that a nonspacing mark inserted after a character
      of the class @('L'), @('R'), @('AL'), @('ON') or @('NSM')
      that is not a paired bracket
      gets the level of that character;
      with canonically equivalent texts
      that it does not display in canonically equivalent ways,
      and the proof that it displays canonically equivalent texts
      in canonically equivalent ways under three conditions,
      each of which is needed;
      and the proof of how far @('Bidi_Class') and @('Bidi_Mirrored')
      agree with canonical equivalence,
      with six symbols that are mirrored
      and whose canonical decompositions are not,
      and the proof that replacing a code point by its mirroring glyph
      commutes with canonical decomposition,
      but for nine code points:
      see @(see bidirectional-algorithm),
      @(see bidi-mark-insertion)
      and @(see bidi-canonical-equivalence).")
    (xdoc::li
     "The Bidi Rule of Internationalized Domain Names,
      a condition on a name with right-to-left characters,
      and two rules derived from it:
      see @(see bidi-rule).")
    (xdoc::li
     "Unicode IDNA Compatibility Processing [UTS #46],
      which maps and checks domain names:
      the IDNA Mapping Table, Punycode [RFC 3492],
      the processing of [UTS #46, Section 4] with its validity criteria,
      ToUnicode and ToASCII,
      checked against the whole test file of [UTS #46];
      with the proofs that the errors of the rules CONTEXTJ
      and of the Bidi Rule are recorded exactly when these rules fail,
      that ToASCII gives a string of ASCII
      unless it records the error of Punycode,
      and that the option @('IgnoreInvalidPunycode') changes neither
      the output nor whether there is an error:
      see @(see idna).")
    (xdoc::li
     "The Unicode Collation Algorithm [UTS #10],
      which orders strings,
      with the Default Unicode Collation Element Table (DUCET):
      the collation elements of a string,
      with its contractions and its implicit weights,
      the options for the variable collation elements,
      the sort keys up to the identical level and their comparison,
      checked against every line of the conformance test of [UTS #10];
      with the proofs that the comparison of sort keys is a total order,
      that canonical equivalents compare as equal,
      and that with the identical level only they do,
      and the checks of the conditions of well-formedness of the DUCET:
      see @(see collation).")
    (xdoc::li
     "The emoji properties and the regional indicators:
      see @(see emoji).")
    (xdoc::li
     "The decimal digits of every system of digits, with their values:
      see @(see decimal-digits).
      The @('Numeric_Type') and @('Numeric_Value') properties,
      which give the value of every character that stands for a number,
      such as a fraction, a Roman numeral or an ideograph:
      see @(see numeric-properties).")
    (xdoc::li
     "The @('Ideographic') property,
      which says which characters are ideographs
      of Chinese, Japanese, Korean or Vietnamese,
      or of another writing system related to Chinese,
      and the @('Unified_Ideograph') property,
      which gives the exact set of the unified ideographs
      of Chinese, Japanese and Korean:
      see @(see ideographic).
      The @('Radical') property and the three properties
      of the operators of the Ideographic Description Sequences:
      see @(see ideographic-description).")
    (xdoc::li
     "The @('ASCII_Hex_Digit') and @('Hex_Digit') properties,
      which give the hexadecimal digits:
      see @(see hex-digits).")
    (xdoc::li
     "The @('Dash'), @('Hyphen'), @('Quotation_Mark'),
      @('Terminal_Punctuation') and @('Sentence_Terminal') properties,
      which say what a punctuation character is for:
      see @(see punctuation-properties).")
    (xdoc::li
     "The @('Diacritic') and @('Extender') properties:
      see @(see diacritics-and-extenders).")
    (xdoc::li
     "The @('Math') property,
      which gives the characters of mathematical notation,
      with the proof of how it is derived:
      see @(see math).")
    (xdoc::li
     "The @('Logical_Order_Exception') property,
      which gives the vowels of four scripts of Southeast Asia
      that are stored before the consonant that begins their syllable,
      and the @('Modifier_Combining_Mark') property,
      which gives the Arabic combining marks
      that an algorithm of Unicode Arabic Mark Rendering may reorder:
      see @(see logical-order-exception)
      and @(see modifier-combining-marks).")
    (xdoc::li
     "The @('Indic_Positional_Category') property,
      which tells on which side of a consonant
      a dependent vowel of an Indic script is placed,
      with the proof that its value for the vowels
      that are stored before the consonant
      is the @('Logical_Order_Exception') property:
      see @(see indic-positional-category-property).")
    (xdoc::li
     "The @('Age') property,
      which gives the version of Unicode
      in which a code point was first assigned,
      with the proofs that an age does not change
      from a version to a later one,
      and that the code points with the age of a version
      are those that the version assigns:
      see @(see age-property).")
    (xdoc::li
     "The @('Block') property: see @(see blocks).")
    (xdoc::li
     "The names of the characters,
      which are the values of the @('Name') property,
      with the function from a name to its code point
      and the loose matching of names:
      see @(see names).
      The aliases of the names,
      which are the values of the @('Name_Alias') property:
      see @(see name-aliases).
      The named sequences of characters,
      with the proof that their names, the names of the characters
      and the aliases are unique in one namespace:
      see @(see named-sequences).
      The labels of the code points that have no name:
      see @(see code-point-labels).")
    (xdoc::li
     "The seven basic types of code points,
      such as graphic, control and reserved:
      see @(see code-point-types).
      The code points that a display for programmers
      writes as escapes:
      see @(see escaped-code-points).")
    (xdoc::li
     "The extended and the legacy grapheme clusters of a text,
      which are what a reader takes as single characters,
      with the rules of Unicode Text Segmentation that define them,
      the @('Grapheme_Cluster_Break') property,
      and the @('Grapheme_Extend') and @('Indic_Conjunct_Break')
      properties that the rules also use:
      see @(see grapheme-cluster-boundaries),
      @(see legacy-grapheme-cluster-boundaries),
      @(see grapheme-cluster-break-property),
      @(see grapheme-extend)
      and @(see indic-conjunct-break-property),
      with the derivation of @('Indic_Conjunct_Break')
      from the @('Indic_Syllabic_Category') property:
      see @(see indic-conjunct-break-derivation)
      and @(see indic-syllabic-category-property).
      The @('Grapheme_Base') property,
      with the proof of how it is derived:
      see @(see grapheme-base).
      The clusters of canonically equivalent texts
      are canonically equivalent, except with one character:
      see @(see grapheme-clusters-of-canonical-equivalents).
      The rules as a state machine,
      which finds the boundaries in one pass:
      see @(see grapheme-cluster-states).
      The regular expressions of the grapheme clusters,
      with the proof that they determine the clusters of the rules:
      see @(see grapheme-cluster-regular-expressions)
      and @(see grapheme-cluster-regex-equivalence).")
    (xdoc::li
     "The words of a text,
      with the rules of Unicode Text Segmentation
      that define their boundaries:
      see @(see word-boundaries).
      The theorem that a word boundary is a boundary
      of the legacy grapheme clusters,
      except where they pair regional indicators,
      and of the extended ones,
      except where they also keep a spacing mark, a prepended character
      or a conjunct with what is next to it,
      and texts with a word boundary inside a grapheme cluster
      of each variant,
      although [UAX #29, Section 6.1] says that the word boundaries
      never fall inside grapheme clusters;
      and canonically equivalent texts with different words:
      see @(see word-boundaries-and-grapheme-clusters).")
    (xdoc::li
     "The @('Sentence_Break') property,
      with the proofs that give its values in terms of other properties,
      as [UAX #29, Table 4] describes them for eleven of the values,
      and otherwise for three:
      see @(see sentence-break-property)
      and @(see sentence-break-derivation).
      The sentences of a text,
      with the rules of Unicode Text Segmentation
      that define their boundaries,
      and the theorem that a text without paragraph separators
      and sentence terminators is one sentence:
      see @(see sentence-boundaries).
      The theorem that a sentence boundary is a boundary
      of the legacy grapheme clusters,
      except where rule GB9 or GB11 applies,
      and of the extended ones,
      except where rule GB9, GB9a, GB9b or GB11 applies,
      or GB9c in Unicode 18.0.0,
      and texts with a sentence boundary inside a grapheme cluster
      of each variant, and inside a word:
      see @(see sentence-boundaries-and-other-segments).")
    (xdoc::li
     "The @('Hangul_Syllable_Type') property,
      and the syllable blocks of the Hangul script:
      their boundaries, the standard Korean syllable blocks,
      and the fillers that make a sequence of jamo
      into standard syllable blocks:
      see @(see hangul-syllable-type-property)
      and @(see hangul-syllable-boundaries).")
    (xdoc::li
     "The emoji sequences, such as flags, keycaps, skin tones and families,
      with the sets of them that are recommended for general interchange,
      the emoji that are fully qualified, minimally qualified
      and unqualified,
      and the variation sequences,
      which ask for a particular form of a character:
      see @(see emoji-sequences), @(see emoji-qualification)
      and @(see variation-sequences).")
    (xdoc::li
     "Six more properties of characters
      that a lexer may have to reject, report or treat specially:
      the default ignorable code points, the variation selectors,
      the join controls, the noncharacters, the deprecated characters
      and the prepended concatenation marks.
      See @(see default-ignorable), @(see variation-selectors),
      @(see join-controls), @(see noncharacters), @(see deprecated)
      and @(see prepended-concatenation-marks).")
    (xdoc::li
     "Theorems that relate these properties to each other:
      see @(see property-relations).")
    (xdoc::li
     "Theorems about what stays the same
      from a version of Unicode to a later one:
      assigned code points, identifiers,
      the normalization forms of text whose characters are assigned,
      and the properties of letters and of case;
      and the list of what does change in the @('General_Category').
      See @(see versions).")
    (xdoc::li
     "Union, intersection, difference and complement
      of sets of code points that are given as lists of ranges,
      for models that define their own sets of characters
      and for comparing a property between versions:
      see @(see range-operations)."))
   (xdoc::p
    "What the library models of each Unicode specification,
     and what it does not model,
     is listed in @(see unicode-coverage).")
   (xdoc::p
    "For UTF-8, the library @(see acl2::unicode)
     (in @('[books]/unicode'))
     has a verified decoder and encoder,
     whose decoder fails on ill-formed byte sequences.
     The book @('utf-8') of this library
     connects the scalar values here to it: see @(see utf-8).
     The decoder of @(see utf-8-substitution)
     replaces the ill-formed parts by U+FFFD.
     @('[books]/kestrel/unicode-light') has
     lightweight utilities for UTF-8 and UTF-16;
     the decoder of UTF-16 here combines surrogate pairs
     with its function @('acl2::combine-utf-16-surrogates').")
   (xdoc::h3 "Including parts of the library")
   (xdoc::p
    "The book @('top') has everything,
     but each part can be included on its own,
     which brings in only the books it depends on
     and the tables of its own properties:")
   (xdoc::ul
    (xdoc::li
     "@('kestrel/unicode/code-points') for the code points and scalar values.")
    (xdoc::li
     "@('kestrel/unicode/xid') for @(tsee xid-start-p),
      @(tsee xid-continue-p) and @(tsee xid-identifier-p).")
    (xdoc::li
     "@('kestrel/unicode/general-category')
      for @(tsee code-point-general-category), @(tsee assigned-p)
      and @(tsee general-category-ranges);
      @('kestrel/unicode/general-category-changes')
      for @(tsee general-category-changes)
      and the theorem that the @('General_Category')
      of an assigned code point is the same in every later version,
      with one exception.
      It loads @('general-category') and @('range-operations').")
    (xdoc::li
     "@('kestrel/unicode/range-operations')
      for @(tsee ranges-union), @(tsee ranges-intersection),
      @(tsee ranges-difference) and @(tsee ranges-complement).
      It loads no tables.
      @('kestrel/unicode/range-trees')
      for @(tsee range-tree-from-entries), @(tsee range-tree-find)
      and the macro @(tsee def-range-tree).
      It loads no tables either.
      @('kestrel/unicode/map-value-ranges')
      for @(tsee map-value-ranges), the ranges of the code points
      to which a map gives a value.
      It loads @('range-operations') and no tables.")
    (xdoc::li
     "@('kestrel/unicode/id') for @(tsee id-start-p)
      and @(tsee id-continue-p), which loads @('xid');
      @('kestrel/unicode/id-compat-math')
      for @(tsee id-compat-math-start-p)
      and @(tsee id-compat-math-continue-p).")
    (xdoc::li
     "@('kestrel/unicode/scripts') for @(tsee code-point-script)
      and @(tsee code-point-script-extensions);
      @('kestrel/unicode/bidi-class')
      for @(tsee code-point-bidi-class),
      which loads @('bidi-controls');
      @('kestrel/unicode/blocks') for @(tsee code-point-block);
      @('kestrel/unicode/emoji') for @(tsee emoji-p)
      and the other emoji properties;
      @('kestrel/unicode/decimal-digits')
      for @(tsee decimal-digit-value).")
    (xdoc::li
     "@('kestrel/unicode/identifier-status')
      for @(tsee identifier-allowed-p)
      and @(tsee code-point-identifier-types);
      @('kestrel/unicode/identifier-status-normalization')
      for the theorems that relate them to Normalization Form KC,
      which loads @('normalization').")
    (xdoc::li
     "@('kestrel/unicode/confusables') for @(tsee prototype);
      @('kestrel/unicode/skeleton') for @(tsee internal-skeleton),
      @(tsee skeleton) and @(tsee confusable-p),
      which loads @('confusables'), @('normalization'),
      @('default-ignorable') and @('right-to-left-free');
      @('kestrel/unicode/bidi-skeleton') for @(tsee bidi-skeleton)
      and @(tsee bidi-confusable-p),
      which loads @('skeleton') and the books
      of the bidirectional algorithm;
      @('kestrel/unicode/mixed-scripts')
      for @(tsee resolved-script-set) and @(tsee single-script-p),
      which loads @('scripts');
      @('kestrel/unicode/confusable-kinds')
      for @(tsee whole-script-confusable-p) and the other two classes,
      which loads @('skeleton') and @('mixed-scripts');
      @('kestrel/unicode/bidi-confusable-kinds')
      for @(tsee bidi-whole-script-confusable-p)
      and the other two classes, for each direction of the paragraph,
      which loads @('bidi-skeleton') and @('confusable-kinds');
      @('kestrel/unicode/mixed-numbers')
      for @(tsee mixed-number-systems-p),
      which loads @('decimal-digits');
      @('kestrel/unicode/unlikely-mark-sequences')
      for @(tsee doubled-nonspacing-mark-p),
      @(tsee repeated-nonspacing-mark-p)
      and @(tsee long-nonspacing-mark-run-p),
      which loads @('general-category');
      @('kestrel/unicode/restriction-levels')
      for @(tsee detect-restriction-level) and @(tsee scripts-cover-p),
      which loads @('mixed-scripts') and @('identifier-status');
      @('kestrel/unicode/potential-mixed-script-confusables')
      for @(tsee potential-mixed-script-confusable-p),
      which loads @('confusables'), @('identifier-status')
      and @('scripts');
      @('kestrel/unicode/identifier-chunks')
      for @(tsee identifier-chunks),
      which loads @('general-category') and @('scripts');
      @('kestrel/unicode/source-code-security-profile')
      for @(tsee source-code-security-profile-p),
      which loads @('visibly-mixed-script-chunks'),
      @('joining-control-contexts') and @('join-controls');
      @('kestrel/unicode/block-comments')
      for @(tsee block-comment-warning-p),
      which loads @('bidi-skeleton'), @('line-boundaries')
      and @('line-break');
      @('kestrel/unicode/source-code-ordering')
      for @(tsee basic-ordering-display)
      and @(tsee basic-ordering-with-isolates),
      which loads @('bidi-display');
      @('kestrel/unicode/source-code-ordering-theorem')
      for @(tsee isolate-insertion-conditions-p)
      and the theorems about the isolate insertion,
      which loads @('source-code-ordering')
      and @('bidi-closed-classes')
      (for @(tsee bidi-closed-classes-p));
      @('kestrel/unicode/source-code-nested-ordering')
      for @(tsee nested-text-with-isolates)
      and @(tsee nested-ordering-order),
      which loads @('source-code-ordering');
      @('kestrel/unicode/source-code-plain-text')
      for @(tsee plain-text-conversion-of-lines)
      and @(tsee directional-formatting-warning-p),
      which loads @('source-code-ordering');
      @('kestrel/unicode/source-code-plain-text-theorem')
      for the theorems about that conversion,
      which loads @('source-code-plain-text');
      @('kestrel/unicode/source-code-plain-text-brackets')
      for @(tsee plain-text-bracket-warning-p),
      which loads @('source-code-plain-text')
      and @('bidi-bracket-pair-directions');
      @('kestrel/unicode/source-code-plain-text-corrected')
      for @(tsee corrected-plain-text-conversion-of-lines),
      which loads @('source-code-plain-text-brackets')
      and @('right-to-left-free');
      @('kestrel/unicode/source-code-plain-text-corrected-theorem')
      for the theorems about that conversion,
      which loads @('source-code-plain-text-corrected'),
      @('source-code-plain-text-theorem')
      and @('bidi-self-contained');
      @('kestrel/unicode/source-code-plain-text-marks-only')
      for @(tsee marks-only-plain-text-conversion-of-lines),
      which loads @('source-code-plain-text-corrected-theorem');
      @('kestrel/unicode/multiple-visual-forms')
      for @(tsee multiple-visual-forms-p),
      which loads @('normalization').")
    (xdoc::li
     "@('kestrel/unicode/grapheme-clusters')
      for @(tsee grapheme-clusters) and @(tsee grapheme-boundary-p),
      which loads @('grapheme-cluster-break')
      (for @(tsee code-point-grapheme-cluster-break)),
      @('grapheme-extend') (for @(tsee grapheme-extend-p)),
      @('indic-conjunct-break')
      (for @(tsee code-point-indic-conjunct-break))
      and @('emoji');
      @('kestrel/unicode/grapheme-clusters-normalization')
      for the theorems about the grapheme clusters
      of canonically equivalent texts,
      which loads @('grapheme-clusters') and @('normalization');
      @('kestrel/unicode/grapheme-cluster-states')
      for @(tsee grapheme-clusters-from-state),
      which loads @('grapheme-clusters');
      @('kestrel/unicode/grapheme-cluster-regexes')
      for @(tsee extended-grapheme-cluster-regex),
      @(tsee legacy-grapheme-cluster-regex) and @(tsee regex-clusters),
      which loads @('grapheme-clusters');
      @('kestrel/unicode/grapheme-cluster-regex-equivalence')
      for the theorems that the regular expressions
      determine the clusters of the rules,
      which loads @('grapheme-cluster-regexes')
      and @('grapheme-cluster-states').")
    (xdoc::li
     "@('kestrel/unicode/word-boundaries')
      for @(tsee words) and @(tsee word-boundary-p),
      which loads @('word-break') and @('emoji');
      @('kestrel/unicode/word-boundaries-grapheme-clusters')
      for the theorems about the word boundaries
      and the grapheme clusters,
      which loads @('word-boundaries'), @('grapheme-clusters')
      and @('normalization').")
    (xdoc::li
     "@('kestrel/unicode/sentence-break')
      for @(tsee code-point-sentence-break);
      @('kestrel/unicode/sentence-boundaries')
      for @(tsee sentences) and @(tsee sentence-boundary-p),
      which loads @('sentence-break');
      @('kestrel/unicode/sentence-break-derivation')
      for the theorems that give the values of @('Sentence_Break')
      in terms of other properties,
      which loads @('sentence-break'), @('general-category'),
      @('grapheme-extend'), @('white-space'), @('alphabetic'),
      @('punctuation-properties')
      and @('kestrel/unicode/line-break-numeric-quotation'),
      the part for @(tsee line-break-numeric-p)
      and @(tsee line-break-quotation-p);
      @('kestrel/unicode/sentence-boundaries-grapheme-clusters')
      for the theorems about the sentence boundaries,
      the grapheme clusters and the words,
      which loads @('sentence-boundaries'), @('grapheme-clusters')
      and @('word-boundaries').")
    (xdoc::li
     "@('kestrel/unicode/variation-sequences')
      for @(tsee variation-sequence-p),
      @(tsee standardized-variation-sequence-p)
      and @(tsee emoji-variation-sequence-p),
      which loads @('grapheme-clusters'), @('variation-selectors'),
      @('code-point-types'), @('combining-classes'), @('quick-check')
      and @('scripts');
      @('kestrel/unicode/emoji-sequences')
      for @(tsee rgi-emoji-p), @(tsee emoji-sequence-p)
      and the predicates of the kinds of emoji sequences,
      which loads @('variation-sequences');
      @('kestrel/unicode/emoji-qualification')
      for @(tsee fully-qualified-emoji-p),
      @(tsee minimally-qualified-emoji-p)
      and @(tsee unqualified-emoji-p),
      which loads @('emoji-sequences').")
    (xdoc::li
     "@('kestrel/unicode/east-asian-width')
      for @(tsee code-point-east-asian-width),
      which loads @('general-category') and @('emoji');
      @('kestrel/unicode/line-break-ambiguous')
      for @(tsee line-break-ambiguous-p);
      @('kestrel/unicode/display-width')
      for @(tsee code-point-display-width),
      which loads @('east-asian-width'), @('line-break-ambiguous'),
      @('default-ignorable'), @('grapheme-extend'),
      @('hangul-syllable-type'), @('prepended-concatenation-marks')
      and @('decompositions');
      @('kestrel/unicode/string-display-width')
      for @(tsee string-display-width),
      which loads @('display-width'), @('joining-type'),
      @('combining-classes'), @('emoji'), @('variation-sequences'),
      @('blocks') and @('kestrel/unicode/joining-group-alef-lam'),
      the part for @(tsee joining-group-alef-p)
      and @(tsee joining-group-lam-p).")
    (xdoc::li
     "@('kestrel/unicode/joining-group')
      for @(tsee code-point-joining-group),
      which loads @('joining-group-alef-lam') and @('joining-type');
      @('kestrel/unicode/line-break')
      for @(tsee code-point-line-break),
      which loads @('line-break-ambiguous')
      and @('line-break-numeric-quotation');
      @('kestrel/unicode/line-breaking')
      for @(tsee line-break-opportunities)
      and @(tsee mandatory-line-breaks),
      which loads @('line-break') and @('east-asian-width');
      @('kestrel/unicode/line-breaking-grapheme-clusters')
      for the texts with a break opportunity inside a grapheme cluster,
      which loads @('line-breaking') and @('grapheme-clusters');
      @('kestrel/unicode/vertical-orientation')
      for @(tsee code-point-vertical-orientation)
      and @(tsee vertical-orientation-of-cluster),
      which loads @('general-category');
      @('kestrel/unicode/grapheme-link')
      for @(tsee grapheme-link-p),
      which loads @('combining-classes').")
    (xdoc::li
     "@('kestrel/unicode/case-sensitive')
      for @(tsee case-sensitive-p),
      which loads @('case-mappings'), @('case-folding')
      and @('lowercase');
      @('kestrel/unicode/segment-starter')
      for @(tsee segment-starter-p),
      which loads @('composing-pairs') and @('combining-classes');
      @('kestrel/unicode/normalization-form-inert')
      for @(tsee nfd-inert-p), @(tsee nfc-inert-p),
      @(tsee nfkd-inert-p) and @(tsee nfkc-inert-p),
      which loads @('normalization-inert'), @('quick-check'),
      @('quick-check-theorems') and @('quick-check-algorithm-theorems');
      @('kestrel/unicode/normalization-stable')
      for @(tsee nfd-stable-p), @(tsee nfc-stable-p),
      @(tsee nfkd-stable-p) and @(tsee nfkc-stable-p),
      with the theorems that they hold
      of the code points that are inert under the forms,
      which loads @('normalization-form-inert').")
    (xdoc::li
     "@('kestrel/unicode/joining-type')
      for @(tsee code-point-joining-type);
      @('kestrel/unicode/joining-control-contexts')
      for @(tsee joining-controls-allowed-p) and @(tsee contextj-p),
      which loads @('joining-type'), @('general-category'),
      @('combining-classes'), @('indic-syllabic-category'),
      @('scripts'), @('normalization') and @('identifier-status').")
    (xdoc::li
     "@('kestrel/unicode/punycode')
      for @(tsee punycode-encode) and @(tsee punycode-decode),
      which loads only @('code-points') of this library;
      @('kestrel/unicode/idna-mapping-table')
      for @(tsee code-point-idna-status)
      and @(tsee code-point-idna-mapping),
      which loads @('nfkc-case-folding') and @('bidi-controls');
      @('kestrel/unicode/idna')
      for @(tsee idna-to-unicode) and @(tsee idna-to-ascii),
      which loads @('idna-mapping-table'), @('punycode'),
      @('normalization'), @('bidi-rule')
      and @('joining-control-contexts').")
    (xdoc::li
     "@('kestrel/unicode/collation')
      for @(tsee collation-sort-key) and @(tsee collation-compare),
      which loads @('ducet'), @('normalization'),
      @('general-category'), @('ideographic') and @('blocks').")
    (xdoc::li
     "@('kestrel/unicode/lowercase'), @('kestrel/unicode/uppercase'),
      @('kestrel/unicode/alphabetic'), @('kestrel/unicode/cased')
      and @('kestrel/unicode/case-ignorable')
      for @(tsee lowercase-p), @(tsee uppercase-p), @(tsee alphabetic-p),
      @(tsee cased-p) and @(tsee case-ignorable-p).
      Each loads @('general-category') and the ones before it in this list,
      and @('case-ignorable') also loads
      @('kestrel/unicode/word-break'),
      which is the part for @(tsee code-point-word-break).")
    (xdoc::li
     "@('kestrel/unicode/ideographic') for @(tsee ideographic-p)
      and @(tsee unified-ideograph-p),
      which loads @('general-category') for its theorems,
      and @('kestrel/unicode/ideographic-description')
      for @(tsee radical-p), @(tsee ids-unary-operator-p),
      @(tsee ids-binary-operator-p) and @(tsee ids-trinary-operator-p),
      which loads @('ideographic').")
    (xdoc::li
     "@('kestrel/unicode/hex-digits')
      for @(tsee hex-digit-p) and @(tsee ascii-hex-digit-p),
      which loads none of the other books of properties.")
    (xdoc::li
     "@('kestrel/unicode/punctuation-properties')
      for @(tsee dash-p), @(tsee hyphen-p), @(tsee quotation-mark-p),
      @(tsee terminal-punctuation-p) and @(tsee sentence-terminal-p),
      @('kestrel/unicode/diacritics-and-extenders')
      for @(tsee diacritic-p) and @(tsee extender-p),
      and @('kestrel/unicode/math')
      for @(tsee math-p) and @(tsee other-math-p).
      Each loads @('general-category') for its theorems.")
    (xdoc::li
     "@('kestrel/unicode/grapheme-base') for @(tsee grapheme-base-p),
      which loads @('grapheme-extend').")
    (xdoc::li
     "@('kestrel/unicode/logical-order-exception')
      for @(tsee logical-order-exception-p)
      and @('kestrel/unicode/modifier-combining-marks')
      for @(tsee modifier-combining-mark-p).
      Each loads @('general-category') and @('scripts'),
      and the second also loads @('combining-classes').")
    (xdoc::li
     "@('kestrel/unicode/indic-positional-category')
      for @(tsee code-point-indic-positional-category),
      which loads @('general-category') and @('logical-order-exception');
      and @('kestrel/unicode/age')
      for @(tsee code-point-age) and @(tsee age-at-most-p),
      which loads @('general-category') and @('noncharacters').")
    (xdoc::li
     "@('kestrel/unicode/escaped-code-points')
      for @(tsee escaped-code-point-p),
      which loads @('code-point-types') and @('grapheme-extend').")
    (xdoc::li
     "@('kestrel/unicode/case-mappings')
      for @(tsee uppercase-mapping), @(tsee lowercase-mapping),
      @(tsee titlecase-mapping) and the simple case mappings,
      which loads only the tables of the case mappings;
      @('kestrel/unicode/case-conversions')
      for @(tsee to-uppercase), @(tsee to-lowercase),
      @(tsee to-titlecase) and @(tsee to-titlecase-word),
      which loads @('case-mappings'), @('cased'), @('case-ignorable')
      and @('word-boundaries');
      @('kestrel/unicode/case-conversion-properties')
      for the theorems about converting twice
      and about the characters that are not cased,
      which loads @('case-folding');
      @('kestrel/unicode/tailored-case-conversions')
      for @(tsee to-lowercase-for-language),
      @(tsee to-uppercase-for-language)
      and @(tsee to-titlecase-for-language),
      which loads @('case-conversions')
      and @('kestrel/unicode/casing-contexts'),
      the part for the four casing contexts,
      which loads @('kestrel/unicode/soft-dotted'),
      the part for @(tsee soft-dotted-p), and @('combining-classes');
      @('kestrel/unicode/case-folding')
      for @(tsee full-case-folding), @(tsee simple-case-folding)
      and @(tsee to-casefold),
      which loads @('case-conversions');
      @('kestrel/unicode/turkic-case-folding')
      for @(tsee to-turkic-casefold) and @(tsee to-turkic-simple-casefold),
      which loads @('case-folding') and @('normalization');
      @('kestrel/unicode/icu-case-conversions')
      for @(tsee icu-to-uppercase), @(tsee icu-to-lowercase),
      @(tsee icu-titlecase-segment),
      @(tsee icu-case-closure-code-points)
      and @(tsee icu-string-case-closure),
      which loads @('tailored-case-conversions'), @('case-folding'),
      @('kestrel/unicode/simple-loose-matches'), @('decompositions'),
      @('normalization'), @('scripts') and @('general-category');
      @('kestrel/unicode/property-aliases')
      for @(tsee property-with-loose-alias),
      @(tsee property-value-with-loose-alias),
      @(tsee symbolic-value-loose-key) and @(tsee numeral-value)
      (see @(see numeric-value-matching)),
      which loads its tables only;
      @('kestrel/unicode/case-folding-by-case-mappings')
      for @(tsee to-simple-lowercase-of-uppercase),
      which loads @('case-folding');
      @('kestrel/unicode/nfkc-case-folding')
      for @(tsee nfkc-casefold), @(tsee nfkc-simple-casefold),
      @(tsee changes-when-nfkc-casefolded-p) and @(tsee to-nfkc-casefold),
      which loads @('case-folding'), @('normalization')
      and @('default-ignorable');
      @('kestrel/unicode/case-detection')
      for @(tsee changes-when-lowercased-p) and the other four properties,
      which loads @('case-folding') and @('normalization');
      @('kestrel/unicode/string-case-detection')
      for @(tsee lowercase-string-p) and the other four predicates,
      which loads @('case-detection');
      @('kestrel/unicode/caseless-matching')
      for @(tsee caseless-match-p) and the other three kinds of matching,
      which loads @('nfkc-case-folding') and @('xid');
      @('kestrel/unicode/case-folding-across-versions')
      for the theorems about the case foldings across versions,
      which loads @('caseless-matching')
      and @('normalization-across-versions').")
    (xdoc::li
     "@('kestrel/unicode/pattern-white-space')
      for @(tsee pattern-white-space-p),
      @('kestrel/unicode/white-space')
      for @(tsee white-space-p),
      and @('kestrel/unicode/pattern-syntax')
      for @(tsee pattern-syntax-p).")
    (xdoc::li
     "@('kestrel/unicode/default-ignorable'),
      @('kestrel/unicode/variation-selectors'),
      @('kestrel/unicode/join-controls'),
      @('kestrel/unicode/noncharacters'),
      @('kestrel/unicode/deprecated') and
      @('kestrel/unicode/prepended-concatenation-marks')
      for @(tsee default-ignorable-p), @(tsee variation-selector-p),
      @(tsee join-control-p), @(tsee noncharacter-p),
      @(tsee deprecated-p) and @(tsee prepended-concatenation-mark-p).")
    (xdoc::li
     "@('kestrel/unicode/bidi-controls') for @(tsee bidi-control-p),
      @(tsee bidi-explicit-formatting-p)
      and @(tsee bidi-explicit-formatting-class).")
    (xdoc::li
     "@('kestrel/unicode/bidi-brackets')
      for @(tsee code-point-bidi-bracket)
      and @(tsee code-point-bidi-paired-bracket-type),
      and @('kestrel/unicode/bidi-mirroring')
      for @(tsee code-point-bidi-mirroring-glyph),
      which loads @('bidi-brackets').")
    (xdoc::li
     "@('kestrel/unicode/bidirectional-algorithm')
      for @(tsee bidi-levels), @(tsee bidi-display-order)
      and @(tsee bidi-display),
      which loads @('bidi-class'), @('bidi-brackets'),
      @('bidi-mirroring'), @('decompositions') and @('general-category').
      The rules are in seven books that it loads,
      from @('bidi-characters') to @('bidi-display'),
      and the theorems about them
      in @('bidi-rearrangement'), @('bidi-left-to-right'),
      @('bidi-confinement'), @('bidi-guarded-theorem'),
      @('bidi-self-contained'), @('bidi-insertion-theorem'),
      @('bidi-canonical-equivalence'), @('bidi-canonical-theorem'),
      @('bidi-reordering-pairs') and @('bidi-boundary-neutrals'):
      see @(see bidirectional-algorithm).
      @('kestrel/unicode/bidi-lines')
      for @(tsee bidi-levels-of-line)
      and @(tsee bidi-display-order-of-line),
      which loads the first six of those seven books.
      @('kestrel/unicode/right-to-left-free')
      for @(tsee right-to-left-free-p),
      which loads only @('bidi-class').
      @('kestrel/unicode/bidi-rule')
      for @(tsee bidi-rule-p), @(tsee bidi-rule-strict-p)
      and @(tsee bidi-rule-wide-p),
      which loads @('bidi-class'), @('bidi-brackets')
      and @('right-to-left-free'), and not the algorithm.
      @('kestrel/unicode/bidi-rule-display')
      for @(tsee bidi-name-display) and @(tsee bidi-name-read),
      which loads the rules of the algorithm up to the bracket pairs
      (@('bidi-neutral-types')) and not the rest.
      @('kestrel/unicode/bidi-rule-display-theorem')
      for the theorems that the algorithm displays a name
      that satisfies @(tsee bidi-rule-wide-p)
      as @(tsee bidi-name-display) says,
      which loads the whole algorithm.
      @('kestrel/unicode/bidi-bracket-pair-directions')
      for @(tsee bidi-paragraph-directed-pairs),
      which loads the rules of the algorithm up to the resolved levels
      (@('bidi-resolved-levels')) and not the rest.
      @('kestrel/unicode/bidi-plain-bracket-pairs')
      for the two theorems about those pairs in a plain paragraph
      (see @(see bidi-plain-bracket-pairs)),
      which loads @('bidi-bracket-pair-directions')
      and @('bidi-confinement').")
    (xdoc::li
     "@('kestrel/unicode/normalization') for @(tsee nfd), @(tsee nfc),
      @(tsee nfkd) and @(tsee nfkc),
      for the predicates that say that a list is in one of these forms,
      such as @(tsee nfc-memberp),
      for @(tsee canonical-equivalent-p)
      and @(tsee compatibility-equivalent-p),
      and for what the forms are made of.
      This is the largest part.")
    (xdoc::li
     "@('kestrel/unicode/composing-pairs')
      for @(tsee composes-with-following-p)
      and @(tsee composes-with-previous-p);
      @('kestrel/unicode/composition-exclusions')
      for @(tsee composition-exclusion-p)
      and the derivation of @('Full_Composition_Exclusion'),
      which loads @('compositions') and @('combining-classes');
      @('kestrel/unicode/normalization-inert')
      for @(tsee normalization-inert-p) and the theorems
      that each form normalizes separately
      what is before and what is after an inert code point;
      @('kestrel/unicode/normalization-members') for the theorems
      about the code points that occur in a form of a list;
      @('kestrel/unicode/normalization-substrings') for the theorems
      that every part of a list in a form is in the form;
      @('kestrel/unicode/stream-safe')
      for @(tsee stream-safe-p) and @(tsee stream-safe-process);
      and @('kestrel/unicode/normalization-across-versions')
      for the theorems that the forms of text
      whose characters are assigned in a version of Unicode
      are the same in every later version,
      which also loads @('general-category').
      Each of these loads @('normalization').")
    (xdoc::li
     "@('kestrel/unicode/identifier-closure') for the theorems
      that normalizing an identifier gives an identifier,
      and for the derivation of @('XID_Start') and @('XID_Continue').
      It loads @('xid'), @('id') and @('normalization').")
    (xdoc::li
     "@('kestrel/unicode/identifier-syntax')
      for @(tsee identifier-syntax-p) and @(tsee identifier-classes),
      which loads no table;
      @('kestrel/unicode/identifier-profiles')
      for @(tsee default-identifier-classes),
      @(tsee optional-characters-profile) and the other profiles,
      which loads @('identifier-syntax'), @('xid'), @('id'),
      @('id-compat-math') and @('default-ignorable');
      @('kestrel/unicode/immutable-identifiers')
      for @(tsee immutable-identifier-p),
      and @('kestrel/unicode/whitespace-and-syntax')
      for @(tsee pattern-white-space-class),
      @(tsee lexical-sets-disjoint-p) and @(tsee operator-identifier-p);
      each of these two loads @('identifier-profiles'),
      @('pattern-white-space'), @('pattern-syntax')
      and @('general-category').
      @('kestrel/unicode/hashtag-identifiers')
      for @(tsee hashtag-identifier-p)
      and @(tsee hashtag-identifiers-match-p),
      which loads @('identifier-syntax'), @('xid'), @('emoji')
      and @('nfkc-case-folding').")
    (xdoc::li
     "@('kestrel/unicode/identifier-comparison')
      for @(tsee equivalent-normalized-identifiers-p),
      @(tsee filtered-normalized-identifier-p)
      and the same two for case folding.
      It loads @('identifier-profiles'), @('identifier-closure'),
      @('caseless-matching'), @('string-case-detection')
      and @('quick-check-algorithm-theorems').
      @('kestrel/unicode/identifier-case-closure') for the theorems
      that the case conversions and the case foldings of an identifier
      are identifiers.
      It loads @('xid'), @('case-conversions') and @('case-folding').")
    (xdoc::li
     "@('kestrel/unicode/quick-check') for the quick check properties.")
    (xdoc::li
     "@('kestrel/unicode/quick-check-theorems') for the theorems
      that relate the quick check properties to the normalization forms.
      It loads @('quick-check') and @('normalization').")
    (xdoc::li
     "@('kestrel/unicode/quick-check-algorithm')
      for @(tsee nfc-quick-check-of-list)
      and the same function for each of the other three forms.
      It loads @('quick-check') and @('combining-classes'),
      and not @('normalization').
      @('kestrel/unicode/quick-check-algorithm-theorems') for the theorems
      that relate the answers of these functions
      to the normalization forms.
      It loads @('quick-check-algorithm'), @('normalization')
      and @('composing-pairs').")
    (xdoc::li
     "@('kestrel/unicode/names') for @(tsee code-point-name),
      @(tsee name-code-point) and @(tsee loose-name-code-point).
      It loads @('jamo-short-names'), @('hangul')
      and @('general-category'),
      and the tables of the names, which are the largest of the library
      and which this part, the next two and the character classes load.
      @('kestrel/unicode/jamo-short-names') for @(tsee jamo-short-name)
      loads the table of the short names of the jamo
      and not those of the names.")
    (xdoc::li
     "@('kestrel/unicode/name-aliases')
      for @(tsee code-point-name-aliases),
      @(tsee name-or-alias-code-point)
      and @(tsee loose-name-or-alias-code-point).
      It loads @('names').")
    (xdoc::li
     "@('kestrel/unicode/code-point-labels') for @(tsee code-point-label)
      and @(tsee code-point-name-or-label).
      It loads @('name-aliases') and @('code-point-types').")
    (xdoc::li
     "@('kestrel/unicode/code-point-types')
      for @(tsee code-point-basic-type).
      It loads @('general-category') and @('noncharacters').")
    (xdoc::li
     "@('kestrel/unicode/utf-8') for the theorems that connect this library
      to the UTF-8 decoder of @('[books]/unicode'), which it loads,
      and @('kestrel/unicode/utf-8-substitution')
      for the UTF-8 decoder that puts U+FFFD for ill-formed parts;
      it loads @('utf-8').
      Neither loads a table.")
    (xdoc::li
     "@('kestrel/unicode/compatibility-properties')
      for @(tsee has-compatibility-property-p)
      and @(tsee compatibility-property-ranges),
      which loads @('alphabetic'), @('lowercase'), @('uppercase'),
      @('white-space'), @('hex-digits'), @('join-controls')
      and @('general-category');
      @('kestrel/unicode/simple-loose-matches')
      for @(tsee simple-case-equivalents), @(tsee simple-loose-match-p)
      and @(tsee ranges-simple-case-closure),
      which loads @('compatibility-properties'), @('case-folding')
      and @('blocks');
      and @('kestrel/unicode/line-boundaries')
      for @(tsee newline-sequence-length) and @(tsee logical-lines),
      which loads no table.")
    (xdoc::li
     "@('kestrel/unicode/regular-expressions')
      for @(tsee regular-expression-match-p),
      @(tsee regular-expression-match-ends)
      and @(tsee regular-expression-search);
      it loads @('character-classes') for @(tsee character-class),
      which loads @('property-string-classes'),
      @('property-classes') and @('simple-loose-matches'),
      and with them the tables of the properties
      that a character class can name,
      those of the names of the code points among them.
      @('kestrel/unicode/case-insensitive-matching')
      for @(tsee regular-expression-case-insensitive);
      it loads @('regular-expressions').
      @('kestrel/unicode/regular-expression-match-orders')
      for @(tsee regular-expression-ordered-search),
      the first match in an order that has a name;
      it loads @('regular-expressions').
      @('kestrel/unicode/regular-expression-ordered-captures')
      for @(tsee regular-expression-ordered-search-captures),
      that match with the stretches of the groups;
      it loads @('regular-expression-captures')
      and @('regular-expression-match-orders').
      @('kestrel/unicode/regular-expression-match-iterations')
      for @(tsee regular-expression-all-matches),
      the matches of a text one after the other
      in an iteration that has a name;
      it loads @('regular-expression-match-orders').
      @('kestrel/unicode/string-classes')
      for @(tsee string-class), the character classes with strings
      and the properties of strings,
      and for @(tsee string-class-expression);
      it loads @('regular-expressions') and @('emoji-sequences').")
    (xdoc::li
     "@('kestrel/unicode/utf-16') and @('kestrel/unicode/utf-32')
      for the encoding forms UTF-16 and UTF-32,
      and @('kestrel/unicode/encoding-schemes')
      for their encoding schemes; it loads the other two.
      None of the three loads a table.
      @('kestrel/unicode/binary-order')
      for the theorems about the order of encoded strings,
      which loads @('utf-8'), @('utf-16') and @('utf-32').
      @('kestrel/unicode/encoding-form-conversions')
      for the conversions between UTF-8, UTF-16 and UTF-32,
      which loads @('utf-8-substitution'), @('utf-16') and @('utf-32'),
      and no table.
      @('kestrel/unicode/cesu-8') for CESU-8,
      which loads @('utf-8-substitution') and @('utf-16'),
      and no table.
      @('kestrel/unicode/code-unit-offsets')
      for the number of code units of a text
      and the offsets of its positions,
      which loads @('utf-8-substitution') and @('utf-16'),
      and no table.
      The code point boundaries of UTF-8
      are in @('utf-8-substitution').")
    (xdoc::li
     "@('kestrel/unicode/property-relations') for the theorems
      that relate properties to each other.
      It loads the books of all the properties that it relates."))
   (xdoc::p
    "A model of a language whose identifiers follow [UAX #31]
     typically needs @('xid');
     @('identifier-profiles') if its identifiers
     have other characters than the default ones,
     or characters that stand only in the middle;
     @('identifier-comparison') if it compares identifiers
     under a normalization form or under case folding,
     or allows only those that are in such a form;
     @('normalization') if it normalizes or compares identifiers,
     and then @('identifier-closure') for the theorems
     that what it normalizes is still an identifier,
     and @('normalization-inert') for the theorems
     that normalization does not reach across its delimiters;
     @('normalization-across-versions') if it is to show
     that its programs mean the same
     when the implementation moves to a later version of Unicode;
     @('general-category') if its identifiers or its white space
     are defined by general categories;
     and @('pattern-white-space'), @('bidi-controls')
     and the books of the other properties
     if its white space or the characters that it rejects
     are defined by those properties;
     and @('names'), or @('name-aliases'),
     if it has escape sequences
     that denote a character by its name or by an alias of its name.
     A model of the regular expressions of a language
     typically needs @('compatibility-properties')
     for its classes of characters,
     @('simple-loose-matches') if it matches without regard to case,
     and @('line-boundaries') for the lines of a text;
     @('regular-expressions') has an abstract syntax
     and the matching to relate it to.
     None of these loads the tests.
     A book in another package can call the functions of this library
     with the package prefix once it has included the book;
     to import their names into another package,
     the file that defines that package has to include
     @('kestrel/unicode/portcullis') first.
     The property functions take code points,
     so a model that has its own type of code points or scalar values
     needs a theorem that its values are code points of this library.
     See the file @('README.md') for more.")
   (xdoc::h3 "Definitions that are not from the specifications")
   (xdoc::p
    "Nearly all the definitions of this library
     formalize the Unicode specifications,
     and are meant as the target of the formal verification
     of an implementation that follows those specifications.
     A few say what implementations do otherwise, and are kept apart
     in two categories.
     A nonconforming behavior is one that is not
     what a specification asks for:
     see @(see nonconforming-behavior).
     An unspecified behavior is one that the specifications
     do not address, so that implementations have to choose:
     see @(see unspecified-behavior).
     These definitions are not stated
     with the way an implementation works,
     and are not by themselves a model of one.")
   (xdoc::p
    "This library does not depend on a model of a programming language,
     and it has no specification of one implementation.
     A definition is here when it can be stated
     without naming an implementation,
     with the Unicode data and the other definitions of this library,
     and it is of use beyond one implementation, actual or future.
     A definition that can only be stated
     in terms of how one implementation works
     (its syntax, its interface, the automaton that it builds)
     belongs with the model of the programming language
     of that implementation, which builds on this library.
     The file @('README.md') says more.")
   (xdoc::h3 "Versions")
   (xdoc::p
    "The properties of code points depend on the version of Unicode.
     Every function of this library that depends on the version
     takes it as an explicit argument;
     there is no default version and no notion of latest version.
     See @(see versions).")
   (xdoc::h3 "Data")
   (xdoc::p
    "The tables in the @('data') directory are generated,
     by the script @('tools/generate-ucd-books.py'),
     from the files of the Unicode Character Database
     of each supported version.
     Each generated book says which file it comes from,
     with the URL of the file and the SHA-256 of its contents.
     Derived properties are read from the derived files of the database;
     they are not recomputed.
     See the file @('README.md') for how to regenerate the tables
     and how to add a version.")
   (xdoc::p
    "Some of the generated books are not from that database,
     but from data files of Unicode Technical Standards
     that are published for each version of Unicode:
     the tables of @('Identifier_Status') and @('Identifier_Type')
     and the table of the prototypes of confusable characters,
     from three files of [UTS #39];
     the emoji sequences, from two files of [UTS #51];
     the IDNA Mapping Table and the test of [UTS #46],
     from its two files;
     and the DUCET, from a file of [UTS #10].
     The files of four conformance tests, those of normalization,
     of the bidirectional algorithm on classes and on characters,
     and of the Unicode Collation Algorithm,
     are not written as books:
     the directory @('data/tests') has them as Unicode publishes them,
     in archives compressed with @('xz'),
     which the tests read when they are certified.")
   (xdoc::p
    "The tables are lists of ranges of code points,
     tree maps from code points to values,
     or lists of runs of code points with the same value,
     with fixtypes that are checked when the books are certified:
     see @(see tables).
     A few sets of code points that are computed from the tables
     are tree sets: see @(tsee code-point-set).")
   (xdoc::h3 "Representation")
   (xdoc::p
    "Code points are natural numbers, never ACL2 characters.
     All the functions are in logic mode and guard-verified.")
   (xdoc::h3 "Validation")
   (xdoc::p
    "The books in the @('tests') directory run, when they are certified,
     the whole normalization conformance test
     of the Unicode Character Database,
     the conformance tests of the bidirectional algorithm,
     and the tests of the grapheme clusters, of the word boundaries,
     of the sentence boundaries, of the line breaking algorithm,
     of Unicode IDNA Compatibility Processing
     and of the Unicode Collation Algorithm,
     for each supported version.
     In addition, the results of the functions of this library
     on every code point have been compared with those of
     independent implementations of the same versions of Unicode:
     the Rust crates that the Rust compiler uses,
     the standard library of Rust,
     the standard library of Python, the ICU library,
     and, for the properties of characters, the simple case mappings
     and the case closures, the ICU4X library.
     The tools for that are in the @('validation') directory,
     and the file @('README.md') says how to run them
     and what was compared.
     The sets of emoji that are recommended for general interchange
     have been compared with those of the ICU library too,
     the grapheme clusters, the words and the sentences
     of random strings
     with those of the ICU library and of a Rust crate,
     the conversions of random strings to titlecase,
     their conversions tailored for a language,
     their case foldings for Turkic languages
     and their toNFKC_Casefold
     with those of the ICU library,
     the restriction levels of random strings
     with those of the ICU library and of a Rust crate,
     the widths of random strings on a display
     with those of a Rust crate,
     the case conversions and the case foldings of strings
     with those of the ICU4X library,
     the names of the values of the properties and their matching
     with those of the ICU4X library, for the properties
     whose values have names in it,
     the compatibility properties of regular expressions,
     the code points that match without regard to case
     and the lines of random texts
     with those of the ICU library,
     the break opportunities of random strings
     with those of the ICU library and of the ICU4X library,
     ToUnicode and ToASCII of random domain names
     with those of the ICU library,
     three classes of the regular expressions of Python
     with what they are in terms of the properties,
     the first matches of random regular expressions
     with those of a Rust crate,
     and the encoders and decoders of UTF-16 and UTF-32
     with the codecs of Python.")
   (xdoc::h3 "References")
   (xdoc::p
    "In the documentation of this library,
     [Unicode] refers to the core specification of the Unicode Standard,
     whose definitions are numbered D1, D2, etc.,
     and whose conformance clauses are numbered C1, C2, etc.;
     and [UAX #n] refers to the Unicode Standard Annex with that number:
     [UAX #9] is the Unicode Bidirectional Algorithm,
     [UAX #11] is East Asian Width,
     [UAX #14] is the Unicode Line Breaking Algorithm,
     [UAX #15] is Unicode Normalization Forms,
     [UAX #24] is Unicode Script Property,
     [UAX #29] is Unicode Text Segmentation,
     [UAX #31] is Unicode Identifiers and Syntax,
     [UAX #44] is the Unicode Character Database,
     [UAX #50] is Unicode Vertical Text Layout
     and [UAX #53] is Unicode Arabic Mark Rendering.
     [UTS #n] refers to the Unicode Technical Standard with that number:
     [UTS #10] is the Unicode Collation Algorithm,
     [UTS #18] is Unicode Regular Expressions,
     [UTS #39] is Unicode Security Mechanisms,
     [UTS #46] is Unicode IDNA Compatibility Processing,
     [UTS #51] is Unicode Emoji
     and [UTS #55] is Unicode Source Code Handling.
     [UTR #26] is the Unicode Technical Report
     Compatibility Encoding Scheme for UTF-16: 8-Bit (CESU-8).
     [RFC n] refers to the Request for Comments with that number,
     of the Internet Engineering Task Force:
     [RFC 3492] is Punycode: A Bootstring encoding of Unicode
     for Internationalized Domain Names in Applications (IDNA),
     [RFC 5892] is The Unicode Code Points
     and Internationalized Domain Names for Applications (IDNA),
     and [RFC 5893] is Right-to-Left Scripts
     for Internationalized Domain Names for Applications (IDNA).
     [Stability] refers to the "
    (xdoc::ahref "https://unicode.org/policies/stability_policy.html"
                 "Unicode Character Encoding Stability Policies")
    ", which say what will not change in later versions of the standard;
     its policies are cited by their names.
     [XML] refers to "
    (xdoc::ahref "https://www.w3.org/TR/xml/"
                 "Extensible Markup Language (XML) 1.0 (Fifth Edition)")
    ", a Recommendation of the World Wide Web Consortium,
     with which [UAX #31] compares its identifiers.
     [POSIX] refers to the "
    (xdoc::ahref
     "https://pubs.opengroup.org/onlinepubs/009695399/basedefs/xbd_chap07.html"
     "chapter Locale")
    " of the Base Definitions volume of
     The Open Group Base Specifications Issue 6,
     IEEE Std 1003.1, 2004 Edition,
     which is the edition that [UTS #18] refers to
     for the classes of characters of POSIX
     (the Portable Operating System Interface).
     [ECMA-262] refers to the section "
    (xdoc::ahref
     "https://tc39.es/ecma262/2026/multipage/text-processing.html"
     "Text Processing")
    " of the ECMAScript 2026 Language Specification,
     the 17th edition of the standard ECMA-262 of Ecma International.
     Its operation @('RepeatMatcher'), under Pattern Semantics,
     is the rule for a repetition of one of the orders of the matches
     of a regular expression
     (see @(see regular-expression-match-orders)).")
   (xdoc::p
    "[unicode-width] and [unicode-security] refer to two libraries
     for the Rust programming language, which the Rust compiler uses.
     They define things that Unicode does not.
     The library "
    (xdoc::ahref "https://github.com/unicode-rs/unicode-width"
                 "@('unicode-width')")
    " gives the width of a character and of a string on a display
     (see @(see display-width) and @(see display-width-of-strings)),
     in its versions 0.2.1, 0.2.2 and 0.2.3,
     which are for Unicode 16.0.0, 17.0.0 and 18.0.0.
     The library "
    (xdoc::ahref "https://github.com/unicode-rs/unicode-security"
                 "@('unicode-security')")
    " gives the potential mixed-script confusables
     (see @(see potential-mixed-script-confusables)),
     in its versions 0.1.2 and 0.1.3,
     which are for Unicode 16.0.0 and 18.0.0.
     For the programs that use the two libraries,
     see @(see unicode-coverage).")
   (xdoc::p
    "[ICU] refers to the documentation of the properties of characters
     of the International Components for Unicode,
     a library of the Unicode Consortium:
     the file "
    (xdoc::ahref
    "https://unicode-org.github.io/icu-docs/apidoc/released/icu4c/uchar_8h.html"
    "@('unicode/uchar.h')")
    " of ICU4C, and the function @('isInert')
     of the class @('Normalizer2') of ICU4C.
     Six of the properties that the file describes
     are not properties of Unicode:
     @('Case_Sensitive') (see @(see case-sensitive)),
     @('Segment_Starter') (see @(see segment-starters)),
     and @('NFD_Inert'), @('NFC_Inert'), @('NFKD_Inert')
     and @('NFKC_Inert') (see @(see inert-under-normalization-forms)).")
   (xdoc::p
    "[ICU4X] refers to the component for case mapping of ICU4X,
     a library of the Unicode Consortium
     for the Rust programming language: the crate "
    (xdoc::ahref "https://docs.rs/icu_casemap/2.4.0/icu_casemap/"
                 "@('icu_casemap')")
    ", in its versions 2.3.0 and 2.4.0,
     whose data are for Unicode 17.0.0 and 18.0.0.
     Its documentation describes its operations
     and gives examples of them;
     the rules for Greek, for Dutch and for Armenian
     are in its source code,
     which for the uppercase of Greek refers to the page "
    (xdoc::ahref "https://icu.unicode.org/design/case/greek-upper"
                 "Greek Upper")
    " of the design documents of ICU.
     See @(see icu-case-conversions).")
   (xdoc::p
    "Each topic of this library says where its definitions come from:
     a document of Unicode, a Request for Comments, [XML], [POSIX],
     [ECMA-262], or one of the four libraries above, cited as above;
     or this library itself, for a notion of its own,
     and then the topic says so.
     Where a function, a type, or a section of theorems or examples
     cites nothing, its source is that of the topic that it is under.
     The representations of the tables (see @(see tables))
     are this library's own."))
  :order-subtopics (code-points
                    utf-8
                    utf-16
                    utf-32
                    encoding-schemes
                    encoding-form-conversions
                    binary-order
                    cesu-8
                    versions
                    xid
                    id-properties
                    normalization
                    identifier-closure
                    identifier-syntax
                    identifier-profiles
                    immutable-identifiers
                    whitespace-and-syntax
                    hashtag-identifiers
                    identifier-comparison
                    identifier-case-closure
                    identifier-status
                    confusables
                    confusable-detection
                    mixed-script-detection
                    mixed-number-detection
                    unlikely-mark-sequences
                    restriction-level-detection
                    potential-mixed-script-confusables
                    joining-control-contexts
                    idna
                    collation
                    identifier-word-boundaries
                    source-code-security-profile
                    block-comment-extent
                    multiple-visual-forms
                    source-code-ordering
                    scripts
                    pattern-white-space
                    white-space
                    alphabetic
                    lowercase
                    uppercase
                    cased
                    case-ignorable
                    case-mappings
                    case-conversions
                    case-folding
                    nfkc-case-folding
                    case-detection
                    caseless-matching
                    compatibility-properties
                    simple-loose-matches
                    line-boundaries
                    regular-expressions
                    bidi-controls
                    bidi-class-property
                    bidi-paired-brackets
                    bidi-mirroring
                    bidirectional-algorithm
                    names
                    name-aliases
                    property-aliases
                    code-point-labels
                    code-point-types
                    escaped-code-points
                    grapheme-cluster-boundaries
                    grapheme-cluster-break-property
                    grapheme-extend
                    indic-conjunct-break-property
                    word-boundaries
                    word-break-property
                    sentence-boundaries
                    sentence-break-property
                    east-asian-width-property
                    line-break-ambiguous
                    line-break-numeric-and-quotation
                    display-width
                    joining-group-alef-and-lam
                    joining-type-property
                    joining-group-property
                    line-break-property
                    line-breaking
                    vertical-orientation-property
                    indic-positional-category-property
                    age-property
                    grapheme-link
                    icu-case-conversions
                    case-sensitive
                    emoji-sequences
                    variation-sequences
                    nonconforming-behavior
                    unspecified-behavior
                    tables))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc nonconforming-behavior
  :parents (unicode)
  :short "The definitions of this library for behaviors
          that are not what a specification asks for."
  :long
  (xdoc::topstring
   (xdoc::p
    "Nearly all the definitions of this library
     formalize the Unicode Standard, its annexes,
     the Unicode Technical Standards and Reports,
     and the few other specifications that those rely on.
     Each says which rule or which table it comes from.
     Together they are meant as the target of the formal verification
     of an implementation that follows the specifications:
     such an implementation is correct
     if it computes what these definitions say.")
   (xdoc::p
    "An implementation does not always follow the specifications.
     Where a specification asks for a behavior
     and an implementation has another,
     the implementation does not conform to the specification there:
     its behavior is nonconforming,
     and the implementation cannot be verified
     against the definitions of the first kind alone:
     there must also be a definition of what it does.
     The definitions of nonconforming behaviors are under this topic.
     Each says that it is one,
     and what the specification asks for.
     They are stated with the Unicode data
     and the other definitions of this library,
     not with the way an implementation works;
     @(see unicode-coverage), and a comment in the book of each,
     say which implementations are known to have them.
     They are not, by themselves, a model of an implementation.
     See also @(see unspecified-behavior),
     for what the specifications do not address.")
   (xdoc::p
    "The definitions of nonconforming behaviors are these.")
   (xdoc::ul
    (xdoc::li
     "The line boundaries of regular expression engines
      that have fewer line terminators
      than [UTS #18, Section 1.6] asks for:
      see @(see regular-expression-line-variants).")
    (xdoc::li
     "The comparison of strings by the simple uppercase mapping
      followed by the simple lowercase mapping,
      where the Unicode Standard defines
      the comparison without regard to case by the case folding
      [Unicode, Section 3.13.3]:
      see @(see case-folding-by-case-mappings)."))))

;;;;;;;;;;;;;;;;;;;;

(defxdoc unspecified-behavior
  :parents (unicode)
  :short "The definitions of this library for behaviors
          that the specifications do not address."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the Unicode specifications say nothing,
     an implementation has to choose,
     and two implementations that both follow the specifications
     can choose differently.
     Such a behavior is unspecified.
     To verify an implementation,
     there must be a definition of the behavior that it chose,
     which is not a definition of a specification.
     The definitions of unspecified behaviors are under this topic.
     Each says that it is one,
     and that the specification of its subject does not address it.
     They are stated with the Unicode data
     and the other definitions of this library,
     not with the way an implementation works;
     @(see unicode-coverage), and a comment in the book of each,
     say which implementations are known to have them.
     They are not, by themselves, a model of an implementation:
     one that has them may differ from this library in other ways,
     which need definitions that are not here.
     A behavior that can only be stated
     with the way one implementation works
     is not in the books of this library:
     its place is with the model of the programming language
     of that implementation, which builds on this library.
     See also @(see nonconforming-behavior),
     for what is not what a specification asks for.")
   (xdoc::p
    "The definitions of unspecified behaviors are these.")
   (xdoc::ul
    (xdoc::li
     "The order in which a regular expression matcher tries the matches,
      and with it the match that a search finds,
      the lazy repetitions,
      and the way in which the repetitions with numbers are built:
      see @(see regular-expression-match-order).
      [UTS #18] does not say which match an engine finds.")
    (xdoc::li
     "Two more orders of the matches,
      which differ from the first and from each other in the repetitions
      of a part that can match the empty stretch,
      with a name for each of the three orders:
      see @(see regular-expression-match-orders).
      The three are the same order, by a theorem,
      for a regular expression without such a repetition.")
    (xdoc::li
     "The groups of regular expressions and their captures:
      see @(see regular-expression-captures).
      [UTS #18] says nothing about groups.
      The captures in each of the three named orders,
      where the third order starts each repetition
      without the captures of the repeated part, as [ECMA-262] says:
      see @(see regular-expression-ordered-captures).")
    (xdoc::li
     "The matches of a regular expression in a text,
      one after the other, in three iterations with a name for each,
      which differ in what follows a match of the empty stretch:
      see @(see regular-expression-match-iterations).
      The three give the same list, by a theorem,
      for a regular expression that cannot match the empty stretch.")
    (xdoc::li
     "The strings that are numerals
      for the values of the numeric properties,
      such as the number of a combining class:
      see @(see numeric-value-matching).
      [UAX #44, Section 5.9.1] has examples
      and no syntax for the numerals.")
    (xdoc::li
     "The number of columns that a character takes on a display,
      by the rules of a library:
      see @(see display-width).
      Unicode does not define this number.")
    (xdoc::li
     "The code points that a display for programmers writes as escapes:
      see @(see escaped-code-points).")
    (xdoc::li
     "The characters that a library calls
      potential mixed-script confusables:
      see @(see potential-mixed-script-confusables).
      Unicode does not define these characters.")
    (xdoc::li
     "Case conversions that a library has
      and that the Unicode Standard leaves to tailorings:
      the uppercase for Greek, the titlecase of the Dutch IJ,
      the Armenian ligature, the titlecase of a segment
      and the case closure
      (see @(see icu-case-conversions)).")
    (xdoc::li
     "Six properties of characters that a library has
      and Unicode does not define:
      the case sensitive code points (see @(see case-sensitive)),
      the code points that are inert under each normalization form
      (see @(see inert-under-normalization-forms)),
      and the segment starters (see @(see segment-starters))."))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ tables
  :parents (unicode)
  :short "Representations of the tables
          of the Unicode Character Database."
  :long
  (xdoc::topstring
   (xdoc::p
    "Most of the data of this library is in tables of three kinds:")
   (xdoc::ul
    (xdoc::li
     "Lists of ranges of code points, for the binary properties:
      see @(see ranges).")
    (xdoc::li
     "Maps from code points to values,
      for the properties that have a value
      that most code points share:
      see @(see maps).")
    (xdoc::li
     "Lists of runs of code points with the same value,
      for the properties that have no such value,
      such as @('General_Category') and @('Script'),
      and for the properties whose values are sets,
      such as @('Script_Extensions'):
      see @(see runs).
      Each of these properties has a topic
      for the type of its values and for its runs:
      @(see general-category-tables), @(see script-tables),
      @(see bidi-class-tables), @(see block-tables),
      @(see identifier-type-tables),
      @(see grapheme-cluster-break-tables), @(see word-break-tables),
      @(see sentence-break-tables),
      @(see hangul-syllable-type-tables),
      @(see indic-syllabic-category-tables),
      @(see indic-positional-category-tables),
      @(see age-tables),
      @(see east-asian-width-tables),
      @(see joining-type-tables)
      and @(see idna-status-tables)."))
   (xdoc::p
    "The collation element tables of the Unicode Collation Algorithm
     are tree maps from sequences of code points
     to sequences of collation elements:
     see @(see collation-element-tables).")
   (xdoc::p
    "The emoji sequences and the variation sequences
     are lists of lists of code points:
     see @(see emoji-sequences) and @(see variation-sequences).")
   (xdoc::p
    "The names of the characters have tables of their own,
     a map from code points to strings and a list of patterns,
     and so do their aliases:
     see @(see name-tables).")
   (xdoc::p
    "All three kinds are fixtypes:
     a range is a product of two code points,
     a run is a product of two code points and a value,
     and the maps are @(see tmap::tmap)s
     whose keys and values have fixtypes.
     Every generated table is built with the constructors of its type,
     in the book that defines it,
     and the tables that are computed from the generated ones
     are checked against the recognizers of their types.
     For each table
     there is a function that selects the table of a version of Unicode
     and that returns a value of the type.")
   (xdoc::p
    "The tables of the lowest supported version are written in full.
     A table of a later version is written
     as the table of the version before it, if the two are the same,
     or as the changes to that table,
     if fewer than half of its items change,
     and otherwise in full.
     The changes to a list of ranges are
     the code points that lose the property and those that gain it,
     which @(tsee ranges-change) applies;
     the changes to a list of runs are its runs
     that are not runs of the table of the version before,
     which the functions @('...-run-list-change') of @(see runs) apply;
     and the changes to a map are its entries
     that are not entries of the map of the version before,
     which @(tsee tmap::update-from-alist) puts in.
     The changes are built with the constructors of their types
     and recorded when the book is certified,
     and the table is computed from them when the book is included,
     so the certificates do not record the tables of the later versions.
     The names of the characters are written in the same way:
     as the names that each version adds.
     A list of emoji sequences or of variation sequences
     is written as the list of the version before it,
     if the two are the same,
     and otherwise in full.")
   (xdoc::p
    "Membership in a list of ranges takes time linear in the number of ranges,
     and so does a lookup in a list of runs.
     The functions of the properties whose tables are long
     look up search trees of the tables in execution,
     in time logarithmic in the length of the table:
     see @(see range-trees).
     A lookup in a map takes time logarithmic in the size of the map.")
   (xdoc::p
    "Lists of ranges can be combined as sets of code points,
     with union, intersection, difference and complement:
     see @(see range-operations)."))
  :order-subtopics (ranges
                    range-operations
                    maps
                    runs
                    range-trees
                    general-category-tables
                    script-tables
                    bidi-class-tables
                    block-tables
                    identifier-type-tables
                    grapheme-cluster-break-tables
                    word-break-tables
                    sentence-break-tables
                    hangul-syllable-type-tables
                    indic-syllabic-category-tables
                    indic-positional-category-tables
                    age-tables
                    east-asian-width-tables
                    joining-type-tables
                    joining-group-tables
                    line-break-tables
                    vertical-orientation-tables
                    idna-status-tables
                    collation-element-tables
                    name-tables))
