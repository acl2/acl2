; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../xid")
(include-book "../pattern-white-space")
(include-book "../white-space")
(include-book "../bidi-controls")
(include-book "../normalization")
(include-book "../stream-safe")
(include-book "../quick-check-algorithm")
(include-book "../general-category")
(include-book "../default-ignorable")
(include-book "../variation-selectors")
(include-book "../join-controls")
(include-book "../noncharacters")
(include-book "../deprecated")
(include-book "../prepended-concatenation-marks")
(include-book "../pattern-syntax")
(include-book "../id")
(include-book "../scripts")
(include-book "../bidi-class")
(include-book "../blocks")
(include-book "../decimal-digits")
(include-book "../numeric")
(include-book "../decomposition-type")
(include-book "../bidi-mirroring")
(include-book "../soft-dotted")
(include-book "../ideographic")
(include-book "../ideographic-description")
(include-book "../hex-digits")
(include-book "../punctuation-properties")
(include-book "../diacritics-and-extenders")
(include-book "../math")
(include-book "../grapheme-base")
(include-book "../logical-order-exception")
(include-book "../modifier-combining-marks")
(include-book "../named-sequences")
(include-book "../emoji")
(include-book "../identifier-status")
(include-book "../skeleton")
(include-book "../mixed-scripts")
(include-book "../potential-mixed-script-confusables")
(include-book "../display-width")
(include-book "../joining-control-contexts")
(include-book "../names")
(include-book "../code-point-labels")
(include-book "../grapheme-cluster-break")
(include-book "../indic-conjunct-break")
(include-book "../case-ignorable")
(include-book "../case-detection")
(include-book "../nfkc-case-folding")
(include-book "../vertical-orientation")
(include-book "../grapheme-link")
(include-book "../joining-group")
(include-book "../line-break")
(include-book "../case-sensitive")
(include-book "../segment-starter")
(include-book "../normalization-form-inert")
(include-book "../hangul-syllable-type")
(include-book "../indic-syllabic-category")
(include-book "../sentence-break")
(include-book "../id-compat-math")
(include-book "../bidi-brackets")
(include-book "../compatibility-properties")
(include-book "../emoji-sequences")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that writes, to a file,
; what the functions of this library return for EVERY code point,
; in a version of Unicode.
; The file is then compared with the files that independent implementations
; of the same version of Unicode write in the same format:
; see the section "Validation" of ../README.md.
;
; The file has a header line and then one line for each code point,
; from 0 to #x10FFFF, with these fields, separated by semicolons:
;
;   cp      the code point
;   xids    1 if it has XID_Start, 0 otherwise
;   xidc    1 if it has XID_Continue, 0 otherwise
;   pws     1 if it has Pattern_White_Space, 0 otherwise
;   bidic   1 if it has Bidi_Control, 0 otherwise
;   bidif   its Bidi_Class if that is one of the explicit directional
;           formatting classes (LRE, RLE, LRO, RLO, PDF, LRI, RLI, FSI, PDI),
;           - otherwise
;   ccc     its Canonical_Combining_Class
;   fce     1 if it has Full_Composition_Exclusion, 0 otherwise
;   dm      its Decomposition_Mapping, as in UnicodeData.txt:
;           c: and the mapping if it is canonical,
;           k: and the mapping if it is a compatibility one,
;           - if there is none
;   nfd     the NFD form of the code point alone
;   nfc     the NFC form of the code point alone
;   nfkd    the NFKD form of the code point alone
;   nfkc    the NFKC form of the code point alone
;   gc      its General_Category, by its two-letter abbreviation
;   di      1 if it has Default_Ignorable_Code_Point, 0 otherwise
;   vs      1 if it has Variation_Selector, 0 otherwise
;   jc      1 if it has Join_Control, 0 otherwise
;   nchar   1 if it has Noncharacter_Code_Point, 0 otherwise
;   dep     1 if it has Deprecated, 0 otherwise
;   pcm     1 if it has Prepended_Concatenation_Mark, 0 otherwise
;   psyn    1 if it has Pattern_Syntax, 0 otherwise
;   ids     1 if it has ID_Start, 0 otherwise
;   idc     1 if it has ID_Continue, 0 otherwise
;   sc      its Script, by its four-letter code
;   scx     its Script_Extensions: the four-letter codes of the scripts,
;           in the order of the codes
;   bc      its Bidi_Class, by its abbreviation
;   blk     the name of its Block, with spaces, or No_Block
;   dd      its value as a decimal digit, or - if it is not one
;   emoji   1 if it has Emoji, 0 otherwise
;   epres   1 if it has Emoji_Presentation, 0 otherwise
;   emod    1 if it has Emoji_Modifier, 0 otherwise
;   ebase   1 if it has Emoji_Modifier_Base, 0 otherwise
;   ecomp   1 if it has Emoji_Component, 0 otherwise
;   extpict 1 if it has Extended_Pictographic, 0 otherwise
;   ri      1 if it has Regional_Indicator, 0 otherwise
;   idst    1 if its Identifier_Status is Allowed, 0 if it is Restricted
;   idty    its Identifier_Type: the names of the types,
;           in the order of the file IdentifierType.txt
;   skel    the internal skeleton of the code point alone
;   skelk   the same without the second step of the internal skeleton,
;           which removes the default ignorable code points
;           (an earlier definition, which some implementations have)
;   skelm   the internal skeleton of the letter a, the code point,
;           U+0301 COMBINING ACUTE ACCENT and U+0327 COMBINING CEDILLA
;   ass     its augmented script set: ALL, or the four-letter codes
;           of its elements, the scripts first, in the order of the codes,
;           and then those of Hanb, Hntl, Jpan and Kore that it has
;   wspace  1 if it has White_Space, 0 otherwise
;   name    its name, the Name property; empty if it has none
;   aliases its aliases, the Name_Alias property, in the order of the
;           file NameAliases.txt, separated by vertical bars;
;           each is the alias, a colon, and its type; empty if it has none
;   label   its label; empty if it has a name
;   gcb     its Grapheme_Cluster_Break, by its name in the file
;           GraphemeBreakProperty.txt, such as SpacingMark, or Other
;   incb    its Indic_Conjunct_Break: None, Linker, Consonant or Extend
;   gext    1 if it has Grapheme_Extend, 0 otherwise
;   alpha   1 if it has Alphabetic, 0 otherwise
;   lower   1 if it has Lowercase, 0 otherwise
;   upper   1 if it has Uppercase, 0 otherwise
;   cased   1 if it has Cased, 0 otherwise
;   ci      1 if it has Case_Ignorable, 0 otherwise
;   wb      its Word_Break, by its name in the file
;           WordBreakProperty.txt, such as MidNumLet, or Other
;   suc     its Simple_Uppercase_Mapping
;   slc     its Simple_Lowercase_Mapping
;   stc     its Simple_Titlecase_Mapping
;   uc      its Uppercase_Mapping
;   lc      its Lowercase_Mapping
;   tc      its Titlecase_Mapping
;   cwl     1 if it has Changes_When_Lowercased, 0 otherwise
;   cwu     1 if it has Changes_When_Uppercased, 0 otherwise
;   cwt     1 if it has Changes_When_Titlecased, 0 otherwise
;   cwcm    1 if it has Changes_When_Casemapped, 0 otherwise
;   scf     its Simple_Case_Folding
;   cf      its Case_Folding
;   cwcf    1 if it has Changes_When_Casefolded, 0 otherwise
;   nfkccf  its NFKC_Casefold
;   nfkcscf its NFKC_Simple_Casefold
;   cwkcf   1 if it has Changes_When_NFKC_Casefolded, 0 otherwise
;   pmsc    1 if it is a potential mixed-script confusable,
;           0 otherwise
;   eaw     its East_Asian_Width, by its short name, such as Na
;   lbai    1 if its Line_Break is AI, 0 otherwise
;   dw      its width in columns, outside an East Asian context,
;           or - for a control character
;   dwea    its width in columns in an East Asian context,
;           or - for a control character
;   jt      its Joining_Type, by its short name, such as D
;   cj1     1 if the label of U+0915 DEVANAGARI LETTER KA, the code
;           point and U+200D ZERO WIDTH JOINER satisfies the rules
;           CONTEXTJ (contextj-p), 0 otherwise
;   cj2     the same for the code point, U+200C ZERO WIDTH NON-JOINER
;           and U+0628 ARABIC LETTER BEH
;   cj3     the same for U+0628, U+200C and the code point
;   cj4     the same for U+0628, the code point, U+200C and U+0628
;   cj5     the same for U+0628, U+200C, the code point and U+0628
;   nt      its Numeric_Type: None, Decimal, Digit or Numeric
;   nv      its Numeric_Value, as a whole number or as a fraction
;           such as 1/2 or -1/2; - if it has none
;   bidim   1 if it has Bidi_Mirrored, 0 otherwise
;   dt      its Decomposition_Type, by its long name, such as Nobreak
;   sd      1 if it has Soft_Dotted, 0 otherwise
;   ideo    1 if it has Ideographic, 0 otherwise
;   ahex    1 if it has ASCII_Hex_Digit, 0 otherwise
;   hex     1 if it has Hex_Digit, 0 otherwise
;   dash    1 if it has Dash, 0 otherwise
;   hyphen  1 if it has Hyphen, 0 otherwise
;   qmark   1 if it has Quotation_Mark, 0 otherwise
;   term    1 if it has Terminal_Punctuation, 0 otherwise
;   sterm   1 if it has Sentence_Terminal, 0 otherwise
;   dia     1 if it has Diacritic, 0 otherwise
;   ext     1 if it has Extender, 0 otherwise
;   uideo   1 if it has Unified_Ideograph, 0 otherwise
;   radical 1 if it has Radical, 0 otherwise
;   idsun   1 if it has IDS_Unary_Operator, 0 otherwise
;   idsbin  1 if it has IDS_Binary_Operator, 0 otherwise
;   idstri  1 if it has IDS_Trinary_Operator, 0 otherwise
;   loe     1 if it has Logical_Order_Exception, 0 otherwise
;   mcm     1 if it has Modifier_Combining_Mark, 0 otherwise
;   math    1 if it has Math, 0 otherwise
;   gbase   1 if it has Grapheme_Base, 0 otherwise
;   vo      its Vertical_Orientation, by its short name, such as Tu
;   glink   1 if it has Grapheme_Link, 0 otherwise
;   jg      its Joining_Group, by its name in the file
;           PropertyValueAliases.txt, such as Teh_Marbuta_Goal
;   lb      its Line_Break, by its short name, such as OP
;   csens   1 if it has the property Case_Sensitive of ICU, 0 otherwise
;   segst   1 if it has the property Segment_Starter of ICU, 0 otherwise
;   nfdi    1 if it has the property NFD_Inert of ICU, 0 otherwise
;   nfci    1 if it has the property NFC_Inert of ICU, 0 otherwise
;   nfkdi   1 if it has the property NFKD_Inert of ICU, 0 otherwise
;   nfkci   1 if it has the property NFKC_Inert of ICU, 0 otherwise
;   hst     its Hangul_Syllable_Type, by its short name, such as LVT
;   insc    its Indic_Syllabic_Category, by its name, such as Virama
;   sb      its Sentence_Break, by its name in the file
;           SentenceBreakProperty.txt, such as ATerm, or Other
;   icms    1 if it has ID_Compat_Math_Start, 0 otherwise
;   icmc    1 if it has ID_Compat_Math_Continue, 0 otherwise
;   bmg     its Bidi_Mirroring_Glyph, or - if it has none
;   bpt     its Bidi_Paired_Bracket_Type: o, c or n
;   alnum   1 if it has the compatibility property alnum
;           [UTS #18, Annex C] in the standard variant, 0 otherwise
;   blank   the same for the compatibility property blank
;   graph   the same for the compatibility property graph
;   print   the same for the compatibility property print
;   xdigit  the same for the compatibility property xdigit
;   bemoji  1 if the code point alone is a basic emoji
;           (basic-emoji-p), 0 otherwise
;   bemojivs 1 if the code point followed by U+FE0F VARIATION
;           SELECTOR-16 is a basic emoji, 0 otherwise
;
; Numbers are in decimal; the code points of a sequence, and the items
; of a set, are separated by spaces.
;
; This book also defines a function that writes, to another file,
; what the library says about pairs of code points: whether they compose,
; and what the NFC form of the pair is.  The pairs are all the pairs
; (first, second) such that FIRST is the first code point of some pair
; that composes and SECOND is the second code point of some pair that
; composes (including the pairs that compose to Hangul syllables);
; so the file has all the pairs that compose, and many more that do not.
; Each line has the two code points, the code point they compose to
; (or - if they do not compose), and the NFC form of the pair,
; separated by spaces.
;
; A third function writes, to a third file,
; what the library says the Stream-Safe Text Process does
; to sequences of code points that have many non-starters in a row
; in Normalization Form KD.
; There are three sequences for each code point
; whose compatibility decomposition has a non-starter,
; and a few more.
; Each line has a sequence, the character >, and the result of the process,
; separated by spaces.
;
; A fourth function writes, to a fourth file,
; the answers of the quick check of a list of code points
; (the book quick-check-algorithm) for each of the four normalization forms.
; There are four sequences for each code point that is not a starter
; or whose value for one of the four quick check properties is not `yes',
; and a few more.
; Each line has a sequence, the character >, and the four answers,
; for NFD, NFC, NFKD and NFKC in that order,
; each as a letter (Y for `yes', N for `no', M for `maybe'),
; separated by spaces.
;
; A fifth function writes, to a fifth file, the named sequences:
; a line for each, with its name, a semicolon,
; and its code points, separated by spaces.
;
; The second, third, fourth and fifth files end with the line #end,
; which is written last.  A program that reads one of them
; takes a file without that line to be incomplete.
; The first file has a known number of lines.
;
; The functions here are in program mode: they do input/output,
; and they are not part of the library proper.

(program)

(defun dump-nats (nats channel state)
  (declare (xargs :stobjs state))
  (cond ((endp nats) state)
        (t (pprogn (princ$ (car nats) channel state)
                   (if (consp (cdr nats))
                       (princ$ " " channel state)
                     state)
                   (dump-nats (cdr nats) channel state)))))

(defun dump-flag (flag channel state)
  (declare (xargs :stobjs state))
  (princ$ (if flag ";1" ";0") channel state))

(defun dump-strings (strings channel state)
  (declare (xargs :stobjs state))
  (cond ((endp strings) state)
        (t (pprogn (princ$ (car strings) channel state)
                   (if (consp (cdr strings))
                       (princ$ " " channel state)
                     state)
                   (dump-strings (cdr strings) channel state)))))

(defun script-codes (scripts)
  (cond ((endp scripts) nil)
        (t (cons (script-code (car scripts))
                 (script-codes (cdr scripts))))))

(defun identifier-type-names (types)
  (cond ((endp types) nil)
        (t (cons (identifier-type-name (car types))
                 (identifier-type-names (cdr types))))))

(defun dump-name-aliases (aliases channel state)
  (declare (xargs :stobjs state))
  (cond ((endp aliases) state)
        (t (b* ((alias (car aliases))
                (state (princ$ (name-alias->name alias) channel state))
                (state (princ$ ":" channel state))
                (state (princ$ (common-lisp::string-downcase
                                (symbol-name
                                 (name-alias-type-kind
                                  (name-alias->type alias))))
                               channel state))
                (state (if (consp (cdr aliases))
                           (princ$ "|" channel state)
                         state)))
             (dump-name-aliases (cdr aliases) channel state)))))

(defun dump-code-point (cp ver channel state)
  (declare (xargs :stobjs state))
  (b* ((cps (list cp))
       (state (princ$ cp channel state))
       (state (dump-flag (xid-start-p cp ver) channel state))
       (state (dump-flag (xid-continue-p cp ver) channel state))
       (state (dump-flag (pattern-white-space-p cp ver) channel state))
       (state (dump-flag (bidi-control-p cp ver) channel state))
       (class (bidi-explicit-formatting-class cp ver))
       (state (princ$ ";" channel state))
       (state (princ$ (if class
                          (symbol-name (bidi-formatting-class-kind class))
                        "-")
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (canonical-combining-class cp ver) channel state))
       (state (dump-flag (full-composition-exclusion-p cp ver) channel state))
       ((mv canonical mapping) (decomposition-mapping cp ver))
       (state (princ$ (cond (canonical ";c:")
                            (mapping ";k:")
                            (t ";-"))
                      channel state))
       (state (dump-nats mapping channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (nfd cps ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (nfc cps ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (nfkd cps ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (nfkc cps ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (general-category-abbreviation
                       (code-point-general-category cp ver))
                      channel state))
       (state (dump-flag (default-ignorable-p cp ver) channel state))
       (state (dump-flag (variation-selector-p cp ver) channel state))
       (state (dump-flag (join-control-p cp ver) channel state))
       (state (dump-flag (noncharacter-p cp ver) channel state))
       (state (dump-flag (deprecated-p cp ver) channel state))
       (state (dump-flag (prepended-concatenation-mark-p cp ver)
                         channel state))
       (state (dump-flag (pattern-syntax-p cp ver) channel state))
       (state (dump-flag (id-start-p cp ver) channel state))
       (state (dump-flag (id-continue-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (script-code (code-point-script cp ver)) channel state))
       (state (princ$ ";" channel state))
       (state (dump-strings
               (script-codes (code-point-script-extensions cp ver))
               channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (bidi-class-abbreviation
                       (code-point-bidi-class cp ver))
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (code-point-block cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (or (decimal-digit-value cp ver) "-") channel state))
       (state (dump-flag (emoji-p cp ver) channel state))
       (state (dump-flag (emoji-presentation-p cp ver) channel state))
       (state (dump-flag (emoji-modifier-p cp ver) channel state))
       (state (dump-flag (emoji-modifier-base-p cp ver) channel state))
       (state (dump-flag (emoji-component-p cp ver) channel state))
       (state (dump-flag (extended-pictographic-p cp ver) channel state))
       (state (dump-flag (regional-indicator-p cp ver) channel state))
       (state (dump-flag (identifier-allowed-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-strings
               (identifier-type-names (code-point-identifier-types cp ver))
               channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (internal-skeleton (list cp) ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats
               (nfd (replace-by-prototypes (nfd (list cp) ver) ver) ver)
               channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats
               (internal-skeleton (list #x61 cp #x301 #x327) ver)
               channel state))
       (state (princ$ ";" channel state))
       (set (code-point-augmented-script-set cp ver))
       (state (if (equal (script-set-kind set) :all)
                  (princ$ "ALL" channel state)
                (dump-strings
                 (writing-system-list-codes (script-set-of->members set))
                 channel state)))
       (state (dump-flag (white-space-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (code-point-name cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-name-aliases (code-point-name-aliases cp ver)
                                 channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (code-point-label cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (grapheme-cluster-break-name
                       (code-point-grapheme-cluster-break cp ver))
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (indic-conjunct-break-name
                       (code-point-indic-conjunct-break cp ver))
                      channel state))
       (state (dump-flag (grapheme-extend-p cp ver) channel state))
       (state (dump-flag (alphabetic-p cp ver) channel state))
       (state (dump-flag (lowercase-p cp ver) channel state))
       (state (dump-flag (uppercase-p cp ver) channel state))
       (state (dump-flag (cased-p cp ver) channel state))
       (state (dump-flag (case-ignorable-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (word-break-name (code-point-word-break cp ver))
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (simple-uppercase-mapping cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (simple-lowercase-mapping cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (simple-titlecase-mapping cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (uppercase-mapping cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (lowercase-mapping cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (titlecase-mapping cp ver) channel state))
       (state (dump-flag (changes-when-lowercased-p cp ver) channel state))
       (state (dump-flag (changes-when-uppercased-p cp ver) channel state))
       (state (dump-flag (changes-when-titlecased-p cp ver) channel state))
       (state (dump-flag (changes-when-casemapped-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (simple-case-folding cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (full-case-folding cp ver) channel state))
       (state (dump-flag (changes-when-casefolded-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (nfkc-casefold cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (dump-nats (nfkc-simple-casefold cp ver) channel state))
       (state (dump-flag (changes-when-nfkc-casefolded-p cp ver)
                         channel state))
       (state (dump-flag (potential-mixed-script-confusable-p cp ver)
                         channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (east-asian-width-name
                       (code-point-east-asian-width cp ver))
                      channel state))
       (state (dump-flag (line-break-ambiguous-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (or (code-point-display-width cp nil ver) "-")
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (or (code-point-display-width cp t ver) "-")
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (joining-type-name (code-point-joining-type cp ver))
                      channel state))
       (state (dump-flag (contextj-p (list #x0915 cp #x200D) ver)
                         channel state))
       (state (dump-flag (contextj-p (list cp #x200C #x0628) ver)
                         channel state))
       (state (dump-flag (contextj-p (list #x0628 #x200C cp) ver)
                         channel state))
       (state (dump-flag (contextj-p (list #x0628 cp #x200C #x0628) ver)
                         channel state))
       (state (dump-flag (contextj-p (list #x0628 #x200C cp #x0628) ver)
                         channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (numeric-type-name (code-point-numeric-type cp ver))
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (or (code-point-numeric-value cp ver) "-")
                      channel state))
       (state (dump-flag (bidi-mirrored-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (decomposition-type-name
                       (code-point-decomposition-type cp ver))
                      channel state))
       (state (dump-flag (soft-dotted-p cp ver) channel state))
       (state (dump-flag (ideographic-p cp ver) channel state))
       (state (dump-flag (ascii-hex-digit-p cp ver) channel state))
       (state (dump-flag (hex-digit-p cp ver) channel state))
       (state (dump-flag (dash-p cp ver) channel state))
       (state (dump-flag (hyphen-p cp ver) channel state))
       (state (dump-flag (quotation-mark-p cp ver) channel state))
       (state (dump-flag (terminal-punctuation-p cp ver) channel state))
       (state (dump-flag (sentence-terminal-p cp ver) channel state))
       (state (dump-flag (diacritic-p cp ver) channel state))
       (state (dump-flag (extender-p cp ver) channel state))
       (state (dump-flag (unified-ideograph-p cp ver) channel state))
       (state (dump-flag (radical-p cp ver) channel state))
       (state (dump-flag (ids-unary-operator-p cp ver) channel state))
       (state (dump-flag (ids-binary-operator-p cp ver) channel state))
       (state (dump-flag (ids-trinary-operator-p cp ver) channel state))
       (state (dump-flag (logical-order-exception-p cp ver) channel state))
       (state (dump-flag (modifier-combining-mark-p cp ver) channel state))
       (state (dump-flag (math-p cp ver) channel state))
       (state (dump-flag (grapheme-base-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (vertical-orientation-name
                       (code-point-vertical-orientation cp ver))
                      channel state))
       (state (dump-flag (grapheme-link-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (joining-group-name (code-point-joining-group cp ver))
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (line-break-name (code-point-line-break cp ver))
                      channel state))
       (state (dump-flag (case-sensitive-p cp ver) channel state))
       (state (dump-flag (segment-starter-p cp ver) channel state))
       (state (dump-flag (nfd-inert-p cp ver) channel state))
       (state (dump-flag (nfc-inert-p cp ver) channel state))
       (state (dump-flag (nfkd-inert-p cp ver) channel state))
       (state (dump-flag (nfkc-inert-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (hangul-syllable-type-name
                       (code-point-hangul-syllable-type cp ver))
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (indic-syllabic-category-name
                       (code-point-indic-syllabic-category cp ver))
                      channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (sentence-break-name
                       (code-point-sentence-break cp ver))
                      channel state))
       (state (dump-flag (id-compat-math-start-p cp ver) channel state))
       (state (dump-flag (id-compat-math-continue-p cp ver) channel state))
       (state (princ$ ";" channel state))
       (state (princ$ (or (code-point-bidi-mirroring-glyph cp ver) "-")
                      channel state))
       (bracket? (code-point-bidi-bracket cp ver))
       (state (princ$ (cond ((not bracket?) ";n")
                            ((bidi-bracket-case bracket? :open) ";o")
                            (t ";c"))
                      channel state))
       (standard (compatibility-variant-standard))
       (state (dump-flag (has-compatibility-property-p
                          cp (compatibility-property-alnum) standard ver)
                         channel state))
       (state (dump-flag (has-compatibility-property-p
                          cp (compatibility-property-blank) standard ver)
                         channel state))
       (state (dump-flag (has-compatibility-property-p
                          cp (compatibility-property-graph) standard ver)
                         channel state))
       (state (dump-flag (has-compatibility-property-p
                          cp (compatibility-property-print) standard ver)
                         channel state))
       (state (dump-flag (has-compatibility-property-p
                          cp (compatibility-property-xdigit) standard ver)
                         channel state))
       (state (dump-flag (basic-emoji-p (list cp) ver) channel state))
       (state (dump-flag (basic-emoji-p (list cp #xFE0F) ver)
                         channel state)))
    (newline channel state)))

(defun dump-code-points (cp ver channel state)
  (declare (xargs :stobjs state))
  (cond ((> cp #x10FFFF) state)
        (t (pprogn (dump-code-point cp ver channel state)
                   (dump-code-points (+ 1 cp) ver channel state)))))

; Write the file.  For example:
;   (dump-properties (version-v16.0.0) "/tmp/acl2-16.0.0.txt" state)

(defun dump-properties (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (er hard? 'dump-properties "Cannot open ~x0." filename)
                state))
       (state (princ$ "#cp;xids;xidc;pws;bidic;bidif;ccc;fce;dm;"
                      channel state))
       (state (princ$ "nfd;nfc;nfkd;nfkc;" channel state))
       (state (princ$ "gc;di;vs;jc;nchar;dep;pcm;psyn;" channel state))
       (state (princ$ "ids;idc;sc;scx;bc;blk;dd;" channel state))
       (state (princ$ "emoji;epres;emod;ebase;ecomp;extpict;ri;idst;idty;"
                      channel state))
       (state (princ$ "skel;skelk;skelm;ass;wspace;name;aliases;label;"
                      channel state))
       (state (princ$ "gcb;incb;gext;alpha;lower;upper;cased;ci;wb;"
                      channel state))
       (state (princ$ "suc;slc;stc;uc;lc;tc;cwl;cwu;cwt;cwcm;scf;cf;cwcf;"
                      channel state))
       (state (princ$ "nfkccf;nfkcscf;cwkcf;" channel state))
       (state (princ$ "pmsc;eaw;lbai;dw;dwea;jt;cj1;cj2;cj3;cj4;cj5;"
                      channel state))
       (state (princ$ "nt;nv;bidim;dt;sd;ideo;" channel state))
       (state (princ$ "ahex;hex;dash;hyphen;qmark;term;sterm;dia;ext;"
                      channel state))
       (state (princ$ "uideo;radical;idsun;idsbin;idstri;loe;mcm;math;gbase;"
                      channel state))
       (state (princ$ "vo;glink;jg;lb;csens;segst;nfdi;nfci;nfkdi;nfkci;"
                      channel state))
       (state (princ$ "hst;insc;sb;icms;icmc;bmg;bpt;" channel state))
       (state (princ$ "alnum;blank;graph;print;xdigit;bemoji;bemojivs"
                      channel state))
       (state (newline channel state))
       (state (dump-code-points 0 ver channel state)))
    (close-output-channel channel state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The first and the second code points of the canonical decomposition
; mappings of the primary composites among the code points of a list.

(defun composing-firsts-and-seconds (cps ver firsts seconds)
  (cond ((endp cps) (mv firsts seconds))
        (t (b* ((cp (car cps))
                (mapping (decomposition-map-lookup cp
                                                   (canonical-mappings ver)))
                (composes (and (equal (len mapping) 2)
                               (not (full-composition-exclusion-p cp ver)))))
             (composing-firsts-and-seconds
              (cdr cps)
              ver
              (if composes (cons (first mapping) firsts) firsts)
              (if composes (cons (second mapping) seconds) seconds))))))

(defun nats-from (start step count)
  (cond ((zp count) nil)
        (t (cons start (nats-from (+ start step) step (- count 1))))))

(defun dump-pairs-of-first (first seconds ver channel state)
  (declare (xargs :stobjs state))
  (cond ((endp seconds) state)
        (t (b* ((second (car seconds))
                (composite (composition first second ver))
                (state (princ$ first channel state))
                (state (princ$ " " channel state))
                (state (princ$ second channel state))
                (state (princ$ " " channel state))
                (state (princ$ (or composite "-") channel state))
                (state (princ$ " " channel state))
                (state (dump-nats (nfc (list first second) ver)
                                  channel state))
                (state (newline channel state)))
             (dump-pairs-of-first first (cdr seconds) ver channel state)))))

(defun dump-pairs-of-firsts (firsts seconds ver channel state)
  (declare (xargs :stobjs state))
  (cond ((endp firsts) state)
        (t (pprogn (dump-pairs-of-first (car firsts) seconds ver channel state)
                   (dump-pairs-of-firsts (cdr firsts) seconds ver
                                         channel state)))))

; Write the file.  For example:
;   (dump-pairs (version-v16.0.0) "/tmp/acl2-pairs-16.0.0.txt" state)

(defun dump-pairs (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (er hard? 'dump-pairs "Cannot open ~x0." filename)
                state))
       ((mv firsts seconds)
        (composing-firsts-and-seconds (all-code-points) ver nil nil))
       (firsts (append
                (remove-duplicates firsts)
                ;; the leading consonants and the LV syllables:
                (nats-from *hangul-l-base* 1 *hangul-l-count*)
                (nats-from *hangul-s-base*
                           *hangul-t-count*
                           (* *hangul-l-count* *hangul-v-count*))))
       (seconds (append
                 (remove-duplicates seconds)
                 ;; the vowels and the trailing consonants:
                 (nats-from *hangul-v-base* 1 *hangul-v-count*)
                 (nats-from (+ 1 *hangul-t-base*) 1 (- *hangul-t-count* 1))))
       (state (princ$ "#first second composite nfc" channel state))
       (state (newline channel state))
       (state (dump-pairs-of-firsts firsts seconds ver channel state))
       (state (princ$ "#end" channel state))
       (state (newline channel state)))
    (close-output-channel channel state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The Stream-Safe Text Process, on sequences of code points.

(defun has-non-starter-p (cps ver)
  (cond ((endp cps) nil)
        (t (or (not (starter-p (car cps) ver))
               (has-non-starter-p (cdr cps) ver)))))

(defun dump-stream-safe-line (cps ver channel state)
  (declare (xargs :stobjs state))
  (b* ((state (dump-nats cps channel state))
       (state (princ$ " > " channel state))
       (state (dump-nats (stream-safe-process cps ver) channel state)))
    (newline channel state)))

; For a code point whose compatibility decomposition has a non-starter:
; the code point 35 times;
; 29 times U+0301 COMBINING ACUTE ACCENT, the code point, 3 times U+0301;
; and the letter a, the code point 16 times, the letter a, the code point.

(defun dump-stream-safe-of-code-points (cp ver channel state)
  (declare (xargs :stobjs state))
  (cond ((> cp #x10FFFF) state)
        ((has-non-starter-p (decomposition cp t ver) ver)
         (b* ((state (dump-stream-safe-line
                      (make-list 35 :initial-element cp)
                      ver channel state))
              (state (dump-stream-safe-line
                      (append (make-list 29 :initial-element #x301)
                              (list cp)
                              (make-list 3 :initial-element #x301))
                      ver channel state))
              (state (dump-stream-safe-line
                      (append (list #x61)
                              (make-list 16 :initial-element cp)
                              (list #x61 cp))
                      ver channel state)))
           (dump-stream-safe-of-code-points (+ 1 cp) ver channel state)))
        (t (dump-stream-safe-of-code-points (+ 1 cp) ver channel state))))

; Write the file.  For example:
;   (dump-stream-safe (version-v16.0.0) "/tmp/acl2-stream-safe-16.0.0.txt"
;                     state)

(defun dump-stream-safe (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (er hard? 'dump-stream-safe "Cannot open ~x0." filename)
                state))
       (state (princ$ "#sequence > result" channel state))
       (state (newline channel state))
       ;; a few sequences of ASCII and of combining marks:
       (state (dump-stream-safe-line (list #x66 #x6F #x6F) ver channel state))
       (state (dump-stream-safe-line (make-list 30 :initial-element #x301)
                                     ver channel state))
       (state (dump-stream-safe-line (make-list 31 :initial-element #x301)
                                     ver channel state))
       (state (dump-stream-safe-line (make-list 100 :initial-element #x301)
                                     ver channel state))
       (state (dump-stream-safe-line
               (cons #x61 (make-list 61 :initial-element #x323))
               ver channel state))
       (state (dump-stream-safe-of-code-points 0 ver channel state))
       (state (princ$ "#end" channel state))
       (state (newline channel state)))
    (close-output-channel channel state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The quick check of a list of code points, on sequences of code points.

; The answer of the quick check, as a letter:
; Y for `yes', N for `no', M for `maybe'.

(defun dump-quick-check-answer (answer channel state)
  (declare (xargs :stobjs state))
  (princ$ (quick-check-value-case answer :yes "Y" :no "N" :maybe "M")
          channel state))

; A sequence, and the answers for NFD, NFC, NFKD and NFKC, in that order.

(defun dump-quick-check-line (cps ver channel state)
  (declare (xargs :stobjs state))
  (b* ((state (dump-nats cps channel state))
       (state (princ$ " > " channel state))
       (state (dump-quick-check-answer (nfd-quick-check-of-list cps ver)
                                       channel state))
       (state (princ$ " " channel state))
       (state (dump-quick-check-answer (nfc-quick-check-of-list cps ver)
                                       channel state))
       (state (princ$ " " channel state))
       (state (dump-quick-check-answer (nfkd-quick-check-of-list cps ver)
                                       channel state))
       (state (princ$ " " channel state))
       (state (dump-quick-check-answer (nfkc-quick-check-of-list cps ver)
                                       channel state)))
    (newline channel state)))

; The quick check treats alike all the code points
; that are starters and whose four quick check values are `yes'.
; The other code points are those that are not starters
; and those that have a value that is not `yes'.

(defun quick-check-plain-p (cp ver)
  (and (starter-p cp ver)
       (quick-check-value-case (nfd-quick-check cp ver) :yes)
       (quick-check-value-case (nfc-quick-check cp ver) :yes)
       (quick-check-value-case (nfkd-quick-check cp ver) :yes)
       (quick-check-value-case (nfkc-quick-check cp ver) :yes)))

; For each of those other code points, four sequences:
; the code point alone;
; U+0301 COMBINING ACUTE ACCENT, whose class is 230
; and whose value is `maybe' for NFC and NFKC, and the code point;
; the code point and U+0316 COMBINING GRAVE ACCENT BELOW,
; whose class is 220 and whose four values are `yes';
; and the letter a, the code point, and U+0301.

(defun dump-quick-check-of-code-points (cp ver channel state)
  (declare (xargs :stobjs state))
  (cond ((> cp #x10FFFF) state)
        ((quick-check-plain-p cp ver)
         (dump-quick-check-of-code-points (+ 1 cp) ver channel state))
        (t (b* ((state (dump-quick-check-line (list cp) ver channel state))
                (state (dump-quick-check-line (list #x301 cp)
                                              ver channel state))
                (state (dump-quick-check-line (list cp #x316)
                                              ver channel state))
                (state (dump-quick-check-line (list #x61 cp #x301)
                                              ver channel state)))
             (dump-quick-check-of-code-points (+ 1 cp) ver channel state)))))

; Write the file.  For example:
;   (dump-quick-check (version-v16.0.0) "/tmp/acl2-quick-check-16.0.0.txt"
;                     state)

(defun dump-quick-check (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (er hard? 'dump-quick-check "Cannot open ~x0." filename)
                state))
       (state (princ$ "#sequence > nfd nfc nfkd nfkc" channel state))
       (state (newline channel state))
       ;; a few sequences of plain code points, of marks in canonical order
       ;; and out of it, and of Hangul:
       (state (dump-quick-check-line (list #x66 #x6F #x6F) ver channel state))
       (state (dump-quick-check-line (list #x4E00 #x1F600 #x10FFFF)
                                     ver channel state))
       (state (dump-quick-check-line (list #x71 #x323 #x307)
                                     ver channel state))
       (state (dump-quick-check-line (list #x71 #x307 #x323)
                                     ver channel state))
       (state (dump-quick-check-line (list #x61 #x316 #x62 #x316 #x301 #x63)
                                     ver channel state))
       (state (dump-quick-check-line (make-list 100 :initial-element #x316)
                                     ver channel state))
       (state (dump-quick-check-line (list #x1100 #x1161 #x11A8)
                                     ver channel state))
       (state (dump-quick-check-line (list #xAC00 #x11A8) ver channel state))
       (state (dump-quick-check-line (list #x0DD9 #x0DCF #x0DCA)
                                     ver channel state))
       (state (dump-quick-check-of-code-points 0 ver channel state))
       (state (princ$ "#end" channel state))
       (state (newline channel state)))
    (close-output-channel channel state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The named sequences.

(defun dump-named-sequence-lines (sequences channel state)
  (declare (xargs :stobjs state))
  (cond ((endp sequences) state)
        (t (b* ((sequence (car sequences))
                (state (princ$ (named-sequence->name sequence)
                               channel state))
                (state (princ$ ";" channel state))
                (state (dump-nats (named-sequence->code-points sequence)
                                  channel state))
                (state (newline channel state)))
             (dump-named-sequence-lines (cdr sequences) channel state)))))

; Write the file.  For example:
;   (dump-named-sequences (version-v16.0.0)
;                         "/tmp/acl2-named-sequences-16.0.0.txt" state)

(defun dump-named-sequences (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (er hard? 'dump-named-sequences "Cannot open ~x0." filename)
                state))
       (state (princ$ "#name;code points" channel state))
       (state (newline channel state))
       (state (dump-named-sequence-lines (named-sequence-table ver)
                                         channel state))
       (state (princ$ "#end" channel state))
       (state (newline channel state)))
    (close-output-channel channel state)))
