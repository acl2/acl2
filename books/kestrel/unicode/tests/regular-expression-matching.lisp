; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the character classes, of the matching of regular expressions,
; of the boundaries of words and lines, of the search for the first match,
; and of matching without regard to case [UTS #18].

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../case-insensitive-matching")
(include-book "../regular-expression-line-variants")
(include-book "../regular-expression-captures")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

(defun in-class-p (class cp ver)
  (declare (xargs :guard (and (character-class-p class)
                              (code-point-p cp)
                              (versionp ver))))
  (character-class-contains-p class cp ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Properties by name [UTS #18, Section 1.2.4 and RL1.2].
; The names match loosely: the case, spaces, hyphens and underscores
; do not matter [UAX #44, Section 5.9.3].

; \p{L} and \p{Letter} and \p{gc=L}: U+0061 and U+03B1 are letters,
; U+0031 is not.

(assert-in-all-versions
 (and (in-class-p (character-class-property "L") #x61 ver)
      (in-class-p (character-class-property "Letter") #x3B1 ver)
      (in-class-p (character-class-property "letter") #x3B1 ver)
      (in-class-p (character-class-property-value "gc" "L") #x61 ver)
      (in-class-p (character-class-property-value "General_Category"
                                                  "Uppercase_Letter")
                  #x41
                  ver)
      (not (in-class-p (character-class-property "L") #x31 ver))
      (in-class-p (character-class-property "Nd") #x31 ver)))

; \p{Greek}, \p{sc=Grek}, \p{Script=Greek}: U+03B1 is Greek, U+0061 is not.
; \p{scx=Hira}: U+30FC KATAKANA-HIRAGANA PROLONGED SOUND MARK
; has the script Common and has Hiragana in its Script_Extensions.

(assert-in-all-versions
 (and (in-class-p (character-class-property "Greek") #x3B1 ver)
      (in-class-p (character-class-property-value "sc" "Grek") #x3B1 ver)
      (in-class-p (character-class-property-value "Script" "greek") #x3B1 ver)
      (not (in-class-p (character-class-property "Greek") #x61 ver))
      (in-class-p (character-class-property-value "scx" "Hira") #x30FC ver)
      (not (in-class-p (character-class-property-value "sc" "Hira")
                       #x30FC
                       ver))))

; The binary properties, and Any, ASCII and Assigned.

(assert-in-all-versions
 (and (in-class-p (character-class-property "White_Space") #x20 ver)
      (in-class-p (character-class-property "white space") #x2028 ver)
      (in-class-p (character-class-property "WSpace") #x09 ver)
      (not (in-class-p (character-class-property "White_Space") #x61 ver))
      (in-class-p (character-class-property-value "Alphabetic" "Yes")
                  #x61
                  ver)
      (in-class-p (character-class-property-value "Alpha" "N") #x31 ver)
      (in-class-p (character-class-property "Uppercase") #x41 ver)
      (in-class-p (character-class-property "Lowercase") #x61 ver)
      (in-class-p (character-class-property "NChar") #xFFFE ver)
      (in-class-p (character-class-property "DI") #xAD ver)
      (in-class-p (character-class-property "Any") #x10FFFF ver)
      (in-class-p (character-class-property "ASCII") #x7F ver)
      (not (in-class-p (character-class-property "ASCII") #x80 ver))
      (in-class-p (character-class-property "Assigned") #x61 ver)
      (not (in-class-p (character-class-property "Assigned") #x378 ver))))

; Other binary properties [UTS #18, Sections 2.7 and 2.8],
; by their long and short names, and with a value.
; U+FF21 FULLWIDTH LATIN CAPITAL LETTER A is a hexadecimal digit
; that is not an ASCII one.
; Expands_On_NFC and kEH_NoMirror are binary properties without names here.

(assert-in-all-versions
 (and (in-class-p (character-class-property "Emoji") #x1F600 ver)
      (not (in-class-p (character-class-property "Emoji") #x61 ver))
      (in-class-p (character-class-property-value "Emoji" "No") #x61 ver)
      (in-class-p (character-class-property "ExtPict") #x1F600 ver)
      (in-class-p (character-class-property "Ideographic") #x4E00 ver)
      (in-class-p (character-class-property "Bidi_M") #x28 ver)
      (in-class-p (character-class-property "Math") #x2B ver)
      (in-class-p (character-class-property "Dash") #x2D ver)
      (in-class-p (character-class-property "Hex_Digit") #xFF21 ver)
      (not (in-class-p (character-class-property "AHex") #xFF21 ver))
      (in-class-p (character-class-property "ASCII_Hex_Digit") #x66 ver)
      (in-class-p (character-class-property "Cased") #x61 ver)
      (in-class-p (character-class-property "CWU") #x61 ver)
      (not (in-class-p (character-class-property "Changes_When_Uppercased")
                       #x41
                       ver))
      (in-class-p (character-class-property "XID_Start") #x61 ver)
      (in-class-p (character-class-property "XIDC") #x30 ver)
      (not (in-class-p (character-class-property "XIDS") #x30 ver))
      (in-class-p (character-class-property "Join_C") #x200D ver)
      (in-class-p (character-class-property "variation selector")
                  #xFE0F
                  ver)
      (in-class-p (character-class-property "RI") #x1F1E6 ver)
      (not (character-class-valid-p (character-class-property "XO_NFC")
                                    ver))
      (not (character-class-valid-p
            (character-class-property "kEH_NoMirror")
            ver))))

; Age [UTS #18, Section 1.2.7]: \p{Age=3.0} is the code points
; that were assigned in Unicode 3.0 or before it.
; U+0061 has the age 1.1, U+20AC EURO SIGN the age 2.1,
; and U+1F600 GRINNING FACE the age 6.1.
; [\p{Age=6.1}--\p{Age=6.0}] is the code points whose age is 6.1.
; The value Unassigned is not a version, and the property needs a value.

(assert-in-all-versions
 (b* ((new-in-6.1 (character-class-difference
                   (character-class-property-value "Age" "6.1")
                   (character-class-property-value "Age" "6.0"))))
   (and (in-class-p (character-class-property-value "Age" "1.1") #x61 ver)
        (in-class-p (character-class-property-value "age" "V1_1") #x61 ver)
        (in-class-p (character-class-property-value "age" "v11") #x61 ver)
        (in-class-p (character-class-property-value "Age" "3.0") #x61 ver)
        (not (in-class-p (character-class-property-value "Age" "2.0")
                         #x20AC
                         ver))
        (in-class-p (character-class-property-value "Age" "2.1") #x20AC ver)
        (in-class-p (character-class-property-value "Age" "16.0")
                    #x20AC
                    ver)
        (in-class-p new-in-6.1 #x1F600 ver)
        (not (in-class-p new-in-6.1 #x61 ver))
        (not (character-class-valid-p
              (character-class-property-value "Age" "Unassigned")
              ver))
        (not (character-class-valid-p
              (character-class-property-value "Age" "NA")
              ver))
        (not (character-class-valid-p
              (character-class-property-value "Age" "99.0")
              ver))
        (not (character-class-valid-p (character-class-property "Age")
                                      ver)))))

; The names of the values of Age are those of the version:
; 18.0 is a name in 18.0.0 and not in 16.0.0.

(assert-event
 (b* ((class (character-class-property-value "Age" "18.0")))
   (and (not (character-class-valid-p class (version-v16.0.0)))
        (not (character-class-valid-p class (version-v17.0.0)))
        (character-class-valid-p class (version-v18.0.0)))))

; Grapheme_Cluster_Break, Word_Break and Sentence_Break
; [UTS #18, Section 2.7], by the short and long names of their values.
; The value E_Base of Grapheme_Cluster_Break is in PropertyValueAliases.txt
; and no code point has it; a value needs the name of its property.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "GCB" "Extend") #x301 ver)
      (in-class-p (character-class-property-value "Grapheme_Cluster_Break"
                                                  "EX")
                  #x301
                  ver)
      (in-class-p (character-class-property-value "GCB" "ZWJ") #x200D ver)
      (in-class-p (character-class-property-value "gcb" "other") #x61 ver)
      (in-class-p (character-class-property-value "WB" "ALetter") #x61 ver)
      (in-class-p (character-class-property-value "WB" "LE") #x61 ver)
      (in-class-p (character-class-property-value "Word_Break" "Numeric")
                  #x31
                  ver)
      (in-class-p (character-class-property-value "SB" "Sp") #x20 ver)
      (in-class-p (character-class-property-value "SB" "Upper") #x41 ver)
      (in-class-p (character-class-property-value "Sentence_Break" "ATerm")
                  #x2E
                  ver)
      (character-class-valid-p
       (character-class-property-value "GCB" "E_Base")
       ver)
      (equal (character-class-ranges
              (character-class-property-value "GCB" "E_Base")
              ver)
             nil)
      (not (character-class-valid-p
            (character-class-property-value "SB" "Nonesuch")
            ver))
      (not (character-class-valid-p (character-class-property "Extend")
                                    ver))))

; Block [UTS #18, Section 1.2.8], by the short and long names of a block
; and by its name in Blocks.txt, which the loose matching finds too.
; U+03B1 GREEK SMALL LETTER ALPHA is in the block Greek and Coptic;
; U+1F00 is in the block Greek Extended, and its script is Greek.
; U+0378 is in the block Greek and Coptic and is not assigned.
; U+2FE0 is in no block.  A block needs the name of the property.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "Block" "Greek")
                  #x3B1
                  ver)
      (in-class-p (character-class-property-value "blk" "Greek_And_Coptic")
                  #x3B1
                  ver)
      (in-class-p (character-class-property-value "blk" "greek and coptic")
                  #x3B1
                  ver)
      (in-class-p (character-class-property-value "Block" "Greek") #x378 ver)
      (not (in-class-p (character-class-property-value "Block" "Greek")
                       #x1F00
                       ver))
      (in-class-p (character-class-property "Greek") #x1F00 ver)
      (in-class-p (character-class-property-value "Block" "Latin-1 Supplement")
                  #xE9
                  ver)
      (in-class-p (character-class-property-value "Block" "ASCII") #x61 ver)
      (in-class-p (character-class-property-value "Block" "No_Block")
                  #x2FE0
                  ver)
      (not (in-class-p (character-class-property-value "Block" "NB")
                       #x61
                       ver))
      (not (character-class-valid-p
            (character-class-property-value "Block" "Nonesuch")
            ver))
      (not (character-class-valid-p (character-class-property "Basic_Latin")
                                    ver))))

; Ten more enumerated properties [UTS #18, Section 2.7],
; by the short and long names of the properties and of their values.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "Bidi_Class" "R")
                  #x5D0
                  ver)
      (in-class-p (character-class-property-value "bc" "Right_To_Left")
                  #x5D0
                  ver)
      (in-class-p (character-class-property-value "bc" "AN") #x660 ver)
      (in-class-p (character-class-property-value "dt" "Canonical")
                  #xE9
                  ver)
      (in-class-p (character-class-property-value "Decomposition_Type"
                                                  "can")
                  #xE9
                  ver)
      (in-class-p (character-class-property-value "dt" "None") #x61 ver)
      (in-class-p (character-class-property-value "ea" "W") #x4E00 ver)
      (in-class-p (character-class-property-value "East_Asian_Width"
                                                  "Narrow")
                  #x61
                  ver)
      (in-class-p (character-class-property-value "hst" "LVT") #xAC01 ver)
      (in-class-p (character-class-property-value "Hangul_Syllable_Type"
                                                  "Not_Applicable")
                  #x61
                  ver)
      (in-class-p (character-class-property-value "InPC" "Left") #x93F ver)
      (in-class-p (character-class-property-value "InPC" "NA") #x61 ver)
      (in-class-p (character-class-property-value "InSC" "Virama")
                  #x94D
                  ver)
      (in-class-p (character-class-property-value "jt" "D") #x628 ver)
      (in-class-p (character-class-property-value "Joining_Type"
                                                  "Dual_Joining")
                  #x628
                  ver)
      (in-class-p (character-class-property-value "lb" "AL") #x61 ver)
      (in-class-p (character-class-property-value "Line_Break"
                                                  "Alphabetic")
                  #x61
                  ver)
      (in-class-p (character-class-property-value "lb" "SP") #x20 ver)
      (in-class-p (character-class-property-value "nt" "Decimal") #x39 ver)
      (in-class-p (character-class-property-value "Numeric_Type" "De")
                  #x39
                  ver)
      (in-class-p (character-class-property-value "nt" "Numeric")
                  #xBD
                  ver)
      (in-class-p (character-class-property-value "vo" "U") #x4E00 ver)
      (in-class-p (character-class-property-value "Vertical_Orientation"
                                                  "Rotated")
                  #x61
                  ver)
      (not (character-class-valid-p
            (character-class-property-value "lb" "Nonesuch")
            ver))
      (not (character-class-valid-p (character-class-property "Line_Break")
                                    ver))))

; The line breaking class HH is a name from Unicode 17.0.0 on.

(assert-event
 (b* ((class (character-class-property-value "lb" "HH")))
   (and (not (character-class-valid-p class (version-v16.0.0)))
        (character-class-valid-p class (version-v17.0.0))
        (character-class-valid-p class (version-v18.0.0)))))

; Canonical_Combining_Class [UTS #18, Section 2.7].
; U+0301 COMBINING ACUTE ACCENT has the class 230, Above;
; U+0345 COMBINING GREEK YPOGEGRAMMENI the class 240, Iota_Subscript;
; U+05B0 HEBREW POINT SHEVA the class 10; and U+0061 the class 0.
; A class is named by a numeral, which is matched as a number
; [UAX #44, Section 5.9.1], or by a symbolic alias of the file.
; 2 is a class that no code point has and that has no alias;
; 255 is not a class; "1 0" and "is10" are not numerals,
; and a number is not a symbolic alias.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "ccc" "230") #x301 ver)
      (in-class-p (character-class-property-value "ccc" "0230") #x301 ver)
      (in-class-p (character-class-property-value "ccc" "230.0") #x301 ver)
      (in-class-p (character-class-property-value "ccc" "460/2") #x301 ver)
      (in-class-p (character-class-property-value "ccc" "A") #x301 ver)
      (in-class-p (character-class-property-value
                   "Canonical_Combining_Class" "above")
                  #x301
                  ver)
      (not (in-class-p (character-class-property-value "ccc" "230")
                       #x61
                       ver))
      (in-class-p (character-class-property-value "ccc" "0") #x61 ver)
      (in-class-p (character-class-property-value "ccc" "NR") #x61 ver)
      (in-class-p (character-class-property-value "ccc" "Not_Reordered")
                  #x61
                  ver)
      (in-class-p (character-class-property-value "ccc" "240") #x345 ver)
      (in-class-p (character-class-property-value "ccc" "IS") #x345 ver)
      (in-class-p (character-class-property-value "ccc" "iota subscript")
                  #x345
                  ver)
      (in-class-p (character-class-property-value "ccc" "10") #x5B0 ver)
      (in-class-p (character-class-property-value "ccc" "CCC10") #x5B0 ver)
      (character-class-valid-p (character-class-property-value "ccc" "2")
                               ver)
      (equal (character-class-ranges (character-class-property-value "ccc" "2")
                                     ver)
             nil)
      (not (character-class-valid-p
            (character-class-property-value "ccc" "255")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "ccc" "1 0")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "ccc" "is10")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "ccc" "+230")
            ver))))

; The four quick checks of normalization [UTS #18, Section 2.7].
; U+00E9 LATIN SMALL LETTER E WITH ACUTE is in NFC and not in NFD;
; U+0301 may change in NFC; U+0340 COMBINING GRAVE TONE MARK
; is in no normalization form; U+00A0 NO-BREAK SPACE is in NFC and NFD
; and not in NFKC and NFKD.
; Maybe is not a value of the quick checks of the two decompositions,
; and T is not an alias of Yes for a quick check.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "NFC_QC" "Y") #xE9 ver)
      (in-class-p (character-class-property-value "NFD_QC" "N") #xE9 ver)
      (in-class-p (character-class-property-value "NFC_Quick_Check" "Maybe")
                  #x301
                  ver)
      (in-class-p (character-class-property-value "NFKC_QC" "M") #x301 ver)
      (in-class-p (character-class-property-value "NFD_Quick_Check" "Yes")
                  #x301
                  ver)
      (in-class-p (character-class-property-value "NFC_QC" "No") #x340 ver)
      (in-class-p (character-class-property-value "NFD_QC" "No") #x340 ver)
      (in-class-p (character-class-property-value "NFC_QC" "Y") #xA0 ver)
      (in-class-p (character-class-property-value "NFKC_Quick_Check" "no")
                  #xA0
                  ver)
      (in-class-p (character-class-property-value "NFKD_QC" "N") #xA0 ver)
      (in-class-p (character-class-property-value "NFKD_Quick_Check" "Y")
                  #x61
                  ver)
      (not (character-class-valid-p
            (character-class-property-value "NFD_QC" "M")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "NFKD_QC" "Maybe")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "NFC_QC" "T")
            ver))))

; Bidi_Paired_Bracket_Type and Indic_Conjunct_Break
; [UTS #18, Section 2.7].
; U+0028 is an opening bracket and U+0029 a closing one.
; U+094D DEVANAGARI SIGN VIRAMA is a linker,
; U+0915 DEVANAGARI LETTER KA a consonant, and U+0301 extends.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "bpt" "o") #x28 ver)
      (in-class-p (character-class-property-value "bpt" "Close") #x29 ver)
      (in-class-p (character-class-property-value
                   "Bidi_Paired_Bracket_Type" "None")
                  #x61
                  ver)
      (not (in-class-p (character-class-property-value "bpt" "n")
                       #x28
                       ver))
      (in-class-p (character-class-property-value "InCB" "Linker")
                  #x94D
                  ver)
      (in-class-p (character-class-property-value "Indic_Conjunct_Break"
                                                  "consonant")
                  #x915
                  ver)
      (in-class-p (character-class-property-value "InCB" "Extend")
                  #x301
                  ver)
      (in-class-p (character-class-property-value "InCB" "None") #x61 ver)
      (not (in-class-p (character-class-property-value "InCB" "None")
                       #x915
                       ver))))

; Joining_Group [UTS #18, Section 2.7].
; U+0628 ARABIC LETTER BEH is in the group Beh;
; U+06C3 ARABIC LETTER TEH MARBUTA GOAL is in the group
; that has the two names Teh_Marbuta_Goal and Hamza_On_Heh_Goal;
; U+0061 is in no group.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "jg" "Beh") #x628 ver)
      (in-class-p (character-class-property-value "Joining_Group"
                                                  "teh marbuta goal")
                  #x6C3
                  ver)
      (in-class-p (character-class-property-value "jg" "Hamza_On_Heh_Goal")
                  #x6C3
                  ver)
      (in-class-p (character-class-property-value "jg" "No_Joining_Group")
                  #x61
                  ver)
      (not (in-class-p (character-class-property-value "jg" "Beh")
                       #x6C3
                       ver))))

; The joining group Thin_Noon is a name from Unicode 17.0.0 on,
; and Crown_Ain from Unicode 18.0.0 on.

(assert-event
 (b* ((thin-noon (character-class-property-value "jg" "Thin_Noon"))
      (crown-ain (character-class-property-value "jg" "Crown_Ain")))
   (and (not (character-class-valid-p thin-noon (version-v16.0.0)))
        (character-class-valid-p thin-noon (version-v17.0.0))
        (character-class-valid-p thin-noon (version-v18.0.0))
        (not (character-class-valid-p crown-ain (version-v16.0.0)))
        (not (character-class-valid-p crown-ain (version-v17.0.0)))
        (character-class-valid-p crown-ain (version-v18.0.0)))))

; Jamo_Short_Name [UTS #18, Section 2.8]:
; U+1100 HANGUL CHOSEONG KIYEOK and U+11A8 HANGUL JONGSEONG KIYEOK
; have the short name G, and no other code point has it;
; U+1167 HANGUL JUNGSEONG YEO has the short name YEO.
; The empty short name of U+110B HANGUL CHOSEONG IEUNG
; is not a value of the file.

(assert-in-all-versions
 (and (equal (character-class-ranges (character-class-property-value "JSN" "G")
                                     ver)
             (list (range #x1100 #x1100) (range #x11A8 #x11A8)))
      (in-class-p (character-class-property-value "Jamo_Short_Name" "yeo")
                  #x1167
                  ver)
      (not (in-class-p (character-class-property-value "JSN" "YE")
                       #x1167
                       ver))
      (not (character-class-valid-p
            (character-class-property-value "JSN" "")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "JSN" "X")
            ver))))

;;;;;;;;;;;;;;;;;;;;

; Numeric_Value [UTS #18, Section 2.7].
; U+00BD VULGAR FRACTION ONE HALF has the value 1/2,
; U+0F33 TIBETAN DIGIT HALF ZERO the value -1/2,
; U+2154 VULGAR FRACTION TWO THIRDS the value 2/3, and U+0031 the value 1.
; A value is named by a numeral [UAX #44, Section 5.9.1];
; NaN is the code points that have no value.
; No code point has the value 5/3, and 0.66666667 is not 2/3.
; "+1" and "1e2" are not numerals.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "nv" "1/2") #xBD ver)
      (in-class-p (character-class-property-value "nv" "0.5") #xBD ver)
      (in-class-p (character-class-property-value "nv" "2/4") #xBD ver)
      (in-class-p (character-class-property-value "Numeric_Value" "0.50")
                  #xBD
                  ver)
      (in-class-p (character-class-property-value "nv" "-1/2") #x0F33 ver)
      (in-class-p (character-class-property-value "nv" "4/6") #x2154 ver)
      (in-class-p (character-class-property-value "nv" "01") #x31 ver)
      (not (in-class-p (character-class-property-value "nv" "1") #xBD ver))
      (not (in-class-p (character-class-property-value "nv" "1") #x61 ver))
      (in-class-p (character-class-property-value "nv" "NaN") #x61 ver)
      (in-class-p (character-class-property-value "nv" "nan") #x61 ver)
      (not (in-class-p (character-class-property-value "nv" "NaN") #x31 ver))
      (character-class-valid-p (character-class-property-value "nv" "5/3")
                               ver)
      (equal (character-class-ranges
              (character-class-property-value "nv" "5/3")
              ver)
             nil)
      (equal (character-class-ranges
              (character-class-property-value "nv" "0.66666667")
              ver)
             nil)
      (not (character-class-valid-p
            (character-class-property-value "nv" "+1")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "nv" "1e2")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "nv" "one")
            ver))))

;;;;;;;;;;;;;;;;;;;;

; Name and Name_Alias [UTS #18, Sections 2.5 and 2.7].
; The examples of [UTS #18, Section 2.5]:
; a name, a name matched loosely, two aliases, a computed name,
; an alias of a control code and the name of a symbol,
; and the labels of four code points that have no name.
; The label of a reserved code point is not a value,
; and neither is a string that is no name.

(assert-in-all-versions
 (and (equal (character-class-ranges
              (character-class-property-value "name"
                                              "ZERO WIDTH NO-BREAK SPACE")
              ver)
             (list (range #xFEFF #xFEFF)))
      (equal (character-class-ranges
              (character-class-property-value "name"
                                              "zerowidthno breakspace")
              ver)
             (list (range #xFEFF #xFEFF)))
      (equal (character-class-ranges
              (character-class-property-value "name" "BYTE ORDER MARK")
              ver)
             (list (range #xFEFF #xFEFF)))
      (equal (character-class-ranges
              (character-class-property-value "na" "BOM")
              ver)
             (list (range #xFEFF #xFEFF)))
      (equal (character-class-ranges
              (character-class-property-value "name" "HANGUL SYLLABLE GAG")
              ver)
             (list (range #xAC01 #xAC01)))
      (equal (character-class-ranges
              (character-class-property-value "name" "BEL")
              ver)
             (list (range #x7 #x7)))
      (equal (character-class-ranges
              (character-class-property-value "name" "BELL")
              ver)
             (list (range #x1F514 #x1F514)))
      (equal (character-class-ranges
              (character-class-property-value "name" "private-use-E000")
              ver)
             (list (range #xE000 #xE000)))
      (equal (character-class-ranges
              (character-class-property-value "name" "surrogate-D800")
              ver)
             (list (range #xD800 #xD800)))
      (equal (character-class-ranges
              (character-class-property-value "name" "noncharacter-FDD0")
              ver)
             (list (range #xFDD0 #xFDD0)))
      (equal (character-class-ranges
              (character-class-property-value "name" "control-0007")
              ver)
             (list (range #x7 #x7)))
      (not (character-class-valid-p
            (character-class-property-value "name" "reserved-0378")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "name" "NO SUCH NAME")
            ver))
      (equal (character-class-ranges
              (character-class-property-value "Name_Alias" "BOM")
              ver)
             (list (range #xFEFF #xFEFF)))
      (not (character-class-valid-p
            (character-class-property-value "Name_Alias"
                                            "ZERO WIDTH NO-BREAK SPACE")
            ver))))

;;;;;;;;;;;;;;;;;;;;

; Identifier_Status and Identifier_Type [UTS #18, Section 2.7],
; which are properties of [UTS #39] with one name each.
; U+0061 is allowed and recommended; U+0020 is restricted and not XID;
; U+00B7 MIDDLE DOT is allowed, with the type Inclusion.

(assert-in-all-versions
 (and (in-class-p (character-class-property-value "Identifier_Status"
                                                  "Allowed")
                  #x61
                  ver)
      (in-class-p (character-class-property-value "identifier status"
                                                  "restricted")
                  #x20
                  ver)
      (not (in-class-p (character-class-property-value "Identifier_Status"
                                                       "Restricted")
                       #x61
                       ver))
      (in-class-p (character-class-property-value "Identifier_Type"
                                                  "Recommended")
                  #x61
                  ver)
      (in-class-p (character-class-property-value "Identifier_Type"
                                                  "Not_XID")
                  #x20
                  ver)
      (in-class-p (character-class-property-value "identifier-type"
                                                  "inclusion")
                  #xB7
                  ver)
      (in-class-p (character-class-property-value "Identifier_Status"
                                                  "Allowed")
                  #xB7
                  ver)
      (not (character-class-valid-p
            (character-class-property-value "Identifier_Status" "Yes")
            ver))
      (not (character-class-valid-p
            (character-class-property-value "Identifier_Type" "Allowed")
            ver))))

;;;;;;;;;;;;;;;;;;;;

; Properties whose values are strings or code points
; [UTS #18, Sections 1.2.2 and 2.7].
; The code points whose Simple_Lowercase_Mapping is U+0061 are
; U+0041 and U+0061, and so are those whose Simple_Uppercase_Mapping
; is U+0041; three code points fold to U+006B, with U+212A KELVIN SIGN;
; three have the titlecase U+01C5.
; U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE is the one code point
; whose Lowercase_Mapping is U+0069 U+0307;
; NFKC_Casefold maps U+00AD SOFT HYPHEN to the empty string.
; The Bidi_Mirroring_Glyph of U+0029 is U+0028, and so is
; its Bidi_Paired_Bracket; the empty string is the value
; of the code points that have none.
; A value of two code points is no Simple_Lowercase_Mapping.

(assert-in-all-versions
 (and (equal (character-class-ranges
              (character-class-property-string "slc" (list #x61))
              ver)
             (list (range #x41 #x41) (range #x61 #x61)))
      (equal (character-class-ranges
              (character-class-property-string "Simple_Uppercase_Mapping"
                                               (list #x41))
              ver)
             (list (range #x41 #x41) (range #x61 #x61)))
      (equal (character-class-ranges
              (character-class-property-string "scf" (list #x6B))
              ver)
             (list (range #x4B #x4B) (range #x6B #x6B) (range #x212A #x212A)))
      (equal (character-class-ranges
              (character-class-property-string "sfc" (list #x6B))
              ver)
             (list (range #x4B #x4B) (range #x6B #x6B) (range #x212A #x212A)))
      (equal (character-class-ranges
              (character-class-property-string "stc" (list #x1C5))
              ver)
             (list (range #x1C4 #x1C6)))
      (equal (character-class-ranges
              (character-class-property-string "lc" (list #x69 #x307))
              ver)
             (list (range #x130 #x130)))
      (in-class-p (character-class-property-string "NFKC_CF" nil) #xAD ver)
      (not (in-class-p (character-class-property-string "NFKC_CF" nil)
                       #x61
                       ver))
      (in-class-p (character-class-property-string "NFKC_Casefold"
                                                   (list #x61))
                  #xFF21
                  ver)
      (in-class-p (character-class-property-string "NFKC_SCF" (list #x61))
                  #xFF21
                  ver)
      (equal (character-class-ranges
              (character-class-property-string "bmg" (list #x28))
              ver)
             (list (range #x29 #x29)))
      (equal (character-class-ranges
              (character-class-property-string "Bidi_Paired_Bracket"
                                               (list #x28))
              ver)
             (list (range #x29 #x29)))
      (in-class-p (character-class-property-string "bmg" nil) #x61 ver)
      (not (in-class-p (character-class-property-string "bmg" nil) #x28 ver))
      (in-class-p (character-class-property-string "bpb" nil) #x61 ver)
      (not (in-class-p (character-class-property-string "bpb" nil) #x28 ver))
      (character-class-valid-p
       (character-class-property-string "slc" (list #x61 #x62))
       ver)
      (equal (character-class-ranges
              (character-class-property-string "slc" (list #x61 #x62))
              ver)
             nil)
      (not (character-class-valid-p
            (character-class-property-string "gc" (list #x4C))
            ver))
      (not (character-class-valid-p
            (character-class-property-string "na" (list #x41))
            ver))
      (not (character-class-valid-p
            (character-class-property-value "slc" "a")
            ver))))

;;;;;;;;;;;;;;;;;;;;

; U+00DF LATIN SMALL LETTER SHARP S has the Uppercase_Mapping U+0053 U+0053
; and the Titlecase_Mapping U+0053 U+0073,
; and it and U+1E9E LATIN CAPITAL LETTER SHARP S fold to U+0073 U+0073.
; In Unicode 18.0.0 so does the new U+1DF95
; LATIN SMALL LIGATURE LONG S WITH DESCENDER S.

(defmacro assert-sharp-s-classes (ver new)
  `(assert-event
    (let ((ver ,ver))
      (and (equal (character-class-ranges
                   (character-class-property-string "uc" (list #x53 #x53))
                   ver)
                  (cons (range #xDF #xDF) ,new))
           (equal (character-class-ranges
                   (character-class-property-string "tc" (list #x53 #x73))
                   ver)
                  (cons (range #xDF #xDF) ,new))
           (equal (character-class-ranges
                   (character-class-property-string "cf" (list #x73 #x73))
                   ver)
                  (list* (range #xDF #xDF) (range #x1E9E #x1E9E) ,new))))))

(assert-sharp-s-classes (version-v16.0.0) nil)
(assert-sharp-s-classes (version-v17.0.0) nil)
(assert-sharp-s-classes (version-v18.0.0) (list (range #x1DF95 #x1DF95)))

;;;;;;;;;;;;;;;;;;;;

; A name that is not known gives the empty set, and the class is not valid.

(assert-in-all-versions
 (and (not (character-class-valid-p (character-class-property "Nonesuch")
                                    ver))
      (not (in-class-p (character-class-property "Nonesuch") #x61 ver))
      (not (character-class-valid-p
            (character-class-property-value "sc" "Nonesuch")
            ver))
      (character-class-valid-p (character-class-property "Greek") ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The operations on classes [UTS #18, Section 1.3].

; [\p{Greek}&&\p{Lu}]: U+0391 GREEK CAPITAL LETTER ALPHA is in it,
; U+03B1 GREEK SMALL LETTER ALPHA and U+0041 are not.
; [\p{L}--\p{ASCII}]: U+03B1 is in it, U+0061 is not.
; [^\p{L}]: U+0031 is in it.
; [[a-z]~~[x-~]]: the letter a and U+007E are in it, the letter x is not.

(assert-in-all-versions
 (b* ((greek-capitals (character-class-intersection
                       (character-class-property "Greek")
                       (character-class-property "Lu")))
      (letters-not-ascii (character-class-difference
                          (character-class-property "L")
                          (character-class-property "ASCII")))
      (not-letters (character-class-complement
                    (character-class-property "L")))
      (one-of-two (character-class-symmetric-difference
                   (character-class-range-list (list (range #x61 #x7A)))
                   (character-class-range-list (list (range #x78 #x7E))))))
   (and (in-class-p greek-capitals #x391 ver)
        (not (in-class-p greek-capitals #x3B1 ver))
        (not (in-class-p greek-capitals #x41 ver))
        (in-class-p letters-not-ascii #x3B1 ver)
        (not (in-class-p letters-not-ascii #x61 ver))
        (in-class-p not-letters #x31 ver)
        (not (in-class-p not-letters #x61 ver))
        (in-class-p one-of-two #x61 ver)
        (in-class-p one-of-two #x7E ver)
        (not (in-class-p one-of-two #x78 ver)))))

; Two classes with the same code points have the same ranges.

(assert-in-all-versions
 (equal (character-class-ranges
         (character-class-union
          (character-class-range-list (list (range #x61 #x6D)))
          (character-class-range-list (list (range #x6E #x7A))))
         ver)
        (list (range #x61 #x7A))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Matching.

; a(b|c)*d matches all of abcbd and not its first four code points;
; in xabcbdx its first match is from 1 to 6.

(defconst *a-bc-star-d*
  (regular-expression-concat*
   (regular-expression-literal '(#x61))
   (regular-expression-star
    (regular-expression-alt (regular-expression-literal '(#x62))
                            (regular-expression-literal '(#x63))))
   (regular-expression-literal '(#x64))))

(assert-in-all-versions
 (and (regular-expression-match-p *a-bc-star-d*
                                  '(#x61 #x62 #x63 #x62 #x64)
                                  0 5 ver)
      (not (regular-expression-match-p *a-bc-star-d*
                                       '(#x61 #x62 #x63 #x62 #x64)
                                       0 4 ver))
      (regular-expression-match-p *a-bc-star-d* '(#x61 #x64) 0 2 ver)
      (mv-let (found start end)
          (regular-expression-search
           *a-bc-star-d*
           '(#x78 #x61 #x62 #x63 #x62 #x64 #x78)
           ver)
        (and found
             (equal start 1)
             (equal end 6)))
      (not (regular-expression-search-p *a-bc-star-d*
                                        '(#x61 #x62 #x63)
                                        ver))))

; The order of the ends: the first alternative first,
; and one more repetition before none.
; So a|ab finds the match from 0 to 1 in ab, and ab|a the one from 0 to 2.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (ab (regular-expression-literal '(#x61 #x62)))
      (text '(#x61 #x62)))
   (and (equal (regular-expression-match-ends (regular-expression-alt a ab)
                                              text 0 ver)
               '(1 2))
        (equal (regular-expression-match-ends (regular-expression-alt ab a)
                                              text 0 ver)
               '(2 1))
        (equal (regular-expression-match-ends (regular-expression-star a)
                                              '(#x61 #x61 #x61)
                                              0 ver)
               '(3 2 1 0))
        (equal (regular-expression-match-ends (regular-expression-plus a t)
                                              '(#x61 #x61 #x61)
                                              0 ver)
               '(3 2 1))
        (equal (regular-expression-match-ends
                (regular-expression-optional a)
                '(#x61 #x61 #x61)
                0 ver)
               '(1 0))
        (mv-let (found start end)
            (regular-expression-search (regular-expression-alt a ab) text ver)
          (and found (equal start 0) (equal end 1)))
        (mv-let (found start end)
            (regular-expression-search (regular-expression-alt ab a) text ver)
          (and found (equal start 0) (equal end 2))))))

; A repetition of a regular expression that matches the empty stretch:
; an empty match of what is repeated ends the repetition if it is the first,
; and is passed over if it is a later one.
; So (a|)* prefers the longest match and (|a)* the empty one.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (a-or-empty (regular-expression-alt a (regular-expression-empty)))
      (empty-or-a (regular-expression-alt (regular-expression-empty) a)))
   (and (equal (regular-expression-match-ends
                (regular-expression-star a-or-empty)
                '(#x61 #x61)
                0 ver)
               '(2 1 0 0))
        (equal (regular-expression-match-ends
                (regular-expression-star empty-or-a)
                '(#x61)
                0 ver)
               '(0 1 0))
        (mv-let (found start end)
            (regular-expression-search (regular-expression-star empty-or-a)
                                       '(#x61)
                                       ver)
          (and found (equal start 0) (equal end 0)))
        (mv-let (found start end)
            (regular-expression-search (regular-expression-plus empty-or-a t)
                                       '(#x61)
                                       ver)
          (and found (equal start 0) (equal end 0))))))

; X+ and X X* do not have the same order.
; Here X is the choice between the empty stretch after the letter a
; and the letter a, and the text is aa.
; In X+ the empty stretch at 1 is a later match of X, which is passed over,
; so the first end is 2; in X X* it is the first match of X in X*,
; which ends the repetition, so the first end is 1.

(assert-in-all-versions
 (b* ((a (character-class-of-code-point #x61))
      (x (regular-expression-alt (regular-expression-preceded-by a)
                                 (regular-expression-class a)))
      (text '(#x61 #x61)))
   (and (equal (regular-expression-match-ends (regular-expression-plus x t)
                                              text 0 ver)
               '(2 1))
        (equal (regular-expression-match-ends
                (regular-expression-concat x (regular-expression-star x))
                text 0 ver)
               '(1 2 1)))))

; The lazy repetitions have the same ends in another order:
; fewer repetitions first.  The first match of a+? in aaa is from 0 to 1.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (text '(#x61 #x61 #x61)))
   (and (equal (regular-expression-match-ends (regular-expression-plus a nil)
                                              text 0 ver)
               '(1 2 3))
        (equal (regular-expression-match-ends
                (regular-expression-lazy-star a)
                text 0 ver)
               '(0 1 2 3))
        (equal (regular-expression-match-ends
                (regular-expression-lazy-optional a)
                text 0 ver)
               '(0 1))
        (mv-let (found start end)
            (regular-expression-search (regular-expression-plus a nil)
                                       text
                                       ver)
          (and found (equal start 0) (equal end 1))))))

; The repetitions with numbers: a{2}, a{2,}, a{2,}?, a{1,3}, a{1,3}?,
; a{0} and a{0,2} in aaa.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (text '(#x61 #x61 #x61)))
   (and (equal (regular-expression-match-ends
                (regular-expression-repeat-exactly a 2)
                text 0 ver)
               '(2))
        (equal (regular-expression-match-ends
                (regular-expression-repeat-at-least a 2 t)
                text 0 ver)
               '(3 2))
        (equal (regular-expression-match-ends
                (regular-expression-repeat-at-least a 2 nil)
                text 0 ver)
               '(2 3))
        (equal (regular-expression-match-ends
                (regular-expression-repeat-between a 1 3 t)
                text 0 ver)
               '(3 2 1))
        (equal (regular-expression-match-ends
                (regular-expression-repeat-between a 1 3 nil)
                text 0 ver)
               '(1 2 3))
        (equal (regular-expression-match-ends
                (regular-expression-repeat-exactly a 0)
                text 0 ver)
               '(0))
        (equal (regular-expression-match-ends
                (regular-expression-repeat-between a 0 2 t)
                text 0 ver)
               '(2 1 0))
        (not (regular-expression-match-p
              (regular-expression-repeat-exactly a 2)
              text 0 3 ver)))))

; (a*b??)+ in ab: after a*b?? has matched a, it is tried again from 1,
; where it matches b, before the end at 1 is taken.
; So the first match is from 0 to 2.
; (The Rust crate regex, version 1.13.2, finds the match from 0 to 1:
; see the section "Validation" of ../README.md.)

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (b (regular-expression-literal '(#x62)))
      (regex (regular-expression-plus
              (regular-expression-concat
               (regular-expression-star a)
               (regular-expression-lazy-optional b))
              t)))
   (and (equal (regular-expression-match-ends regex '(#x61 #x62) 0 ver)
               '(2 1 2 0))
        (not (regular-expression-repetitions-nonempty-p regex))
        (regular-expression-repetitions-nonempty-p
         (regular-expression-plus (regular-expression-concat a b) t)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Boundaries.

; The boundaries of \p{Alphabetic} in "ab cd" are at 0, 2, 3 and 5.

(assert-in-all-versions
 (b* ((class (character-class-property "Alphabetic"))
      (boundary (regular-expression-class-boundary class))
      (not-boundary (regular-expression-not-class-boundary class))
      (text '(#x61 #x62 #x20 #x63 #x64)))
   (and (regular-expression-match-p boundary text 0 0 ver)
        (not (regular-expression-match-p boundary text 1 1 ver))
        (regular-expression-match-p boundary text 2 2 ver)
        (regular-expression-match-p boundary text 3 3 ver)
        (not (regular-expression-match-p boundary text 4 4 ver))
        (regular-expression-match-p boundary text 5 5 ver)
        (regular-expression-match-p not-boundary text 1 1 ver)
        (not (regular-expression-match-p not-boundary text 2 2 ver)))))

; ^$ matches before and after U+000D U+000A, and not between the two;
; it matches between the two of U+000A U+000D [UTS #18, Section 1.6].

(assert-in-all-versions
 (b* ((empty-line (regular-expression-concat
                   (regular-expression-start-of-line)
                   (regular-expression-end-of-line))))
   (and (regular-expression-match-p empty-line '(#x0D #x0A) 0 0 ver)
        (not (regular-expression-match-p empty-line '(#x0D #x0A) 1 1 ver))
        (regular-expression-match-p empty-line '(#x0D #x0A) 2 2 ver)
        (regular-expression-match-p empty-line '(#x0A #x0D) 1 1 ver)
        (not (regular-expression-match-p empty-line '(#x61 #x0A) 0 0 ver)))))

; ^b$ is found on the second line of a, U+2028, b, U+0085, c.

(assert-in-all-versions
 (mv-let (found start end)
     (regular-expression-search
      (regular-expression-concat* (regular-expression-start-of-line)
                                  (regular-expression-literal '(#x62))
                                  (regular-expression-end-of-line))
      '(#x61 #x2028 #x62 #x85 #x63)
      ver)
   (and found (equal start 2) (equal end 3))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Matching without regard to case [UTS #18, Section 1.5].

; The literal k matches U+004B and U+212A KELVIN SIGN;
; the literal U+03C3 matches U+03C2 and U+03A3.

(assert-in-all-versions
 (b* ((k (regular-expression-case-insensitive
          (regular-expression-literal '(#x6B))))
      (sigma (regular-expression-case-insensitive
              (regular-expression-literal '(#x3C3)))))
   (and (regular-expression-match-p k '(#x6B) 0 1 ver)
        (regular-expression-match-p k '(#x4B) 0 1 ver)
        (regular-expression-match-p k '(#x212A) 0 1 ver)
        (not (regular-expression-match-p k '(#x6A) 0 1 ver))
        (regular-expression-match-p sigma '(#x3C2) 0 1 ver)
        (regular-expression-match-p sigma '(#x3A3) 0 1 ver))))

; [^k] has none of the three; without regard to case it is [^kK] and U+212A.

(assert-in-all-versions
 (b* ((not-k (character-class-complement
              (character-class-of-code-point #x6B)))
      (class (character-class-case-insensitive not-k)))
   (and (in-class-p not-k #x4B ver)
        (not (in-class-p class #x6B ver))
        (not (in-class-p class #x4B ver))
        (not (in-class-p class #x212A ver))
        (in-class-p class #x6A ver))))

; \p{Lu} without regard to case has the small letter a;
; U+01C5, a titlecase letter that matches U+01C4, which is in Lu;
; and U+00DF, which matches U+1E9E, which is in Lu.
; It does not have U+0131 LATIN SMALL LETTER DOTLESS I,
; which matches only itself.

(assert-in-all-versions
 (b* ((class (character-class-case-insensitive
              (character-class-property "Lu"))))
   (and (not (in-class-p (character-class-property "Lu") #x61 ver))
        (in-class-p class #x61 ver)
        (in-class-p class #x1C5 ver)
        (in-class-p class #xDF ver)
        (not (in-class-p class #x131 ver))
        (not (in-class-p class #x31 ver)))))

; The simple case folding does not change the length:
; the literal ss does not match U+00DF.

(assert-in-all-versions
 (b* ((ss (regular-expression-case-insensitive
           (regular-expression-literal '(#x73 #x73)))))
   (and (regular-expression-match-p ss '(#x53 #x73) 0 2 ver)
        (not (regular-expression-search-p ss '(#xDF) ver)))))

; (?i)a(b|c)*d matches ABcBD.

(assert-in-all-versions
 (regular-expression-match-p
  (regular-expression-case-insensitive *a-bc-star-d*)
  '(#x41 #x42 #x63 #x42 #x44)
  0 5 ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The line boundaries with fewer line terminators.
; When only U+000A ends a line, a line starts after U+000A
; and not after U+000D.  When U+000D U+000A, U+000D and U+000A end a line,
; a line starts after U+000D if U+000A does not follow.

(assert-in-all-versions
 (b* ((lf (regular-expression-start-of-lf-line))
      (crlf (regular-expression-start-of-crlf-line))
      (lf-end (regular-expression-end-of-lf-line))
      (crlf-end (regular-expression-end-of-crlf-line)))
   (and (regular-expression-match-p lf '(#x0D #x0A) 0 0 ver)
        (not (regular-expression-match-p lf '(#x0D #x0A) 1 1 ver))
        (regular-expression-match-p lf '(#x0D #x0A) 2 2 ver)
        (not (regular-expression-match-p lf '(#x0D #x61) 1 1 ver))
        (not (regular-expression-match-p crlf '(#x0D #x0A) 1 1 ver))
        (regular-expression-match-p crlf '(#x0D #x0A) 2 2 ver)
        (regular-expression-match-p crlf '(#x0D #x61) 1 1 ver)
        (not (regular-expression-match-p lf '(#x85 #x61) 1 1 ver))
        (regular-expression-match-p (regular-expression-start-of-line)
                                    '(#x85 #x61) 1 1 ver)
        (regular-expression-match-p lf-end '(#x61 #x0A) 1 1 ver)
        (not (regular-expression-match-p lf-end '(#x61 #x0D) 1 1 ver))
        (regular-expression-match-p crlf-end '(#x61 #x0D #x0A) 1 1 ver)
        (not (regular-expression-match-p crlf-end '(#x61 #x0D #x0A)
                                         2 2 ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Captures.

(defun capture-of (index captures)
  (declare (xargs :guard (and (natp index)
                              (group-capture-listp captures))))
  (b* ((capture? (group-capture-with-index index captures)))
    (and capture?
         (list (group-capture->start capture?)
               (group-capture->end capture?)))))

; (a)(b)? in ab and in a: the second group has no capture in a.
; In xab the match starts at 1.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (b (regular-expression-literal '(#x62)))
      (regex (regular-expression-concat
              (regular-expression-group 1 a)
              (regular-expression-optional (regular-expression-group 2 b)))))
   (and (mv-let (found start end captures)
            (regular-expression-search-captures regex '(#x61 #x62) ver)
          (and found
               (equal start 0)
               (equal end 2)
               (equal (capture-of 1 captures) '(0 1))
               (equal (capture-of 2 captures) '(1 2))))
        (mv-let (found start end captures)
            (regular-expression-search-captures regex '(#x61) ver)
          (and found
               (equal start 0)
               (equal end 1)
               (equal (capture-of 1 captures) '(0 1))
               (equal (capture-of 2 captures) nil)))
        (mv-let (found start end captures)
            (regular-expression-search-captures regex '(#x78 #x61 #x62) ver)
          (and found
               (equal start 1)
               (equal end 3)
               (equal (capture-of 1 captures) '(1 2))
               (equal (capture-of 2 captures) '(2 3)))))))

; (a|b)* in ab: the group has its last match.
; ((a)|b)+ in ab: the outer group has its last match, from 1 to 2,
; and the inner group the match from 0 to 1 of the first repetition,
; which stays because the group does not match again.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (b (regular-expression-literal '(#x62)))
      (text '(#x61 #x62)))
   (and (mv-let (found start end captures)
            (regular-expression-search-captures
             (regular-expression-star
              (regular-expression-group 1 (regular-expression-alt a b)))
             text
             ver)
          (and found
               (equal start 0)
               (equal end 2)
               (equal (capture-of 1 captures) '(1 2))))
        (mv-let (found start end captures)
            (regular-expression-search-captures
             (regular-expression-plus
              (regular-expression-group
               1
               (regular-expression-alt (regular-expression-group 2 a) b))
              t)
             text
             ver)
          (and found
               (equal start 0)
               (equal end 2)
               (equal (capture-of 1 captures) '(1 2))
               (equal (capture-of 2 captures) '(0 1)))))))

; The ends of the matches with captures are the ends of the matches.

(assert-in-all-versions
 (b* ((regex (regular-expression-case-insensitive
              (regular-expression-group 1 *a-bc-star-d*)))
      (text '(#x41 #x42 #x63 #x42 #x44)))
   (equal (capture-match-list-ends
           (regular-expression-capture-matches regex text 0 nil ver))
          (regular-expression-match-ends regex text 0 ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The repetition with numbers, as a form of its own,
; in the captures and in the matching without regard to case.

; ((a|b)){2,3} in abaa: the match is from 0 to 3,
; and the group has the last of the three letters.
; The captures are those of the regular expression
; that the repetition stands for.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (b (regular-expression-literal '(#x62)))
      (regex (regular-expression-repeat
              (regular-expression-group 1 (regular-expression-alt a b))
              2 3 t))
      (text '(#x61 #x62 #x61 #x61)))
   (and (mv-let (found start end captures)
            (regular-expression-search-captures regex text ver)
          (and found
               (equal start 0)
               (equal end 3)
               (equal (capture-of 1 captures) '(2 3))))
        (equal (regular-expression-capture-matches regex text 0 nil ver)
               (regular-expression-capture-matches
                (regular-expression-repeat-expansion regex) text 0 nil
                ver)))))

; Without regard to case, a{1,2} is the repetition with the same numbers
; of the regular expression for a without regard to case,
; and it matches A and Aa.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (regex (regular-expression-case-insensitive
              (regular-expression-repeat a 1 2 t))))
   (and (equal regex
               (regular-expression-repeat
                (regular-expression-case-insensitive a)
                1 2 t))
        (regular-expression-case-closed-p regex)
        (regular-expression-match-p regex '(#x41 #x61 #x41) 0 1 ver)
        (regular-expression-match-p regex '(#x41 #x61 #x41) 0 2 ver)
        (not (regular-expression-match-p regex '(#x41 #x61 #x41) 0 3
                                         ver)))))
