; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../top")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Some examples of the functions of the library, as tests.
; The thorough tests are in the other books of this directory.

(defmacro test (form)
  `(assert-event ,form))

(defconst *v16* (version-v16.0.0))
(defconst *v17* (version-v17.0.0))
(defconst *v18* (version-v18.0.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Code points and scalar values.

(test (code-point-p 0))
(test (code-point-p #x10FFFF))
(test (not (code-point-p #x110000)))
(test (not (code-point-p -1)))
(test (not (code-point-p #\a)))
(test (scalar-value-p (char-code #\a)))
(test (scalar-value-p #xD7FF)) ; last before the surrogates
(test (code-point-p #xD800)) ; a surrogate is a code point ...
(test (not (scalar-value-p #xD800))) ; ... but not a scalar value
(test (not (scalar-value-p #xDFFF)))
(test (scalar-value-p #xE000)) ; first after the surrogates
(test (surrogate-p #xDBFF))
(test (not (surrogate-p #xE000)))
(test (scalar-value-listp (list #x66 #x6E #x2028)))
(test (not (scalar-value-listp (list #x66 #xD800))))
(test (code-point-listp (list #x66 #xD800)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; XID_Start and XID_Continue.

; ASCII letters start identifiers; the underscore and digits only continue.

(test (xid-start-p (char-code #\a) *v16*))
(test (xid-start-p (char-code #\Z) *v16*))
(test (not (xid-start-p (char-code #\_) *v16*)))
(test (xid-continue-p (char-code #\_) *v16*))
(test (not (xid-start-p (char-code #\0) *v16*)))
(test (xid-continue-p (char-code #\9) *v16*))
(test (not (xid-continue-p (char-code #\Space) *v16*)))
(test (not (xid-continue-p (char-code #\-) *v16*)))

; Other letters start; combining marks only continue.

(test (xid-start-p #x03BB *v16*)) ; GREEK SMALL LETTER LAMDA
(test (xid-start-p #x4E00 *v16*)) ; CJK UNIFIED IDEOGRAPH-4E00
(test (xid-start-p #x00E9 *v16*)) ; LATIN SMALL LETTER E WITH ACUTE
(test (not (xid-start-p #x0301 *v16*))) ; COMBINING ACUTE ACCENT
(test (xid-continue-p #x0301 *v16*))

; ZERO WIDTH JOINER (and ZERO WIDTH NON-JOINER) have XID_Continue;
; it is Unicode Technical Standard #39, Unicode Security Mechanisms,
; not UAX #31, that restricts them.

(test (not (xid-start-p #x200D *v16*))) ; ZERO WIDTH JOINER
(test (xid-continue-p #x200D *v16*))

; Emoji, surrogates, noncharacters and non-code-points have neither.

(test (not (xid-continue-p #x1F600 *v16*))) ; GRINNING FACE
(test (not (xid-continue-p #xD800 *v16*)))
(test (not (xid-continue-p #x10FFFF *v16*)))

; The version matters:
; U+088F ARABIC LETTER NOON WITH RING ABOVE was added in Unicode 17.0.0.

(test (not (xid-start-p #x088F *v16*)))
(test (xid-start-p #x088F *v17*))
(test (xid-start-p #x088F *v18*))

; And U+0558 was added in Unicode 18.0.0.

(test (not (xid-start-p #x0558 *v17*)))
(test (xid-start-p #x0558 *v18*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers.

(test (xid-identifier-p (list (char-code #\x) (char-code #\1)) *v16*))
(test (not (xid-identifier-p (list (char-code #\1) (char-code #\x))
                             *v16*)))
(test (not (xid-identifier-p (list (char-code #\a) (char-code #\-))
                             *v16*)))
(test (not (xid-identifier-p nil *v16*)))

; An underscore can continue an identifier but cannot start one.

(test (not (xid-identifier-p (list (char-code #\_) (char-code #\x))
                             *v16*)))
(test (xid-continue-listp (list (char-code #\_) (char-code #\x)) *v16*))
(test (xid-continue-listp nil *v16*))

; An identifier is still one after it is normalized.
; Here the two LATIN SMALL LETTER E WITH ACUTE are decomposed,
; and the letter s and its two combining marks are composed.

(test (xid-identifier-p (nfd '(#x00E9 #x0074 #x00E9) *v16*) *v16*))
(test (xid-identifier-p (nfc '(#x0073 #x0323 #x0307) *v16*) *v16*))

; The XID properties leave out the code points
; that would make this fail [UAX #31, Section 5.1].
; U+0E33 THAI CHARACTER SARA AM is a letter,
; but its NFKC form starts with a combining mark:
; it can continue an identifier and cannot start one.
; The NFKC form of U+037A GREEK YPOGEGRAMMENI starts with a space:
; it can do neither.

(test (not (xid-start-p #x0E33 *v16*)))
(test (xid-continue-p #x0E33 *v16*))
(test (equal (nfkc '(#x0E33) *v16*) '(#x0E4D #x0E32)))
(test (not (xid-continue-p #x037A *v16*)))
(test (equal (nfkc '(#x037A) *v16*) '(#x0020 #x0345)))

; Something that is not an identifier can have an NFKC form that is one,
; but not an NFC form that is one:
; the NFKC form of U+2122 TRADE MARK SIGN is TM.

(test (not (xid-identifier-p '(#x2122) *v16*)))
(test (not (xid-identifier-p (nfc '(#x2122) *v16*) *v16*)))
(test (equal (nfkc '(#x2122) *v16*)
             (list (char-code #\T) (char-code #\M))))
(test (xid-identifier-p (nfkc '(#x2122) *v16*) *v16*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Pattern_White_Space.

(test (pattern-white-space-p (char-code #\Space) *v16*))
(test (pattern-white-space-p (char-code #\Tab) *v16*))
(test (pattern-white-space-p (char-code #\Newline) *v16*))
(test (pattern-white-space-p #x0085 *v16*)) ; NEXT LINE
(test (pattern-white-space-p #x200E *v16*)) ; LEFT-TO-RIGHT MARK
(test (pattern-white-space-p #x2028 *v16*)) ; LINE SEPARATOR
(test (not (pattern-white-space-p #x00A0 *v16*))) ; NO-BREAK SPACE
(test (not (pattern-white-space-p #x3000 *v16*))) ; IDEOGRAPHIC SPACE
(test (not (pattern-white-space-p (char-code #\a) *v17*)))

; White_Space.

(test (white-space-p (char-code #\Space) *v16*))
(test (white-space-p (char-code #\Tab) *v17*))
(test (white-space-p (char-code #\Newline) *v18*))
(test (white-space-p #x0085 *v16*)) ; NEXT LINE
(test (white-space-p #x00A0 *v16*)) ; NO-BREAK SPACE
(test (white-space-p #x1680 *v17*)) ; OGHAM SPACE MARK
(test (white-space-p #x2003 *v17*)) ; EM SPACE
(test (white-space-p #x2028 *v18*)) ; LINE SEPARATOR
(test (white-space-p #x3000 *v18*)) ; IDEOGRAPHIC SPACE
(test (not (white-space-p #x200B *v17*))) ; ZERO WIDTH SPACE
(test (not (white-space-p #x200E *v17*))) ; LEFT-TO-RIGHT MARK
(test (not (white-space-p #x180E *v17*))) ; MONGOLIAN VOWEL SEPARATOR
(test (not (white-space-p #xFEFF *v17*))) ; ZERO WIDTH NO-BREAK SPACE
(test (not (white-space-p (char-code #\a) *v17*)))
(test (equal (range-list-size (white-space-ranges *v16*)) 25))
(test (equal (range-list-size (white-space-ranges *v17*)) 25))
(test (equal (range-list-size (white-space-ranges *v18*)) 25))

; The code points with Pattern_White_Space and not White_Space,
; and the number of those with White_Space and not Pattern_White_Space.

(test (equal (range-list-code-points
              (ranges-difference (pattern-white-space-ranges *v17*)
                                 (white-space-ranges *v17*)))
             '(#x200E #x200F)))
(test (equal (range-list-size
              (ranges-difference (white-space-ranges *v17*)
                                 (pattern-white-space-ranges *v17*)))
             16))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Alphabetic, Lowercase, Uppercase, Cased and Case_Ignorable.

; Letters are alphabetic; lowercase and uppercase letters are cased.
(test (alphabetic-p (char-code #\a) *v16*))
(test (lowercase-p (char-code #\a) *v16*))
(test (not (uppercase-p (char-code #\a) *v16*)))
(test (uppercase-p (char-code #\A) *v17*))
(test (cased-p (char-code #\A) *v17*))
(test (not (case-ignorable-p (char-code #\A) *v17*)))
(test (alphabetic-p #x05D0 *v18*)) ; HEBREW LETTER ALEF has no case
(test (not (cased-p #x05D0 *v18*)))

; Digits and punctuation are not alphabetic.
(test (not (alphabetic-p (char-code #\0) *v17*)))
(test (not (alphabetic-p (char-code #\') *v17*)))

; U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON
; is a titlecase letter: cased, and neither lowercase nor uppercase.
(test (cased-p #x01C5 *v17*))
(test (not (lowercase-p #x01C5 *v17*)))
(test (not (uppercase-p #x01C5 *v17*)))

; The Roman numerals are uppercase or lowercase, and alphabetic.
(test (uppercase-p #x2160 *v16*)) ; ROMAN NUMERAL ONE
(test (lowercase-p #x2170 *v16*)) ; SMALL ROMAN NUMERAL ONE
(test (alphabetic-p #x2160 *v16*))

; A vowel sign is alphabetic, through Other_Alphabetic.
(test (alphabetic-p #x093E *v17*)) ; DEVANAGARI VOWEL SIGN AA
(test (other-alphabetic-p #x093E *v17*))

; U+0345 COMBINING GREEK YPOGEGRAMMENI is lowercase, and so cased,
; and, as a nonspacing mark, case-ignorable.
(test (lowercase-p #x0345 *v18*))
(test (cased-p #x0345 *v18*))
(test (case-ignorable-p #x0345 *v18*))

; The apostrophe, the full stop and the colon are case-ignorable
; through Word_Break; the modifier letters through General_Category.
(test (case-ignorable-p (char-code #\') *v16*))
(test (case-ignorable-p (char-code #\.) *v16*))
(test (case-ignorable-p (char-code #\:) *v16*))
(test (not (case-ignorable-p (char-code #\,) *v16*)))
(test (case-ignorable-p #x02B0 *v16*)) ; MODIFIER LETTER SMALL H
(test (cased-p #x02B0 *v16*))

; U+0295 LATIN LETTER PHARYNGEAL VOICED FRICATIVE is lowercase
; in 16.0.0 only.
(test (lowercase-p #x0295 *v16*))
(test (not (lowercase-p #x0295 *v17*)))
(test (alphabetic-p #x0295 *v17*))

; The numbers of code points.
(test (equal (range-list-size (alphabetic-ranges *v17*)) 147421))
(test (equal (range-list-size (lowercase-ranges *v17*)) 2595))
(test (equal (range-list-size (uppercase-ranges *v17*)) 2006))
(test (equal (range-list-size (cased-ranges *v17*)) 4632))
(test (equal (range-list-size (case-ignorable-ranges *v17*)) 2794))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The case mappings, the case conversions and the properties of case
; detection.

; The simple and the full case mappings of the ASCII letters.
(test (equal (simple-uppercase-mapping (char-code #\a) *v16*)
             (char-code #\A)))
(test (equal (simple-lowercase-mapping (char-code #\A) *v16*)
             (char-code #\a)))
(test (equal (simple-titlecase-mapping (char-code #\a) *v16*)
             (char-code #\A)))
(test (equal (uppercase-mapping (char-code #\z) *v17*)
             (list (char-code #\Z))))
(test (equal (lowercase-mapping (char-code #\0) *v18*)
             (list (char-code #\0)))) ; a digit maps to itself

; U+0149 LATIN SMALL LETTER N PRECEDED BY APOSTROPHE is uppercased to
; U+02BC MODIFIER LETTER APOSTROPHE and N.
(test (equal (to-uppercase '(#x0149) *v18*) '(#x02BC #x004E)))

; U+1FB3 GREEK SMALL LETTER ALPHA WITH YPOGEGRAMMENI is uppercased to
; two letters, and titlecased to one.
(test (equal (to-uppercase '(#x1FB3) *v18*) '(#x0391 #x0399)))
(test (equal (titlecase-mapping #x1FB3 *v18*) '(#x1FBC)))

; A capital sigma alone is lowercased to U+03C3; at the end of a word,
; also before an apostrophe or a digit, to the final sigma U+03C2.
(test (equal (to-lowercase '(#x03A3) *v18*) '(#x03C3)))
(test (equal (to-lowercase '(#x0027 #x039F #x03A3 #x0027) *v17*)
             '(#x0027 #x03BF #x03C2 #x0027)))
(test (equal (to-lowercase '(#x039F #x03A3 #x0027 #x0391) *v17*)
             '(#x03BF #x03C3 #x0027 #x03B1)))
(test (equal (to-lowercase '(#x0041 #x03A3 #x0031) *v18*)
             '(#x0061 #x03C2 #x0031)))

; Unicode 18.0.0 adds the cased letter U+1DF95, after which a capital
; sigma does not end a word.
(test (equal (to-lowercase '(#x0041 #x03A3 #x1DF95) *v17*)
             '(#x0061 #x03C2 #x1DF95)))
(test (equal (to-lowercase '(#x0041 #x03A3 #x1DF95) *v18*)
             '(#x0061 #x03C3 #x1DF95)))

; The titlecase conversion of a word with a digraph.
(test (equal (to-titlecase-word '(#x01C6 #x0041) *v16*) '(#x01C5 #x0061)))

; The numbers of code points of the properties of case detection.
(test (equal (range-list-size (changes-when-lowercased-ranges *v17*)) 1488))
(test (equal (range-list-size (changes-when-uppercased-ranges *v17*)) 1580))
(test (equal (range-list-size (changes-when-titlecased-ranges *v17*)) 1507))
(test (equal (range-list-size (changes-when-casemapped-ranges *v17*)) 3037))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Word_Break.

(test (equal (code-point-word-break (char-code #\a) *v16*)
             (word-break-aletter)))
(test (equal (code-point-word-break (char-code #\') *v16*)
             (word-break-single-quote)))
(test (equal (code-point-word-break (char-code #\.) *v17*)
             (word-break-mid-num-let)))
(test (equal (code-point-word-break (char-code #\:) *v17*)
             (word-break-mid-letter)))
(test (equal (code-point-word-break (char-code #\0) *v18*)
             (word-break-numeric)))
(test (equal (code-point-word-break (char-code #\Space) *v18*)
             (word-break-wseg-space)))
(test (equal (code-point-word-break #x30A2 *v18*) ; KATAKANA LETTER A
             (word-break-katakana)))
(test (equal (word-break-name (code-point-word-break #x05D0 *v18*))
             "Hebrew_Letter"))
(test (equal (code-point-word-break #x0021 *v18*) ; EXCLAMATION MARK
             (word-break-other)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bidirectional controls.

(test (bidi-control-p #x202E *v16*)) ; RIGHT-TO-LEFT OVERRIDE
(test (equal (bidi-explicit-formatting-class #x202E *v16*)
             (bidi-formatting-class-rlo)))
(test (bidi-explicit-formatting-p #x2066 *v16*)) ; LEFT-TO-RIGHT ISOLATE
(test (equal (bidi-explicit-formatting-class #x2069 *v17*)
             (bidi-formatting-class-pdi)))
(test (bidi-control-p #x200F *v16*)) ; RIGHT-TO-LEFT MARK is a control ...
(test (not (bidi-explicit-formatting-p #x200F *v16*))) ; ... but not explicit
(test (not (bidi-control-p (char-code #\a) *v16*)))
(test (not (bidi-explicit-formatting-class (char-code #\a) *v16*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Combining classes.

(test (equal (canonical-combining-class (char-code #\a) *v16*) 0))
(test (equal (canonical-combining-class #x0301 *v16*) 230)) ; above
(test (equal (canonical-combining-class #x0323 *v16*) 220)) ; below
(test (equal (canonical-combining-class #x0345 *v16*) 240)) ; iota subscript
(test (equal (canonical-combining-class #xD800 *v16*) 0))
(test (starter-p (char-code #\a) *v16*))
(test (not (starter-p #x0301 *v16*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Decompositions and compositions.

; U+1E69 LATIN SMALL LETTER S WITH DOT BELOW AND DOT ABOVE
; maps to U+1E63 U+0307, and U+1E63 maps to U+0073 U+0323.

(test (mv-let (canonical mapping) (decomposition-mapping #x1E69 *v16*)
        (and canonical (equal mapping '(#x1E63 #x0307)))))
(test (equal (decomposition #x1E69 nil *v16*) '(#x0073 #x0323 #x0307)))
(test (equal (composition #x0073 #x0323 *v16*) #x1E63))
(test (equal (composition #x1E63 #x0307 *v16*) #x1E69))
(test (not (composition #x0073 #x0073 *v16*)))

; U+FB01 LATIN SMALL LIGATURE FI has a compatibility mapping only.

(test (mv-let (canonical mapping) (decomposition-mapping #xFB01 *v16*)
        (and (not canonical) (equal mapping '(#x0066 #x0069)))))
(test (equal (decomposition #xFB01 nil *v16*) '(#xFB01)))
(test (equal (decomposition #xFB01 t *v16*) '(#x0066 #x0069)))

; U+212B ANGSTROM SIGN maps to U+00C5, which is why nothing composes to it.

(test (equal (decomposition #x212B nil *v16*) '(#x0041 #x030A)))
(test (full-composition-exclusion-p #x212B *v16*))
(test (equal (composition #x0041 #x030A *v16*) #x00C5))

; Hangul: U+D55C is the syllable HAN = H (U+1112) A (U+1161) N (U+11AB),
; and U+D558 is the syllable HA.

(test (hangul-syllable-p #xD55C))
(test (hangul-syllable-p #xAC00)) ; the first syllable
(test (hangul-syllable-p #xD7A3)) ; the last syllable
(test (not (hangul-syllable-p #xD7A4)))
(test (hangul-lv-syllable-p #xD558))
(test (not (hangul-lv-syllable-p #xD55C)))
(test (equal (hangul-syllable-decomposition #xD55C) '(#x1112 #x1161 #x11AB)))
(test (equal (hangul-syllable-decomposition-mapping #xD55C) '(#xD558 #x11AB)))
(test (equal (hangul-syllable-decomposition #xD558) '(#x1112 #x1161)))
(test (equal (hangul-composition #x1112 #x1161) #xD558))
(test (equal (hangul-composition #xD558 #x11AB) #xD55C))
(test (not (hangul-composition #xD55C #x11AB))) ; an LVT syllable is complete

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Normalization.

; The marks below and above a letter are put in a canonical order,
; and the letter composes with both.

(test (equal (nfd '(#x0073 #x0307 #x0323) *v16*) '(#x0073 #x0323 #x0307)))
(test (equal (nfc '(#x0073 #x0307 #x0323) *v16*) '(#x1E69)))
(test (equal (nfc '(#x1E9B #x0323) *v16*) '(#x1E9B #x0323)))
(test (equal (nfkc '(#x1E9B #x0323) *v16*) '(#x1E69)))
(test (equal (nfkd '(#x1E9B #x0323) *v16*) '(#x0073 #x0323 #x0307)))

; A mark that does not compose blocks the marks of its class after it,
; but not the marks of a higher class.

(test (equal (nfc '(#x0061 #x0305 #x0301) *v16*) '(#x0061 #x0305 #x0301)))
(test (equal (nfc '(#x0061 #x031B #x0301) *v16*) '(#x00E1 #x031B)))
(test (equal (nfc '(#x0061 #x0323 #x0301) *v16*) '(#x1EA1 #x0301)))

; Hangul syllables are decomposed and recomposed.

(test (equal (nfd '(#xD55C #xAE00) *v16*)
             '(#x1112 #x1161 #x11AB #x1100 #x1173 #x11AF)))
(test (equal (nfc '(#x1112 #x1161 #x11AB #x1100 #x1173 #x11AF) *v16*)
             '(#xD55C #xAE00)))

; ASCII is left alone; so is a lone surrogate.

(test (equal (nfc '(#x66 #x6F #x6F) *v17*) '(#x66 #x6F #x6F)))
(test (equal (nfkc '(#xD800) *v17*) '(#xD800)))

; U+16D6A KIRAT RAI VOWEL SIGN AU, added in Unicode 16.0.0,
; has a decomposition of depth two.

(test (equal (nfd '(#x16D6A) *v16*) '(#x16D63 #x16D67 #x16D67)))
(test (equal (nfd '(#x16D6A) *v17*) '(#x16D63 #x16D67 #x16D67)))

; Being in Normalization Form C.
; A letter and a mark that compose are not in that form,
; and the letter that they compose to is.
; A letter and a mark that do not compose are in that form.
; U+212B ANGSTROM SIGN is not: its form is U+00C5.
; Marks that are not in canonical order are not in that form.

(test (not (nfc-memberp '(#x0065 #x0301) *v16*)))
(test (nfc-memberp '(#x00E9) *v16*))
(test (nfc-memberp '(#x0071 #x0301) *v16*))
(test (not (nfc-memberp '(#x212B) *v16*)))
(test (nfc-memberp '(#x00C5) *v16*))
(test (not (nfc-memberp '(#x0071 #x0307 #x0323) *v16*)))
(test (nfc-memberp '(#x0071 #x0323 #x0307) *v16*))
(test (nfc-memberp '(#x66 #x6F #x6F) *v17*))
(test (nfc-memberp nil *v17*))

; Being in the other three forms.
; U+00E9 LATIN SMALL LETTER E WITH ACUTE is in NFC and NFKC,
; and its decomposition is in NFD and NFKD.
; U+00B5 MICRO SIGN is in NFD and NFC;
; its compatibility decomposition, U+03BC GREEK SMALL LETTER MU,
; is in all four forms.

(test (not (nfd-memberp '(#x00E9) *v16*)))
(test (nfd-memberp '(#x0065 #x0301) *v16*))
(test (nfkc-memberp '(#x00E9) *v16*))
(test (nfkd-memberp '(#x0065 #x0301) *v16*))
(test (nfd-memberp '(#x00B5) *v16*))
(test (nfc-memberp '(#x00B5) *v16*))
(test (not (nfkd-memberp '(#x00B5) *v16*)))
(test (not (nfkc-memberp '(#x00B5) *v16*)))
(test (nfkd-memberp '(#x03BC) *v16*))
(test (nfkc-memberp '(#x03BC) *v16*))
(test (nfd-memberp '(#x03BC) *v16*))
(test (nfc-memberp '(#x03BC) *v16*))

; Canonical and compatibility equivalence.
; U+00E9 LATIN SMALL LETTER E WITH ACUTE and its decomposition
; are canonical equivalents, and so compatibility equivalents.
; Two marks of different classes are canonical equivalents in either order;
; two marks of the same class are not.
; U+212B ANGSTROM SIGN and U+00C5 are canonical equivalents.
; U+FB01 LATIN SMALL LIGATURE FI and the letters f, i
; are compatibility equivalents, but not canonical equivalents.
; U+2122 TRADE MARK SIGN and the letters T, M are compatibility equivalents;
; the letters are an identifier, and the sign is not.

(test (canonical-equivalent-p '(#x00E9) '(#x0065 #x0301) *v16*))
(test (compatibility-equivalent-p '(#x00E9) '(#x0065 #x0301) *v16*))
(test (canonical-equivalent-p '(#x0071 #x0307 #x0323)
                              '(#x0071 #x0323 #x0307)
                              *v16*))
(test (not (canonical-equivalent-p '(#x0071 #x0301 #x0307)
                                   '(#x0071 #x0307 #x0301)
                                   *v16*)))
(test (canonical-equivalent-p '(#x212B) '(#x00C5) *v16*))
(test (not (canonical-equivalent-p '(#x0065) '(#x00E9) *v16*)))
(test (compatibility-equivalent-p '(#xFB01) '(#x66 #x69) *v16*))
(test (not (canonical-equivalent-p '(#xFB01) '(#x66 #x69) *v16*)))
(test (compatibility-equivalent-p '(#x2122) '(#x54 #x4D) *v17*))
(test (xid-identifier-p '(#x54 #x4D) *v17*))
(test (not (xid-identifier-p '(#x2122) *v17*)))
(test (canonical-equivalent-p nil nil *v18*))

; The dollar sign and the underscore, at the start of a list, are left alone,
; and what follows them is normalized as if they were not there.

(test (optional-start-p (char-code #\$)))
(test (optional-start-p (char-code #\_)))
(test (not (optional-start-p (char-code #\a))))
(test (not (xid-start-p (char-code #\_) *v16*)))
(test (xid-continue-p (char-code #\_) *v16*))
(test (not (xid-continue-p (char-code #\$) *v16*)))
(test (equal (nfc '(#x5F #x0065 #x0301) *v16*) '(#x5F #x00E9)))
(test (equal (nfc '(#x5F #x0301 #x0065 #x0301) *v16*) '(#x5F #x0301 #x00E9)))
(test (equal (nfd '(#x24 #x00E9) *v16*) '(#x24 #x0065 #x0301)))
(test (equal (nfkc '(#x24 #xFB01) *v17*) '(#x24 #x66 #x69)))
(test (nfc-memberp '(#x5F #x00E9) *v18*))
(test (not (nfc-memberp '(#x5F #x0065 #x0301) *v18*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Quick checks.

(test (equal (nfc-quick-check (char-code #\a) *v16*)
             (quick-check-value-yes)))
(test (equal (nfc-quick-check #x0301 *v16*)
             (quick-check-value-maybe)))
(test (equal (nfc-quick-check #x212B *v16*)
             (quick-check-value-no)))
(test (equal (nfd-quick-check #x00E9 *v16*)
             (quick-check-value-no)))
(test (equal (nfd-quick-check #x0301 *v16*)
             (quick-check-value-yes)))
(test (equal (nfkc-quick-check #xFB01 *v16*)
             (quick-check-value-no)))

; The quick check of a list, for the two decomposed forms:
; every code point has the value `yes', and the list is in canonical order.
; U+00E9 LATIN SMALL LETTER E WITH ACUTE has the value `no' for both forms.
; U+00B5 MICRO SIGN has the value `yes' for NFD and `no' for NFKD.
; Two marks that are out of canonical order have the value `yes'.

(test (nfd-quick-check-yes-p #x0065 *v16*))
(test (not (nfd-quick-check-yes-p #x00E9 *v16*)))
(test (nfd-quick-check-yes-p #x00B5 *v16*))
(test (not (nfkd-quick-check-yes-p #x00B5 *v16*)))
(test (nfd-quick-check-yes-listp '(#x0065 #x0301) *v16*))
(test (nfkd-quick-check-yes-listp '(#x0065 #x0301) *v16*))
(test (not (nfd-quick-check-yes-listp '(#x0061 #x00E9) *v17*)))
(test (nfd-quick-check-yes-listp '(#x0071 #x0307 #x0323) *v18*))
(test (not (canonically-ordered-p '(#x0071 #x0307 #x0323) *v18*)))
(test (not (nfd-memberp '(#x0071 #x0307 #x0323) *v18*)))
(test (canonically-ordered-p '(#x0071 #x0323 #x0307) *v18*))
(test (nfd-memberp '(#x0071 #x0323 #x0307) *v18*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; General_Category: one code point for each of the thirty values.

(defmacro test-general-category (cp ver constructor)
  `(test (equal (code-point-general-category ,cp ,ver) (,constructor))))

(test-general-category #x0041 *v17* general-category-uppercase-letter) ; A
(test-general-category #x0061 *v17* general-category-lowercase-letter) ; a
(test-general-category #x01C5 *v17* general-category-titlecase-letter)
(test-general-category #x02B0 *v17* general-category-modifier-letter)
(test-general-category #x4E00 *v17* general-category-other-letter)
(test-general-category #x0301 *v17* general-category-nonspacing-mark)
(test-general-category #x0903 *v17* general-category-spacing-mark)
(test-general-category #x20DD *v17* general-category-enclosing-mark)
(test-general-category #x0030 *v17* general-category-decimal-number) ; 0
(test-general-category #x2160 *v17* general-category-letter-number)
(test-general-category #x00B2 *v17* general-category-other-number)
(test-general-category #x005F *v17* general-category-connector-punctuation)
(test-general-category #x002D *v17* general-category-dash-punctuation)
(test-general-category #x0028 *v17* general-category-open-punctuation)
(test-general-category #x0029 *v17* general-category-close-punctuation)
(test-general-category #x00AB *v17* general-category-initial-punctuation)
(test-general-category #x00BB *v17* general-category-final-punctuation)
(test-general-category #x0021 *v17* general-category-other-punctuation)
(test-general-category #x002B *v17* general-category-math-symbol)
(test-general-category #x0024 *v17* general-category-currency-symbol)
(test-general-category #x005E *v17* general-category-modifier-symbol)
(test-general-category #x00A9 *v17* general-category-other-symbol)
(test-general-category #x0020 *v17* general-category-space-separator)
(test-general-category #x2028 *v17* general-category-line-separator)
(test-general-category #x2029 *v17* general-category-paragraph-separator)
(test-general-category #x0000 *v17* general-category-control)
(test-general-category #x200D *v17* general-category-format)
(test-general-category #xD800 *v17* general-category-surrogate)
(test-general-category #xE000 *v17* general-category-private-use)
(test-general-category #x0378 *v17* general-category-unassigned)
(test-general-category #x10FFFF *v17* general-category-unassigned)

; The property is not stable:
; U+0295 LATIN LETTER PHARYNGEAL VOICED FRICATIVE changed in Unicode 17.0.0.

(test-general-category #x0295 *v16* general-category-lowercase-letter)
(test-general-category #x0295 *v17* general-category-other-letter)
(test-general-category #x0295 *v18* general-category-other-letter)

; Abbreviations and major classes.

(test (equal (general-category-abbreviation
              (code-point-general-category #x0041 *v17*))
             "Lu"))
(test (equal (general-category-abbreviation (general-category-unassigned))
             "Cn"))
(test (general-category-letter-p (code-point-general-category #x4E00 *v17*)))
(test (general-category-cased-letter-p
       (code-point-general-category #x01C5 *v17*)))
(test (not (general-category-cased-letter-p
            (code-point-general-category #x4E00 *v17*))))
(test (general-category-mark-p (code-point-general-category #x0301 *v17*)))
(test (general-category-number-p (code-point-general-category #x2160 *v17*)))
(test (general-category-punctuation-p
       (code-point-general-category #x005F *v17*)))
(test (general-category-symbol-p (code-point-general-category #x002B *v17*)))
(test (general-category-separator-p
       (code-point-general-category #x2028 *v17*)))
(test (general-category-other-p (code-point-general-category #xD800 *v17*)))
(test (not (general-category-letter-p
            (code-point-general-category #x0030 *v17*))))

; Assigned code points.  U+088F was assigned in Unicode 17.0.0
; and U+0558 in Unicode 18.0.0.  Surrogates and private-use code points
; count as assigned; noncharacters do not.

(test (assigned-p #x0041 *v16*))
(test (not (assigned-p #x0378 *v18*)))
(test (not (assigned-p #x088F *v16*)))
(test (assigned-p #x088F *v17*))
(test (not (assigned-p #x0558 *v17*)))
(test (assigned-p #x0558 *v18*))
(test (assigned-p #xD800 *v16*))
(test (assigned-p #xE000 *v16*))
(test (not (assigned-p #xFFFF *v16*)))

; The code points that have a value, as ranges.

(test (equal (general-category-ranges (general-category-line-separator) *v17*)
             (list (range #x2028 #x2028))))
(test (equal (general-category-ranges (general-category-surrogate) *v16*)
             (list (range #xD800 #xDFFF))))
(test (equal (range-list-size
              (general-category-ranges (general-category-format) *v17*))
             170))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Default_Ignorable_Code_Point.

(test (default-ignorable-p #x00AD *v17*)) ; SOFT HYPHEN
(test (default-ignorable-p #x200D *v17*)) ; ZERO WIDTH JOINER
(test (default-ignorable-p #xFE0F *v17*)) ; VARIATION SELECTOR-16
(test (default-ignorable-p #xE0FFF *v17*)) ; unassigned, reserved for these
(test (not (default-ignorable-p #x0041 *v17*)))
(test (not (default-ignorable-p #x0600 *v17*))) ; ARABIC NUMBER SIGN

; Variation_Selector and Join_Control.

(test (variation-selector-p #x180B *v16*))
(test (variation-selector-p #xFE0F *v17*))
(test (variation-selector-p #xE01EF *v18*))
(test (not (variation-selector-p #xFE10 *v17*)))
(test (not (variation-selector-p #x180E *v17*))) ; MONGOLIAN VOWEL SEPARATOR
(test (join-control-p #x200C *v16*)) ; ZERO WIDTH NON-JOINER
(test (join-control-p #x200D *v18*)) ; ZERO WIDTH JOINER
(test (not (join-control-p #x200B *v17*))) ; ZERO WIDTH SPACE

; Noncharacter_Code_Point.

(test (noncharacter-p #xFDD0 *v16*))
(test (noncharacter-p #xFDEF *v16*))
(test (noncharacter-p #xFFFE *v17*))
(test (noncharacter-p #x1FFFF *v17*))
(test (noncharacter-p #x10FFFF *v18*))
(test (not (noncharacter-p #xFDF0 *v17*)))
(test (not (noncharacter-p #xFFFD *v17*))) ; REPLACEMENT CHARACTER

; Deprecated and Prepended_Concatenation_Mark.

(test (deprecated-p #x0149 *v17*)) ; LATIN SMALL LETTER N PRECEDED BY APOSTROPHE
(test (deprecated-p #xE0001 *v17*)) ; LANGUAGE TAG
(test (not (deprecated-p #x0041 *v17*)))
(test (prepended-concatenation-mark-p #x0600 *v17*)) ; ARABIC NUMBER SIGN
(test (prepended-concatenation-mark-p #x06DD *v17*)) ; ARABIC END OF AYAH
(test (not (prepended-concatenation-mark-p #x0041 *v17*)))

; Pattern_Syntax.

(test (pattern-syntax-p (char-code #\+) *v16*))
(test (pattern-syntax-p (char-code #\() *v16*))
(test (pattern-syntax-p #x2190 *v17*)) ; LEFTWARDS ARROW
(test (not (pattern-syntax-p (char-code #\_) *v16*)))
(test (not (pattern-syntax-p (char-code #\a) *v16*)))
(test (not (pattern-syntax-p (char-code #\Space) *v16*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The compact way of writing a list of runs of General_Category:
; each triple becomes a run built by the typed constructors.

(test (equal (general-category-run-table
              (#x0041 #x005A "Lu")
              (#x005B #x005B "Ps"))
             (list (general-category-run #x0041
                                         #x005A
                                         (general-category-uppercase-letter))
                   (general-category-run #x005B
                                         #x005B
                                         (general-category-open-punctuation)))))
(test (general-category-run-listp
       (general-category-run-table (#x0000 #x001F "Cc") (#x0020 #x0020 "Zs"))))
(test (equal (general-category-run-table) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The code points that compose with others.

; The letter s composes with a combining mark after it;
; U+0307 COMBINING DOT ABOVE composes with a letter before it.
; The letter q composes with nothing, and neither does a parenthesis.
; The equals sign composes with U+0338 COMBINING LONG SOLIDUS OVERLAY.

(test (composes-with-following-p #x0073 *v16*))
(test (not (composes-with-previous-p #x0073 *v16*)))
(test (composes-with-previous-p #x0307 *v16*))
(test (not (composes-with-following-p #x0071 *v16*)))
(test (not (composes-with-following-p #x0028 *v16*)))
(test (composes-with-following-p #x003D *v16*))
(test (composes-with-previous-p #x0338 *v16*))
(test (equal (composition #x003D #x0338 *v16*) #x2260))

; A composite can compose again:
; U+1E63 LATIN SMALL LETTER S WITH DOT BELOW composes with U+0307.

(test (composes-with-following-p #x1E63 *v16*))

; Hangul: a leading consonant and an LV syllable compose with what follows;
; a vowel and a trailing consonant compose with what precedes;
; an LVT syllable composes with nothing.

(test (composes-with-following-p #x1112 *v16*))
(test (composes-with-following-p #xD558 *v16*))
(test (composes-with-previous-p #x1161 *v16*))
(test (composes-with-previous-p #x11AB *v16*))
(test (not (composes-with-following-p #xD55C *v16*)))
(test (not (composes-with-previous-p #xD55C *v16*)))

; The sets of the first and of the second code points of the pairs
; that compose to primary composites have the same sizes in the three versions.

(test (equal (tset::cardinality (canonical-composition-firsts *v16*)) 391))
(test (equal (tset::cardinality (canonical-composition-firsts *v17*)) 391))
(test (equal (tset::cardinality (canonical-composition-firsts *v18*)) 391))
(test (equal (tset::cardinality (canonical-composition-seconds *v16*)) 72))
(test (equal (tset::cardinality (canonical-composition-seconds *v17*)) 72))
(test (equal (tset::cardinality (canonical-composition-seconds *v18*)) 72))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Code points that are inert under normalization.

; ASCII punctuation, digits and the space are inert,
; except for the three characters < = >.
; Of the ASCII letters, only Q and q are.

(test (normalization-inert-p #x0028 *v16*))
(test (normalization-inert-p #x003B *v16*))
(test (normalization-inert-p #x0030 *v16*))
(test (normalization-inert-p #x0020 *v16*))
(test (not (normalization-inert-p #x003D *v16*)))
(test (not (normalization-inert-p #x0041 *v16*)))
(test (normalization-inert-p #x0051 *v16*))
(test (normalization-inert-p #x0071 *v16*))

; U+2028 LINE SEPARATOR and U+200B ZERO WIDTH SPACE are inert.
; U+00A0 NO-BREAK SPACE and U+3000 IDEOGRAPHIC SPACE are not:
; they have compatibility decompositions.
; A combining mark is not: it is not a starter.
; The Hangul jamo and syllables are not.

(test (normalization-inert-p #x2028 *v16*))
(test (normalization-inert-p #x200B *v16*))
(test (not (normalization-inert-p #x00A0 *v16*)))
(test (not (normalization-inert-p #x3000 *v16*)))
(test (not (normalization-inert-p #x0301 *v16*)))
(test (not (normalization-inert-p #x1112 *v16*)))
(test (not (normalization-inert-p #xD55C *v16*)))

; A code point that is not assigned is inert:
; U+0558 before Unicode 18.0.0.

(test (normalization-inert-p #x0558 *v17*))

; What is before and what is after a parenthesis is normalized separately.
; The equals sign is different: it composes with the mark after it.

(test (equal (nfc '(#x0065 #x0301 #x0028 #x0073 #x0307 #x0323) *v16*)
             (append (nfc '(#x0065 #x0301) *v16*)
                     (list #x0028)
                     (nfc '(#x0073 #x0307 #x0323) *v16*))))
(test (equal (nfc '(#x0028 #x0338) *v16*) '(#x0028 #x0338)))
(test (equal (nfc '(#x003D #x0338) *v16*) '(#x2260)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Where ASCII code points of the canonical forms come from.

; U+037E GREEK QUESTION MARK becomes a semicolon,
; U+1FEF GREEK VARIA becomes a grave accent,
; and U+212A KELVIN SIGN becomes the letter K.

(test (equal (nfc '(#x037E) *v16*) '(#x003B)))
(test (equal (nfc '(#x1FEF) *v16*) '(#x0060)))
(test (equal (nfc '(#x212A) *v16*) '(#x004B)))
(test (equal (nfd '(#x037E) *v18*) '(#x003B)))

; The letter A comes out of U+00C0 LATIN CAPITAL LETTER A WITH GRAVE
; in NFD, and not in NFC.

(test (member-equal #x0041 (nfd '(#x00C0) *v16*)))
(test (not (member-equal #x0041 (nfc '(#x00C0) *v16*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The code points that the composed forms change.

; U+00A0 NO-BREAK SPACE is changed by NFKC and not by NFC.
; U+037E GREEK QUESTION MARK is changed by both.
; U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE is changed by neither.
; These are the code points whose quick check value is `no'.

(test (nfkc-changes-p #x00A0 *v16*))
(test (not (nfc-changes-p #x00A0 *v16*)))
(test (nfc-changes-p #x037E *v16*))
(test (nfkc-changes-p #x037E *v16*))
(test (not (nfc-changes-p #x00C5 *v16*)))
(test (not (nfkc-changes-p #x00C5 *v16*)))
(test (quick-check-value-case (nfkc-quick-check #x00A0 *v16*) :no))
(test (quick-check-value-case (nfc-quick-check #x00A0 *v16*) :yes))

; A combining mark alone is not changed, although its value is `maybe'.

(test (not (nfc-changes-p #x0301 *v16*)))
(test (quick-check-value-case (nfc-quick-check #x0301 *v16*) :maybe))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The Stream-Safe Text Format.

; A letter followed by 30 combining marks is in the format;
; with 31 marks it is not,
; and the process puts U+034F COMBINING GRAPHEME JOINER before the last one.

(test (stream-safe-p (cons #x0061 (make-list 30 :initial-element #x0301))
                     *v16*))
(test (not (stream-safe-p (cons #x0061
                                (make-list 31 :initial-element #x0301))
                          *v16*)))
(test (equal (stream-safe-process
              (cons #x0061 (make-list 31 :initial-element #x0301))
              *v16*)
             (append (cons #x0061 (make-list 30 :initial-element #x0301))
                     (list #x034F #x0301))))
(test (stream-safe-p (stream-safe-process
                      (cons #x0061 (make-list 100 :initial-element #x0301))
                      *v16*)
                     *v16*))

; The count is taken in Normalization Form KD.
; U+0F73 TIBETAN VOWEL SIGN II is a starter,
; but its decomposition is two non-starters.
; So 15 of them in a row are in the format, and 16 are not;
; the process puts the joiner before the sixteenth.

(test (starter-p #x0F73 *v16*))
(test (equal (decomposition #x0F73 t *v16*) '(#x0F71 #x0F72)))
(test (not (starter-p #x0F71 *v16*)))
(test (not (starter-p #x0F72 *v16*)))
(test (stream-safe-p (make-list 15 :initial-element #x0F73) *v16*))
(test (not (stream-safe-p (make-list 16 :initial-element #x0F73) *v16*)))
(test (equal (stream-safe-process (make-list 16 :initial-element #x0F73)
                                  *v16*)
             (append (make-list 15 :initial-element #x0F73)
                     (list #x034F #x0F73))))

; ASCII text is in the format, and the process leaves it alone.

(test (stream-safe-p '(#x66 #x6F #x6F) *v17*))
(test (equal (stream-safe-process '(#x66 #x6F #x6F) *v17*)
             '(#x66 #x6F #x6F)))
(test (equal (stream-safe-process nil *v18*) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ASCII code points in Normalization Form C.

; A letter that comes out of a decomposition composes again,
; possibly with another mark than the one it came with:
; U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE and U+0323 COMBINING DOT BELOW
; give U+1EA0 LATIN CAPITAL LETTER A WITH DOT BELOW
; and U+030A COMBINING RING ABOVE.

(test (equal (nfd '(#x00C5 #x0323) *v16*) '(#x0041 #x0323 #x030A)))
(test (equal (nfc '(#x00C5 #x0323) *v16*) '(#x1EA0 #x030A)))
(test (not (member-equal #x0041 (nfc '(#x00C5 #x0323) *v16*))))

; U+226E NOT LESS-THAN is the less-than sign and a mark, and stays composed.

(test (equal (nfd '(#x226E) *v16*) '(#x003C #x0338)))
(test (equal (nfc '(#x226E) *v16*) '(#x226E)))

; A letter that is in the list may not be in its form.

(test (not (member-equal #x0041 (nfc '(#x0041 #x0300) *v16*))))

; The letter K is in the form of U+212A KELVIN SIGN.

(test (member-equal #x004B (nfc '(#x212A) *v17*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Being in a form, on the two sides of an inert code point.
; Here the code point is a parenthesis;
; what is before it is in Normalization Form C in the first list
; and not in the second one.

(test (nfc-memberp '(#x00E9 #x0028 #x0073) *v16*))
(test (not (nfc-memberp '(#x0065 #x0301 #x0028 #x0073) *v16*)))
(test (nfd-memberp '(#x0065 #x0301 #x0028 #x0073) *v16*))
(test (not (nfd-memberp '(#x0065 #x0301 #x0028 #x00E9) *v16*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The Stream-Safe Text Format and the normalization forms.

; Normalizing does not change whether text is in the format.
; U+00E1 LATIN SMALL LETTER A WITH ACUTE and 30 more acute accents
; are 31 non-starters in a row in Normalization Form KD.

(test (not (stream-safe-p (cons #x00E1 (make-list 30 :initial-element #x0301))
                          *v16*)))
(test (not (stream-safe-p
            (nfd (cons #x00E1 (make-list 30 :initial-element #x0301)) *v16*)
            *v16*)))
(test (not (stream-safe-p
            (nfkc (cons #x00E1 (make-list 30 :initial-element #x0301)) *v16*)
            *v16*)))

; The process keeps text in its normalization form.
; This list is in Normalization Forms C and KC, and so is the result;
; its decomposed form is in Normalization Forms D and KD,
; and so is the result for it.

(test (nfc-memberp (cons #x00E1 (make-list 30 :initial-element #x0301))
                   *v16*))
(test (equal (stream-safe-process
              (cons #x00E1 (make-list 30 :initial-element #x0301))
              *v16*)
             (append (cons #x00E1 (make-list 29 :initial-element #x0301))
                     (list #x034F #x0301))))
(test (nfc-memberp (stream-safe-process
                    (cons #x00E1 (make-list 30 :initial-element #x0301))
                    *v16*)
                   *v16*))
(test (nfkc-memberp (stream-safe-process
                     (cons #x00E1 (make-list 30 :initial-element #x0301))
                     *v16*)
                    *v16*))
(test (nfd-memberp (stream-safe-process
                    (cons #x0061 (make-list 31 :initial-element #x0301))
                    *v16*)
                   *v16*))
(test (nfkd-memberp (stream-safe-process
                     (cons #x0061 (make-list 31 :initial-element #x0301))
                     *v16*)
                    *v16*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The quick check of a list of code points.

; For Normalization Form C the answer is `yes' for text
; whose code points all have the value `yes' and are in canonical order,
; and then the text is in the form.

(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x66 #x6F #x6F) *v17*) :yes))
(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x00E9) *v16*) :yes))
(test (quick-check-value-case (nfc-quick-check-of-list nil *v18*) :yes))

; The answer is `no' for a code point whose value is `no',
; such as U+212B ANGSTROM SIGN,
; and for marks that are not in canonical order;
; and then the text is not in the form.

(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x212B) *v16*) :no))
(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x0071 #x0307 #x0323) *v16*) :no))
(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x0071 #x0323 #x0307) *v16*) :maybe))

; The answer `maybe' does not say whether the text is in the form.
; U+0301 COMBINING ACUTE ACCENT has the value `maybe'.
; After the letter q it stays, so the list is in the form;
; after the letter a it composes, so the list is not.

(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x0071 #x0301) *v16*) :maybe))
(test (nfc-memberp '(#x0071 #x0301) *v16*))
(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x0061 #x0301) *v16*) :maybe))
(test (not (nfc-memberp '(#x0061 #x0301) *v16*)))

; For Normalization Form D the answer is `yes' or `no':
; `yes' for a letter and its accent, `no' for the accented letter.

(test (quick-check-value-case
       (nfd-quick-check-of-list '(#x0065 #x0301) *v16*) :yes))
(test (quick-check-value-case
       (nfd-quick-check-of-list '(#x00E9) *v16*) :no))
(test (quick-check-value-case
       (nfd-quick-check-of-list '(#x0065 #x0323 #x0301) *v18*) :yes))
(test (quick-check-value-case
       (nfd-quick-check-of-list '(#x0065 #x0301 #x0323) *v18*) :no))

; The two compatibility forms.
; U+00A0 NO-BREAK SPACE is in NFC and NFD, and not in NFKC or NFKD.

(test (quick-check-value-case
       (nfc-quick-check-of-list '(#x00A0) *v16*) :yes))
(test (quick-check-value-case
       (nfd-quick-check-of-list '(#x00A0) *v16*) :yes))
(test (quick-check-value-case
       (nfkc-quick-check-of-list '(#x00A0) *v16*) :no))
(test (quick-check-value-case
       (nfkd-quick-check-of-list '(#x00A0) *v16*) :no))
(test (quick-check-value-case
       (nfkc-quick-check-of-list '(#x0071 #x0301) *v17*) :maybe))
(test (quick-check-value-case
       (nfkd-quick-check-of-list '(#x0071 #x0301) *v17*) :yes))

; The functions that do the work start from the canonical combining class
; of the previous code point and from the answer so far.
; U+0323 COMBINING DOT BELOW has the class 220:
; after a code point of class 230 it is out of canonical order.

(test (quick-check-value-case
       (nfd-quick-check-of-list-from 230 (quick-check-value-yes)
                                     '(#x0323) *v16*)
       :no))
(test (quick-check-value-case
       (nfd-quick-check-of-list-from 0 (quick-check-value-yes)
                                     '(#x0323) *v16*)
       :yes))
(test (quick-check-value-case
       (nfc-quick-check-of-list-from 0 (quick-check-value-maybe)
                                     '(#x0071) *v16*)
       :maybe))

; A code point whose value is `yes' is not always a starter.
; U+0316 COMBINING GRAVE ACCENT BELOW has the value `yes'
; for NFC and for NFKC, in every supported version,
; and its canonical combining class is 220.

(test (quick-check-value-case (nfc-quick-check #x0316 *v16*) :yes))
(test (quick-check-value-case (nfc-quick-check #x0316 *v17*) :yes))
(test (quick-check-value-case (nfc-quick-check #x0316 *v18*) :yes))
(test (quick-check-value-case (nfkc-quick-check #x0316 *v16*) :yes))
(test (quick-check-value-case (nfkc-quick-check #x0316 *v17*) :yes))
(test (quick-check-value-case (nfkc-quick-check #x0316 *v18*) :yes))
(test (equal (canonical-combining-class #x0316 *v16*) 220))
(test (equal (canonical-combining-class #x0316 *v17*) 220))
(test (equal (canonical-combining-class #x0316 *v18*) 220))
(test (not (starter-p #x0316 *v16*)))
(test (not (starter-p #x0316 *v17*)))
(test (not (starter-p #x0316 *v18*)))
(test (not (composes-with-previous-p #x0316 *v16*)))
(test (composes-with-previous-p #x0301 *v16*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Parts of a list that is in a normalization form.

; The parts of a list in Normalization Form C are in that form.

(test (nfc-memberp '(#x0071 #x0323 #x0307 #x00E9 #x0301) *v16*))
(test (nfc-memberp '(#x0071 #x0323) *v16*))
(test (nfc-memberp '(#x0307 #x00E9 #x0301) *v16*))
(test (nfc-memberp (take 3 '(#x0071 #x0323 #x0307 #x00E9 #x0301)) *v16*))
(test (nfc-memberp (nthcdr 4 '(#x0071 #x0323 #x0307 #x00E9 #x0301)) *v16*))

; Two lists in the form, one after the other, may not be in the form
; [UAX #15, Section 1.4, Table 2]:
; the letter a is in each of the four forms,
; and so is U+0302 COMBINING CIRCUMFLEX ACCENT;
; the two together are in NFD and NFKD, and not in NFC or NFKC,
; where they compose to U+00E2 LATIN SMALL LETTER A WITH CIRCUMFLEX.

(test (nfc-memberp '(#x0061) *v16*))
(test (nfc-memberp '(#x0302) *v16*))
(test (not (nfc-memberp '(#x0061 #x0302) *v16*)))
(test (equal (nfc '(#x0061 #x0302) *v16*) '(#x00E2)))
(test (nfkc-memberp '(#x0061) *v18*))
(test (nfkc-memberp '(#x0302) *v18*))
(test (not (nfkc-memberp '(#x0061 #x0302) *v18*)))
(test (nfd-memberp '(#x0061 #x0302) *v16*))
(test (nfkd-memberp '(#x0061 #x0302) *v16*))

; For NFD and NFKD, two lists in the form may be out of canonical order
; when put together.

(test (nfd-memberp '(#x0061 #x0307) *v16*))
(test (nfd-memberp '(#x0323) *v16*))
(test (not (nfd-memberp '(#x0061 #x0307 #x0323) *v16*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Operations on lists of ranges.

; The results are in normal form:
; ranges that overlap or touch are merged, and empty ranges are dropped.

(test (equal (ranges-union (list (range #x41 #x5A))
                           (list (range #x61 #x7A)))
             (list (range #x41 #x5A) (range #x61 #x7A))))
(test (equal (ranges-union (list (range 0 5) (range 20 30))
                           (list (range 6 9) (range 25 40)))
             (list (range 0 9) (range 20 40))))
(test (equal (ranges-normalize
              (list (range 10 20) (range 0 9) (range 15 30) (range 5 3)))
             (list (range 0 30))))
(test (ranges-normalized-p (list (range 0 9) (range 20 40))))
(test (not (ranges-normalized-p (list (range 0 9) (range 10 40)))))
(test (equal (ranges-complement nil)
             (list (range 0 #x10FFFF))))
(test (equal (ranges-complement (list (range 0 #x10FFFF)))
             nil))
(test (equal (ranges-complement (list (range #xD800 #xDFFF)))
             (list (range 0 #xD7FF) (range #xE000 #x10FFFF))))
(test (equal (range-list-code-points (list (range 3 5) (range 9 9)))
             (list 3 4 5 9)))

; The ASCII code points that have XID_Start are the letters;
; those that have XID_Continue and not XID_Start
; are the digits and the underscore.

(test (equal (ranges-intersection (list (range 0 #x7F))
                                  (xid-start-ranges *v16*))
             (list (range #x41 #x5A) (range #x61 #x7A))))
(test (equal (ranges-difference
              (ranges-intersection (xid-continue-ranges *v16*)
                                   (list (range 0 #x7F)))
              (xid-start-ranges *v16*))
             (list (range #x30 #x39) (range #x5F #x5F))))

; No code point has both Pattern_White_Space and Pattern_Syntax;
; the code points of Pattern_White_Space that are not ASCII are five.

(test (equal (ranges-intersection (pattern-white-space-ranges *v16*)
                                  (pattern-syntax-ranges *v16*))
             nil))
(test (equal (ranges-difference (pattern-white-space-ranges *v16*)
                                (list (range 0 #x7F)))
             (list (range #x85 #x85)
                   (range #x200E #x200F)
                   (range #x2028 #x2029))))

; The number of the assigned code points of each version,
; which counts the surrogates and the private-use code points.

(test (equal (range-list-size
              (ranges-complement
               (general-category-ranges (general-category-unassigned) *v16*)))
             294579))
(test (equal (range-list-size
              (ranges-complement
               (general-category-ranges (general-category-unassigned) *v17*)))
             299382))
(test (equal (range-list-size
              (ranges-complement
               (general-category-ranges (general-category-unassigned) *v18*)))
             312389))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; From a version to a later one.

(test (version<= *v16* *v16*))
(test (version<= *v16* *v17*))
(test (version<= *v16* *v18*))
(test (not (version<= *v18* *v17*)))

; Unicode 17.0.0 assigns 4,803 code points more than Unicode 16.0.0,
; and Unicode 18.0.0 assigns 13,007 more than Unicode 17.0.0.
; No code point stops being assigned.

(test (equal (range-list-size
              (ranges-difference
               (general-category-ranges (general-category-unassigned) *v16*)
               (general-category-ranges (general-category-unassigned) *v17*)))
             4803))
(test (equal (range-list-size
              (ranges-difference
               (general-category-ranges (general-category-unassigned) *v17*)
               (general-category-ranges (general-category-unassigned) *v18*)))
             13007))
(test (equal (ranges-difference
              (general-category-ranges (general-category-unassigned) *v17*)
              (general-category-ranges (general-category-unassigned) *v16*))
             nil))

; The code points that got XID_Start in Unicode 17.0.0 are 4,647,
; one of them U+088F ARABIC LETTER NOON WITH RING ABOVE;
; no code point lost the property.

(test (equal (range-list-size
              (ranges-difference (xid-start-ranges *v17*)
                                 (xid-start-ranges *v16*)))
             4647))
(test (code-point-in-ranges-p
       #x088F
       (ranges-difference (xid-start-ranges *v17*)
                          (xid-start-ranges *v16*))))
(test (equal (ranges-difference (xid-start-ranges *v16*)
                                (xid-start-ranges *v17*))
             nil))

; The General_Category: the thirty values.

(test (equal (len (general-category-values)) 30))
(test (equal (general-category-abbreviation (car (general-category-values)))
             "Lu"))

; The one change to an existing character, in the supported versions,
; is U+0295 LATIN LETTER PHARYNGEAL VOICED FRICATIVE, in Unicode 17.0.0.
; The other code points whose value is not the same in two versions
; are those that the later version adds.

(test (equal (general-category-changes-of-assigned *v16* *v17*)
             (list (range #x0295 #x0295))))
(test (equal (general-category-changes-of-assigned *v17* *v18*)
             nil))
(test (equal (general-category-changes-of-assigned *v16* *v18*)
             (list (range #x0295 #x0295))))
(test (equal (range-list-size (general-category-changes *v16* *v17*))
             4804))
(test (equal (range-list-size (general-category-changes *v17* *v18*))
             13007))
(test (equal (general-category-changes *v17* *v17*)
             nil))
(test (code-point-in-ranges-p #x088F (general-category-changes *v16* *v17*)))
(test (not (code-point-in-ranges-p (char-code #\a)
                                   (general-category-changes *v16* *v18*))))

; The code points of three values never change.

(test (equal (general-category-ranges (general-category-control) *v18*)
             (list (range #x00 #x1F) (range #x7F #x9F))))
(test (equal (general-category-ranges (general-category-surrogate) *v18*)
             (list (range #xD800 #xDFFF))))
(test (equal (general-category-ranges (general-category-private-use) *v18*)
             (list (range #xE000 #xF8FF)
                   (range #xF0000 #xFFFFD)
                   (range #x100000 #x10FFFD))))

; Normalization is the same in a later version
; for text whose characters are assigned in the earlier one.

(test (assigned-listp '(#x0065 #x0301 #x0028 #xD55C) *v16*))
(test (equal (nfc '(#x0065 #x0301 #x0028 #xD55C) *v18*)
             (nfc '(#x0065 #x0301 #x0028 #xD55C) *v16*)))
(test (equal (nfkd '(#x0065 #x0301 #x0028 #xD55C) *v18*)
             (nfkd '(#x0065 #x0301 #x0028 #xD55C) *v16*)))

; It need not be the same for other text.
; U+1ACF COMBINING DOUBLE CARON was added in Unicode 17.0.0,
; with combining class 230.
; In Unicode 16.0.0 it is not assigned, so its class is 0,
; and U+0323 COMBINING DOT BELOW after it does not move before it;
; in Unicode 17.0.0 the dot below moves and composes with the letter,
; which gives U+1EA1 LATIN SMALL LETTER A WITH DOT BELOW.

(test (not (assigned-p #x1ACF *v16*)))
(test (assigned-p #x1ACF *v17*))
(test (equal (canonical-combining-class #x1ACF *v16*) 0))
(test (equal (canonical-combining-class #x1ACF *v17*) 230))
(test (equal (nfc '(#x0061 #x1ACF #x0323) *v16*)
             '(#x0061 #x1ACF #x0323)))
(test (equal (nfc '(#x0061 #x1ACF #x0323) *v17*)
             '(#x1EA1 #x1ACF)))

; An identifier of a version is an identifier of the later versions.

(test (xid-identifier-p '(#x0078 #x00E9 #x0031) *v16*))
(test (xid-identifier-p '(#x0078 #x00E9 #x0031) *v18*))
(test (not (xid-identifier-p '(#x088F) *v16*)))
(test (xid-identifier-p '(#x088F) *v17*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tables of runs.

(test (equal (script-run-table (#x0041 #x005A "Latn"))
             (list (script-run #x0041 #x005A (script-latin)))))
(test (equal (script-extensions-run-table (#x3001 #x3003 "Bopo" "Hang"))
             (list (script-extensions-run
                    #x3001 #x3003
                    (list (script-bopomofo) (script-hangul))))))
(test (equal (bidi-class-run-table (#x0041 #x005A "L") (#x005B #x0060 "ON"))
             (list (bidi-class-run #x0041 #x005A (bidi-class-left-to-right))
                   (bidi-class-run #x005B #x0060
                                   (bidi-class-other-neutral)))))
(test (equal (block-run-table (#x0000 #x007F "Basic Latin"))
             (list (block-run #x0000 #x007F "Basic Latin"))))
(test (equal (identifier-type-run-table
              (#x018D #x018D "Technical" "Obsolete"))
             (list (identifier-type-run
                    #x018D #x018D
                    (list (identifier-type-technical)
                          (identifier-type-obsolete))))))
(test (script-run-list-covers-p 0 2 (script-run-table (0 1 "Latn")
                                                      (2 2 "Grek"))))
(test (not (script-run-list-covers-p 0 3 (script-run-table (0 1 "Latn")
                                                           (3 3 "Grek")))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Script and Script_Extensions.

(test (equal (script-code (script-latin)) "Latn"))
(test (equal (script-name (script-old-hungarian)) "Old_Hungarian"))
(test (equal (len (script-values)) 179))

(test (equal (code-point-script (char-code #\a) *v16*) (script-latin)))
(test (equal (code-point-script #x03B1 *v16*) (script-greek)))
(test (equal (code-point-script #x4E00 *v16*) (script-han)))
(test (equal (code-point-script (char-code #\Space) *v16*) (script-common)))
(test (equal (code-point-script #x0301 *v16*) (script-inherited)))
(test (equal (code-point-script #x0378 *v16*) (script-unknown))) ; unassigned
(test (equal (code-point-script #xE000 *v16*) (script-unknown))) ; private use

; The Sidetic script was added in Unicode 17.0.0.

(test (equal (code-point-script #x10940 *v16*) (script-unknown)))
(test (equal (code-point-script #x10940 *v17*) (script-sidetic)))

; The script extensions of a letter are its script.
; U+3001 IDEOGRAPHIC COMMA has the script Common
; and is used with seven scripts;
; U+0301 COMBINING ACUTE ACCENT has the script Inherited
; and is used with eight.

(test (equal (code-point-script-extensions (char-code #\a) *v16*)
             (list (script-latin))))
(test (equal (code-point-script-extensions #x3001 *v16*)
             (list (script-bopomofo) (script-hangul) (script-han)
                   (script-hiragana) (script-katakana) (script-mongolian)
                   (script-yi))))
(test (equal (len (code-point-script-extensions #x0301 *v16*)) 8))
(test (member-equal (script-latin)
                    (code-point-script-extensions #x0301 *v16*)))
(test (not (member-equal (script-inherited)
                         (code-point-script-extensions #x0301 *v16*))))

; Counts: the code points whose script is Latin,
; and those whose script extensions have Latin.

(test (equal (range-list-size (script-ranges (script-latin) *v16*)) 1487))
(test (equal (range-list-size (script-ranges (script-latin) *v18*)) 1653))
(test (equal (range-list-size (script-extensions-ranges (script-latin) *v16*))
             1555))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bidi_Class.

(defmacro test-bidi-class (cp ver abbreviation)
  `(test (equal (bidi-class-abbreviation (code-point-bidi-class ,cp ,ver))
                ,abbreviation)))

(test-bidi-class (char-code #\a) *v16* "L")
(test-bidi-class #x05D0 *v16* "R") ; HEBREW LETTER ALEF
(test-bidi-class #x0627 *v16* "AL") ; ARABIC LETTER ALEF
(test-bidi-class (char-code #\0) *v16* "EN")
(test-bidi-class #x0660 *v16* "AN") ; ARABIC-INDIC DIGIT ZERO
(test-bidi-class (char-code #\+) *v16* "ES")
(test-bidi-class (char-code #\$) *v16* "ET")
(test-bidi-class (char-code #\,) *v16* "CS")
(test-bidi-class #x0301 *v16* "NSM")
(test-bidi-class (char-code #\Space) *v16* "WS")
(test-bidi-class 9 *v16* "S") ; tab
(test-bidi-class 10 *v16* "B") ; line feed
(test-bidi-class #x202E *v16* "RLO")

; Code points that are not assigned have default classes:
; U+05FF, in the Hebrew block, is R; U+0378 is L.

(test (not (assigned-p #x05FF *v16*)))
(test-bidi-class #x05FF *v16* "R")
(test-bidi-class #x0378 *v16* "L")

(test (bidi-class-right-to-left-p (code-point-bidi-class #x0627 *v16*)))
(test (not (bidi-class-right-to-left-p
            (code-point-bidi-class (char-code #\a) *v16*))))
(test (bidi-class-explicit-formatting-p (code-point-bidi-class #x202E *v16*)))

; The property is not stable:
; U+1B3A BALINESE VOWEL SIGN RA REPA changed in Unicode 18.0.0.

(test-bidi-class #x1B3A *v17* "NSM")
(test-bidi-class #x1B3A *v18* "L")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Block.

(test (equal (code-point-block (char-code #\a) *v16*) "Basic Latin"))
(test (equal (code-point-block #x2118 *v16*) "Letterlike Symbols"))
(test (equal (block-ranges "Letterlike Symbols" *v16*)
             (list (range #x2100 #x214F))))
(test (equal (block-ranges "Letterlike Symbols" *v18*)
             (list (range #x2100 #x214F))))
(test (equal (code-point-block #x2FE0 *v16*) "No_Block"))
(test (equal (block-ranges "No Such Block" *v16*) nil))
(test (equal (len (block-names *v16*)) 338))
(test (equal (len (block-names *v17*)) 346))
(test (equal (len (block-names *v18*)) 353))

; The Sidetic block was added in Unicode 17.0.0.

(test (equal (block-ranges "Sidetic" *v16*) nil))
(test (equal (block-ranges "Sidetic" *v17*) (list (range #x10940 #x1095F))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ID_Start and ID_Continue.

(test (id-start-p (char-code #\a) *v16*))
(test (not (id-start-p (char-code #\_) *v16*)))
(test (id-continue-p (char-code #\_) *v16*))

; U+037A GREEK YPOGEGRAMMENI has ID_Start and not XID_Start;
; U+0E33 THAI CHARACTER SARA AM has ID_Start,
; and of the XID properties only XID_Continue.

(test (id-start-p #x037A *v16*))
(test (not (xid-start-p #x037A *v16*)))
(test (id-start-p #x0E33 *v16*))
(test (not (xid-start-p #x0E33 *v16*)))
(test (xid-continue-p #x0E33 *v16*))
(test (equal (range-list-size (id-start-not-xid-start-ranges)) 23))
(test (equal (range-list-size (id-continue-not-xid-continue-ranges)) 19))

; U+2118 SCRIPT CAPITAL P is a symbol with Other_ID_Start;
; U+00B7 MIDDLE DOT is punctuation with Other_ID_Continue.

(test (other-id-start-p #x2118 *v16*))
(test (id-start-p #x2118 *v16*))
(test (other-id-continue-p #x00B7 *v16*))
(test (id-continue-p #x00B7 *v16*))
(test (not (id-start-p #x00B7 *v16*)))

(test (equal (range-list-size (id-start-ranges *v16*)) 141269))
(test (equal (range-list-size (id-continue-ranges *v18*)) 162100))
(test (not (id-start-p #x088F *v16*)))
(test (id-start-p #x088F *v17*))

; The mathematical notation profile.

(test (id-compat-math-start-p #x2202 *v16*)) ; PARTIAL DIFFERENTIAL
(test (id-compat-math-continue-p #x2202 *v16*))
(test (id-compat-math-continue-p #x00B2 *v16*)) ; SUPERSCRIPT TWO
(test (not (id-compat-math-start-p #x00B2 *v16*)))
(test (not (id-compat-math-continue-p (char-code #\a) *v16*)))
(test (equal (range-list-size (id-compat-math-start-ranges *v18*)) 13))
(test (equal (range-list-size (id-compat-math-continue-ranges *v18*)) 43))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Emoji properties.

; U+1F600 GRINNING FACE.

(test (emoji-p #x1F600 *v16*))
(test (emoji-presentation-p #x1F600 *v16*))
(test (extended-pictographic-p #x1F600 *v16*))

; The number sign is an emoji, because of the keycap sequences,
; but it is not shown as one by default, and it is not a pictograph.

(test (emoji-p (char-code #\#) *v16*))
(test (emoji-component-p (char-code #\#) *v16*))
(test (not (emoji-presentation-p (char-code #\#) *v16*)))
(test (not (extended-pictographic-p (char-code #\#) *v16*)))

; U+00A9 COPYRIGHT SIGN is an emoji that is shown as text by default.

(test (emoji-p #x00A9 *v16*))
(test (not (emoji-presentation-p #x00A9 *v16*)))

(test (emoji-modifier-p #x1F3FB *v16*))
(test (emoji-modifier-base-p #x1F44D *v16*)) ; THUMBS UP SIGN
(test (regional-indicator-p #x1F1E6 *v16*))
(test (emoji-component-p #x200D *v16*)) ; ZERO WIDTH JOINER
(test (not (emoji-p #x200D *v16*)))
(test (not (emoji-p (char-code #\a) *v16*)))

; Emoji are added in each version;
; Extended_Pictographic lost code points in 17.0.0 and in 18.0.0.

(test (equal (range-list-size (emoji-ranges *v16*)) 1431))
(test (equal (range-list-size (emoji-ranges *v17*)) 1438))
(test (equal (range-list-size (emoji-ranges *v18*)) 1447))
(test (equal (range-list-size (extended-pictographic-ranges *v16*)) 3537))
(test (equal (range-list-size (extended-pictographic-ranges *v17*)) 2848))
(test (equal (range-list-size (extended-pictographic-ranges *v18*)) 2830))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Decimal digits.

(test (equal (decimal-digit-value (char-code #\7) *v16*) 7))
(test (equal (decimal-digit-value #x0667 *v16*) 7)) ; ARABIC-INDIC DIGIT SEVEN
(test (equal (decimal-digit-value #xFF19 *v16*) 9)) ; FULLWIDTH DIGIT NINE
(test (not (decimal-digit-value (char-code #\a) *v16*)))
(test (not (decimal-digit-value #x00B2 *v16*))) ; SUPERSCRIPT TWO
(test (not (decimal-digit-p #x2460 *v16*))) ; CIRCLED DIGIT ONE

; The zero of the system of a digit.
; Two digits are of the same system when they have the same zero.

(test (equal (decimal-digit-zero (char-code #\7) *v16*) (char-code #\0)))
(test (equal (decimal-digit-zero #x0667 *v16*) #x0660))
(test (not (equal (decimal-digit-zero (char-code #\7) *v16*)
                  (decimal-digit-zero #x0667 *v16*))))

(test (equal (tmap::size (decimal-digit-values *v16*)) 760))
(test (equal (tmap::size (decimal-digit-values *v18*)) 770))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifier_Status and Identifier_Type.

(test (identifier-allowed-p (char-code #\a) *v16*))
(test (equal (code-point-identifier-types (char-code #\a) *v16*)
             (list (identifier-type-recommended))))

; The apostrophe is allowed although it does not have XID_Continue.

(test (identifier-allowed-p (char-code #\') *v16*))
(test (equal (code-point-identifier-types (char-code #\') *v16*)
             (list (identifier-type-inclusion))))
(test (not (xid-continue-p (char-code #\') *v16*)))

(test (not (identifier-allowed-p (char-code #\$) *v16*)))
(test (equal (code-point-identifier-types (char-code #\$) *v16*)
             (list (identifier-type-not-xid))))

; U+00AA FEMININE ORDINAL INDICATOR is changed by NFKC.

(test (equal (code-point-identifier-types #x00AA *v16*)
             (list (identifier-type-not-nfkc))))
(test (nfkc-changes-p #x00AA *v16*))

; A code point can have more than one type.

(test (equal (code-point-identifier-types #x018D *v16*)
             (list (identifier-type-technical) (identifier-type-obsolete))))

; An unassigned code point.

(test (equal (code-point-identifier-types #x0378 *v16*)
             (list (identifier-type-not-character))))

; U+0149 is changed by NFKC but its type is Deprecated.

(test (equal (code-point-identifier-types #x0149 *v16*)
             (list (identifier-type-deprecated))))
(test (nfkc-changes-p #x0149 *v16*))

; The properties are not stable.
; Unicode 17.0.0 restricted many characters that Unicode 16.0.0 allowed,
; among them U+0114 LATIN CAPITAL LETTER E WITH BREVE
; and the ideograph U+4E12.

(test (identifier-allowed-p #x0114 *v16*))
(test (not (identifier-allowed-p #x0114 *v17*)))
(test (equal (code-point-identifier-types #x0114 *v17*)
             (list (identifier-type-uncommon-use))))
(test (identifier-allowed-p #x4E12 *v16*))
(test (not (identifier-allowed-p #x4E12 *v17*)))
(test (identifier-allowed-p #x4E00 *v17*))
(test (equal (range-list-size (identifier-allowed-ranges *v16*)) 112778))
(test (equal (range-list-size (identifier-allowed-ranges *v17*)) 33791))
(test (equal (range-list-size (identifier-allowed-ranges *v18*)) 33792))

; The allowed code points of Unicode 17.0.0
; are the 33,773 that are Recommended and the 18 that are Inclusion.

(test (equal (range-list-size
              (identifier-type-ranges (identifier-type-recommended) *v17*))
             33773))
(test (equal (range-list-size
              (identifier-type-ranges (identifier-type-inclusion) *v17*))
             18))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Prototypes of confusable characters.

; U+0441 CYRILLIC SMALL LETTER ES looks like the letter c;
; U+0153 LATIN SMALL LIGATURE OE looks like o followed by e.

(test (equal (prototype #x0441 *v17*) '(#x63)))
(test (equal (prototype #x0153 *v17*) '(#x6F #x65)))
(test (equal (prototype #x63 *v17*) '(#x63)))
(test (own-prototype-p #x63 *v17*))
(test (not (own-prototype-p #x0441 *v17*)))
(test (equal (replace-by-prototypes '(#x0441 #x0153) *v17*)
             '(#x63 #x6F #x65)))

; The digit one, the capital letter I and the vertical line
; look like the small letter l.

(test (equal (prototype #x31 *v17*) '(#x6C)))
(test (equal (prototype #x49 *v17*) '(#x6C)))
(test (equal (prototype #x7C *v17*) '(#x6C)))

; The data changes between versions:
; the prototype of U+01C6 LATIN SMALL LETTER DZ WITH CARON.

(test (equal (prototype #x1C6 *v16*) '(#x64 #x17E)))
(test (equal (prototype #x1C6 *v17*) '(#x64 #x17E)))
(test (equal (prototype #x1C6 *v18*) '(#x64 #x7A #x306)))

; The longest prototype is the one of
; U+FDFA ARABIC LIGATURE SALLALLAHOU ALAYHE WASALLAM.

(test (equal (len (prototype #xFDFA *v17*)) 18))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Skeletons and confusable strings.

; The examples of UTS #39, Section 4.

(defconst *paypal* '(#x70 #x61 #x79 #x70 #x61 #x6C))
(defconst *paypal-with-cyrillic-a* '(#x70 #x430 #x79 #x70 #x430 #x6C))
(defconst *scope* '(#x73 #x63 #x6F #x70 #x65))
(defconst *scope-in-cyrillic* '(#x455 #x441 #x43E #x440 #x435))
(defconst *ljeto-with-digraph* '(#x1C9 #x65 #x74 #x6F))
(defconst *ljeto* '(#x6C #x6A #x65 #x74 #x6F))

(test (equal (skeleton *paypal* *v17*) *paypal*))
(test (equal (skeleton *paypal-with-cyrillic-a* *v17*) *paypal*))
(test (confusable-p *paypal* *paypal-with-cyrillic-a* *v17*))
(test (mixed-script-confusable-p *paypal* *paypal-with-cyrillic-a* *v17*))
(test (not (single-script-confusable-p *paypal* *paypal-with-cyrillic-a*
                                       *v17*)))
(test (not (whole-script-confusable-p *paypal* *paypal-with-cyrillic-a*
                                      *v17*)))

(test (confusable-p *scope* *scope-in-cyrillic* *v17*))
(test (whole-script-confusable-p *scope* *scope-in-cyrillic* *v17*))
(test (mixed-script-confusable-p *scope* *scope-in-cyrillic* *v17*))

(test (confusable-p *ljeto-with-digraph* *ljeto* *v17*))
(test (single-script-confusable-p *ljeto-with-digraph* *ljeto* *v17*))
(test (not (mixed-script-confusable-p *ljeto-with-digraph* *ljeto* *v17*)))

(test (not (confusable-p *paypal* *scope* *v17*)))

; The second step removes the default ignorable code points,
; such as U+200D ZERO WIDTH JOINER and U+00AD SOFT HYPHEN.

(test (equal (remove-default-ignorable '(#x61 #x200D #x62 #xAD) *v17*)
             '(#x61 #x62)))
(test (equal (internal-skeleton '(#x61 #x200D #x62 #xAD) *v17*)
             '(#x61 #x62)))
(test (equal (internal-skeleton '(#x200D) *v17*) nil))

; The first step is canonical decomposition:
; a list and its NFC form have the same skeleton.
; U+00E9 is e with acute; U+0301 is the combining acute accent.

(test (equal (internal-skeleton '(#xE9) *v17*)
             (internal-skeleton '(#x65 #x301) *v17*)))
(test (confusable-p '(#xE9) '(#x65 #x301) *v17*))

; The skeleton is defined here for the lists
; that are displayed in the order in which they are stored.
; U+05D0 HEBREW LETTER ALEF and U+0627 ARABIC LETTER ALEF are not such,
; and neither is U+202E RIGHT-TO-LEFT OVERRIDE.

(test (right-to-left-free-p *paypal-with-cyrillic-a* *v17*))
(test (right-to-left-code-point-p #x05D0 *v17*))
(test (right-to-left-code-point-p #x0627 *v17*))
(test (right-to-left-code-point-p #x202E *v17*))
(test (not (right-to-left-code-point-p #x202D *v17*))) ; LEFT-TO-RIGHT OVERRIDE
(test (not (right-to-left-free-p '(#x61 #x05D0) *v17*)))
(test (not (right-to-left-free-p '(#x61 #x202E #x62) *v17*)))

; Neither are the Arabic-Indic digits, whose class is AN (Arabic_Number):
; U+0661, a space and U+0662 are displayed with U+0662 first.
; The European digits, whose class is EN, are.

(test (right-to-left-code-point-p #x0661 *v17*))
(test (not (right-to-left-free-p '(#x0661 #x20 #x0662) *v17*)))
(test (not (right-to-left-code-point-p #x31 *v17*)))
(test (right-to-left-free-p '(#x31 #x20 #x32) *v17*))

; Taking the internal skeleton a second time changes nothing
; in Unicode 18.0.0.  In Unicode 16.0.0 and 17.0.0 it does, for
; thirteen code points, such as U+01C6 LATIN SMALL LETTER DZ WITH CARON,
; whose internal skeleton ends with U+030C COMBINING CARON,
; which has the prototype U+0306 COMBINING BREVE.

(test (equal (internal-skeleton '(#x1C6) *v17*) '(#x64 #x7A #x30C)))
(test (equal (internal-skeleton '(#x64 #x7A #x30C) *v17*)
             '(#x64 #x7A #x306)))
(test (equal (internal-skeleton '(#x1C6) *v18*) '(#x64 #x7A #x306)))
(test (equal (internal-skeleton '(#x64 #x7A #x306) *v18*)
             '(#x64 #x7A #x306)))
(test (equal (len (internal-skeleton-unstable-code-points *v16*)) 13))
(test (equal (internal-skeleton-unstable-code-points *v16*)
             (internal-skeleton-unstable-code-points *v17*)))
(test (equal (internal-skeleton-unstable-code-points *v18*) nil))
(test (not (internal-skeleton-stable-listp '(#x61 #x1C6) *v17*)))
(test (internal-skeleton-stable-listp '(#x61 #x1C6) *v18*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Mixed-script detection.

; The resolved script set of a list, as :all or as a list of codes.

(define resolved-script-codes ((cps code-point-listp) (ver versionp))
  (b* ((set (resolved-script-set cps ver)))
    (script-set-case set
                     :all :all
                     :of (writing-system-list-codes set.members))))

; The examples of UTS #39, Table 1a, in the order of the table.
; The second and third are "Circle" written in Cyrillic letters,
; and with Cyrillic letters in place of three of the Latin ones;
; the fourth has the digit one in place of the letter l;
; the fifth and the sixth have mathematical sans-serif letters,
; whose Script_Extensions is Common;
; the last two are Japanese.

(test (equal (resolved-script-codes '(#x43 #x69 #x72 #x63 #x6C #x65) *v17*)
             '("Latn")))
(test (equal (resolved-script-codes '(#x421 #x456 #x433 #x441 #x4C0 #x435)
                                    *v17*)
             '("Cyrl")))
(test (equal (resolved-script-codes '(#x421 #x69 #x72 #x441 #x6C #x435)
                                    *v17*)
             nil))
(test (equal (resolved-script-codes '(#x43 #x69 #x72 #x63 #x31 #x65) *v17*)
             '("Latn")))
(test (equal (resolved-script-codes
              '(#x43 #x1D5C2 #x1D5CB #x1D5BC #x1D5C5 #x1D5BE) *v17*)
             '("Latn")))
(test (equal (resolved-script-codes
              '(#x1D5A2 #x1D5C2 #x1D5CB #x1D5BC #x1D5C5 #x1D5BE) *v17*)
             :all))
(test (equal (resolved-script-codes '(#x3006 #x5207) *v17*)
             '("Hani" "Hanb" "Jpan" "Kore")))
(test (equal (resolved-script-codes '(#x306D #x30AC) *v17*)
             '("Jpan")))

(test (single-script-p '(#x43 #x69 #x72 #x63 #x6C #x65) *v17*))
(test (mixed-script-p '(#x421 #x69 #x72 #x441 #x6C #x435) *v17*))
(test (not (single-script-p '(#x421 #x69 #x72 #x441 #x6C #x435) *v17*)))
(test (single-script-p '(#x3006 #x5207) *v17*))
(test (single-script-p nil *v17*))

; From Unicode 18.0.0 on, there is one more writing system, Hntl
; (traditional Han with Latin), which Latin and Han characters have.
; So a list of a Latin letter and a Han character,
; mixed-script before, is single-script.

(test (equal (resolved-script-codes '(#x43 #x69 #x72 #x63 #x6C #x65) *v18*)
             '("Latn" "Hntl")))
(test (equal (resolved-script-codes '(#x3006 #x5207) *v18*)
             '("Hani" "Hanb" "Hntl" "Jpan" "Kore")))
(test (mixed-script-p '(#x61 #x5207) *v17*))
(test (equal (resolved-script-codes '(#x61 #x5207) *v18*) '("Hntl")))
(test (single-script-p '(#x61 #x5207) *v18*))

; The augmented script set of a code point.
; U+30FC KATAKANA-HIRAGANA PROLONGED SOUND MARK
; has both Japanese syllabaries in its Script_Extensions.

(test (equal (script-set-kind (code-point-augmented-script-set #x31 *v17*))
             :all))
(test (equal (writing-system-list-codes
              (script-set-of->members
               (code-point-augmented-script-set #x30FC *v17*)))
             '("Hira" "Kana" "Jpan")))
(test (script-set-in (writing-system-japanese)
                     (code-point-augmented-script-set #x30FC *v17*)))
(test (script-set-in (writing-system-script (script-greek))
                     (code-point-augmented-script-set #x31 *v17*)))
(test (not (script-set-in (writing-system-script (script-greek))
                          (code-point-augmented-script-set #x61 *v17*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Mixed-number detection.

; ASCII digits only; ASCII and Arabic-Indic digits;
; U+0660 ARABIC-INDIC DIGIT ZERO and
; U+06F0 EXTENDED ARABIC-INDIC DIGIT ZERO, of two systems;
; U+09EA BENGALI DIGIT FOUR and the digit eight.

(test (not (mixed-number-systems-p '(#x61 #x31 #x32 #x39) *v17*)))
(test (equal (decimal-digit-zeros '(#x61 #x31 #x32 #x39) *v17*) '(#x30)))
(test (mixed-number-systems-p '(#x31 #x662) *v17*))
(test (mixed-number-systems-p '(#x660 #x6F0) *v17*))
(test (mixed-number-systems-p '(#x9EA #x38) *v17*))
(test (not (mixed-number-systems-p '(#x661 #x662 #x669) *v17*)))
(test (not (mixed-number-systems-p '(#x61 #x62) *v17*)))
(test (equal (decimal-digit-zeros '(#x61 #x62) *v17*) nil))

; U+2163 ROMAN NUMERAL FOUR is not a decimal digit and is ignored.

(test (not (mixed-number-systems-p '(#x31 #x2163) *v17*)))

; The unlikely sequences of combining marks.
; U+0301 COMBINING ACUTE ACCENT and U+20DD COMBINING ENCLOSING CIRCLE
; are nonspacing marks; U+093E DEVANAGARI VOWEL SIGN AA is a spacing mark.

(test (nonspacing-mark-p #x301 *v17*))
(test (nonspacing-mark-p #x20DD *v17*))
(test (not (nonspacing-mark-p #x93E *v17*)))
(test (not (nonspacing-mark-p #x61 *v17*)))
(test (equal (leading-nonspacing-marks '(#x301 #x20DD #x93E #x300) *v17*)
             '(#x301 #x20DD)))

; The same mark twice in a row, after a letter;
; two enclosing marks; two spacing marks, which are not counted;
; the same mark on two letters.

(test (doubled-nonspacing-mark-p '(#x65 #x301 #x301) *v16*))
(test (doubled-nonspacing-mark-p '(#x65 #x301 #x301) *v17*))
(test (doubled-nonspacing-mark-p '(#x65 #x301 #x301) *v18*))
(test (doubled-nonspacing-mark-p '(#x31 #x20DD #x20DD) *v17*))
(test (not (doubled-nonspacing-mark-p '(#x915 #x93E #x93E) *v17*)))
(test (not (doubled-nonspacing-mark-p '(#x61 #x301 #x62 #x301) *v17*)))
(test (not (repeated-nonspacing-mark-p '(#x61 #x301 #x62 #x301) *v17*)))
(test (not (doubled-nonspacing-mark-p nil *v17*)))
(test (not (doubled-nonspacing-mark-p '(#x301) *v17*)))

; An acute accent, a grave accent and an acute accent again:
; the same mark twice among marks in a row, but not twice in a row.

(test (not (doubled-nonspacing-mark-p '(#x61 #x301 #x300 #x301) *v17*)))
(test (repeated-nonspacing-mark-p '(#x61 #x301 #x300 #x301) *v16*))
(test (repeated-nonspacing-mark-p '(#x61 #x301 #x300 #x301) *v17*))
(test (repeated-nonspacing-mark-p '(#x61 #x301 #x300 #x301) *v18*))
(test (repeated-nonspacing-mark-p '(#x65 #x301 #x301) *v17*))
(test (not (repeated-nonspacing-mark-p '(#x61 #x301 #x300 #x302) *v17*)))

; The checks depend on the normalization form.
; U+00E9 and an acute accent are in Normalization Form C,
; with one nonspacing mark; Normalization Form D has the accent twice.

(test (equal (nfc '(#x65 #x301 #x301) *v17*) '(#xE9 #x301)))
(test (equal (nfd '(#xE9 #x301) *v17*) '(#x65 #x301 #x301)))
(test (not (doubled-nonspacing-mark-p '(#xE9 #x301) *v16*)))
(test (not (doubled-nonspacing-mark-p '(#xE9 #x301) *v17*)))
(test (not (doubled-nonspacing-mark-p '(#xE9 #x301) *v18*)))
(test (not (repeated-nonspacing-mark-p '(#xE9 #x301) *v17*)))
(test (doubled-nonspacing-mark-p (nfd '(#xE9 #x301) *v16*) *v16*))
(test (doubled-nonspacing-mark-p (nfd '(#xE9 #x301) *v17*) *v17*))
(test (doubled-nonspacing-mark-p (nfd '(#xE9 #x301) *v18*) *v18*))

; U+0341 COMBINING ACUTE TONE MARK is a canonical equivalent
; of the acute accent.

(test (not (doubled-nonspacing-mark-p '(#x301 #x341) *v17*)))
(test (doubled-nonspacing-mark-p (nfd '(#x301 #x341) *v17*) *v17*))

; U+0344 COMBINING GREEK DIALYTIKA TONOS twice is a doubled mark
; whose Normalization Form D has no doubled mark, but a repeated one.

(test (doubled-nonspacing-mark-p '(#x344 #x344) *v17*))
(test (equal (nfd '(#x344 #x344) *v17*) '(#x308 #x301 #x308 #x301)))
(test (not (doubled-nonspacing-mark-p (nfd '(#x344 #x344) *v17*) *v17*)))
(test (repeated-nonspacing-mark-p (nfd '(#x344 #x344) *v17*) *v17*))

; More than four nonspacing marks in a row: five accents are,
; and four are not.

(test (long-nonspacing-mark-run-p '(#x61 #x300 #x301 #x302 #x303 #x304)
                                  *v17*))
(test (not (long-nonspacing-mark-run-p '(#x61 #x300 #x301 #x302 #x303)
                                       *v17*)))
(test (not (long-nonspacing-mark-run-p nil *v17*)))

; Four nonspacing marks, a spacing mark and a nonspacing mark.

(test (not (long-nonspacing-mark-run-p
            '(#x61 #x300 #x301 #x302 #x303 #x93E #x304) *v17*)))

; U+1EAD, with a dot below and a circumflex, and three more marks
; are in Normalization Form C, with three nonspacing marks;
; Normalization Form D has five.

(test (equal (nfd '(#x1EAD #x304 #x306 #x308) *v17*)
             '(#x61 #x323 #x302 #x304 #x306 #x308)))
(test (equal (nfc '(#x61 #x323 #x302 #x304 #x306 #x308) *v17*)
             '(#x1EAD #x304 #x306 #x308)))
(test (not (long-nonspacing-mark-run-p '(#x1EAD #x304 #x306 #x308) *v16*)))
(test (not (long-nonspacing-mark-run-p '(#x1EAD #x304 #x306 #x308) *v17*)))
(test (not (long-nonspacing-mark-run-p '(#x1EAD #x304 #x306 #x308) *v18*)))
(test (long-nonspacing-mark-run-p (nfd '(#x1EAD #x304 #x306 #x308) *v16*)
                                  *v16*))
(test (long-nonspacing-mark-run-p (nfd '(#x1EAD #x304 #x306 #x308) *v17*)
                                  *v17*))
(test (long-nonspacing-mark-run-p (nfd '(#x1EAD #x304 #x306 #x308) *v18*)
                                  *v18*))

; A Burmese syllable with a spacing mark and four nonspacing marks,
; and a Tibetan stack of a letter and eight nonspacing marks,
; seven of them subjoined letters.

(test (not (long-nonspacing-mark-run-p
            '(#x101C #x103B #x103E #x102D #x102F #x1037) *v17*)))
(test (not (repeated-nonspacing-mark-p
            '(#x101C #x103B #x103E #x102D #x102F #x1037) *v17*)))
(test (long-nonspacing-mark-run-p
       '(#xF67 #xF90 #xFB5 #xFA8 #xFB3 #xFBA #xFBC #xFBB #xF82) *v17*))
(test (not (repeated-nonspacing-mark-p
            '(#xF67 #xF90 #xFB5 #xFA8 #xFB3 #xFBA #xFBC #xFBB #xF82) *v17*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifier chunks.

; The code points of an ASCII string.

(defun char-codes (chars)
  (declare (xargs :guard (character-listp chars)))
  (if (endp chars)
      nil
    (cons (char-code (car chars))
          (char-codes (cdr chars)))))

(defmacro ascii (string)
  `(char-codes (coerce ,string 'list)))

; The examples of UTS #55, Section 5.1.2.1, in the order of its table.

(test (equal (identifier-chunks (ascii "TypeII") *v17*)
             (list (ascii "Type") (ascii "II"))))
(test (equal (identifier-chunks (ascii "OCaml") *v17*)
             (list (ascii "O") (ascii "Caml"))))

; HTTP followed by a word in Cyrillic letters, the first one uppercase.

(test (equal (identifier-chunks
              (append (ascii "HTTP") '(#x417 #x430 #x43F #x440 #x43E #x441))
              *v17*)
             (list (ascii "HTTP") '(#x417 #x430 #x43F #x440 #x43E #x441))))
(test (equal (identifier-chunks (ascii "UAX9ClauseHL4") *v17*)
             (list (ascii "UAX9") (ascii "Clause") (ascii "HL4"))))
(test (equal (identifier-chunks (ascii "LOUD_SNAKE") *v17*)
             (list (ascii "LOUD") (ascii "_") (ascii "SNAKE"))))
(test (equal (identifier-chunks (ascii "Fancy_Snake") *v17*)
             (list (ascii "Fancy") (ascii "_") (ascii "Snake"))))
(test (equal (identifier-chunks (ascii "snake-kebab") *v17*)
             (list (ascii "snake") (ascii "-") (ascii "kebab"))))

; U+00B7 MIDDLE DOT is Other_Punctuation and makes no boundary.

(test (equal (identifier-chunks
              (append (ascii "Paral") '(#xB7) (ascii "lel")) *v17*)
             (list (append (ascii "Paral") '(#xB7) (ascii "lel")))))
(test (equal (identifier-chunks (ascii "microB") *v17*)
             (list (ascii "micro") (ascii "B"))))

; U+15AF CANADIAN SYLLABICS AIVILIK B is an Other_Letter:
; no boundary after a lowercase letter.

(test (equal (identifier-chunks (append (ascii "micro") '(#x15AF)) *v17*)
             (list (append (ascii "micro") '(#x15AF)))))

; HTTP followed by a word in Devanagari, which has no case.

(test (equal (identifier-chunks
              (append (ascii "HTTP") '(#x938 #x930 #x94D #x935 #x930)) *v17*)
             (list (append (ascii "HTTP")
                           '(#x938 #x930 #x94D #x935 #x930)))))
(test (equal (identifier-chunks (ascii "dromedaryCamel") *v17*)
             (list (ascii "dromedary") (ascii "Camel"))))
(test (equal (identifier-chunks (ascii "snakeELEPHANTSnake") *v17*)
             (list (ascii "snake") (ascii "ELEPHANT") (ascii "Snake"))))

; Marks after a letter count as that letter:
; e, U+0301 COMBINING ACUTE ACCENT, A.

(test (equal (identifier-chunks '(#x65 #x301 #x41) *v17*)
             '((#x65 #x301) (#x41))))

; Titlecase letters.  U+01C5 is Latin: there is a boundary before it,
; and after it when an uppercase letter follows.
; U+1F88 is Greek: a boundary after a lowercase letter,
; here U+03B1 GREEK SMALL LETTER ALPHA, but none before
; U+0391 GREEK CAPITAL LETTER ALPHA.

(test (equal (identifier-chunks '(#x61 #x1C5 #x62) *v17*)
             '((#x61) (#x1C5 #x62))))
(test (equal (identifier-chunks '(#x1C5 #x41) *v17*)
             '((#x1C5) (#x41))))
(test (equal (identifier-chunks '(#x3B1 #x1F88) *v17*)
             '((#x3B1) (#x1F88))))
(test (equal (identifier-chunks '(#x1F88 #x391) *v17*)
             '((#x1F88 #x391))))
(test (chunk-non-greek-titlecase-p #x1C5 *v17*))
(test (not (chunk-non-greek-titlecase-p #x1F88 *v17*)))

; The empty list has no chunk; no chunk is empty.

(test (equal (identifier-chunks nil *v17*) nil))
(test (equal (identifier-chunks (ascii "_") *v17*) (list (ascii "_"))))
(test (equal (identifier-chunks (ascii "__") *v17*)
             (list (ascii "_") (ascii "_"))))

; The boundaries themselves.  A position is given by the code points
; before it, the nearest one first, and by the code points after it.

; The positions of the boundaries of a list of code points,
; from 0, which is the start, to its length, which is the end.

(defun boundary-positions-from (before after position ver)
  (declare (xargs :mode :program))
  (let ((rest (if (endp after)
                  nil
                (boundary-positions-from (cons (car after) before)
                                         (cdr after)
                                         (+ 1 position)
                                         ver))))
    (if (identifier-word-boundary-p before after ver)
        (cons position rest)
      rest)))

(defmacro boundary-positions (cps ver)
  `(boundary-positions-from nil ,cps 0 ,ver))

; The examples of UTS #55, Section 5.1.2.1, in the order of its table,
; with the boundaries that the table marks.
; It marks one at the start of the first example, by the second rule,
; and at the start of two more.

(test (equal (boundary-positions (ascii "TypeII") *v16*) '(0 4)))
(test (equal (boundary-positions (ascii "TypeII") *v17*) '(0 4)))
(test (equal (boundary-positions (ascii "TypeII") *v18*) '(0 4)))
(test (equal (boundary-positions (ascii "OCaml") *v17*) '(1)))
(test (equal (boundary-positions
              (append (ascii "HTTP") '(#x417 #x430 #x43F #x440 #x43E #x441))
              *v17*)
             '(4)))
(test (equal (boundary-positions (ascii "UAX9ClauseHL4") *v17*) '(4 10)))
(test (equal (boundary-positions (ascii "LOUD_SNAKE") *v17*) '(4 5)))
(test (equal (boundary-positions (ascii "Fancy_Snake") *v17*) '(0 5 6)))
(test (equal (boundary-positions (ascii "snake-kebab") *v17*) '(5 6)))
(test (equal (boundary-positions
              (append (ascii "Paral") '(#xB7) (ascii "lel")) *v17*)
             '(0)))
(test (equal (boundary-positions (ascii "microB") *v17*) '(5)))
(test (equal (boundary-positions (append (ascii "micro") '(#x15AF)) *v17*)
             nil))
(test (equal (boundary-positions
              (append (ascii "HTTP") '(#x938 #x930 #x94D #x935 #x930)) *v17*)
             nil))
(test (equal (boundary-positions (ascii "dromedaryCamel") *v17*) '(9)))
(test (equal (boundary-positions (ascii "snakeELEPHANTSnake") *v17*)
             '(5 13)))

; In TypeII: a boundary at the start, and between e and I by the first rule;
; none between y and p, between I and I, or at the end.

(test (identifier-word-boundary-p nil (ascii "TypeII") *v17*))
(test (identifier-word-boundary-p (ascii "epyT") (ascii "II") *v17*))
(test (not (identifier-word-boundary-p (ascii "yT") (ascii "peII") *v17*)))
(test (not (identifier-word-boundary-p (ascii "IepyT") (ascii "I") *v17*)))
(test (not (identifier-word-boundary-p (ascii "IIepyT") nil *v17*)))

; The third rule puts a boundary on each side of a low line,
; also when the low line is the whole text or is at one end of it.

(test (identifier-word-boundary-p nil (ascii "_") *v17*))
(test (identifier-word-boundary-p (ascii "_") nil *v17*))
(test (identifier-word-boundary-p nil (ascii "_x") *v17*))
(test (identifier-word-boundary-p (ascii "_") (ascii "x") *v17*))
(test (identifier-word-boundary-p (ascii "x") (ascii "_") *v17*))
(test (identifier-word-boundary-p (ascii "_x") nil *v17*))

; No boundary at either end of abc, or in the empty text.

(test (not (identifier-word-boundary-p nil (ascii "abc") *v17*)))
(test (not (identifier-word-boundary-p (ascii "cba") nil *v17*)))
(test (not (identifier-word-boundary-p nil nil *v17*)))

; Titlecase letters at the start: a boundary before U+01C5, which is Latin;
; before U+1F88, which is Greek, when a lowercase letter follows,
; here U+03B1 GREEK SMALL LETTER ALPHA; none before U+1F88 alone.

(test (identifier-word-boundary-p nil '(#x1C5) *v17*))
(test (identifier-word-boundary-p nil '(#x1F88 #x3B1) *v17*))
(test (not (identifier-word-boundary-p nil '(#x1F88) *v17*)))

; Marks after a letter count as that letter, at the start too:
; A, U+0301 COMBINING ACUTE ACCENT, b.

(test (identifier-word-boundary-p nil '(#x41 #x301 #x62) *v17*))

; There are thirty-one titlecase letters in each version: four Latin ones,
; and twenty-seven Greek ones.

(test (equal (range-list-code-points
              (ranges-difference
               (general-category-ranges (general-category-titlecase-letter)
                                        *v17*)
               (script-ranges (script-greek) *v17*)))
             '(#x1C5 #x1C8 #x1CB #x1F2)))
(test (equal (len (range-list-code-points
                   (general-category-ranges
                    (general-category-titlecase-letter) *v16*)))
             31))
(test (equal (len (range-list-code-points
                   (general-category-ranges
                    (general-category-titlecase-letter) *v17*)))
             31))
(test (equal (len (range-list-code-points
                   (general-category-ranges
                    (general-category-titlecase-letter) *v18*)))
             31))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Paired brackets and mirroring glyphs.

(test (equal (code-point-bidi-bracket #x28 *v17*) (bidi-bracket-open #x29)))
(test (equal (code-point-bidi-bracket #x29 *v17*) (bidi-bracket-close #x28)))
(test (equal (code-point-bidi-bracket #x3C *v17*) nil)) ; LESS-THAN SIGN
(test (equal (code-point-bidi-bracket #xAB *v17*) nil)) ; a quotation mark
(test (equal (code-point-bidi-mirroring-glyph #x28 *v17*) #x29))
(test (equal (code-point-bidi-mirroring-glyph #x3C *v17*) #x3E))
(test (equal (code-point-bidi-mirroring-glyph #x61 *v17*) nil))

; U+222B INTEGRAL is drawn mirrored in text from right to left,
; but no character has the mirrored glyph.

(test (equal (code-point-bidi-mirroring-glyph #x222B *v17*) nil))

; The pairs that Unicode 18.0.0 adds.

(test (equal (code-point-bidi-bracket #x2E62 *v17*) nil))
(test (equal (code-point-bidi-bracket #x2E62 *v18*)
             (bidi-bracket-open #x2E63)))
(test (equal (code-point-bidi-mirroring-glyph #x221D *v17*) nil))
(test (equal (code-point-bidi-mirroring-glyph #x221D *v18*) #x1DB10))
(test (equal (tmap::size (bidi-brackets *v16*)) 128))
(test (equal (tmap::size (bidi-brackets *v18*)) 130))
(test (equal (tmap::size (bidi-mirroring-glyphs *v17*)) 428))
(test (equal (tmap::size (bidi-mirroring-glyphs *v18*)) 438))

; Bidi_Mirrored: the characters above that have a mirroring glyph,
; and U+222B INTEGRAL, which has none.
; A letter and a quotation mark do not have it.

(test (bidi-mirrored-p #x28 *v17*))
(test (bidi-mirrored-p #x29 *v17*))
(test (bidi-mirrored-p #x3C *v17*))
(test (bidi-mirrored-p #x222B *v17*))
(test (not (bidi-mirrored-p #x61 *v17*)))
(test (not (bidi-mirrored-p #x22 *v17*)))
(test (equal (range-list-size (bidi-mirrored-ranges *v16*)) 554))
(test (equal (range-list-size (bidi-mirrored-ranges *v17*)) 554))
(test (equal (range-list-size (bidi-mirrored-ranges *v18*)) 570))

; U+2260 NOT EQUAL TO has Bidi_Mirrored,
; and its canonical decomposition, U+003D U+0338, does not.

(test (bidi-mirrored-p #x2260 *v17*))
(test (equal (decomposition #x2260 nil *v17*) '(#x3D #x338)))
(test (not (bidi-mirrored-p #x3D *v17*)))
(test (not (bidi-mirrored-p #x338 *v17*)))

; The two angle brackets that have canonical equivalents
; have the identifiers of those in bracket pairs.

(test (equal (code-point-bidi-bracket-role #x2329 *v17*)
             (bidi-bracket-role-open #x3009)))
(test (equal (code-point-bidi-bracket-role #x3008 *v17*)
             (bidi-bracket-role-open #x3009)))
(test (equal (code-point-bidi-bracket-role #x232A *v17*)
             (bidi-bracket-role-close #x3009)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The Unicode Bidirectional Algorithm.
; All the lines of the two conformance files are checked
; in the books bidi-test and bidi-character-test;
; these are a few examples to read.

(defconst *ltr* (paragraph-direction-left-to-right))
(defconst *rtl* (paragraph-direction-right-to-left))
(defconst *first-strong* (paragraph-direction-first-strong))

; A Latin letter and two Hebrew letters.

(test (equal (bidi-levels '(#x61 #x5D0 #x5D1) *ltr* *v17*) '(0 1 1)))
(test (equal (bidi-display-order '(#x61 #x5D0 #x5D1) *ltr* *v17*)
             '(0 2 1)))
(test (equal (bidi-levels '(#x61 #x5D0 #x5D1) *rtl* *v17*) '(2 1 1)))
(test (equal (bidi-display-order '(#x61 #x5D0 #x5D1) *rtl* *v17*)
             '(2 1 0)))
(test (equal (bidi-levels '(#x61 #x5D0 #x5D1) *first-strong* *v17*)
             '(0 1 1)))
(test (equal (bidi-levels '(#x5D0 #x61) *first-strong* *v17*) '(1 2)))

; Text with no character written from right to left is not reordered.

(test (equal (bidi-display-order (ascii "f(x) = 2*y;") *ltr* *v17*)
             '(0 1 2 3 4 5 6 7 8 9 10)))

; Two Arabic-Indic digits with a space between them are reordered,
; though no letter is written from right to left.

(test (equal (bidi-display-order '(#x661 #x20 #x662) *ltr* *v17*)
             '(2 1 0)))

; An override from right to left reverses Latin letters.
; The override itself, U+202E, has no level and is not displayed.

(test (equal (bidi-levels '(#x61 #x202E #x62 #x63) *ltr* *v17*)
             '(0 nil 1 1)))
(test (equal (bidi-display-order '(#x61 #x202E #x62 #x63) *ltr* *v17*)
             '(0 3 2)))

; An isolate from right to left, U+2067, ended by U+2069.

(test (equal (bidi-display-order '(#x61 #x2067 #x62 #x21 #x2069 #x63)
                                 *ltr* *v17*)
             '(0 1 3 2 4 5)))

; Brackets around Hebrew, after Latin, in a paragraph from left to right:
; the brackets go with the Latin text.

(test (equal (bidi-levels '(#x61 #x28 #x5D0 #x29) *ltr* *v17*)
             '(0 0 1 0)))

; Two paragraphs, cut at U+2029 PARAGRAPH SEPARATOR,
; each with its own direction.

(test (equal (bidi-levels '(#x5D0 #x61 #x2029 #x61 #x5D0)
                          *first-strong* *v17*)
             '(1 2 1 0 1)))
(test (equal (bidi-display-order '(#x5D0 #x61 #x2029 #x61 #x5D0)
                                 *first-strong* *v17*)
             '(2 1 0 3 4)))
(test (equal (bidi-display-order nil *ltr* *v17*) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The whole text as it is displayed, with every character kept.

; Text with no character that can start text from right to left
; is displayed as it is stored, unless the paragraph is from right to left.
; These are instances of the theorem bidi-display-when-right-to-left-free-p.

(test (equal (bidi-display (ascii "f(x) = 2*y;") *ltr* *v17*)
             (ascii "f(x) = 2*y;")))
(test (equal (bidi-display (ascii "f(x) = 2*y;") *first-strong* *v17*)
             (ascii "f(x) = 2*y;")))

; In a paragraph from right to left, the last character comes first.

(test (equal (bidi-display (ascii "f(x) = 2*y;") *rtl* *v17*)
             (ascii ";f(x) = 2*y")))

; Each of the six classes that right-to-left-free-p excludes
; can change the order by itself, in a paragraph from left to right.
; Class R: two Hebrew letters after a Latin one.

(test (equal (bidi-display '(#x61 #x5D0 #x5D1) *ltr* *v17*)
             '(#x61 #x5D1 #x5D0)))

; Class AL: two Arabic letters after a Latin one.

(test (equal (bidi-display '(#x61 #x627 #x628) *ltr* *v17*)
             '(#x61 #x628 #x627)))

; Class AN: two Arabic-Indic digits with a space between them.

(test (equal (bidi-display '(#x661 #x20 #x662) *ltr* *v17*)
             '(#x662 #x20 #x661)))

; Class RLE: an exclamation mark and a question mark
; after U+202B RIGHT-TO-LEFT EMBEDDING.

(test (equal (bidi-display '(#x61 #x202B #x21 #x3F) *ltr* *v17*)
             '(#x61 #x202B #x3F #x21)))

; Class RLO: two Latin letters after U+202E RIGHT-TO-LEFT OVERRIDE.
; The override has no level of its own: it is kept,
; at the level of the character before it.

(test (equal (bidi-display '(#x61 #x202E #x62 #x63) *ltr* *v17*)
             '(#x61 #x202E #x63 #x62)))

; Class RLI: the same two marks between U+2067 RIGHT-TO-LEFT ISOLATE
; and U+2069 POP DIRECTIONAL ISOLATE.

(test (equal (bidi-display '(#x61 #x2067 #x21 #x3F #x2069) *ltr* *v17*)
             '(#x61 #x2067 #x3F #x21 #x2069)))

; Rule L3.  Alef with two combining marks, then bet with one:
; bet comes first, and each letter is followed by its marks,
; in the order in which they are stored.

(test (equal (bidi-display '(#x5D0 #x301 #x302 #x5D1 #x303) *ltr* *v17*)
             '(#x5D1 #x303 #x5D0 #x301 #x302)))

; Two marks with no base before them, in a paragraph from right to left,
; stay in the order in which they are stored.

(test (equal (bidi-display '(#x301 #x302 #x5D0) *rtl* *v17*)
             '(#x5D0 #x301 #x302)))

; Rule L4.  The parentheses around bet, after alef, are at an odd level:
; each is replaced by the other.

(test (equal (bidi-display '(#x5D0 #x28 #x5D1 #x29) *ltr* *v17*)
             '(#x28 #x5D1 #x29 #x5D0)))

; Two paragraphs, each displayed by itself, one after the other.

(test (equal (bidi-display '(#x5D0 #x61 #x2029 #x61 #x5D0 #x5D1)
                           *first-strong* *v17*)
             '(#x2029 #x61 #x5D0 #x61 #x5D1 #x5D0)))

; Before rule L4, the characters with their levels.

(test (equal (bidi-arrange '(#x61 #x5D0 #x5D1) *ltr* *v17*)
             (list (bidi-shown-char #x61 0)
                   (bidi-shown-char #x5D1 1)
                   (bidi-shown-char #x5D0 1))))
(test (equal (bidi-display nil *ltr* *v17*) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The bidirectional skeleton.

; The example of [UTS #39, Section 4].
; S1 is A, 1, <, shin, sin dot; S2 is Alpha, shin, holam haser, >, 1.
; In a paragraph from left to right both are displayed as
; a capital letter, the digit one, a less-than sign, shin and a mark,
; and they have the same bidirectional skeleton:
; A, l, <, shin, U+0307 COMBINING DOT ABOVE.

(defconst *uts39-s1* '(#x41 #x31 #x3C #x5E9 #x5C2))
(defconst *uts39-s2* '(#x391 #x5E9 #x5BA #x3E #x31))

(test (equal (bidi-display *uts39-s1* *ltr* *v17*)
             '(#x41 #x31 #x3C #x5E9 #x5C2)))
(test (equal (bidi-display *uts39-s2* *ltr* *v17*)
             '(#x391 #x31 #x3C #x5E9 #x5BA)))
(test (equal (bidi-skeleton *uts39-s1* *ltr* *v17*)
             '(#x41 #x6C #x3C #x5E9 #x307)))
(test (equal (bidi-skeleton *uts39-s2* *ltr* *v17*)
             '(#x41 #x6C #x3C #x5E9 #x307)))
(test (bidi-confusable-p *uts39-s1* *uts39-s2* *ltr* *v16*))
(test (bidi-confusable-p *uts39-s1* *uts39-s2* *ltr* *v17*))
(test (bidi-confusable-p *uts39-s1* *uts39-s2* *ltr* *v18*))

; The specification notes that they are not confusable
; in a paragraph from right to left.

(test (not (bidi-confusable-p *uts39-s1* *uts39-s2* *rtl* *v16*)))
(test (not (bidi-confusable-p *uts39-s1* *uts39-s2* *rtl* *v17*)))
(test (not (bidi-confusable-p *uts39-s1* *uts39-s2* *rtl* *v18*)))
(test (equal (bidi-skeleton *uts39-s1* *rtl* *v17*)
             '(#x5E9 #x307 #x3E #x41 #x6C)))
(test (equal (bidi-skeleton *uts39-s2* *rtl* *v17*)
             '(#x6C #x3C #x5E9 #x307 #x41)))

; For a list that satisfies right-to-left-free-p,
; the bidirectional skeleton for a direction that is not from right to left
; is the skeleton: instances of bidi-skeleton-when-right-to-left-free-p
; and of bidi-confusable-p-when-right-to-left-free-p.

(test (equal (bidi-skeleton *paypal-with-cyrillic-a* *ltr* *v17*)
             (skeleton *paypal-with-cyrillic-a* *v17*)))
(test (bidi-confusable-p *paypal* *paypal-with-cyrillic-a*
                         *first-strong* *v17*))

; A character that rule X9 of the bidirectional algorithm removes
; has no level and is not in the order of display,
; but it is kept in the text as displayed,
; so it is there when the internal skeleton is taken.
; That matters for a, U+0300 COMBINING GRAVE ACCENT,
; U+200D ZERO WIDTH JOINER, which rule X9 removes,
; and U+05B9 HEBREW POINT HOLAM.
; The list is an identifier and satisfies right-to-left-free-p.
; The joiner keeps the holam, whose combining class is the lower one,
; behind the accent when the list is first decomposed;
; then the joiner is removed and the holam becomes
; U+0307 COMBINING DOT ABOVE, which has the combining class of the accent.
; Without the joiner the two marks end in the other order.

(defconst *marks-with-joiner* '(#x61 #x300 #x200D #x5B9))

(test (xid-identifier-p *marks-with-joiner* *v17*))
(test (right-to-left-free-p *marks-with-joiner* *v17*))
(test (equal (bidi-display-order *marks-with-joiner* *ltr* *v17*)
             '(0 1 3)))
(test (equal (bidi-display *marks-with-joiner* *ltr* *v17*)
             *marks-with-joiner*))
(test (equal (bidi-skeleton *marks-with-joiner* *ltr* *v16*)
             '(#x61 #x300 #x307)))
(test (equal (bidi-skeleton *marks-with-joiner* *ltr* *v17*)
             '(#x61 #x300 #x307)))
(test (equal (bidi-skeleton *marks-with-joiner* *ltr* *v18*)
             '(#x61 #x300 #x307)))
(test (equal (skeleton *marks-with-joiner* *v17*)
             '(#x61 #x300 #x307)))
(test (equal (bidi-skeleton '(#x61 #x300 #x5B9) *ltr* *v17*)
             '(#x61 #x307 #x300)))
(test (not (bidi-confusable-p *marks-with-joiner* '(#x61 #x300 #x5B9)
                              *ltr* *v17*)))

; U+0001, a control character, is removed by rule X9 too,
; and is not default ignorable: it is its own skeleton.

(test (right-to-left-free-p '(#x01) *v17*))
(test (equal (bidi-display-order '(#x01) *ltr* *v17*) nil))
(test (equal (bidi-display '(#x01) *ltr* *v17*) '(#x01)))
(test (equal (bidi-skeleton '(#x01) *ltr* *v17*) '(#x01)))
(test (equal (skeleton '(#x01) *v17*) '(#x01)))

; The specification says that the bidirectional skeleton
; for the direction from left to right is the internal skeleton
; when the string has no character of class R or AL.
; That is not so: here are four lists with no such character,
; one for each of the classes AN, RLE, RLO and RLI,
; whose bidirectional skeleton is not their internal skeleton.
; The prototype of U+0661 ARABIC-INDIC DIGIT ONE is the letter l;
; the formatting characters are default ignorable.

(test (equal (bidi-skeleton '(#x661 #x20 #x662) *ltr* *v17*)
             '(#x662 #x20 #x6C)))
(test (equal (internal-skeleton '(#x661 #x20 #x662) *v17*)
             '(#x6C #x20 #x662)))
(test (equal (bidi-skeleton '(#x61 #x202B #x21 #x3F) *ltr* *v17*)
             '(#x61 #x3F #x21)))
(test (equal (internal-skeleton '(#x61 #x202B #x21 #x3F) *v17*)
             '(#x61 #x21 #x3F)))
(test (equal (bidi-skeleton '(#x61 #x202E #x62 #x63) *ltr* *v17*)
             '(#x61 #x63 #x62)))
(test (equal (internal-skeleton '(#x61 #x202E #x62 #x63) *v17*)
             '(#x61 #x62 #x63)))
(test (equal (bidi-skeleton '(#x61 #x2067 #x21 #x3F #x2069) *ltr* *v17*)
             '(#x61 #x3F #x21)))
(test (equal (internal-skeleton '(#x61 #x2067 #x21 #x3F #x2069) *v17*)
             '(#x61 #x21 #x3F)))

; So a, U+202E RIGHT-TO-LEFT OVERRIDE, b, c, which is displayed as a, c, b,
; is confusable with a, c, b and not with a, b, c.

(test (bidi-confusable-p '(#x61 #x202E #x62 #x63) '(#x61 #x63 #x62)
                         *ltr* *v17*))
(test (not (bidi-confusable-p '(#x61 #x202E #x62 #x63) '(#x61 #x62 #x63)
                              *ltr* *v17*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The three classes of confusable strings, for every string
; and each direction of the paragraph.

; The two lists of the example of [UTS #39, Section 4]
; have letters of two scripts each, so their resolved script sets are empty.
; They are mixed-script confusables for a paragraph from left to right,
; and are not confusable for a paragraph from right to left.

(test (equal (resolved-script-set *uts39-s1* *v17*) (script-set-of nil)))
(test (equal (resolved-script-set *uts39-s2* *v17*) (script-set-of nil)))
(test (bidi-mixed-script-confusable-p *uts39-s1* *uts39-s2* *ltr* *v16*))
(test (bidi-mixed-script-confusable-p *uts39-s1* *uts39-s2* *ltr* *v17*))
(test (bidi-mixed-script-confusable-p *uts39-s1* *uts39-s2* *ltr* *v18*))
(test (not (bidi-single-script-confusable-p *uts39-s1* *uts39-s2*
                                            *ltr* *v17*)))
(test (not (bidi-whole-script-confusable-p *uts39-s1* *uts39-s2*
                                           *ltr* *v17*)))
(test (not (bidi-mixed-script-confusable-p *uts39-s1* *uts39-s2*
                                           *rtl* *v17*)))

; U+05E1 HEBREW LETTER SAMEKH and U+0647 ARABIC LETTER HEH
; both have the prototype o, U+006F LATIN SMALL LETTER O.
; Each of the three letters is single-script,
; so any two of them are whole-script confusables, for each direction.
; The Hebrew letter has the bidirectional class R,
; so the functions of confusable-kinds do not apply to it.

(test (not (right-to-left-free-p '(#x5E1) *v17*)))
(test (bidi-whole-script-confusable-p '(#x5E1) '(#x647) *ltr* *v17*))
(test (bidi-whole-script-confusable-p '(#x5E1) '(#x647) *rtl* *v17*))
(test (bidi-whole-script-confusable-p '(#x5E1) '(#x647)
                                      *first-strong* *v17*))
(test (bidi-whole-script-confusable-p '(#x5E1) '(#x6F) *ltr* *v17*))
(test (bidi-whole-script-confusable-p '(#x647) '(#x6F) *rtl* *v18*))

; For lists with no character that can make text be displayed
; from right to left, and a direction that is not from right to left,
; these are the functions of confusable-kinds:
; the examples of [UTS #39, Section 4] give the same answers.

(test (bidi-mixed-script-confusable-p *paypal* *paypal-with-cyrillic-a*
                                      *ltr* *v17*))
(test (bidi-whole-script-confusable-p *scope* *scope-in-cyrillic*
                                      *first-strong* *v17*))
(test (bidi-single-script-confusable-p *ljeto-with-digraph* *ljeto*
                                       *ltr* *v17*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The number of code units of code points and of lists,
; in UTF-8 and in UTF-16, at the ends of each length;
; for scalar values they are the lengths of what the encoders give.

(test (equal (utf-8-length #x7F) 1))
(test (equal (utf-8-length #x80) 2))
(test (equal (utf-8-length #x7FF) 2))
(test (equal (utf-8-length #x800) 3))
(test (equal (utf-8-length #xFFFF) 3))
(test (equal (utf-8-length #x10000) 4))
(test (equal (utf-8-length #x10FFFF) 4))
(test (equal (utf-16-length #xFFFF) 1))
(test (equal (utf-16-length #x10000) 2))
(test (equal (utf-8-list-length '(#x41 #xE9 #x20AC #x1F600)) 10))
(test (equal (utf-16-list-length '(#x41 #xE9 #x20AC #x1F600)) 5))
(test (equal (len (acl2::ustring=>utf8 '(#x41 #xE9 #x20AC #x1F600))) 10))
(test (equal (len (utf-16-encode '(#x41 #xE9 #x20AC #x1F600))) 5))

; The offsets of the positions of that text in each encoding form,
; the number of its code units, and the positions of some offsets:
; an offset inside the code units of a code point is that of no position.

(defconst *four-lengths* '(#x41 #xE9 #x20AC #x1F600))

(defun offsets-up-to (form position cps)
  (declare (xargs :measure (nfix position)))
  (if (zp position)
      (list (code-unit-offset form 0 cps))
    (append (offsets-up-to form (- position 1) cps)
            (list (code-unit-offset form position cps)))))

(test (equal (offsets-up-to (encoding-form-utf-8) 5 *four-lengths*)
             '(0 1 3 6 10 10)))
(test (equal (offsets-up-to (encoding-form-utf-16) 5 *four-lengths*)
             '(0 1 2 3 5 5)))
(test (equal (offsets-up-to (encoding-form-utf-32) 5 *four-lengths*)
             '(0 1 2 3 4 4)))
(test (equal (code-unit-count (encoding-form-utf-8) *four-lengths*) 10))
(test (equal (code-unit-count (encoding-form-utf-16) *four-lengths*) 5))
(test (equal (code-unit-count (encoding-form-utf-32) *four-lengths*) 4))
(test (equal (code-unit-length (encoding-form-utf-8) #x20AC) 3))
(test (equal (code-unit-length (encoding-form-utf-16) #x1F600) 2))
(test (equal (code-unit-length (encoding-form-utf-32) #x1F600) 1))

(defun position-of-offset (form offset cps)
  (mv-let (found position)
      (code-unit-offset-position form offset cps)
    (if found position :none)))

(test (equal (position-of-offset (encoding-form-utf-8) 0 *four-lengths*) 0))
(test (equal (position-of-offset (encoding-form-utf-8) 3 *four-lengths*) 2))
(test (equal (position-of-offset (encoding-form-utf-8) 2 *four-lengths*)
             :none))
(test (equal (position-of-offset (encoding-form-utf-8) 8 *four-lengths*)
             :none))
(test (equal (position-of-offset (encoding-form-utf-8) 10 *four-lengths*) 4))
(test (equal (position-of-offset (encoding-form-utf-8) 11 *four-lengths*)
             :none))
(test (equal (position-of-offset (encoding-form-utf-16) 3 *four-lengths*) 3))
(test (equal (position-of-offset (encoding-form-utf-16) 4 *four-lengths*)
             :none))
(test (equal (position-of-offset (encoding-form-utf-16) 5 *four-lengths*) 4))
(test (equal (position-of-offset (encoding-form-utf-32) 4 *four-lengths*) 4))

; The German sharp s folds to two letters, and the ligature ffi to three.

(test (equal (to-casefold '(#xDF #xFB03) *v17*)
             '(#x73 #x73 #x66 #x66 #x69)))
(test (equal (utf-8-list-length '(#xDF #xFB03)) 5))
(test (equal (utf-8-list-length (to-casefold '(#xDF #xFB03) *v17*)) 5))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Confusing identifier chunks [UTS #55, Section 5.1.2.2]:
; the conditions (a) to (c) on a string Y for a chunk X,
; which can be evaluated.  That the chunks of the table
; of the specification are confusing is a theorem of the library.

; The Cyrillic letters of a Russian word, with a Latin a at the end,
; and the word, all in Cyrillic.

(defconst *stroka* '(#x0421 #x0442 #x0440 #x043E #x043A #x0061))
(defconst *stroka-cyrillic* '(#x0421 #x0442 #x0440 #x043E #x043A #x0430))
(defconst *micro-b* (append (ascii "micro") '(#x15AF)))

(test (chunk-script-witness-p *stroka-cyrillic* *stroka* *ltr* *v17*))
(test (identifier-allowed-listp *stroka-cyrillic* *v17*))

; The chunk is confusable with itself,
; but its resolved script set is empty.

(test (bidi-confusable-p *stroka* *stroka* *ltr* *v17*))
(test (script-set-empty-p (resolved-script-set *stroka* *v17*)))
(test (not (chunk-script-witness-p *stroka* *stroka* *ltr* *v17*)))

; A string that is not confusable with the chunk.

(test (not (chunk-script-witness-p (ascii "stroka") *stroka* *ltr* *v17*)))

; The union of the Script_Extensions of the characters of a chunk.

(test (equal (code-point-list-script-extensions '(#x0061 #x0430) *v17*)
             (list (script-latin) (script-cyrillic))))
(test (equal (code-point-list-script-extensions nil *v17*) nil))

; A resolved script set as a subset of a list of scripts.
; ALL is not one; a set with a writing system that uses several scripts
; is not one, as that of a Han character in every version,
; and that of a Latin letter from Unicode 18.0.0 on.

(test (script-set-within-scripts-p (resolved-script-set (ascii "a") *v17*)
                                   (list (script-latin))))
(test (not (script-set-within-scripts-p
            (resolved-script-set (ascii "a") *v18*)
            (list (script-latin)))))
(test (not (script-set-within-scripts-p (resolved-script-set nil *v17*)
                                        (list (script-latin)))))
(test (not (script-set-within-scripts-p
            (resolved-script-set '(#x4E00) *v17*)
            (list (script-han)))))

; So the all-Latin string that the specification gives
; for "micro" followed by U+15AF CANADIAN SYLLABICS AIVILIK B
; satisfies the conditions in Unicode 16.0.0 and 17.0.0 only.

(test (chunk-script-witness-p (ascii "microb") *micro-b* *ltr* *v16*))
(test (chunk-script-witness-p (ascii "microb") *micro-b* *ltr* *v17*))
(test (not (chunk-script-witness-p (ascii "microb") *micro-b* *ltr* *v18*)))

; The first condition: a restriction level above Highly Restrictive.

(test (chunk-above-highly-restrictive-p
       *stroka* (identifier-allowed-ranges *v17*) *v17*))
(test (chunk-above-highly-restrictive-p
       *micro-b* (identifier-allowed-ranges *v17*) *v17*))
(test (not (chunk-above-highly-restrictive-p
            (ascii "micro") (identifier-allowed-ranges *v17*) *v17*)))
(test (not (chunk-above-highly-restrictive-p
            *stroka-cyrillic* (identifier-allowed-ranges *v17*) *v17*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Visibly mixed-script chunks: the check that is enough
; for no string to satisfy the conditions for a chunk.
; That the chunks of the table of the specification
; are visibly mixed-script is a theorem of the library.

; The code points of the canonical decompositions
; of the allowed code points are allowed code points,
; conjoining jamo, and a few more.
; U+0313 COMBINING COMMA ABOVE is allowed in Unicode 16.0.0 only;
; it is in the decomposition of U+1FA0, which is allowed.

(test (allowed-decomposition-p #x0061 *v17*))
(test (not (identifier-allowed-p #x1100 *v17*)))
(test (allowed-decomposition-p #x1100 *v17*))
(test (identifier-allowed-p #x0313 *v16*))
(test (not (identifier-allowed-p #x0313 *v17*)))
(test (allowed-decomposition-p #x0313 *v17*))
(test (identifier-allowed-p #x1FA0 *v17*))
(test (equal (decomposition #x1FA0 nil *v17*) '(#x03C9 #x0313 #x0345)))
(test (allowed-decomposition-listp (nfd '(#x1FA0 #xAC00) *v17*) *v17*))
(test (not (identifier-allowed-listp (nfd '(#x1FA0 #xAC00) *v17*) *v17*)))

; Each of the few more code points is not allowed,
; and is in the canonical decomposition of an allowed code point:
; here each is paired with one.

(defun exception-sources-p (pairs ver)
  (declare (xargs :mode :program))
  (or (endp pairs)
      (and (not (identifier-allowed-p (car (car pairs)) ver))
           (member-equal (car (car pairs))
                         (allowed-decomposition-exceptions ver))
           (identifier-allowed-p (cdr (car pairs)) ver)
           (member-equal (car (car pairs))
                         (decomposition (cdr (car pairs)) nil ver))
           (exception-sources-p (cdr pairs) ver))))

(defconst *exception-sources-v16*
  '((#x01B7 . #x01EE) (#x0292 . #x01EF) (#x0DDF . #x0DDE)))

(defconst *exception-sources-v17*
  '((#x0313 . #x1FA0) (#x0314 . #x1FA1) (#x032D . #x1E12)
    (#x0342 . #x1FA6) (#x0345 . #x1FA0) (#x0653 . #x0622)
    (#x09D7 . #x09CC) (#x0B57 . #x0B4C) (#x0BD7 . #x0B94)
    (#x0C56 . #x0C48) (#x0CD5 . #x0CC0) (#x0CD6 . #x0CC8)
    (#x0DDF . #x0DDE) (#x3099 . #x304C) (#x309A . #x3071)))

(test (exception-sources-p *exception-sources-v16* *v16*))
(test (equal (strip-cars *exception-sources-v16*)
             (allowed-decomposition-exceptions *v16*)))
(test (exception-sources-p *exception-sources-v17* *v17*))
(test (equal (strip-cars *exception-sources-v17*)
             (allowed-decomposition-exceptions *v17*)))
(test (exception-sources-p *exception-sources-v17* *v18*))
(test (equal (strip-cars *exception-sources-v17*)
             (allowed-decomposition-exceptions *v18*)))

; U+1D42D MATHEMATICAL BOLD SMALL T and U+00B5 MICRO SIGN are not
; among those code points.

(test (not (allowed-decomposition-p #x1D42D *v17*)))
(test (not (allowed-decomposition-p #x00B5 *v17*)))

; The scripts that come with a writing system that uses several scripts.

(test (script-with-writing-system-p (script-han) *v16*))
(test (script-with-writing-system-p (script-katakana) *v17*))
(test (not (script-with-writing-system-p (script-latin) *v17*)))
(test (script-with-writing-system-p (script-latin) *v18*))
(test (not (script-with-writing-system-p (script-greek) *v18*)))

; A code point of a string that satisfies the conditions,
; when Greek is in the resolved script set of the string:
; a Greek letter and a digit, which is Common, pass the check;
; a Latin letter and the mathematical letter do not.

(defconst *greek* (writing-system-script (script-greek)))

(test (chunk-witness-code-point-p #x03B1 *greek* *v17*))
(test (chunk-witness-code-point-p #x0031 *greek* *v17*))
(test (not (chunk-witness-code-point-p #x0061 *greek* *v17*)))
(test (not (chunk-witness-code-point-p #x1D42D *greek* *v17*)))

; The code points that give a code point of a skeleton:
; U+03BF GREEK SMALL LETTER OMICRON gives the letter o,
; the mathematical letter gives the letter t,
; U+03C4 GREEK SMALL LETTER TAU does not,
; and a left parenthesis gives itself and, as its mirroring glyph,
; a right parenthesis.

(test (skeleton-source-p #x03BF #x006F *v17*))
(test (skeleton-source-p #x1D42D #x0074 *v17*))
(test (not (skeleton-source-p #x03C4 #x0074 *v17*)))
(test (skeleton-source-p #x0028 #x0028 *v17*))
(test (skeleton-source-p #x0028 #x0029 *v17*))

; So the letter t is out of reach of Greek, and the letter o is not.
; U+0394 GREEK CAPITAL LETTER DELTA is out of reach of Latin.

(test (skeleton-code-point-out-of-reach-p #x0074 *greek* *v17*))
(test (not (skeleton-code-point-out-of-reach-p #x006F *greek* *v17*)))
(test (skeleton-code-point-out-of-reach-p
       #x0394 (writing-system-script (script-latin)) *v17*))

; U+0394 GREEK CAPITAL LETTER DELTA followed by the letter t:
; its scripts, Greek and Latin, are blocked.
; U+0394 followed by the mathematical letter
; satisfies the conditions (a) to (c) for it.

(defconst *delta-t* '(#x0394 #x0074))

(test (chunk-scripts-blocked-p *delta-t* *ltr* *v17*))
(test (chunk-script-witness-p '(#x0394 #x1D42D) *delta-t* *ltr* *v17*))
(test (not (allowed-decomposition-listp (nfd '(#x0394 #x1D42D) *v17*)
                                        *v17*)))

; A chunk that is confusing is not blocked.

(test (not (chunk-scripts-blocked-p *stroka* *ltr* *v17*)))

; "micro" followed by U+15AF CANADIAN SYLLABICS AIVILIK B
; is blocked from Unicode 18.0.0 on.
; Its skeleton is "rnicrob", and the letter r
; is out of reach of Canadian Aboriginal.

(test (not (chunk-scripts-blocked-p *micro-b* *ltr* *v17*)))
(test (chunk-scripts-blocked-p *micro-b* *ltr* *v18*))
(test (equal (bidi-skeleton *micro-b* *ltr* *v18*) (ascii "rnicrob")))
(test (skeleton-code-point-out-of-reach-p
       #x0072 (writing-system-script (script-canadian-aboriginal)) *v18*))

; A Han character followed by a Latin letter is blocked:
; Han comes with writing systems,
; and the Han character is out of reach of Latin.

(test (chunk-scripts-blocked-p '(#x4E00 #x0061) *ltr* *v17*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Soft_Dotted and Ideographic.

; The letters i and j have a soft dot; the capital I and U+0131 LATIN
; SMALL LETTER DOTLESS I do not.  U+0456 CYRILLIC SMALL LETTER
; BYELORUSSIAN-UKRAINIAN I and U+2071 SUPERSCRIPT LATIN SMALL LETTER I
; have one.
(test (soft-dotted-p #x0069 *v17*))
(test (soft-dotted-p #x006A *v17*))
(test (not (soft-dotted-p #x0049 *v17*)))
(test (not (soft-dotted-p #x0131 *v17*)))
(test (soft-dotted-p #x0456 *v16*))
(test (soft-dotted-p #x2071 *v16*))

; U+1DF6F LATIN SMALL LETTER PHONOTYPIC DIPHTHONG AI is added, with a
; soft dot, in Unicode 18.0.0.
(test (not (soft-dotted-p #x1DF6F *v17*)))
(test (soft-dotted-p #x1DF6F *v18*))

(test (equal (range-list-size (soft-dotted-ranges *v16*)) 50))
(test (equal (range-list-size (soft-dotted-ranges *v17*)) 50))
(test (equal (range-list-size (soft-dotted-ranges *v18*)) 54))

; A Han character, U+3007 IDEOGRAPHIC NUMBER ZERO, a Tangut character
; and a Nushu character are ideographic; a Hiragana letter, a Hangul
; syllable and a Latin letter are not.
(test (ideographic-p #x4E00 *v17*))
(test (ideographic-p #x3007 *v17*))
(test (ideographic-p #x17000 *v17*))
(test (ideographic-p #x1B170 *v17*))
(test (not (ideographic-p #x3042 *v17*)))
(test (not (ideographic-p #xAC00 *v17*)))
(test (not (ideographic-p #x0061 *v17*)))

(test (equal (range-list-size (ideographic-ranges *v16*)) 106477))
(test (equal (range-list-size (ideographic-ranges *v17*)) 110943))
(test (equal (range-list-size (ideographic-ranges *v18*)) 123244))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The casing contexts.

; U+0328 COMBINING OGONEK has the combining class 202: the contexts
; go past it.  U+034F COMBINING GRAPHEME JOINER has the class 0,
; and U+0300 COMBINING GRAVE ACCENT the class 230: they stop them.
(test (more-above-p '(#x0328 #x0301) *v17*))
(test (not (more-above-p '(#x034F #x0301) *v17*)))
(test (before-dot-p '(#x0328 #x0307) *v17*))
(test (not (before-dot-p '(#x0300 #x0307) *v17*)))
(test (after-soft-dotted-p '(#x0328 #x0456) *v17*))
(test (not (after-soft-dotted-p '(#x0300 #x0456) *v17*)))
(test (after-i-p '(#x0328 #x0049) *v17*))
(test (not (after-i-p '(#x034F #x0049) *v17*)))

; The condition Not_Before_Dot is true of a character that is followed
; by a letter, and false of one that is followed by U+0307.
(defconst *not-before-dot*
  (list (casing-condition (casing-context-before-dot) t)))

(test (casing-conditions-hold-p *not-before-dot* nil '(#x0061) *v17*))
(test (not (casing-conditions-hold-p *not-before-dot* nil '(#x0307) *v17*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The case conversions tailored for a language.

(defconst *lt* (casing-language-lithuanian))
(defconst *tr* (casing-language-turkish))
(defconst *az* (casing-language-azerbaijani))

; The file has fifteen lines with a language.
(test (equal (len (language-special-casings *v16*)) 15))
(test (equal (language-special-casings *v18*)
             (language-special-casings *v16*)))

; In Turkish and in Azerbaijani, DIYARBAKIR is lowercased with two
; U+0131 LATIN SMALL LETTER DOTLESS I, and the lowercase word with a
; letter i and a U+0131 is uppercased with U+0130 LATIN CAPITAL LETTER I
; WITH DOT ABOVE and a capital I.
(defconst *diyarbakir-lower*
  '(#x0064 #x0069 #x0079 #x0061 #x0072 #x0062 #x0061 #x006B #x0131 #x0072))

(test (equal (to-lowercase-for-language (ascii "DIYARBAKIR") *tr* *v17*)
             '(#x0064 #x0131 #x0079 #x0061 #x0072
               #x0062 #x0061 #x006B #x0131 #x0072)))
(test (equal (to-uppercase-for-language *diyarbakir-lower* *tr* *v17*)
             '(#x0044 #x0130 #x0059 #x0041 #x0052
               #x0042 #x0041 #x004B #x0049 #x0052)))
(test (equal (to-uppercase-for-language *diyarbakir-lower* *az* *v17*)
             (to-uppercase-for-language *diyarbakir-lower* *tr* *v17*)))
(test (equal (to-uppercase *diyarbakir-lower* *v17*)
             (ascii "DIYARBAKIR")))

; Each word of "izmir ilk" is titlecased with U+0130.
(test (equal (to-titlecase-for-language (ascii "izmir ilk") *tr* *v17*)
             '(#x0130 #x007A #x006D #x0069 #x0072 #x0020
               #x0130 #x006C #x006B)))

; The casing context Final_Sigma applies in the tailored conversions.
(test (equal (to-lowercase-for-language '(#x039F #x03A3) *tr* *v17*)
             '(#x03BF #x03C2)))

; U+FB01 LATIN SMALL LIGATURE FI has no line for Turkish: it is
; uppercased to F and I, which are lowercased to f and U+0131.
(test (equal (to-uppercase-for-language '(#xFB01) *tr* *v17*)
             '(#x0046 #x0049)))
(test (equal (to-lowercase-for-language '(#x0046 #x0049) *tr* *v17*)
             '(#x0066 #x0131)))

; In Lithuanian, a capital J with an acute accent, a capital I with an
; ogonek and a tilde, and U+0128 LATIN CAPITAL LETTER I WITH TILDE are
; lowercased with a dot above.
(test (equal (to-lowercase-for-language '(#x004A #x0301) *lt* *v17*)
             '(#x006A #x0307 #x0301)))
(test (equal (to-lowercase-for-language '(#x012E #x0303) *lt* *v17*)
             '(#x012F #x0307 #x0303)))
(test (equal (to-lowercase-for-language '(#x0128) *lt* *v17*)
             '(#x0069 #x0307 #x0303)))

; The dot above is removed in the uppercase of a letter with a soft dot,
; also with an ogonek between them; not after the letter a.
(test (equal (to-uppercase-for-language '(#x006A #x0307) *lt* *v17*)
             '(#x004A)))
(test (equal (to-uppercase-for-language '(#x0069 #x0328 #x0307 #x0301)
                                        *lt* *v17*)
             '(#x0049 #x0328 #x0301)))
(test (equal (to-uppercase-for-language '(#x0061 #x0307) *lt* *v17*)
             '(#x0041 #x0307)))

; A string without the code points that are tailored for a language
; is converted as by default.
(test (equal (tailored-code-points *tr* *v18*)
             '(#x0130 #x0307 #x0049 #x0069)))
(test (equal (to-lowercase-for-language (ascii "ABC DEF") *tr* *v18*)
             (to-lowercase (ascii "ABC DEF") *v18*)))
(test (equal (to-titlecase-for-language (ascii "abc def") *lt* *v18*)
             (to-titlecase (ascii "abc def") *v18*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The case foldings for Turkic languages.

(test (equal (to-turkic-casefold (ascii "KIZ") *v17*)
             '(#x006B #x0131 #x007A)))
(test (equal (to-casefold (ascii "KIZ") *v17*) (ascii "kiz")))
(test (equal (to-turkic-simple-casefold '(#x0130 #x0049 #x0041) *v18*)
             '(#x0069 #x0131 #x0061)))
(test (equal (to-simple-casefold '(#x0130 #x0049 #x0041) *v18*)
             '(#x0130 #x0069 #x0061)))

; U+00DF LATIN SMALL LETTER SHARP S folds as by default.
(test (equal (to-turkic-casefold '(#x00DF) *v17*) '(#x0073 #x0073)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Case detection of strings.

(test (lowercase-string-p (ascii "abc 123") *v17*))
(test (not (lowercase-string-p (ascii "aBc") *v17*)))
(test (uppercase-string-p (ascii "ABC 123") *v17*))
(test (not (uppercase-string-p (ascii "ABc") *v17*)))
(test (titlecase-string-p (ascii "Hello World") *v17*))
(test (not (titlecase-string-p (ascii "Hello world") *v17*)))
(test (not (titlecase-string-p (ascii "hello") *v17*)))

; U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE is uppercase:
; the definition is on its Normalization Form D, the letter A and a mark.
(test (uppercase-string-p '(#x00C5) *v17*))
(test (not (lowercase-string-p '(#x00C5) *v17*)))

; U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON
; is titlecase, and neither lowercase nor uppercase.
(test (titlecase-string-p '(#x01C5) *v17*))
(test (not (lowercase-string-p '(#x01C5) *v17*)))
(test (not (uppercase-string-p '(#x01C5) *v17*)))

; U+03C2 GREEK SMALL LETTER FINAL SIGMA is lowercase and not case-folded.
; U+13A0 CHEROKEE LETTER A is uppercase and case-folded;
; U+AB70 CHEROKEE SMALL LETTER A is lowercase and not case-folded.
(test (lowercase-string-p '(#x03C2) *v17*))
(test (not (casefolded-string-p '(#x03C2) *v17*)))
(test (uppercase-string-p '(#x13A0) *v17*))
(test (casefolded-string-p '(#x13A0) *v17*))
(test (lowercase-string-p '(#xAB70) *v17*))
(test (not (casefolded-string-p '(#xAB70) *v17*)))

; A Han character and a digit are not cased.
; U+00AA FEMININE ORDINAL INDICATOR has the property Cased
; and no case mapping: the string that it makes is not cased.
(test (not (cased-string-p '(#x4E00 #x0031) *v17*)))
(test (cased-p #x00AA *v17*))
(test (not (cased-string-p '(#x00AA) *v17*)))
(test (cased-string-p (ascii "a1") *v17*))

; The tests by the properties of code points.
(test (changes-when-lowercased-free-p (ascii "abc 123") *v17*))
(test (not (changes-when-lowercased-free-p (ascii "aBc") *v17*)))
(test (changes-when-casemapped-free-p '(#x4E00 #x0031 #x00AA) *v17*))
(test (not (changes-when-casefolded-free-p '(#x03C2) *v17*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The simple lowercase mapping of the simple uppercase mapping.

(test (equal (to-simple-lowercase-of-uppercase (ascii "MASSE Masse") *v17*)
             (ascii "masse masse")))

; U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE, U+0131 LATIN SMALL LETTER
; DOTLESS I and the capital I are mapped to the letter i;
; the simple case folding does not change the first two.
(test (equal (to-simple-lowercase-of-uppercase '(#x0130 #x0131 #x0049) *v17*)
             '(#x0069 #x0069 #x0069)))
(test (equal (to-simple-casefold '(#x0130 #x0131 #x0049) *v17*)
             '(#x0130 #x0131 #x0069)))

; Characters that the two map alike: U+1E9E LATIN CAPITAL LETTER SHARP S,
; U+03C2 GREEK SMALL LETTER FINAL SIGMA, U+00B5 MICRO SIGN,
; U+017F LATIN SMALL LETTER LONG S, U+212A KELVIN SIGN
; and U+0345 COMBINING GREEK YPOGEGRAMMENI.
(defconst *alike* '(#x1E9E #x03C2 #x00B5 #x017F #x212A #x0345))

(test (equal (to-simple-lowercase-of-uppercase *alike* *v17*)
             '(#x00DF #x03C3 #x03BC #x0073 #x006B #x03B9)))
(test (equal (to-simple-casefold *alike* *v17*)
             '(#x00DF #x03C3 #x03BC #x0073 #x006B #x03B9)))

; The exceptions.
(test (equal (simple-lowercase-of-uppercase-exceptions *v17*)
             '(#x0130 #x0131 #x1FD3 #x1FE3 #xFB05)))
(test (equal (simple-lowercase-of-uppercase-exceptions *v18*)
             '(#x0130 #x0131 #x1FD3 #x1FE3 #xFB05 #x1DF95)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ASCII_Hex_Digit and Hex_Digit.

; The letters f and F are hexadecimal digits and the letters g and G
; are not.  U+FF26 FULLWIDTH LATIN CAPITAL LETTER F has Hex_Digit and
; not ASCII_Hex_Digit.  U+0669 ARABIC-INDIC DIGIT NINE has neither.
(test (ascii-hex-digit-p (char-code #\f) *v17*))
(test (ascii-hex-digit-p (char-code #\F) *v17*))
(test (ascii-hex-digit-p (char-code #\7) *v17*))
(test (not (ascii-hex-digit-p (char-code #\g) *v17*)))
(test (not (ascii-hex-digit-p (char-code #\G) *v17*)))
(test (hex-digit-p (char-code #\f) *v17*))
(test (hex-digit-p #xFF26 *v17*))
(test (not (ascii-hex-digit-p #xFF26 *v17*)))
(test (not (hex-digit-p #xFF27 *v17*)))
(test (not (hex-digit-p #x0669 *v17*)))

(test (equal (range-list-size (ascii-hex-digit-ranges *v16*)) 22))
(test (equal (range-list-size (ascii-hex-digit-ranges *v18*)) 22))
(test (equal (range-list-size (hex-digit-ranges *v16*)) 44))
(test (equal (range-list-size (hex-digit-ranges *v18*)) 44))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Dash, Hyphen, Quotation_Mark, Terminal_Punctuation, Sentence_Terminal.

; U+2E3A TWO-EM DASH and U+301C WAVE DASH are dashes and not hyphens;
; U+2010 HYPHEN and U+FF0D FULLWIDTH HYPHEN-MINUS are both.
(test (dash-p #x2E3A *v17*))
(test (not (hyphen-p #x2E3A *v17*)))
(test (dash-p #x301C *v17*))
(test (dash-p #x2010 *v17*))
(test (hyphen-p #x2010 *v17*))
(test (dash-p #xFF0D *v16*))
(test (hyphen-p #xFF0D *v16*))
(test (not (dash-p (char-code #\+) *v17*)))

(test (equal (range-list-size (dash-ranges *v16*)) 31))
(test (equal (range-list-size (dash-ranges *v18*)) 31))
(test (equal (range-list-size (hyphen-ranges *v16*)) 11))
(test (equal (range-list-size (hyphen-ranges *v18*)) 11))

; U+00AB LEFT-POINTING DOUBLE ANGLE QUOTATION MARK,
; U+201C LEFT DOUBLE QUOTATION MARK and U+300C LEFT CORNER BRACKET
; are quotation marks; U+0060 GRAVE ACCENT is not.
(test (quotation-mark-p #x00AB *v17*))
(test (quotation-mark-p #x201C *v17*))
(test (quotation-mark-p #x300C *v17*))
(test (quotation-mark-p (char-code #\") *v17*))
(test (not (quotation-mark-p #x0060 *v17*)))

(test (equal (range-list-size (quotation-mark-ranges *v16*)) 30))
(test (equal (range-list-size (quotation-mark-ranges *v18*)) 30))

; The semicolon, the colon and U+061B ARABIC SEMICOLON end a textual
; unit and not a sentence; the exclamation mark and U+3002 IDEOGRAPHIC
; FULL STOP end a sentence.
(test (terminal-punctuation-p (char-code #\;) *v17*))
(test (not (sentence-terminal-p (char-code #\;) *v17*)))
(test (terminal-punctuation-p (char-code #\:) *v17*))
(test (not (sentence-terminal-p (char-code #\:) *v17*)))
(test (terminal-punctuation-p #x061B *v17*))
(test (not (sentence-terminal-p #x061B *v17*)))
(test (terminal-punctuation-p (char-code #\!) *v17*))
(test (sentence-terminal-p (char-code #\!) *v17*))
(test (terminal-punctuation-p #x3002 *v17*))
(test (sentence-terminal-p #x3002 *v17*))
(test (not (terminal-punctuation-p (char-code #\-) *v17*)))

; U+2E61 INVERTED WIGGLY EXCLAMATION MARK is added in Unicode 18.0.0.
(test (not (sentence-terminal-p #x2E61 *v17*)))
(test (sentence-terminal-p #x2E61 *v18*))
(test (terminal-punctuation-p #x2E61 *v18*))

(test (equal (range-list-size (terminal-punctuation-ranges *v16*)) 291))
(test (equal (range-list-size (terminal-punctuation-ranges *v17*)) 291))
(test (equal (range-list-size (terminal-punctuation-ranges *v18*)) 293))
(test (equal (range-list-size (sentence-terminal-ranges *v16*)) 170))
(test (equal (range-list-size (sentence-terminal-ranges *v17*)) 170))
(test (equal (range-list-size (sentence-terminal-ranges *v18*)) 172))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Diacritic and Extender.

; U+00B4 ACUTE ACCENT, U+02B0 MODIFIER LETTER SMALL H,
; U+0301 COMBINING ACUTE ACCENT and U+0F3E TIBETAN SIGN YAR TSHES
; are diacritics.  U+3005 IDEOGRAPHIC ITERATION MARK and
; U+0640 ARABIC TATWEEL are extenders.  U+00B7 MIDDLE DOT and
; U+02D0 MODIFIER LETTER TRIANGULAR COLON are both.
(test (diacritic-p #x00B4 *v17*))
(test (diacritic-p #x02B0 *v17*))
(test (diacritic-p #x0301 *v17*))
(test (diacritic-p #x0F3E *v17*))
(test (not (extender-p #x0301 *v17*)))
(test (extender-p #x3005 *v17*))
(test (extender-p #x0640 *v17*))
(test (not (diacritic-p #x0640 *v17*)))
(test (diacritic-p #x00B7 *v17*))
(test (extender-p #x00B7 *v17*))
(test (diacritic-p #x02D0 *v16*))
(test (extender-p #x02D0 *v16*))
(test (not (diacritic-p (char-code #\a) *v17*)))
(test (not (extender-p (char-code #\a) *v17*)))

; U+05A2 HEBREW ACCENT ATNAH HAFUKH is assigned in the three versions,
; and it is a diacritic from Unicode 17.0.0 on.
(test (assigned-p #x05A2 *v16*))
(test (not (diacritic-p #x05A2 *v16*)))
(test (diacritic-p #x05A2 *v17*))
(test (diacritic-p #x05A2 *v18*))

; U+11DD9 TOLONG SIKI SIGN SELA is added in Unicode 17.0.0.
(test (not (extender-p #x11DD9 *v16*)))
(test (extender-p #x11DD9 *v17*))

(test (equal (range-list-size (diacritic-ranges *v16*)) 1178))
(test (equal (range-list-size (diacritic-ranges *v17*)) 1247))
(test (equal (range-list-size (diacritic-ranges *v18*)) 1334))
(test (equal (range-list-size (extender-ranges *v16*)) 59))
(test (equal (range-list-size (extender-ranges *v17*)) 62))
(test (equal (range-list-size (extender-ranges *v18*)) 63))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Math and Other_Math.

; U+2044 FRACTION SLASH and U+2118 SCRIPT CAPITAL P are mathematical
; symbols.  U+23B4 TOP SQUARE BRACKET and U+1D7CE MATHEMATICAL BOLD
; DIGIT ZERO have Other_Math.
(test (math-p #x2044 *v17*))
(test (not (other-math-p #x2044 *v17*)))
(test (math-p #x2118 *v17*))
(test (other-math-p #x23B4 *v17*))
(test (math-p #x23B4 *v17*))
(test (other-math-p #x1D7CE *v17*))
(test (math-p #x1D7CE *v17*))
(test (math-p (char-code #\=) *v17*))
(test (math-p (char-code #\^) *v17*))
(test (not (math-p (char-code #\x) *v17*)))
(test (not (math-p (char-code #\%) *v17*)))

(test (equal (range-list-size (math-ranges *v16*)) 2312))
(test (equal (range-list-size (math-ranges *v17*)) 2322))
(test (equal (range-list-size (math-ranges *v18*)) 2384))
(test (equal (range-list-size (other-math-ranges *v16*)) 1362))
(test (equal (range-list-size (other-math-ranges *v17*)) 1362))
(test (equal (range-list-size (other-math-ranges *v18*)) 1379))

; The derivation, on some code points.
(test (equal (math-p #x2044 *v18*)
             (or (equal (code-point-general-category #x2044 *v18*)
                        (general-category-math-symbol))
                 (other-math-p #x2044 *v18*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Other_Default_Ignorable_Code_Point.

; U+115F HANGUL CHOSEONG FILLER and the unassigned U+2065 have it;
; U+200D ZERO WIDTH JOINER, a format character, does not,
; and it has Default_Ignorable_Code_Point.
(test (other-default-ignorable-p #x115F *v17*))
(test (other-default-ignorable-p #x2065 *v17*))
(test (default-ignorable-p #x2065 *v17*))
(test (not (other-default-ignorable-p #x200D *v17*)))
(test (default-ignorable-p #x200D *v17*))

(test (equal (range-list-size (other-default-ignorable-ranges *v16*)) 3776))
(test (equal (range-list-size (other-default-ignorable-ranges *v18*)) 3776))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Grapheme_Base.

; U+1100 HANGUL CHOSEONG KIYEOK, the Hangul syllable U+AC00 and
; U+1F600 GRINNING FACE have it.  U+200D ZERO WIDTH JOINER,
; U+0301 COMBINING ACUTE ACCENT, U+2029 PARAGRAPH SEPARATOR,
; the noncharacter U+FFFF and U+0085, a control, do not.
(test (grapheme-base-p #x1100 *v17*))
(test (grapheme-base-p #xAC00 *v17*))
(test (grapheme-base-p #x1F600 *v17*))
(test (grapheme-base-p #x3000 *v17*))
(test (not (grapheme-base-p #x200D *v17*)))
(test (not (grapheme-base-p #x0301 *v17*)))
(test (not (grapheme-base-p #x2029 *v17*)))
(test (not (grapheme-base-p #xFFFF *v17*)))
(test (not (grapheme-base-p #x0085 *v17*)))

; U+2E60 WIGGLY EXCLAMATION MARK is added in Unicode 18.0.0.
(test (not (grapheme-base-p #x2E60 *v17*)))
(test (grapheme-base-p #x2E60 *v18*))

(test (equal (range-list-size (grapheme-base-ranges *v16*)) 152730))
(test (equal (range-list-size (grapheme-base-ranges *v17*)) 157494))
(test (equal (range-list-size (grapheme-base-ranges *v18*)) 170464))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Unified_Ideograph, Radical and the IDS operators.

; U+4E00 and U+20000 are unified ideographs.  U+F900 CJK COMPATIBILITY
; IDEOGRAPH-F900, U+3007 IDEOGRAPHIC NUMBER ZERO and the Tangut
; character U+17000 are ideographic and not unified.
; U+FA0E CJK COMPATIBILITY IDEOGRAPH-FA0E is unified.
(test (unified-ideograph-p #x4E00 *v17*))
(test (unified-ideograph-p #x20000 *v17*))
(test (ideographic-p #xF900 *v17*))
(test (not (unified-ideograph-p #xF900 *v17*)))
(test (not (unified-ideograph-p #x3007 *v17*)))
(test (not (unified-ideograph-p #x17000 *v17*)))
(test (unified-ideograph-p #xFA0E *v17*))

(test (equal (range-list-size (unified-ideograph-ranges *v16*)) 97680))
(test (equal (range-list-size (unified-ideograph-ranges *v17*)) 101996))
(test (equal (range-list-size (unified-ideograph-ranges *v18*)) 101997))

; U+2ECF CJK RADICAL CITY and U+2FD5 KANGXI RADICAL FLUTE are radicals.
(test (radical-p #x2ECF *v17*))
(test (radical-p #x2FD5 *v17*))
(test (not (radical-p #x2FD6 *v17*)))
(test (not (ideographic-p #x2ECF *v17*)))

(test (equal (range-list-size (radical-ranges *v16*)) 329))
(test (equal (range-list-size (radical-ranges *v18*)) 329))

; The operators: U+2FFF is unary, U+2FF1 and U+2FFB are binary,
; and U+2FF3 is trinary.
(test (ids-unary-operator-p #x2FFF *v17*))
(test (ids-binary-operator-p #x2FF1 *v17*))
(test (ids-binary-operator-p #x2FFB *v17*))
(test (ids-trinary-operator-p #x2FF3 *v17*))
(test (not (ids-binary-operator-p #x2FF3 *v17*)))
(test (not (ids-trinary-operator-p #x2FF1 *v17*)))
(test (not (ids-unary-operator-p #x2FF0 *v17*)))

(test (equal (range-list-size (ids-unary-operator-ranges *v18*)) 2))
(test (equal (range-list-size (ids-binary-operator-ranges *v18*)) 13))
(test (equal (range-list-size (ids-trinary-operator-ranges *v18*)) 2))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Logical_Order_Exception and Modifier_Combining_Mark.

; U+0E44 THAI CHARACTER SARA AI MAIMALAI and U+AABC TAI VIET VOWEL AY
; have the first; U+0E45 THAI CHARACTER LAKKHANGYAO does not.
(test (logical-order-exception-p #x0E44 *v17*))
(test (logical-order-exception-p #xAABC *v17*))
(test (not (logical-order-exception-p #x0E45 *v17*)))

(test (equal (range-list-size (logical-order-exception-ranges *v16*)) 19))
(test (equal (range-list-size (logical-order-exception-ranges *v18*)) 19))

; U+0655 ARABIC HAMZA BELOW and U+08D3 ARABIC SMALL LOW WAW have the
; second; U+0650 ARABIC KASRA does not.  U+10EF4 ARABIC SMALL LOW NOON
; WITH FATHA is added in Unicode 18.0.0.
(test (modifier-combining-mark-p #x0655 *v17*))
(test (modifier-combining-mark-p #x08D3 *v17*))
(test (not (modifier-combining-mark-p #x0650 *v17*)))
(test (not (modifier-combining-mark-p #x10EF4 *v17*)))
(test (modifier-combining-mark-p #x10EF4 *v18*))

(test (equal (range-list-size (modifier-combining-mark-ranges *v16*)) 14))
(test (equal (range-list-size (modifier-combining-mark-ranges *v17*)) 14))
(test (equal (range-list-size (modifier-combining-mark-ranges *v18*)) 17))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Joining_Group.

; U+0628 ARABIC LETTER BEH and U+062A ARABIC LETTER TEH are in the
; group Beh, which has 27 code points in every supported version;
; U+0640 ARABIC TATWEEL is in no group.
(test (equal (code-point-joining-group #x0628 *v16*) (joining-group-beh)))
(test (equal (code-point-joining-group #x062A *v17*) (joining-group-beh)))
(test (equal (code-point-joining-group #x0640 *v18*)
             (joining-group-no-joining-group)))
(test (equal (joining-group-name (code-point-joining-group #x06C3 *v18*))
             "Teh_Marbuta_Goal"))
(test (equal (range-list-size (joining-group-ranges (joining-group-beh) *v16*))
             27))
(test (equal (range-list-size (joining-group-ranges (joining-group-beh) *v18*))
             27))
(test (equal (range-list-size (joining-group-ranges (joining-group-alef) *v17*))
             29))
(test (equal (range-list-size (joining-group-ranges (joining-group-lam) *v17*))
             8))

; The group Thin_Noon has a code point from Unicode 17.0.0 on,
; and the group Crown_Ain from Unicode 18.0.0 on.
(test (equal (joining-group-ranges (joining-group-thin-noon) *v16*) nil))
(test (equal (range-list-size
              (joining-group-ranges (joining-group-thin-noon) *v17*))
             1))
(test (equal (joining-group-ranges (joining-group-crown-ain) *v17*) nil))
(test (equal (range-list-size
              (joining-group-ranges (joining-group-crown-ain) *v18*))
             2))

; The number of the code points that are in no group.
(test (equal (range-list-size
              (joining-group-ranges (joining-group-no-joining-group) *v16*))
             1113759))
(test (equal (range-list-size
              (joining-group-ranges (joining-group-no-joining-group) *v17*))
             1113756))
(test (equal (range-list-size
              (joining-group-ranges (joining-group-no-joining-group) *v18*))
             1113734))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Line_Break.

(test (equal (code-point-line-break (char-code #\a) *v16*) (line-break-al)))
(test (equal (code-point-line-break (char-code #\() *v17*) (line-break-op)))
(test (equal (code-point-line-break (char-code #\Space) *v18*)
             (line-break-sp)))
(test (equal (line-break-name (code-point-line-break #x000A *v18*)) "LF"))
(test (equal (line-break-long-name (code-point-line-break #x000A *v18*))
             "Line_Feed"))

; U+2010 HYPHEN is BA in Unicode 16.0.0; the class HH is new in 17.0.0.
(test (equal (code-point-line-break #x2010 *v16*) (line-break-ba)))
(test (equal (code-point-line-break #x2010 *v17*) (line-break-hh)))
(test (equal (line-break-ranges (line-break-hh) *v16*) nil))
(test (equal (range-list-size (line-break-ranges (line-break-hh) *v17*)) 11))
(test (equal (range-list-size (line-break-ranges (line-break-hh) *v18*)) 10))

; The numbers of the code points of three classes.
(test (equal (range-list-size (line-break-ranges (line-break-al) *v16*))
             26679))
(test (equal (range-list-size (line-break-ranges (line-break-al) *v17*))
             26954))
(test (equal (range-list-size (line-break-ranges (line-break-al) *v18*))
             27601))
(test (equal (range-list-size (line-break-ranges (line-break-id) *v16*))
             172421))
(test (equal (range-list-size (line-break-ranges (line-break-id) *v17*))
             172561))
(test (equal (range-list-size (line-break-ranges (line-break-id) *v18*))
             173515))
(test (equal (range-list-size (line-break-ranges (line-break-xx) *v16*))
             895121))
(test (equal (range-list-size (line-break-ranges (line-break-xx) *v17*))
             894650))
(test (equal (range-list-size (line-break-ranges (line-break-xx) *v18*))
             893002))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Vertical_Orientation.

(test (equal (code-point-vertical-orientation (char-code #\a) *v16*)
             (vertical-orientation-rotated)))
(test (equal (code-point-vertical-orientation #x3042 *v17*)
             (vertical-orientation-upright)))
(test (equal (vertical-orientation-name
              (code-point-vertical-orientation #x3001 *v18*))
             "Tu"))
(test (equal (vertical-orientation-name
              (code-point-vertical-orientation #x300C *v18*))
             "Tr"))

; A grapheme cluster with an enclosing mark is upright.
(test (equal (vertical-orientation-of-cluster (list (char-code #\a) #x20DD)
                                              *v18*)
             (vertical-orientation-upright)))
(test (equal (vertical-orientation-of-cluster (list (char-code #\a) #x0301)
                                              *v18*)
             (vertical-orientation-rotated)))

; The numbers of the code points of the four values.
(test (equal (range-list-size
              (vertical-orientation-ranges (vertical-orientation-upright)
                                           *v16*))
             331308))
(test (equal (range-list-size
              (vertical-orientation-ranges (vertical-orientation-upright)
                                           *v17*))
             331486))
(test (equal (range-list-size
              (vertical-orientation-ranges (vertical-orientation-upright)
                                           *v18*))
             332511))
(test (equal (range-list-size
              (vertical-orientation-ranges (vertical-orientation-rotated)
                                           *v18*))
             781387))
(test (equal (range-list-size
              (vertical-orientation-ranges
               (vertical-orientation-transformed-upright) *v16*))
             148))
(test (equal (range-list-size
              (vertical-orientation-ranges
               (vertical-orientation-transformed-upright) *v18*))
             163))
(test (equal (range-list-size
              (vertical-orientation-ranges
               (vertical-orientation-transformed-rotated) *v16*))
             47))
(test (equal (range-list-size
              (vertical-orientation-ranges
               (vertical-orientation-transformed-rotated) *v18*))
             51))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Grapheme_Link.

(test (grapheme-link-p #x094D *v16*))
(test (not (grapheme-link-p #x093C *v16*)))
(test (equal (range-list-size (grapheme-link-ranges *v16*)) 69))
(test (equal (range-list-size (grapheme-link-ranges *v17*)) 69))
(test (equal (range-list-size (grapheme-link-ranges *v18*)) 69))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The properties Case_Sensitive and Segment_Starter of ICU.

; The letter a and U+0307 COMBINING DOT ABOVE are case sensitive;
; a digit and U+0303 COMBINING TILDE are not.
(test (case-sensitive-p (char-code #\a) *v16*))
(test (case-sensitive-p #x0307 *v17*))
(test (not (case-sensitive-p (char-code #\0) *v18*)))
(test (not (case-sensitive-p #x0303 *v18*)))
(test (equal (case-mapping-changes (char-code #\a) *v18*)
             (list #x61 #x41 #x61 #x41 #x61 #x41 #x61 #x41 #x61)))
(test (equal (case-mapping-changes #x00DF *v18*)
             (list #xDF #xDF #xDF #xDF #xDF #x53 #x53 #xDF #x53 #x73
                   #x73 #x73)))

; The numbers of the case sensitive code points.
(test (equal (tmap::size (case-sensitive-witness-map *v16*)) 2992))
(test (equal (tmap::size (case-sensitive-witness-map *v17*)) 3048))
(test (equal (tmap::size (case-sensitive-witness-map *v18*)) 3089))

; The letter a and the Hangul syllable U+AC00 are segment starters;
; the Hangul vowel U+1161 and U+0301 COMBINING ACUTE ACCENT are not.
(test (segment-starter-p (char-code #\a) *v16*))
(test (segment-starter-p #xAC00 *v17*))
(test (not (segment-starter-p #x1161 *v18*)))
(test (not (segment-starter-p #x0301 *v18*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The properties NFD_Inert, NFC_Inert, NFKD_Inert and NFKC_Inert of ICU.

; The space is inert under the four forms; the letter A composes with a
; mark after it; U+00A0 NO-BREAK SPACE has a compatibility decomposition;
; the Hangul syllable U+AC01 has a canonical decomposition, and nothing
; composes with it.
(test (and (nfd-inert-p #x20 *v16*) (nfc-inert-p #x20 *v16*)
           (nfkd-inert-p #x20 *v16*) (nfkc-inert-p #x20 *v16*)))
(test (and (nfd-inert-p #x41 *v17*) (not (nfc-inert-p #x41 *v17*))
           (nfkd-inert-p #x41 *v17*) (not (nfkc-inert-p #x41 *v17*))))
(test (and (nfd-inert-p #xA0 *v18*) (nfc-inert-p #xA0 *v18*)
           (not (nfkd-inert-p #xA0 *v18*)) (not (nfkc-inert-p #xA0 *v18*))))
(test (and (not (nfd-inert-p #xAC01 *v18*)) (nfc-inert-p #xAC01 *v18*)
           (not (nfkd-inert-p #xAC01 *v18*)) (nfkc-inert-p #xAC01 *v18*)))

; The code points whose quick check value is `maybe'.
(test (equal (len (nfc-quick-check-maybe-code-points *v16*)) 132))
(test (equal (len (nfc-quick-check-maybe-code-points *v18*)) 132))
(test (equal (nfc-quick-check-maybe-code-points *v18*)
             (nfkc-quick-check-maybe-code-points *v18*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Age.

; The letter A is from Unicode 1.1; U+20AC EURO SIGN and U+FFFC OBJECT
; REPLACEMENT CHARACTER are the two code points of Unicode 2.1
; (UAX #44, Section 5.14, has the first as its example).
(test (equal (code-point-age (char-code #\A) *v16*) (age-v1-1)))
(test (equal (code-point-age #x20AC *v17*) (age-v2-1)))
(test (equal (age-ranges (age-v2-1) *v18*)
             (list (range #x20AC #x20AC) (range #xFFFC #xFFFC))))
(test (equal (age-name (code-point-age #x0220 *v18*)) "3.2"))
(test (equal (age-name (code-point-age #x1F600 *v18*)) "6.1"))

; The surrogates, the Hangul syllables and the last noncharacter have the
; age 2.0; the noncharacters from U+FDD0 on have 3.1, and U+FFFE has 1.1.
(test (equal (code-point-age #xD800 *v16*) (age-v2-0)))
(test (equal (code-point-age #xAC00 *v16*) (age-v2-0)))
(test (equal (code-point-age #x10FFFF *v16*) (age-v2-0)))
(test (equal (code-point-age #xFDD0 *v16*) (age-v3-1)))
(test (equal (code-point-age #xFFFE *v16*) (age-v1-1)))

; U+0378 is reserved in every supported version.
(test (equal (code-point-age #x0378 *v18*) (age-unassigned)))
(test (equal (age-name (code-point-age #x0378 *v18*)) "NA"))

; The numbers of the code points of some values.
(test (equal (range-list-size (age-ranges (age-v1-1) *v16*)) 33979))
(test (equal (range-list-size (age-ranges (age-v16-0) *v16*)) 5185))
(test (equal (range-list-size (age-ranges (age-v17-0) *v16*)) 0))
(test (equal (range-list-size (age-ranges (age-v17-0) *v17*)) 4803))
(test (equal (range-list-size (age-ranges (age-v17-0) *v18*)) 4803))
(test (equal (range-list-size (age-ranges (age-v18-0) *v18*)) 13007))
(test (equal (range-list-size (age-ranges (age-unassigned) *v16*)) 819467))
(test (equal (range-list-size (age-ranges (age-unassigned) *v17*)) 814664))
(test (equal (range-list-size (age-ranges (age-unassigned) *v18*)) 801657))

; The order of the values, and the code points of a version or before it.
(test (age<= (age-v2-1) (age-v3-0)))
(test (age<= (age-v9-0) (age-v10-0)))
(test (age<= (age-v12-0) (age-v12-1)))
(test (not (age<= (age-v3-0) (age-v2-1))))
(test (not (age<= (age-unassigned) (age-v18-0))))
(test (not (age<= (age-v1-1) (age-unassigned))))
(test (age-at-most-p #x20AC (age-v2-1) *v16*))
(test (age-at-most-p #x20AC (age-v3-0) *v16*))
(test (not (age-at-most-p #x20AC (age-v2-0) *v16*)))
(test (not (age-at-most-p #x0378 (age-v18-0) *v18*)))
(test (equal (range-list-size (age-at-most-ranges (age-v3-0) *v18*))
             188809))
(test (equal (range-list-size (age-at-most-ranges (age-v16-0) *v18*))
             294645))
(test (equal (age-at-most-ranges (age-unassigned) *v18*) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Indic_Positional_Category.

; Four vowel signs of Devanagari, on the four sides of the consonant.
(test (equal (code-point-indic-positional-category #x093F *v16*)
             (indic-positional-category-left)))
(test (equal (code-point-indic-positional-category #x0940 *v16*)
             (indic-positional-category-right)))
(test (equal (code-point-indic-positional-category #x0941 *v17*)
             (indic-positional-category-bottom)))
(test (equal (code-point-indic-positional-category #x0947 *v18*)
             (indic-positional-category-top)))

; U+09CB BENGALI VOWEL SIGN O has a part on each side of the consonant, and
; U+0F73 TIBETAN VOWEL SIGN II a part above it and a part below it.
(test (equal (indic-positional-category-name
              (code-point-indic-positional-category #x09CB *v18*))
             "Left_And_Right"))
(test (equal (indic-positional-category-name
              (code-point-indic-positional-category #x0F73 *v18*))
             "Top_And_Bottom"))

; U+0E40 THAI CHARACTER SARA E is stored before its consonant.
(test (equal (code-point-indic-positional-category #x0E40 *v18*)
             (indic-positional-category-visual-order-left)))
(test (logical-order-exception-p #x0E40 *v18*))

; The letter a has no position.
(test (equal (indic-positional-category-name
              (code-point-indic-positional-category (char-code #\a) *v18*))
             "NA"))

; The numbers of the code points of some values.
(test (equal (range-list-size
              (indic-positional-category-ranges
               (indic-positional-category-right) *v16*))
             313))
(test (equal (range-list-size
              (indic-positional-category-ranges
               (indic-positional-category-right) *v17*))
             316))
(test (equal (range-list-size
              (indic-positional-category-ranges
               (indic-positional-category-top) *v16*))
             445))
(test (equal (range-list-size
              (indic-positional-category-ranges
               (indic-positional-category-top) *v18*))
             450))
(test (equal (range-list-size
              (indic-positional-category-ranges
               (indic-positional-category-visual-order-left) *v18*))
             19))
(test (equal (range-list-size
              (indic-positional-category-ranges
               (indic-positional-category-overstruck) *v18*))
             10))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; CESU-8.

(test (equal (cesu-8-encode '(#x4D #x61 #xF0000))
             '(#x4D #x61 #xED #xAE #x80 #xED #xB0 #x80)))
(test (equal (cesu-8-encode '(#x0000 #x007F #x0080 #x07FF #x0800 #xFFFF))
             '(#x00 #x7F #xC2 #x80 #xDF #xBF #xE0 #xA0 #x80 #xEF #xBF #xBF)))
(test (equal (cesu-8-encode '(#x10000 #x10FFFF))
             '(#xED #xA0 #x80 #xED #xB0 #x80 #xED #xAF #xBF #xED #xBF #xBF)))
(test (mv-let (ok svs)
        (cesu-8-decode '(#x4D #x61 #xED #xAE #x80 #xED #xB0 #x80))
        (and ok (equal svs '(#x4D #x61 #xF0000)))))
(test (cesu-8-well-formed-p '(#xED #xA0 #x80 #xED #xB0 #x80)))
(test (not (cesu-8-well-formed-p '(#xF0 #x90 #x80 #x80)))) ; UTF-8 of U+10000
(test (not (cesu-8-well-formed-p '(#xED #xA0 #x80)))) ; one surrogate
(test (not (cesu-8-well-formed-p '(#xED #xB0 #x80 #xED #xA0 #x80))))
(test (not (cesu-8-well-formed-p '(#xC0 #x80)))) ; not the shortest form
(test (not (cesu-8-well-formed-p '(#xE0 #x9F #xBF))))
(test (not (cesu-8-well-formed-p '(#xE2 #x82)))) ; cut short
(test (not (utf-8-well-formed-p '(#xED #xA0 #x80 #xED #xB0 #x80))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The code point boundaries of UTF-8.

; U+0061, U+00E9, U+20AC and U+1F600: 1, 2, 3 and 4 bytes.
(defconst *boundaries-bytes*
  '(#x61 #xC3 #xA9 #xE2 #x82 #xAC #xF0 #x9F #x98 #x80))

(test (equal (acl2::ustring=>utf8 '(#x61 #xE9 #x20AC #x1F600))
             *boundaries-bytes*))
(test (equal (utf-8-code-point-offsets '(#x61 #xE9 #x20AC #x1F600) 0)
             '(0 1 3 6 10)))
(test (utf-8-code-point-boundary-p 0 *boundaries-bytes*))
(test (utf-8-code-point-boundary-p 1 *boundaries-bytes*))
(test (not (utf-8-code-point-boundary-p 2 *boundaries-bytes*)))
(test (utf-8-code-point-boundary-p 3 *boundaries-bytes*))
(test (not (utf-8-code-point-boundary-p 4 *boundaries-bytes*)))
(test (not (utf-8-code-point-boundary-p 5 *boundaries-bytes*)))
(test (utf-8-code-point-boundary-p 6 *boundaries-bytes*))
(test (not (utf-8-code-point-boundary-p 7 *boundaries-bytes*)))
(test (not (utf-8-code-point-boundary-p 9 *boundaries-bytes*)))
(test (utf-8-code-point-boundary-p 10 *boundaries-bytes*))
(test (not (utf-8-code-point-boundary-p 11 *boundaries-bytes*)))
(test (utf-8-code-point-boundary-p 0 nil))
(test (not (utf-8-code-point-boundary-p 1 nil)))
; In ill-formed bytes, no offset after the first error is a boundary.
(test (utf-8-code-point-boundary-p 1 '(#x61 #xFF #x62)))
(test (not (utf-8-code-point-boundary-p 2 '(#x61 #xFF #x62))))
(test (not (utf-8-code-point-boundary-p 3 '(#x61 #xFF #x62))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The code points that are escaped.

(test (escaped-code-point-p #x0000 *v17*))
(test (escaped-code-point-p #x001F *v17*))
(test (not (escaped-code-point-p #x0020 *v17*)))
(test (not (escaped-code-point-p #x007E *v17*)))
(test (escaped-code-point-p #x007F *v17*))
(test (escaped-code-point-p #x00A0 *v17*)) ; NO-BREAK SPACE
(test (not (escaped-code-point-p #x00A1 *v17*)))
(test (escaped-code-point-p #x00AD *v17*)) ; SOFT HYPHEN
(test (escaped-code-point-p #x0300 *v17*))
(test (not (escaped-code-point-p #x0903 *v17*))) ; a spacing mark
(test (not (escaped-code-point-p #x115F *v17*))) ; HANGUL CHOSEONG FILLER
(test (escaped-code-point-p #x2028 *v17*)) ; LINE SEPARATOR
(test (escaped-code-point-p #x3000 *v17*)) ; IDEOGRAPHIC SPACE
(test (escaped-code-point-p #xD800 *v17*))
(test (escaped-code-point-p #xE000 *v17*))
(test (escaped-code-point-p #xFF9E *v17*))
(test (escaped-code-point-p #xFFFE *v17*))
(test (not (escaped-code-point-p #x1F600 *v17*)))
(test (escaped-code-point-p #x10FFFF *v17*))
; The scalar values that are escaped: all but the surrogates.
(test (equal (range-list-size
              (ranges-difference (escaped-code-point-ranges *v17*)
                                 (list (range #xD800 #xDFFF))))
             954586))
; A code point that Unicode 17.0.0 assigns.
(test (escaped-code-point-p #x088F *v16*))
(test (not (escaped-code-point-p #x088F *v17*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lines of a paragraph, for the Unicode Bidirectional Algorithm.

; U+0061, a space, U+05D0, a space, U+05D1.
(defconst *lines-text* '(#x61 #x20 #x5D0 #x20 #x5D1))

(test (equal (bidi-levels-of-line *lines-text* *ltr* 0 5 *v17*)
             (bidi-levels *lines-text* *ltr* *v17*)))
(test (equal (bidi-display-order-of-line *lines-text* *ltr* 0 5 *v17*)
             (bidi-display-order *lines-text* *ltr* *v17*)))
(test (equal (bidi-levels-of-line *lines-text* *ltr* 0 4 *v17*)
             '(0 0 1 0)))
(test (equal (bidi-display-order-of-line *lines-text* *ltr* 0 4 *v17*)
             '(0 1 2 3)))
(test (equal (bidi-display-order-of-line *lines-text* *ltr* 4 5 *v17*)
             '(4)))
(test (equal (bidi-display-order-of-line *lines-text* *ltr* 2 5 *v17*)
             '(4 3 2)))
(test (equal (bidi-levels-of-line *lines-text* *rtl* 0 2 *v17*)
             '(2 1)))
(test (equal (bidi-display-order-of-line *lines-text* *rtl* 0 2 *v17*)
             '(1 0)))
(test (equal (bidi-levels-of-line *lines-text* *ltr* 3 3 *v17*) nil))
; A line of a text that the crate unicode-bidi 0.3.18 resolves otherwise
; (see the README): a, U+05D0, LRI, x, PDI, [, b, ] from right to left.
(test (equal (bidi-levels '(#x61 #x5D0 #x2066 #x78 #x2069 #x5B #x62 #x5D)
                          *rtl* *v17*)
             '(2 1 1 2 1 1 2 1)))
(test (equal (bidi-levels '(#x5D0 #x61 #x2066 #x78 #x2069 #x5B #x62 #x5D)
                          *rtl* *v17*)
             '(1 2 2 2 2 2 2 2)))
