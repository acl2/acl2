; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the identifiers of UAX #31:
; the identifier syntax and its profiles, immutable identifiers,
; white space and syntax, operators, hashtags,
; and the comparison of identifiers.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../identifier-syntax")
(include-book "../identifier-profiles")
(include-book "../immutable-identifiers")
(include-book "../whitespace-and-syntax")
(include-book "../hashtag-identifiers")
(include-book "../identifier-comparison")
(include-book "../identifier-case-closure")
(include-book "../identifier-closure")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro test (form)
  `(assert-event ,form))

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

(defconst *v16* (version-v16.0.0))
(defconst *v17* (version-v17.0.0))
(defconst *v18* (version-v18.0.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The identifier syntax, for classes that are easy to read:
; Start is a to z, Continue is a to z and 0 to 9, Medial is the hyphen.

(defconst *letters* (list (range #x61 #x7A)))

(defconst *letters-and-digits* (list (range #x30 #x39) (range #x61 #x7A)))

(defconst *hyphen* (list (range #x2D #x2D)))

(defconst *classes*
  (make-identifier-classes :start *letters*
                           :continue *letters-and-digits*
                           :medial *hyphen*))

; a1, a-1, a-b-c and a.

(test (identifier-syntax-p '(#x61 #x31) *classes*))
(test (identifier-syntax-p '(#x61 #x2D #x31) *classes*))
(test (identifier-syntax-p '(#x61 #x2D #x62 #x2D #x63) *classes*))
(test (identifier-syntax-p '(#x61) *classes*))

; Not identifiers: the empty list, 1a, -a, a-, a--b and a followed by a space.

(test (not (identifier-syntax-p nil *classes*)))
(test (not (identifier-syntax-p '(#x31 #x61) *classes*)))
(test (not (identifier-syntax-p '(#x2D #x61) *classes*)))
(test (not (identifier-syntax-p '(#x61 #x2D) *classes*)))
(test (not (identifier-syntax-p '(#x61 #x2D #x2D #x62) *classes*)))
(test (not (identifier-syntax-p '(#x61 #x20) *classes*)))

; What can follow the first code point.

(test (identifier-continuation-p nil *letters-and-digits* *hyphen*))
(test (identifier-continuation-p '(#x31 #x32) *letters-and-digits* *hyphen*))
(test (identifier-continuation-p '(#x2D #x31) *letters-and-digits* *hyphen*))
(test (not (identifier-continuation-p '(#x2D) *letters-and-digits* *hyphen*)))
(test (not (identifier-continuation-p '(#x31 #x2D)
                                      *letters-and-digits* *hyphen*)))
(test (not (identifier-continuation-p '(#x2D #x2D #x31)
                                      *letters-and-digits* *hyphen*)))

; Without Medial, the syntax is a Start and then Continue.

(test (identifier-continuation-p '(#x31 #x61) *letters-and-digits* nil))
(test (not (identifier-continuation-p '(#x2D #x31) *letters-and-digits* nil)))

; Classes within classes.

(test (identifier-classes-within-p
       (make-identifier-classes :start *letters*
                                :continue *letters*
                                :medial nil)
       *classes*))
(test (not (identifier-classes-within-p
            *classes*
            (make-identifier-classes :start *letters*
                                     :continue *letters*
                                     :medial nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The identifiers of ID_Start and ID_Continue.

(assert-in-all-versions (id-identifier-p '(#x61 #x31 #x5F) ver))
(assert-in-all-versions (not (id-identifier-p '(#x31 #x61) ver)))
(assert-in-all-versions (not (id-identifier-p nil ver)))

; U+037A GREEK YPOGEGRAMMENI has ID_Start and not XID_Start.

(assert-in-all-versions (id-identifier-p '(#x037A) ver))
(assert-in-all-versions (not (xid-identifier-p '(#x037A) ver)))

; U+2118 SCRIPT CAPITAL P has Other_ID_Start.

(assert-in-all-versions (id-identifier-p '(#x2118) ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The default classes and the classes of ID_Start and ID_Continue.

(assert-in-all-versions
 (identifier-syntax-p '(#x61 #x31) (default-identifier-classes ver)))
(assert-in-all-versions
 (not (identifier-syntax-p '(#x037A) (default-identifier-classes ver))))
(assert-in-all-versions
 (identifier-syntax-p '(#x037A) (id-identifier-classes ver)))
(assert-in-all-versions
 (not (identifier-classes->medial (default-identifier-classes ver))))

; Adding to classes and removing from them.

(test (identifier-syntax-p
       '(#x5F #x61 #x2E #x61)
       (identifier-classes-add *classes*
                               (list (range #x5F #x5F))
                               nil
                               (list (range #x2E #x2E)))))
(test (not (identifier-syntax-p '(#x5F #x61) *classes*)))
(test (not (identifier-syntax-p
            '(#x61 #x31)
            (identifier-classes-remove *classes*
                                       nil
                                       (list (range #x30 #x39))
                                       nil))))
(test (not (identifier-syntax-p
            '(#x61 #x2D #x61)
            (identifier-classes-remove *classes* nil nil *hyphen*))))

; The optional characters.

(test (equal (range-list-size (optional-start-ranges)) 2))
(test (equal (range-list-size (optional-medial-ranges)) 11))
(test (equal (range-list-size (optional-continue-ranges)) 1))
(test (optional-start-p #x24))
(test (optional-start-p #x5F))
(test (not (optional-start-p #x2D)))
(test (optional-medial-p #x27))
(test (optional-medial-p #x2D))
(test (optional-medial-p #x30A0))
(test (not (optional-medial-p #x30FB)))
(test (not (optional-medial-p #x5F)))
(test (optional-continue-p #x05F3))
(test (not (optional-continue-p #x05F4)))
(test (not (optional-continue-p #x5F)))

; The profile adds Table 3 to Start and to Continue,
; Table 3b to Continue and Table 3a to Medial: x$ and x_ and x, U+05F3.

(assert-in-all-versions
 (b* ((classes (optional-characters-profile (default-identifier-classes ver))))
   (and (identifier-syntax-p '(#x78 #x24) classes)
        (identifier-syntax-p '(#x5F #x78 #x5F) classes)
        (identifier-syntax-p '(#x78 #x05F3) classes)
        (not (identifier-syntax-p '(#x05F3 #x78) classes)))))

; can't, x-y and $x are identifiers of the profile; x- and -x are not;
; none of them is a default identifier.

(assert-in-all-versions
 (b* ((classes (optional-characters-profile (default-identifier-classes ver))))
   (and (identifier-syntax-p '(#x63 #x61 #x6E #x27 #x74) classes)
        (identifier-syntax-p '(#x78 #x2D #x79) classes)
        (identifier-syntax-p '(#x24 #x78) classes)
        (not (identifier-syntax-p '(#x78 #x2D) classes))
        (not (identifier-syntax-p '(#x2D #x78) classes)))))
(assert-in-all-versions
 (and (not (xid-identifier-p '(#x63 #x61 #x6E #x27 #x74) ver))
      (not (xid-identifier-p '(#x78 #x2D #x79) ver))
      (not (xid-identifier-p '(#x24 #x78) ver))))

; The Mathematical Compatibility Notation Profile:
; U+2207 NABLA can start an identifier,
; and U+00B2 SUPERSCRIPT TWO can continue one.

(assert-in-all-versions
 (b* ((classes (mathematical-compatibility-notation-profile
                (default-identifier-classes ver)
                ver)))
   (and (identifier-syntax-p '(#x2207 #x66) classes)
        (identifier-syntax-p '(#x78 #xB2) classes)
        (not (identifier-syntax-p '(#xB2 #x78) classes)))))
(assert-in-all-versions
 (and (not (xid-identifier-p '(#x2207 #x66) ver))
      (not (xid-identifier-p '(#x78 #xB2) ver))))

; The Default Ignorable Exclusion Profile:
; a, U+200D ZERO WIDTH JOINER, b is a default identifier,
; and so is U+3164 HANGUL FILLER; the profile excludes both.

(assert-in-all-versions
 (b* ((classes (default-ignorable-exclusion-profile
                 (default-identifier-classes ver)
                 ver)))
   (and (xid-identifier-p '(#x61 #x200D #x62) ver)
        (not (identifier-syntax-p '(#x61 #x200D #x62) classes))
        (xid-identifier-p '(#x3164) ver)
        (not (identifier-syntax-p '(#x3164) classes))
        (identifier-syntax-p '(#x61 #x62) classes))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Immutable identifiers.

; A letter, an emoji, and U+0378, which is not assigned in these versions.

(assert-in-all-versions (immutable-identifier-code-point-p #x61 ver))
(assert-in-all-versions (immutable-identifier-code-point-p #x1F600 ver))
(assert-in-all-versions (immutable-identifier-code-point-p #x0378 ver))

; Not allowed: Pattern_White_Space, Pattern_Syntax, private use,
; a surrogate, a control and a noncharacter.

(assert-in-all-versions (not (immutable-identifier-code-point-p #x20 ver)))
(assert-in-all-versions (not (immutable-identifier-code-point-p #x2B ver)))
(assert-in-all-versions (not (immutable-identifier-code-point-p #xE000 ver)))
(assert-in-all-versions (not (immutable-identifier-code-point-p #xD800 ver)))
(assert-in-all-versions (not (immutable-identifier-code-point-p #x00 ver)))
(assert-in-all-versions (not (immutable-identifier-code-point-p #xFFFE ver)))

(assert-in-all-versions (immutable-identifier-p '(#x1F600 #x0378 #x31) ver))
(assert-in-all-versions (immutable-identifier-p '(#x31) ver))
(assert-in-all-versions (not (immutable-identifier-p nil ver)))
(assert-in-all-versions (not (immutable-identifier-p '(#x61 #x20) ver)))
(assert-in-all-versions
 (immutable-identifier-code-point-listp '(#x61 #x62) ver))
(assert-in-all-versions (immutable-identifier-code-point-listp nil ver))

(assert-in-all-versions
 (equal (range-list-size (immutable-identifier-ranges ver)) 971700))
(assert-in-all-versions
 (identifier-syntax-p '(#x1F600 #x0378) (immutable-identifier-classes ver)))
(assert-in-all-versions
 (not (identifier-syntax-p '(#x61 #x2B) (immutable-identifier-classes ver))))

; The name characters of XML.

(test (equal (len (xml-name-char-ranges)) 22))
(test (equal (range-list-size (xml-name-char-ranges)) 971633))
(test (code-point-in-ranges-p #x3A (xml-name-char-ranges)))
(test (code-point-in-ranges-p #x2D (xml-name-char-ranges)))
(test (code-point-in-ranges-p #xB7 (xml-name-char-ranges)))
(test (not (code-point-in-ranges-p #x20 (xml-name-char-ranges))))
(test (not (code-point-in-ranges-p #xD7 (xml-name-char-ranges))))
(test (not (code-point-in-ranges-p #xAA (xml-name-char-ranges))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; White space and syntax.

(test (end-of-line-character-p #x0A))
(test (end-of-line-character-p #x0B))
(test (end-of-line-character-p #x0C))
(test (end-of-line-character-p #x0D))
(test (end-of-line-character-p #x85))
(test (end-of-line-character-p #x2028))
(test (end-of-line-character-p #x2029))
(test (not (end-of-line-character-p #x20)))
(test (not (end-of-line-character-p #x09)))

(test (white-space-class-p (white-space-class-end-of-line)))
(test (white-space-class-option-p nil))
(test (white-space-class-option-p (white-space-class-horizontal-space)))

(assert-in-all-versions
 (equal (pattern-white-space-class #x0A ver)
        (white-space-class-end-of-line)))
(assert-in-all-versions
 (equal (pattern-white-space-class #x200E ver)
        (white-space-class-ignorable-format-control)))
(assert-in-all-versions
 (equal (pattern-white-space-class #x200F ver)
        (white-space-class-ignorable-format-control)))
(assert-in-all-versions
 (equal (pattern-white-space-class #x20 ver)
        (white-space-class-horizontal-space)))
(assert-in-all-versions
 (equal (pattern-white-space-class #x09 ver)
        (white-space-class-horizontal-space)))

; A letter, and U+00A0 NO-BREAK SPACE, which does not have Pattern_White_Space.

(assert-in-all-versions (not (pattern-white-space-class #x61 ver)))
(assert-in-all-versions (not (pattern-white-space-class #xA0 ver)))

; The three sets of UAX31-R3b.

(assert-in-all-versions
 (lexical-sets-disjoint-p (default-identifier-classes ver)
                          (pattern-white-space-ranges ver)
                          (pattern-syntax-ranges ver)))

; With the hyphen as Medial, the sets are not disjoint.

(assert-in-all-versions
 (not (lexical-sets-disjoint-p
       (optional-characters-profile (default-identifier-classes ver))
       (pattern-white-space-ranges ver)
       (pattern-syntax-ranges ver))))

; U+2202 PARTIAL DIFFERENTIAL is taken out of the characters of syntax
; for the Mathematical Compatibility Notation Profile; the plus sign is not.

(assert-in-all-versions
 (b* ((syntax (mathematical-compatibility-notation-syntax-ranges ver)))
   (and (not (code-point-in-ranges-p #x2202 syntax))
        (not (code-point-in-ranges-p #x2207 syntax))
        (not (code-point-in-ranges-p #x221E syntax))
        (code-point-in-ranges-p #x2B syntax))))
(assert-in-all-versions
 (lexical-sets-disjoint-p
  (mathematical-compatibility-notation-profile (default-identifier-classes ver)
                                               ver)
  (pattern-white-space-ranges ver)
  (mathematical-compatibility-notation-syntax-ranges ver)))
(assert-in-all-versions
 (not (lexical-sets-disjoint-p
       (mathematical-compatibility-notation-profile
        (default-identifier-classes ver)
        ver)
       (pattern-white-space-ranges ver)
       (pattern-syntax-ranges ver))))

; Operators: +, += and + followed by U+0301 COMBINING ACUTE ACCENT.

(assert-in-all-versions (operator-identifier-p '(#x2B) ver))
(assert-in-all-versions (operator-identifier-p '(#x2B #x3D) ver))
(assert-in-all-versions (operator-identifier-p '(#x2B #x0301) ver))

; Not operators: the empty list, a letter, a mark alone, + followed by a,
; and U+242A, which has Pattern_Syntax and is not assigned.

(assert-in-all-versions (not (operator-identifier-p nil ver)))
(assert-in-all-versions (not (operator-identifier-p '(#x61) ver)))
(assert-in-all-versions (not (operator-identifier-p '(#x0301) ver)))
(assert-in-all-versions (not (operator-identifier-p '(#x2B #x61) ver)))
(assert-in-all-versions (not (operator-identifier-p '(#x242A) ver)))
(assert-in-all-versions (pattern-syntax-p #x242A ver))

; The classes of the operators grow with the versions.

(test (equal (range-list-size
              (identifier-classes->start (operator-identifier-classes *v16*)))
             2680))
(test (equal (range-list-size
              (identifier-classes->start (operator-identifier-classes *v17*)))
             2681))
(test (equal (range-list-size
              (identifier-classes->start (operator-identifier-classes *v18*)))
             2685))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Hashtag identifiers.

(test (equal (range-list-size (hashtag-start-ranges)) 3))

; #a1, #a-b, #a+b, #_ and # alone;
; # followed by U+1F600 GRINNING FACE;
; U+FF03 FULLWIDTH NUMBER SIGN followed by a.

(assert-in-all-versions (hashtag-identifier-p '(#x23 #x61 #x31) ver))
(assert-in-all-versions (hashtag-identifier-p '(#x23 #x61 #x2D #x62) ver))
(assert-in-all-versions (hashtag-identifier-p '(#x23 #x61 #x2B #x62) ver))
(assert-in-all-versions (hashtag-identifier-p '(#x23 #x5F) ver))
(assert-in-all-versions (hashtag-identifier-p '(#x23) ver))
(assert-in-all-versions (hashtag-identifier-p '(#x23 #x1F600) ver))
(assert-in-all-versions (hashtag-identifier-p '(#xFF03 #x61) ver))

; Not hashtag identifiers: a, ##, #a#, #a b and the empty list.

(assert-in-all-versions (not (hashtag-identifier-p '(#x61) ver)))
(assert-in-all-versions (not (hashtag-identifier-p '(#x23 #x23) ver)))
(assert-in-all-versions (not (hashtag-identifier-p '(#x23 #x61 #x23) ver)))
(assert-in-all-versions
 (not (hashtag-identifier-p '(#x23 #x61 #x20 #x62) ver)))
(assert-in-all-versions (not (hashtag-identifier-p nil ver)))
(assert-in-all-versions
 (not (identifier-classes->medial (hashtag-identifier-classes ver))))

; # followed by U+2605 BLACK STAR is a hashtag identifier in 16.0.0,
; where the star has Extended_Pictographic, and not in the later versions.

(test (hashtag-identifier-p '(#x23 #x2605) *v16*))
(test (not (hashtag-identifier-p '(#x23 #x2605) *v17*)))
(test (not (hashtag-identifier-p '(#x23 #x2605) *v18*)))

; #AbC and #abc match; so do #a and U+FF03 followed by a; #a and #b do not.

(assert-in-all-versions
 (hashtag-identifiers-match-p '(#x23 #x41 #x62 #x43) '(#x23 #x61 #x62 #x63)
                              ver))
(assert-in-all-versions
 (hashtag-identifiers-match-p '(#x23 #x61) '(#xFF03 #x61) ver))
(assert-in-all-versions
 (not (hashtag-identifiers-match-p '(#x23 #x61) '(#x23 #x62) ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The comparison of identifiers.

(defconst *nfc* (normalization-form-nfc))
(defconst *nfd* (normalization-form-nfd))
(defconst *nfkc* (normalization-form-nfkc))
(defconst *nfkd* (normalization-form-nfkd))
(defconst *simple* (case-folding-kind-simple))
(defconst *full* (case-folding-kind-full))

(test (normalization-form-p *nfkc*))
(test (equal (normalization-form-kind *nfkd*) :nfkd))
(test (case-folding-kind-p *simple*))
(test (equal (case-folding-kind-kind *full*) :full))

; U+00E1 LATIN SMALL LETTER A WITH ACUTE in the four forms.

(assert-in-all-versions
 (equal (to-normalization-form '(#xE1) *nfc* ver) '(#xE1)))
(assert-in-all-versions
 (equal (to-normalization-form '(#xE1) *nfd* ver) '(#x61 #x0301)))
(assert-in-all-versions
 (equal (to-normalization-form '(#xE1) *nfkc* ver) '(#xE1)))
(assert-in-all-versions
 (equal (to-normalization-form '(#xE1) *nfkd* ver) '(#x61 #x0301)))

; U+FB01 LATIN SMALL LIGATURE FI in the four forms.

(assert-in-all-versions
 (equal (to-normalization-form '(#xFB01) *nfc* ver) '(#xFB01)))
(assert-in-all-versions
 (equal (to-normalization-form '(#xFB01) *nfd* ver) '(#xFB01)))
(assert-in-all-versions
 (equal (to-normalization-form '(#xFB01) *nfkc* ver) '(#x66 #x69)))
(assert-in-all-versions
 (equal (to-normalization-form '(#xFB01) *nfkd* ver) '(#x66 #x69)))

(assert-in-all-versions (in-normalization-form-p '(#xE1) *nfc* ver))
(assert-in-all-versions (not (in-normalization-form-p '(#xE1) *nfd* ver)))
(assert-in-all-versions (in-normalization-form-p '(#x61 #x0301) *nfd* ver))
(assert-in-all-versions
 (not (in-normalization-form-p '(#x61 #x0301) *nfc* ver)))
(assert-in-all-versions (in-normalization-form-p '(#xFB01) *nfc* ver))
(assert-in-all-versions (not (in-normalization-form-p '(#xFB01) *nfkc* ver)))
(assert-in-all-versions (not (in-normalization-form-p '(#xFB01) *nfkd* ver)))

; U+00DF LATIN SMALL LETTER SHARP S in the two case foldings.

(assert-in-all-versions
 (equal (to-case-folded-form '(#x41 #xDF) *simple* ver) '(#x61 #xDF)))
(assert-in-all-versions
 (equal (to-case-folded-form '(#x41 #xDF) *full* ver) '(#x61 #x73 #x73)))
(assert-in-all-versions (in-case-folded-form-p '(#x61 #xDF) *simple* ver))
(assert-in-all-versions (not (in-case-folded-form-p '(#x61 #xDF) *full* ver)))
(assert-in-all-versions (not (in-case-folded-form-p '(#x41) *simple* ver)))
(assert-in-all-versions (in-case-folded-form-p nil *full* ver))

; UAX31-R4.

(assert-in-all-versions
 (equivalent-normalized-identifiers-p '(#xE1) '(#x61 #x0301) *nfc* ver))
(assert-in-all-versions
 (equivalent-normalized-identifiers-p '(#xE1) '(#x61 #x0301) *nfkd* ver))
(assert-in-all-versions
 (equivalent-normalized-identifiers-p '(#xFB01) '(#x66 #x69) *nfkc* ver))
(assert-in-all-versions
 (not (equivalent-normalized-identifiers-p '(#xFB01) '(#x66 #x69) *nfc* ver)))
(assert-in-all-versions
 (not (equivalent-normalized-identifiers-p '(#x61) '(#x41) *nfkc* ver)))

; UAX31-R5.

(assert-in-all-versions
 (equivalent-case-insensitive-identifiers-p '(#x41 #x62) '(#x61 #x42)
                                            *simple* ver))
(assert-in-all-versions
 (equivalent-case-insensitive-identifiers-p '(#xDF) '(#x73 #x73) *full* ver))
(assert-in-all-versions
 (not (equivalent-case-insensitive-identifiers-p '(#xDF) '(#x73 #x73)
                                                 *simple* ver)))
(assert-in-all-versions
 (not (equivalent-case-insensitive-identifiers-p '(#xE1) '(#x61 #x0301)
                                                 *full* ver)))

; UAX31-R6.

(assert-in-all-versions
 (filtered-normalized-identifier-p '(#xE1) (default-identifier-classes ver)
                                   *nfc* ver))
(assert-in-all-versions
 (not (filtered-normalized-identifier-p '(#x61 #x0301)
                                        (default-identifier-classes ver)
                                        *nfc* ver)))
(assert-in-all-versions
 (not (filtered-normalized-identifier-p '(#x31 #x61)
                                        (default-identifier-classes ver)
                                        *nfc* ver)))

; UAX31-R7.  U+01F0 LATIN SMALL LETTER J WITH CARON
; is one of the 24 code points that full case folding changes
; and that do not have Changes_When_Casefolded.

(assert-in-all-versions
 (filtered-case-insensitive-identifier-p '(#x61 #x62)
                                         (default-identifier-classes ver)
                                         *full* ver))
(assert-in-all-versions
 (not (filtered-case-insensitive-identifier-p '(#x41 #x62)
                                              (default-identifier-classes ver)
                                              *full* ver)))
(assert-in-all-versions
 (not (filtered-case-insensitive-identifier-p '(#x01F0)
                                              (default-identifier-classes ver)
                                              *full* ver)))
(assert-in-all-versions
 (filtered-case-insensitive-identifier-p '(#x01F0)
                                         (default-identifier-classes ver)
                                         *simple* ver))
(assert-in-all-versions (not (changes-when-casefolded-p #x01F0 ver)))
(test (equal (len (changes-when-casefolded-exceptions)) 24))
(test (no-duplicatesp-equal (changes-when-casefolded-exceptions)))
(test (member-equal #x01F0 (changes-when-casefolded-exceptions)))
(test (not (member-equal #xDF (changes-when-casefolded-exceptions))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The closure of the default identifiers under the case operations.
; The uppercase of U+00DF is SS; U+03A3 GREEK CAPITAL LETTER SIGMA
; at the end of a word has the lowercase U+03C2.

(assert-in-all-versions
 (equal (to-uppercase '(#x61 #xDF) ver) '(#x41 #x53 #x53)))
(assert-in-all-versions (xid-identifier-p (to-uppercase '(#x61 #xDF) ver) ver))
(assert-in-all-versions
 (equal (to-lowercase '(#x0391 #x03A3) ver) '(#x03B1 #x03C2)))
(assert-in-all-versions
 (xid-identifier-p (to-lowercase '(#x0391 #x03A3) ver) ver))
(assert-in-all-versions
 (xid-identifier-p (to-casefold '(#x0391 #x03A3) ver) ver))

; U+0345 COMBINING GREEK YPOGEGRAMMENI is not an identifier;
; its uppercase and its case folding are.

(assert-in-all-versions (not (xid-identifier-p '(#x0345) ver)))
(assert-in-all-versions (xid-identifier-p (to-uppercase '(#x0345) ver) ver))
(assert-in-all-versions (xid-identifier-p (to-casefold '(#x0345) ver) ver))
(assert-in-all-versions
 (not (xid-identifier-p (to-lowercase '(#x0345) ver) ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The examples of UAX #31, Table 8: a followed by U+2460 CIRCLED DIGIT ONE
; is not an identifier, and its Normalization Form KC, which is a1, is one.

(test (equal (range-list-size (reverse-closure-example-ranges)) 193))
(assert-in-all-versions (not (xid-identifier-p '(#x61 #x2460) ver)))
(assert-in-all-versions (equal (nfkc '(#x61 #x2460) ver) '(#x61 #x31)))
(assert-in-all-versions (xid-identifier-p (nfkc '(#x61 #x2460) ver) ver))
(assert-in-all-versions (not (xid-identifier-p (nfc '(#x61 #x2460) ver) ver)))
