; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the parts of UTS #18 (Unicode Regular Expressions)
; that are in the library:
; the compatibility properties of Annex C, the simple word characters,
; the simple loose matches, and the newline sequences and logical lines.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../compatibility-properties")
(include-book "../simple-loose-matches")
(include-book "../line-boundaries")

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

(defconst *standard* (compatibility-variant-standard))
(defconst *posix* (compatibility-variant-posix))

(defconst *alpha* (compatibility-property-alpha))
(defconst *lower* (compatibility-property-lower))
(defconst *upper* (compatibility-property-upper))
(defconst *punct* (compatibility-property-punct))
(defconst *digit* (compatibility-property-digit))
(defconst *xdigit* (compatibility-property-xdigit))
(defconst *alnum* (compatibility-property-alnum))
(defconst *space* (compatibility-property-space))
(defconst *blank* (compatibility-property-blank))
(defconst *cntrl* (compatibility-property-cntrl))
(defconst *graph* (compatibility-property-graph))
(defconst *print* (compatibility-property-print))
(defconst *word* (compatibility-property-word))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The number of code points of each compatibility property,
; in the three versions.
; These numbers were computed from the files of the Unicode Character Database
; with a script that is not part of the library.

(defun sizes (property variant)
  (declare (xargs :guard (and (compatibility-property-p property)
                              (compatibility-variant-p variant))))
  (list (range-list-size
         (compatibility-property-ranges property variant (version-v16.0.0)))
        (range-list-size
         (compatibility-property-ranges property variant (version-v17.0.0)))
        (range-list-size
         (compatibility-property-ranges property variant (version-v18.0.0)))))

(test (equal (sizes *alpha* *standard*) '(142759 147421 160254)))
(test (equal (sizes *lower* *standard*) '(2569 2595 2740)))
(test (equal (sizes *upper* *standard*) '(1978 2006 2026)))
(test (equal (sizes *punct* *standard*) '(855 856 860)))
(test (equal (sizes *digit* *standard*) '(760 770 770)))
(test (equal (sizes *xdigit* *standard*) '(784 794 794)))
(test (equal (sizes *alnum* *standard*) '(143519 148191 161024)))
(test (equal (sizes *space* *standard*) '(25 25 25)))
(test (equal (sizes *blank* *standard*) '(18 18 18)))
(test (equal (sizes *cntrl* *standard*) '(65 65 65)))
(test (equal (sizes *graph* *standard*) '(292447 297250 310257)))
(test (equal (sizes *print* *standard*) '(292464 297267 310274)))
(test (equal (sizes *word* *standard*) '(144667 149366 162226)))

(test (equal (sizes *alpha* *posix*) '(142759 147421 160254)))
(test (equal (sizes *lower* *posix*) '(2569 2595 2740)))
(test (equal (sizes *upper* *posix*) '(1978 2006 2026)))
(test (equal (sizes *punct* *posix*) '(9239 9343 9490)))
(test (equal (sizes *digit* *posix*) '(10 10 10)))
(test (equal (sizes *xdigit* *posix*) '(22 22 22)))
(test (equal (sizes *alnum* *posix*) '(142769 147431 160264)))
(test (equal (sizes *space* *posix*) '(25 25 25)))
(test (equal (sizes *blank* *posix*) '(18 18 18)))
(test (equal (sizes *cntrl* *posix*) '(65 65 65)))
(test (equal (sizes *graph* *posix*) '(292447 297250 310257)))
(test (equal (sizes *print* *posix*) '(292464 297267 310274)))
(test (equal (sizes *word* *posix*) '(144667 149366 162226)))

; The ranges of three properties.

(assert-in-all-versions
 (equal (compatibility-property-ranges *cntrl* *standard* ver)
        (list (range #x0000 #x001F)
              (range #x007F #x009F))))

(assert-in-all-versions
 (equal (compatibility-property-ranges *digit* *posix* ver)
        (list (range #x0030 #x0039))))

(assert-in-all-versions
 (equal (compatibility-property-ranges *xdigit* *posix* ver)
        (list (range #x0030 #x0039)
              (range #x0041 #x0046)
              (range #x0061 #x0066))))

(assert-in-all-versions
 (equal (compatibility-property-ranges *blank* *standard* ver)
        (list (range #x0009 #x0009)
              (range #x0020 #x0020)
              (range #x00A0 #x00A0)
              (range #x1680 #x1680)
              (range #x2000 #x200A)
              (range #x202F #x202F)
              (range #x205F #x205F)
              (range #x3000 #x3000))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ASCII characters of the properties.

(test (equal (compatibility-property-ascii-ranges *alpha* *posix*)
             (list (range #x41 #x5A) (range #x61 #x7A))))
(test (equal (compatibility-property-ascii-ranges *space* *standard*)
             (list (range #x09 #x0D) (range #x20 #x20))))
(test (equal (compatibility-property-ascii-ranges *word* *standard*)
             (list (range #x30 #x39)
                   (range #x41 #x5A)
                   (range #x5F #x5F)
                   (range #x61 #x7A))))
(test (equal (range-list-size
              (compatibility-property-ascii-ranges *print* *posix*))
             95))
(test (equal (range-list-size
              (compatibility-property-ascii-ranges *graph* *posix*))
             94))
(test (equal (range-list-size
              (compatibility-property-ascii-ranges *alnum* *posix*))
             62))
(test (equal (range-list-size
              (compatibility-property-ascii-ranges *punct* *posix*))
             32))
(test (equal (range-list-size
              (compatibility-property-ascii-ranges *punct* *standard*))
             23))

(assert-in-all-versions
 (equal (ranges-intersection
         (compatibility-property-ranges *print* *standard* ver)
         (list (range #x00 #x7F)))
        (compatibility-property-ascii-ranges *print* *standard*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Code points and their properties.

(defmacro has (cp property variant)
  `(assert-in-all-versions
    (has-compatibility-property-p ,cp ,property ,variant ver)))

(defmacro has-not (cp property variant)
  `(assert-in-all-versions
    (not (has-compatibility-property-p ,cp ,property ,variant ver))))

; The letter a.

(has #x0061 *alpha* *standard*)
(has #x0061 *lower* *standard*)
(has-not #x0061 *upper* *standard*)
(has #x0061 *xdigit* *standard*)
(has #x0061 *xdigit* *posix*)
(has #x0061 *alnum* *posix*)
(has #x0061 *graph* *standard*)
(has #x0061 *print* *standard*)
(has #x0061 *word* *standard*)
(has-not #x0061 *punct* *posix*)

; The letter g is not a hexadecimal digit.

(has-not #x0067 *xdigit* *standard*)
(has-not #x0067 *xdigit* *posix*)

; U+00DF LATIN SMALL LETTER SHARP S and U+01C5, a titlecase letter.

(has #x00DF *lower* *standard*)
(has-not #x01C5 *lower* *standard*)
(has-not #x01C5 *upper* *standard*)
(has #x01C5 *alpha* *standard*)

; U+0660 ARABIC-INDIC DIGIT ZERO: a digit in the standard variant only.

(has #x0660 *digit* *standard*)
(has-not #x0660 *digit* *posix*)
(has #x0660 *xdigit* *standard*)
(has-not #x0660 *xdigit* *posix*)
(has #x0660 *alnum* *standard*)
(has-not #x0660 *alnum* *posix*)
(has #x0660 *word* *posix*)

; U+FF10 FULLWIDTH DIGIT ZERO and U+FF21 FULLWIDTH LATIN CAPITAL LETTER A.

(has #xFF10 *digit* *standard*)
(has #xFF21 *xdigit* *standard*)
(has-not #xFF21 *xdigit* *posix*)
(has-not #xFF27 *xdigit* *standard*)

; U+00B2 SUPERSCRIPT TWO is a number that is not a decimal digit.

(has-not #x00B2 *digit* *standard*)
(has-not #x00B2 *alnum* *standard*)
(has-not #x00B2 *word* *standard*)
(has #x00B2 *graph* *standard*)

; U+0021 EXCLAMATION MARK and U+002B PLUS SIGN:
; the second is a symbol, which is punctuation in the POSIX variant only.

(has #x0021 *punct* *standard*)
(has #x0021 *punct* *posix*)
(has-not #x002B *punct* *standard*)
(has #x002B *punct* *posix*)
(has #x20AC *punct* *posix*)     ; EURO SIGN
(has-not #x20AC *punct* *standard*)

; U+24B6 CIRCLED LATIN CAPITAL LETTER A is a symbol that is alphabetic.

(has #x24B6 *alpha* *standard*)
(has-not #x24B6 *punct* *posix*)
(has-not #x24B6 *punct* *standard*)

; U+005F LOW LINE is connector punctuation.

(has #x005F *punct* *standard*)
(has #x005F *word* *standard*)
(has-not #x005F *alnum* *standard*)

; Spaces.

(has #x0020 *space* *standard*)
(has #x0020 *blank* *standard*)
(has #x0020 *print* *standard*)
(has-not #x0020 *graph* *standard*)
(has-not #x0020 *punct* *posix*)
(has #x0009 *space* *standard*)
(has #x0009 *blank* *standard*)
(has #x0009 *cntrl* *standard*)
(has-not #x0009 *print* *standard*)
(has #x000A *space* *standard*)
(has-not #x000A *blank* *standard*)
(has #x2028 *space* *standard*)
(has-not #x2028 *blank* *standard*)
(has-not #x2028 *print* *standard*)
(has-not #x2028 *graph* *standard*)
(has #x3000 *blank* *standard*)  ; IDEOGRAPHIC SPACE
(has #x3000 *print* *standard*)
(has-not #x200B *space* *standard*) ; ZERO WIDTH SPACE is a format character
(has #x200B *graph* *standard*)

; Control characters.

(has #x0000 *cntrl* *standard*)
(has #x007F *cntrl* *standard*)
(has #x0085 *cntrl* *standard*)
(has #x0085 *space* *standard*)
(has-not #x00A0 *cntrl* *standard*)
(has-not #x0000 *graph* *standard*)
(has-not #x0000 *print* *standard*)

; A surrogate, a private use code point, a noncharacter,
; and a code point that is not assigned in any of the versions.

(has-not #xD800 *graph* *standard*)
(has-not #xD800 *print* *standard*)
(has #xE000 *graph* *standard*)
(has #xE000 *print* *standard*)
(has-not #xFFFF *graph* *standard*)
(has-not #x0378 *graph* *standard*)
(has-not #x0378 *print* *standard*)
(has-not #x0378 *alpha* *standard*)

; Marks and join controls are word characters.

(has #x0301 *word* *standard*)   ; COMBINING ACUTE ACCENT
(has-not #x0301 *alpha* *standard*)
(has #x20DD *word* *standard*)   ; COMBINING ENCLOSING CIRCLE
(has #x200C *word* *standard*)
(has #x200D *word* *standard*)
(has-not #x200D *alnum* *standard*)
(has-not #x002D *word* *standard*) ; HYPHEN-MINUS
(has-not #x00B7 *word* *standard*) ; MIDDLE DOT

; U+0345 COMBINING GREEK YPOGEGRAMMENI is a mark that is alphabetic.

(has #x0345 *alpha* *standard*)
(has #x0345 *lower* *standard*)

; A code point assigned in Unicode 17.0.0:
; U+088F ARABIC LETTER NOON WITH RING ABOVE.

(test (not (has-compatibility-property-p #x088F *alpha* *standard* *v16*)))
(test (not (has-compatibility-property-p #x088F *graph* *standard* *v16*)))
(test (has-compatibility-property-p #x088F *alpha* *standard* *v17*))
(test (has-compatibility-property-p #x088F *graph* *standard* *v17*))
(test (has-compatibility-property-p #x088F *word* *posix* *v18*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The relations that POSIX requires between its classes.

(test (compatibility-properties-exclusive-p *upper* *digit*))
(test (compatibility-properties-exclusive-p *digit* *upper*))
(test (compatibility-properties-exclusive-p *cntrl* *print*))
(test (compatibility-properties-exclusive-p *space* *graph*))
(test (compatibility-properties-exclusive-p *punct* *alpha*))
(test (not (compatibility-properties-exclusive-p *upper* *lower*)))
(test (not (compatibility-properties-exclusive-p *space* *cntrl*)))
(test (not (compatibility-properties-exclusive-p *space* *print*)))
(test (not (compatibility-properties-exclusive-p *alpha* *alpha*)))
(test (not (compatibility-properties-exclusive-p *word* *cntrl*)))

(test (compatibility-property-included-p *upper* *alpha*))
(test (compatibility-property-included-p *digit* *xdigit*))
(test (compatibility-property-included-p *blank* *space*))
(test (compatibility-property-included-p *graph* *print*))
(test (compatibility-property-included-p *punct* *graph*))
(test (not (compatibility-property-included-p *alpha* *upper*)))
(test (not (compatibility-property-included-p *blank* *print*)))
(test (not (compatibility-property-included-p *alnum* *graph*)))
(test (not (compatibility-property-included-p *alnum* *word*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The simple word characters.

(assert-in-all-versions (simple-word-character-p #x0061 ver))
(assert-in-all-versions (simple-word-character-p #x0039 ver))
(assert-in-all-versions (simple-word-character-p #x0660 ver))
(assert-in-all-versions (simple-word-character-p #x200C ver))
(assert-in-all-versions (simple-word-character-p #x200D ver))
(assert-in-all-versions (simple-word-character-p #x0345 ver))
(assert-in-all-versions (not (simple-word-character-p #x0301 ver)))
(assert-in-all-versions (not (simple-word-character-p #x005F ver)))
(assert-in-all-versions (not (simple-word-character-p #x0020 ver)))
(assert-in-all-versions (not (simple-word-character-p #x00B2 ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Code points that match without regard to case.

(assert-in-all-versions
 (equal (simple-case-equivalents #x006B ver) '(#x006B #x004B #x212A)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x004B ver) '(#x006B #x004B #x212A)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x212A ver) '(#x006B #x004B #x212A)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x0073 ver) '(#x0073 #x0053 #x017F)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x03B8 ver) '(#x03B8 #x0398 #x03D1 #x03F4)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x0442 ver) '(#x0442 #x0422 #x1C84 #x1C85)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x01C5 ver) '(#x01C6 #x01C4 #x01C5)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x0031 ver) '(#x0031)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x0130 ver) '(#x0130)))
(assert-in-all-versions
 (equal (simple-case-equivalents #x0131 ver) '(#x0131)))

(assert-in-all-versions (simple-case-equivalent-p #x0041 #x0061 ver))
(assert-in-all-versions (simple-case-equivalent-p #x03C2 #x03A3 ver))
(assert-in-all-versions (simple-case-equivalent-p #x1E9E #x00DF ver))
(assert-in-all-versions (not (simple-case-equivalent-p #x0049 #x0131 ver)))
(assert-in-all-versions (not (simple-case-equivalent-p #x0069 #x0130 ver)))
(assert-in-all-versions (not (simple-case-equivalent-p #x0041 #x0042 ver)))

; U+A7DC, a capital letter assigned in Unicode 16.0.0,
; and U+A7CE, one assigned in Unicode 17.0.0.

(assert-in-all-versions
 (equal (simple-case-equivalents #xA7DC ver) '(#x019B #xA7DC)))
(test (equal (simple-case-equivalents #xA7CE *v16*) '(#xA7CE)))
(test (equal (simple-case-equivalents #xA7CE *v17*) '(#xA7CF #xA7CE)))

; U+00DF LATIN SMALL LETTER SHARP S matches its capital letter U+1E9E,
; and in Unicode 18.0.0 also
; U+1DF95 LATIN SMALL LIGATURE LONG S WITH DESCENDER S,
; which is assigned in that version.

(test (equal (simple-case-equivalents #x00DF *v16*) '(#x00DF #x1E9E)))
(test (equal (simple-case-equivalents #x00DF *v17*) '(#x00DF #x1E9E)))
(test (equal (simple-case-equivalents #x00DF *v18*)
             '(#x00DF #x1E9E #x1DF95)))
(test (not (simple-case-equivalent-p #x1DF95 #x1E9E *v17*)))
(test (simple-case-equivalent-p #x1DF95 #x1E9E *v18*))

; The code points that match another one.

(test (equal (len (simple-case-variants *v16*)) 2938))
(test (equal (len (simple-case-variants *v17*)) 2994))
(test (equal (len (simple-case-variants *v18*)) 3035))
(assert-in-all-versions
 (equal (take 4 (simple-case-variants ver)) '(#x0041 #x0042 #x0043 #x0044)))
(assert-in-all-versions
 (and (member-equal #x212A (simple-case-variants ver))
      (not (member-equal #x0130 (simple-case-variants ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Sets of code points and their closure under case.

; The set of a to z: its closure adds A to Z,
; U+017F LATIN SMALL LETTER LONG S and U+212A KELVIN SIGN.

(defconst *a-to-z* (list (range #x0061 #x007A)))

(assert-in-all-versions
 (equal (ranges-simple-case-closure *a-to-z* ver)
        (list (range #x0041 #x005A)
              (range #x0061 #x007A)
              (range #x017F #x017F)
              (range #x212A #x212A))))

(assert-in-all-versions (not (simple-case-closed-p *a-to-z* ver)))

(assert-in-all-versions
 (simple-case-closed-p (ranges-simple-case-closure *a-to-z* ver) ver))

(assert-in-all-versions
 (and (simple-case-match-in-ranges-p #x004B *a-to-z* ver)
      (simple-case-match-in-ranges-p #x212A *a-to-z* ver)
      (simple-case-match-in-ranges-p #x006B *a-to-z* ver)
      (not (simple-case-match-in-ranges-p #x00C5 *a-to-z* ver))
      (not (simple-case-match-in-ranges-p #x0031 *a-to-z* ver))))

; The set of the digits is closed, and so is the empty set.

(assert-in-all-versions
 (simple-case-closed-p (list (range #x0030 #x0039)) ver))
(assert-in-all-versions (simple-case-closed-p nil ver))
(assert-in-all-versions (equal (ranges-simple-case-closure nil ver) nil))

; The set of U+03C2 GREEK SMALL LETTER FINAL SIGMA.

(assert-in-all-versions
 (equal (ranges-simple-case-closure (list (range #x03C2 #x03C2)) ver)
        (list (range #x03A3 #x03A3)
              (range #x03C2 #x03C3))))

; The example of UTS #18:
; the block Phonetic Extensions and the letters A to E.

(assert-in-all-versions
 (b* ((set (ranges-union (block-ranges "Phonetic Extensions" ver)
                         (list (range #x0041 #x0045)))))
   (and (equal (range-list-size set) 133)
        (equal (range-list-size (ranges-simple-case-closure set ver)) 140))))

; The numbers of code points that the closure adds
; to the lowercase and to the uppercase code points.

(defun closure-additions (ranges ver)
  (declare (xargs :guard (and (range-listp ranges) (versionp ver))))
  (- (range-list-size (ranges-simple-case-closure ranges ver))
     (range-list-size (ranges-normalize ranges))))

(test (equal (closure-additions (lowercase-ranges *v16*) *v16*) 1459))
(test (equal (closure-additions (lowercase-ranges *v17*) *v17*) 1487))
(test (equal (closure-additions (lowercase-ranges *v18*) *v18*) 1507))
(test (equal (closure-additions (uppercase-ranges *v16*) *v16*) 1450))
(test (equal (closure-additions (uppercase-ranges *v17*) *v17*) 1478))
(test (equal (closure-additions (uppercase-ranges *v18*) *v18*) 1499))

(assert-in-all-versions
 (equal (closure-additions (alphabetic-ranges ver) ver) 0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Strings that match without regard to case.

; Strasse and STRASSE match;
; with U+00DF LATIN SMALL LETTER SHARP S in place of ss they do not,
; and the capital letter U+1E9E matches U+00DF.

(assert-in-all-versions
 (simple-loose-match-p '(#x53 #x74 #x72 #x61 #x73 #x73 #x65)
                       '(#x53 #x54 #x52 #x41 #x53 #x53 #x45)
                       ver))

(assert-in-all-versions
 (not (simple-loose-match-p '(#x53 #x74 #x72 #x61 #xDF #x65)
                            '(#x53 #x54 #x52 #x41 #x53 #x53 #x45)
                            ver)))

(assert-in-all-versions
 (simple-loose-match-p '(#x53 #x74 #x72 #x61 #xDF #x65)
                       '(#x53 #x54 #x52 #x41 #x1E9E #x45)
                       ver))

; The empty string matches only itself.

(assert-in-all-versions (simple-loose-match-p nil nil ver))
(assert-in-all-versions (not (simple-loose-match-p nil '(#x61) ver)))

; A string and one that is longer.

(assert-in-all-versions (not (simple-loose-match-p '(#x61) '(#x41 #x41) ver)))

; I and i match; neither matches U+0130 or U+0131.

(assert-in-all-versions (simple-loose-match-p '(#x49) '(#x69) ver))
(assert-in-all-versions (not (simple-loose-match-p '(#x49) '(#x131) ver)))
(assert-in-all-versions (not (simple-loose-match-p '(#x69) '(#x130) ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Newline sequences and logical lines.

(test (newline-character-p #x000A))
(test (newline-character-p #x000B))
(test (newline-character-p #x000C))
(test (newline-character-p #x000D))
(test (newline-character-p #x0085))
(test (newline-character-p #x2028))
(test (newline-character-p #x2029))
(test (not (newline-character-p #x0009)))
(test (not (newline-character-p #x000E)))
(test (not (newline-character-p #x0020)))
(test (not (newline-character-p #x001E)))
(test (not (newline-character-p #x202F)))

(test (equal (newline-sequence-length nil) 0))
(test (equal (newline-sequence-length '(#x61 #x0A)) 0))
(test (equal (newline-sequence-length '(#x0A #x61)) 1))
(test (equal (newline-sequence-length '(#x0D)) 1))
(test (equal (newline-sequence-length '(#x0D #x61)) 1))
(test (equal (newline-sequence-length '(#x0D #x0A)) 2))
(test (equal (newline-sequence-length '(#x0D #x0A #x0A)) 2))
(test (equal (newline-sequence-length '(#x0A #x0D)) 1))
(test (equal (newline-sequence-length '(#x0D #x0D #x0A)) 1))
(test (equal (newline-sequence-length '(#x0D #x85)) 1))
(test (equal (newline-sequence-length '(#x2029 #x2028)) 1))

(test (equal (newline-sequence-count nil) 0))
(test (equal (newline-sequence-count '(#x61 #x62)) 0))
(test (equal (newline-sequence-count '(#x61 #x0A #x62)) 1))
(test (equal (newline-sequence-count '(#x0D #x0A)) 1))
(test (equal (newline-sequence-count '(#x0A #x0D)) 2))
(test (equal (newline-sequence-count '(#x0D #x0D #x0A)) 2))
(test (equal (newline-sequence-count '(#x0D #x0A #x0D #x0A)) 2))
(test (equal (newline-sequence-count '(#x0A #x0B #x0C #x0D #x85 #x2028 #x2029))
             7))

; Three lines that end with three different newline sequences.

(test (equal (logical-lines '(#x61 #x0A #x62 #x0D #x0A #x63 #x2029))
             '((#x61) (#x62) (#x63) nil)))

; Empty lines.

(test (equal (logical-lines '(#x0A #x0A)) '(nil nil nil)))
(test (equal (logical-lines '(#x0D #x0D #x0A)) '(nil nil nil)))
(test (equal (logical-lines '(#x0D #x0A #x0D #x0A)) '(nil nil nil)))

; A line with a tab and a space, which are not newline sequences.

(test (equal (logical-lines '(#x09 #x61 #x20 #x62 #x0C #x63))
             '((#x09 #x61 #x20 #x62) (#x63))))

; There is one more line than there are newline sequences.

(test (b* ((text '(#x61 #x0D #x0A #x0A #x62 #x85 #x0B #x63 #x0D)))
        (and (equal (newline-sequence-count text) 5)
             (equal (len (logical-lines text)) 6)
             (equal (logical-lines text)
                    '((#x61) nil (#x62) nil (#x63) nil)))))
