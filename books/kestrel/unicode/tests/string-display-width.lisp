; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the widths of strings, in each supported version of Unicode:
; a string for each kind of sequence whose width is not the sum
; of the widths of its code points, with its width
; outside an East Asian context and in one.
; The widths are those that the Rust crate unicode-width gives,
; in its versions 0.2.1, 0.2.2 and 0.2.3
; (see the section "Validation" of ../README.md).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../string-display-width")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Check the two widths of a string in a version.

(define widths-ok ((cps code-point-listp)
                   (width natp)
                   (width-east-asian natp)
                   (ver versionp))
  :returns (yes/no booleanp)
  (and (equal (string-display-width cps nil ver) width)
       (equal (string-display-width cps t ver) width-east-asian))
  :hooks nil)

; Check the two widths of a string in every supported version.

(defmacro test (cps width width-east-asian)
  `(progn
     (assert-event
      (widths-ok ',cps ,width ,width-east-asian (version-v16.0.0)))
     (assert-event
      (widths-ok ',cps ,width ,width-east-asian (version-v17.0.0)))
     (assert-event
      (widths-ok ',cps ,width ,width-east-asian (version-v18.0.0)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The empty string.
(test () 0 0)

; U+000D and U+000A.
(test (#x000D #x000A) 1 1)

; An emoji presentation sequence.
(test (#x2764 #xFE0F) 2 2)

; A text presentation sequence.
(test (#x231A #xFE0E) 1 2)

; A text presentation sequence of the block Enclosed Ideographic Supplement.
(test (#x1F21A #xFE0E) 2 2)

; An emoji modifier sequence.
(test (#x1F44D #x1F3FB) 2 2)

; A flag sequence.
(test (#x1F1E6 #x1F1FF) 2 2)

; Three regional indicators.
(test (#x1F1E6 #x1F1E6 #x1F1E6) 3 3)

; A keycap sequence.
(test (#x0023 #xFE0F #x20E3) 2 2)

; An emoji ZWJ sequence.
(test (#x1F468 #x200D #x1F469 #x200D #x1F9D1) 2 2)

; An emoji ZWJ sequence with an emoji presentation sequence.
(test (#x1F469 #x200D #x2764 #xFE0F #x200D #x1F468) 2 2)

; An emoji ZWJ sequence with a modifier.
(test (#x1F9D1 #x1F3FB #x200D #x1F9D1 #x1F3FF) 2 2)

; An emoji ZWJ sequence that ends with a flag.
(test (#x1F600 #x200D #x1F1E6 #x1F1FF) 2 2)

; An emoji ZWJ sequence that ends with a keycap sequence.
(test (#x1F600 #x200D #x0030 #xFE0F #x20E3) 2 2)

; The tag sequence of the flag of England.
(test (#x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067 #xE007F) 2 2)

; An emoji ZWJ sequence that ends with a tag sequence.
(test (#x1F600 #x200D #x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067
       #xE007F) 2 2)

; A quotation mark and VS1.
(test (#x2018 #xFE00) 1 1)

; A quotation mark and VS2.
(test (#x201C #xFE01) 2 2)

; A quotation mark and VS3.
; In an East Asian context the width is not the same in the versions.
(assert-event
 (widths-ok '(#x2019 #xFE02) 1 2 (version-v16.0.0)))
(assert-event
 (widths-ok '(#x2019 #xFE02) 1 1 (version-v17.0.0)))
(assert-event
 (widths-ok '(#x2019 #xFE02) 1 1 (version-v18.0.0)))

; Kirat Rai: E, E.
(test (#x16D67 #x16D67) 1 1)

; Kirat Rai: AA, E.
(test (#x16D63 #x16D67) 1 1)

; Kirat Rai: AA, E, E.
(test (#x16D63 #x16D67 #x16D67) 1 1)

; Kirat Rai: O, E.
(test (#x16D69 #x16D67) 1 1)

; Kirat Rai: AA, AI.
(test (#x16D63 #x16D68) 1 1)

; Arabic lam, alef.
(test (#x0644 #x0627) 1 1)

; Arabic lam, shadda, alef.
(test (#x0644 #x0651 #x0627) 1 1)

; Hebrew alef, ZWJ, lamed.
(test (#x05D0 #x200D #x05DC) 1 1)

; Buginese a, i, ZWJ, ya.
(test (#x1A15 #x1A17 #x200D #x1A10) 1 1)

; Khmer letter, coeng, letter.
(test (#x1780 #x17D2 #x1780) 1 1)

; Lisu tone letters.
(test (#xA4F8 #xA4FC) 1 1)

; Old Turkic.
(test (#x10C32 #x200D #x10C03) 1 1)

; Tifinagh consonant, joiner, consonant.
(test (#x2D31 #x2D7F #x2D32) 1 1)

; Tifinagh consonant, ZWJ, consonant.
(test (#x2D31 #x200D #x2D32) 1 1)

; Less-than sign and the solidus overlay.
(test (#x003C #x0338) 1 2)

; Equals sign, an acute accent and the solidus overlay.
(test (#x003D #x0301 #x0338) 1 2)

; Hebrew ligature with a default-ignorable mark inside.
(test (#x05D0 #x034F #x200D #x05DC) 1 1)

; A string on which the tables of the crate unicode-width
; do not follow the rule of its documentation, which the library follows:
; the crate gives 3 in an East Asian context.
(test (#x003C #x1011B #x0338) 2 2)
