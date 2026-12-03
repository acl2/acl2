; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of emoji sequences and variation sequences.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../emoji-sequences")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Each example holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; U+1F600 GRINNING FACE has Emoji_Presentation: it is a basic emoji alone.
; U+2764 HEAVY BLACK HEART does not: it is a basic emoji
; followed by U+FE0F, not alone.

(assert-in-all-versions (basic-emoji-p '(#x1F600) ver))

(assert-in-all-versions (basic-emoji-p '(#x2764 #xFE0F) ver))

(assert-in-all-versions (not (basic-emoji-p '(#x2764) ver)))

(assert-in-all-versions (emoji-presentation-sequence-p '(#x2764 #xFE0F) ver))

; A keycap: U+0023 NUMBER SIGN, U+FE0F, U+20E3 COMBINING ENCLOSING KEYCAP.
; Without U+FE0F it is not an emoji keycap sequence.

(assert-in-all-versions (rgi-emoji-p '(#x0023 #xFE0F #x20E3) ver))

(assert-event (emoji-keycap-sequence-p '(#x0023 #xFE0F #x20E3)))

(assert-event (not (emoji-keycap-sequence-p '(#x0023 #x20E3))))

(assert-in-all-versions (not (rgi-emoji-p '(#x0023 #x20E3) ver)))

; U+1F44B WAVING HAND SIGN with U+1F3FD, the medium skin tone.

(assert-in-all-versions
 (rgi-emoji-modifier-sequence-p '(#x1F44B #x1F3FD) ver))

; The flag of the United States is two regional indicators, U and S.
; The regional indicators U and U make an emoji flag sequence
; that is not an RGI emoji flag sequence: no region has the code UU.

(assert-in-all-versions (rgi-emoji-flag-sequence-p '(#x1F1FA #x1F1F8) ver))

(assert-in-all-versions (emoji-flag-sequence-p '(#x1F1FA #x1F1FA) ver))

(assert-in-all-versions (not (rgi-emoji-p '(#x1F1FA #x1F1FA) ver)))

; The flag of England: U+1F3F4 WAVING BLACK FLAG,
; the tag characters g, b, e, n, g, and U+E007F CANCEL TAG.

(assert-in-all-versions
 (rgi-emoji-tag-sequence-p
  '(#x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067 #xE007F) ver))

(assert-in-all-versions
 (emoji-tag-sequence-p
  '(#x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067 #xE007F) ver))

; A family: man, woman and girl, joined by U+200D ZERO WIDTH JOINER;
; and the rainbow flag: a white flag and a rainbow.

(assert-in-all-versions
 (rgi-emoji-zwj-sequence-p '(#x1F468 #x200D #x1F469 #x200D #x1F467) ver))

(assert-event
 (equal (zwj-split '(#x1F468 #x200D #x1F469 #x200D #x1F467))
        '((#x1F468) (#x1F469) (#x1F467))))

(assert-in-all-versions
 (rgi-emoji-zwj-sequence-p '(#x1F3F3 #xFE0F #x200D #x1F308) ver))

(assert-in-all-versions
 (equal (grapheme-clusters '(#x1F3F3 #xFE0F #x200D #x1F308) ver)
        '((#x1F3F3 #xFE0F #x200D #x1F308))))

; The flags of the United States and of the United Kingdom joined by
; U+200D are an emoji ZWJ sequence, not an RGI one,
; and two grapheme clusters.

(assert-in-all-versions
 (emoji-zwj-sequence-p '(#x1F1FA #x1F1F8 #x200D #x1F1EC #x1F1E7) ver))

(assert-in-all-versions
 (not (rgi-emoji-p '(#x1F1FA #x1F1F8 #x200D #x1F1EC #x1F1E7) ver)))

(assert-in-all-versions
 (equal (grapheme-clusters '(#x1F1FA #x1F1F8 #x200D #x1F1EC #x1F1E7) ver)
        '((#x1F1FA #x1F1F8 #x200D) (#x1F1EC #x1F1E7))))

; A joiner at the start or at the end makes an empty element.

(assert-in-all-versions (not (emoji-zwj-sequence-p '(#x200D #x1F600) ver)))

(assert-in-all-versions (not (emoji-zwj-sequence-p '(#x1F600 #x200D) ver)))

; U+1FAEA DISTORTED FACE is an emoji from Unicode 17.0.0 on.

(assert-event (not (basic-emoji-p '(#x1FAEA) (version-v16.0.0))))

(assert-event (basic-emoji-p '(#x1FAEA) (version-v17.0.0)))

(assert-event (basic-emoji-p '(#x1FAEA) (version-v18.0.0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Variation sequences.

; U+0030 DIGIT ZERO with U+FE00 VARIATION SELECTOR-1 asks for
; a zero with a short diagonal stroke.

(assert-in-all-versions
 (standardized-variation-sequence-p '(#x0030 #xFE00) ver))

; U+0041 LATIN CAPITAL LETTER A with U+FE00 is a variation sequence,
; but not an assigned one.

(assert-in-all-versions (variation-sequence-p '(#x0041 #xFE00) ver))

(assert-in-all-versions
 (not (standardized-variation-sequence-p '(#x0041 #xFE00) ver)))

; U+0301 COMBINING ACUTE ACCENT has the combining class 230,
; and U+00E9 LATIN SMALL LETTER E WITH ACUTE decomposes:
; neither is a variation base.

(assert-in-all-versions (not (variation-sequence-p '(#x0301 #xFE00) ver)))

(assert-in-all-versions (not (variation-sequence-p '(#x00E9 #xFE00) ver)))

; U+0023 NUMBER SIGN with U+FE0E asks for its text presentation,
; and with U+FE0F for its emoji presentation.

(assert-in-all-versions (emoji-variation-sequence-p '(#x0023 #xFE0E) ver))

(assert-in-all-versions (emoji-variation-sequence-p '(#x0023 #xFE0F) ver))

; A Mongolian standardized variation sequence:
; U+1820 MONGOLIAN LETTER A with U+180B MONGOLIAN FREE VARIATION SELECTOR
; ONE.

(assert-in-all-versions
 (standardized-variation-sequence-p '(#x1820 #x180B) ver))
