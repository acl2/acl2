; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The sample grapheme clusters of Table 1a of UAX #29,
; in each supported version of Unicode.
;
; The table has three groups of samples:
; grapheme clusters both legacy and extended,
; extended grapheme clusters,
; and legacy grapheme clusters, which are the legacy clusters
; of some of the extended clusters of the second group.
; Each test below gives a text and its clusters in each variant.
; The table also has two samples of tailored grapheme clusters,
; which the default rules cut in two.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../grapheme-clusters")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Check that a text has the given extended and legacy clusters
; in every supported version.

(define table-1a-ok ((cps code-point-listp)
                     (extended code-point-list-listp)
                     (legacy code-point-list-listp))
  :returns (yes/no booleanp)
  (and (equal (grapheme-clusters cps (version-v16.0.0)) extended)
       (equal (grapheme-clusters cps (version-v17.0.0)) extended)
       (equal (grapheme-clusters cps (version-v18.0.0)) extended)
       (equal (legacy-grapheme-clusters cps (version-v16.0.0)) legacy)
       (equal (legacy-grapheme-clusters cps (version-v17.0.0)) legacy)
       (equal (legacy-grapheme-clusters cps (version-v18.0.0)) legacy))
  :hooks nil)

(defmacro test (cps extended legacy)
  `(assert-event (table-1a-ok ',cps ',extended ',legacy)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Grapheme clusters, both legacy and extended.

; g with COMBINING DIAERESIS: a combining character sequence.
(test (#x0067 #x0308) ((#x0067 #x0308)) ((#x0067 #x0308)))

; HANGUL SYLLABLE GAG, as one character and as three conjoining jamo.
(test (#xAC01) ((#xAC01)) ((#xAC01)))
(test (#x1100 #x1161 #x11A8) ((#x1100 #x1161 #x11A8)) ((#x1100 #x1161 #x11A8)))

; THAI CHARACTER KO KAI.
(test (#x0E01) ((#x0E01)) ((#x0E01)))

;;;;;;;;;;;;;;;;;;;;

; Extended grapheme clusters, with their legacy clusters.

; Tamil ni: TAMIL LETTER NA, TAMIL VOWEL SIGN I (a SpacingMark).
(test (#x0BA8 #x0BBF) ((#x0BA8 #x0BBF)) ((#x0BA8) (#x0BBF)))

; THAI CHARACTER SARA E.
(test (#x0E40) ((#x0E40)) ((#x0E40)))

; Thai kam: THAI CHARACTER KO KAI, THAI CHARACTER SARA AM,
; whose legacy clusters are the first two samples of the third group.
(test (#x0E01 #x0E33) ((#x0E01 #x0E33)) ((#x0E01) (#x0E33)))

; Devanagari ssi: DEVANAGARI LETTER SSA, DEVANAGARI VOWEL SIGN I,
; whose legacy clusters are the last two samples of the third group.
(test (#x0937 #x093F) ((#x0937 #x093F)) ((#x0937) (#x093F)))

; Devanagari kshi: DEVANAGARI LETTER KA, DEVANAGARI SIGN VIRAMA,
; DEVANAGARI LETTER SSA, DEVANAGARI VOWEL SIGN I:
; rule GB9c keeps the conjunct together, and GB9a the vowel sign.
(test (#x0915 #x094D #x0937 #x093F)
      ((#x0915 #x094D #x0937 #x093F))
      ((#x0915 #x094D) (#x0937) (#x093F)))

;;;;;;;;;;;;;;;;;;;;

; Legacy grapheme clusters, each a text of its own.

; Thai am: THAI CHARACTER SARA AM.
(test (#x0E33) ((#x0E33)) ((#x0E33)))

; Devanagari ssa: DEVANAGARI LETTER SSA.
(test (#x0937) ((#x0937)) ((#x0937)))

; Devanagari i: DEVANAGARI VOWEL SIGN I.
(test (#x093F) ((#x093F)) ((#x093F)))

;;;;;;;;;;;;;;;;;;;;

; Possible tailored grapheme clusters in a profile,
; which the default rules cut in two.

; The Slovak digraph ch.
(test (#x0063 #x0068) ((#x0063) (#x0068)) ((#x0063) (#x0068)))

; k with MODIFIER LETTER SMALL W.
(test (#x006B #x02B7) ((#x006B) (#x02B7)) ((#x006B) (#x02B7)))
