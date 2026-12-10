; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the named sequences (book named-sequences.lisp),
; and of the case pairs (book case-pairs.lisp).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../named-sequences")
(include-book "../case-pairs")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro test (form)
  `(assert-event ,form))

(defconst *v16* (version-v16.0.0))
(defconst *v17* (version-v17.0.0))
(defconst *v18* (version-v18.0.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; From a name to its sequence.  The first and the last of the file,
; and sequences of two, three and four code points.

(test (equal (named-sequence-code-points "KEYCAP NUMBER SIGN" *v16*)
             '(#x0023 #xFE0F #x20E3)))
(test (equal (named-sequence-code-points
              "MODIFIER LETTER EXTRA-LOW EXTRA-HIGH CONTOUR TONE BAR" *v16*)
             '(#x02E9 #x02E5)))
(test (equal (named-sequence-code-points
              "LATIN SMALL LETTER I WITH MACRON AND GRAVE" *v17*)
             '(#x012B #x0300)))
(test (equal (named-sequence-code-points "BENGALI LETTER KHINYA" *v18*)
             '(#x0995 #x09CD #x09B7)))
(test (equal (named-sequence-code-points "GEORGIAN LETTER U-BRJGU" *v16*)
             '(#x10E3 #x0302)))
(test (equal (named-sequence-code-points "HIRAGANA LETTER BIDAKUON NGA"
                                         *v16*)
             '(#x304B #x309A)))

; The name has to be exact; a string that is not a name gives nothing,
; and neither does the name of a character or an alias of one.

(test (equal (named-sequence-code-points "keycap number sign" *v16*) nil))
(test (equal (named-sequence-code-points "KEYCAP  NUMBER SIGN" *v16*) nil))
(test (equal (named-sequence-code-points "" *v16*) nil))
(test (equal (named-sequence-code-points "LATIN SMALL LETTER A" *v16*) nil))
(test (equal (named-sequence-code-points "LINE FEED" *v16*) nil))

; Loose matching: case, spaces, low lines and medial hyphens do not matter.

(test (equal (loose-named-sequence-code-points "keycap number sign" *v16*)
             '(#x0023 #xFE0F #x20E3)))
(test (equal (loose-named-sequence-code-points "Keycap_Number_Sign" *v16*)
             '(#x0023 #xFE0F #x20E3)))
(test (equal (loose-named-sequence-code-points "KEYCAPNUMBERSIGN" *v16*)
             '(#x0023 #xFE0F #x20E3)))
(test (equal (loose-named-sequence-code-points "georgian letter u brjgu"
                                               *v16*)
             '(#x10E3 #x0302)))
(test (equal (loose-named-sequence-code-points "keycap number" *v16*) nil))

; The name of a sequence of code points is no name or alias of a character.

(test (equal (loose-name-or-alias-code-point "KEYCAP NUMBER SIGN" *v16*)
             nil))

; From a sequence to its name.  The code points have to be exact:
; a canonically equivalent sequence has no name.

(test (equal (named-sequence-name '(#x0023 #xFE0F #x20E3) *v16*)
             "KEYCAP NUMBER SIGN"))
(test (equal (named-sequence-name '(#x012B #x0300) *v16*)
             "LATIN SMALL LETTER I WITH MACRON AND GRAVE"))
(test (equal (named-sequence-name '(#x0069 #x0304 #x0300) *v16*) ""))
(test (equal (named-sequence-name '(#x0023) *v16*) ""))
(test (equal (named-sequence-name nil *v16*) ""))

; The number of named sequences, for each version,
; and the numbers of those of two, three and four code points.

(define count-named-sequences-of-length ((n natp)
                                         (sequences named-sequence-listp))
  :returns (count natp)
  (cond ((endp sequences) 0)
        ((equal (len (named-sequence->code-points (car sequences)))
                (lnfix n))
         (+ 1 (count-named-sequences-of-length n (cdr sequences))))
        (t (count-named-sequences-of-length n (cdr sequences)))))

(defmacro test-counts (ver all two three four)
  `(progn
     (test (equal (len (named-sequence-table ,ver)) ,all))
     (test (equal (count-named-sequences-of-length
                   2 (named-sequence-table ,ver))
                  ,two))
     (test (equal (count-named-sequences-of-length
                   3 (named-sequence-table ,ver))
                  ,three))
     (test (equal (count-named-sequences-of-length
                   4 (named-sequence-table ,ver))
                  ,four))
     (test (equal (+ ,two ,three ,four) ,all))))

(test-counts *v16* 461 424 24 13)
(test-counts *v17* 461 424 24 13)
(test-counts *v18* 461 424 24 13)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Case pairs.

; The letters A.  The order matters: the first is the uppercase one.

(test (case-pair-p #x0041 #x0061 *v16*))
(test (not (case-pair-p #x0061 #x0041 *v16*)))
(test (not (case-pair-p #x0041 #x0041 *v16*)))
(test (not (case-pair-p #x0041 #x0062 *v16*)))

; U+00DF LATIN SMALL LETTER SHARP S is uppercased to two letters,
; so it forms no pair with U+1E9E LATIN CAPITAL LETTER SHARP S.

(test (not (case-pair-p #x1E9E #x00DF *v16*)))

; U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE is lowercased
; to two code points, and U+0131 LATIN SMALL LETTER DOTLESS I
; is uppercased to the letter I, whose lowercase is the letter i.

(test (not (case-pair-p #x0130 #x0069 *v16*)))
(test (not (case-pair-p #x0049 #x0131 *v16*)))
(test (case-pair-p #x0049 #x0069 *v16*))

; The titlecase letter U+01C5 forms no pair:
; its lowercase U+01C6 is uppercased to U+01C4.

(test (not (case-pair-p #x01C5 #x01C6 *v16*)))
(test (case-pair-p #x01C4 #x01C6 *v16*))

; The two forms of the Greek small sigma: only one is in a pair.

(test (case-pair-p #x03A3 #x03C3 *v16*))
(test (not (case-pair-p #x03A3 #x03C2 *v16*)))

; Pairs that later versions add, each with a small letter
; that was assigned before:
; U+A7D2 LATIN CAPITAL LETTER DOUBLE THORN in 17.0.0,
; and U+A7DD LATIN CAPITAL LETTER CLOSED OMEGA in 18.0.0.

(test (not (case-pair-p #xA7D2 #xA7D3 *v16*)))
(test (case-pair-p #xA7D2 #xA7D3 *v17*))
(test (case-pair-p #xA7D2 #xA7D3 *v18*))
(test (not (case-pair-p #xA7DD #x0277 *v17*)))
(test (case-pair-p #xA7DD #x0277 *v18*))
