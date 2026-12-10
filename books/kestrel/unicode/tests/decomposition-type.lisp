; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of Decomposition_Type (book decomposition-type.lisp).
;
; The first part has examples of the type of code points,
; with the tag that UnicodeData.txt writes before a compatibility mapping.
; The second part counts the code points of each type,
; for each supported version.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../decomposition-type")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro test (form)
  `(assert-event ,form))

(defconst *v16* (version-v16.0.0))
(defconst *v17* (version-v17.0.0))
(defconst *v18* (version-v18.0.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The field of the decomposition mapping of UnicodeData.txt
; for a code point, as a list: the tag, which is the empty string
; if the mapping is canonical or if there is none, and the mapping.

(define decomposition-field ((cp code-point-p) (ver versionp))
  :returns (field true-listp)
  (b* (((mv & mapping) (decomposition-mapping cp ver)))
    (list (decomposition-type-tag (code-point-decomposition-type cp ver))
          mapping)))

; U+00A0 NO-BREAK SPACE: <noBreak> 0020.

(test (equal (code-point-decomposition-type #x00A0 *v16*)
             (decomposition-type-nobreak)))
(test (equal (decomposition-field #x00A0 *v16*)
             '("<noBreak>" (#x0020))))

; U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE: 0041 030A, canonical.

(test (equal (code-point-decomposition-type #x00C5 *v16*)
             (decomposition-type-canonical)))
(test (equal (decomposition-field #x00C5 *v16*)
             '("" (#x0041 #x030A))))

; U+212B ANGSTROM SIGN: 00C5, canonical, a mapping to one code point.

(test (equal (decomposition-field #x212B *v16*)
             '("" (#x00C5))))

; U+00BD VULGAR FRACTION ONE HALF: <fraction> 0031 2044 0032.

(test (equal (decomposition-field #x00BD *v16*)
             '("<fraction>" (#x0031 #x2044 #x0032))))

; U+FB01 LATIN SMALL LIGATURE FI: <compat> 0066 0069.

(test (equal (decomposition-field #xFB01 *v16*)
             '("<compat>" (#x0066 #x0069))))

; U+2102 DOUBLE-STRUCK CAPITAL C: <font> 0043.

(test (equal (decomposition-field #x2102 *v16*)
             '("<font>" (#x0043))))

; U+3300 SQUARE APAATO: <square> 30A2 30D1 30FC 30C8.

(test (equal (decomposition-field #x3300 *v16*)
             '("<square>" (#x30A2 #x30D1 #x30FC #x30C8))))

; The four forms of an Arabic letter.

(test (equal (decomposition-field #xFB50 *v16*) '("<isolated>" (#x0671))))
(test (equal (decomposition-field #xFB51 *v16*) '("<final>" (#x0671))))
(test (equal (decomposition-field #xFB54 *v16*) '("<initial>" (#x067B))))
(test (equal (decomposition-field #xFB55 *v16*) '("<medial>" (#x067B))))

; Wide and narrow forms, superscripts and subscripts, circled digits,
; small and vertical forms.

(test (equal (decomposition-field #xFF21 *v16*) '("<wide>" (#x0041))))
(test (equal (decomposition-field #xFF61 *v16*) '("<narrow>" (#x3002))))
(test (equal (decomposition-field #x00B2 *v16*) '("<super>" (#x0032))))
(test (equal (decomposition-field #x2082 *v16*) '("<sub>" (#x0032))))
(test (equal (decomposition-field #x2460 *v16*) '("<circle>" (#x0031))))
(test (equal (decomposition-field #xFE50 *v16*) '("<small>" (#x002C))))
(test (equal (decomposition-field #xFE10 *v16*) '("<vertical>" (#x002C))))

; A code point without a mapping.

(test (equal (code-point-decomposition-type #x0041 *v16*)
             (decomposition-type-none)))
(test (equal (decomposition-field #x0041 *v16*) '("" nil)))

; A precomposed Hangul syllable has the type Canonical.
; Its mapping is not in UnicodeData.txt: it is computed.

(test (equal (code-point-decomposition-type #xAC01 *v16*)
             (decomposition-type-canonical)))
(test (equal (decomposition-field #xAC01 *v16*)
             '("" (#xAC00 #x11A8))))

; The predicate for the sixteen kinds of compatibility mapping.

(test (not (decomposition-type-compatibility-p (decomposition-type-none))))
(test (not (decomposition-type-compatibility-p
            (decomposition-type-canonical))))
(test (decomposition-type-compatibility-p (decomposition-type-compat)))
(test (decomposition-type-compatibility-p (decomposition-type-wide)))

; The names of the values.

(test (equal (decomposition-type-name (decomposition-type-nobreak))
             "Nobreak"))
(test (equal (decomposition-type-name (decomposition-type-canonical))
             "Canonical"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The number of code points of each type, for each version,
; in the order of the values in the type.
; The numbers of a version add up to the number of code points.

(define decomposition-type-counts ((ver versionp))
  :returns (counts nat-listp)
  (list
   (range-list-size
    (decomposition-type-ranges (decomposition-type-none) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-canonical) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-compat) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-circle) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-final) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-font) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-fraction) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-initial) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-isolated) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-medial) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-narrow) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-nobreak) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-small) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-square) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-sub) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-super) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-vertical) ver))
   (range-list-size
    (decomposition-type-ranges (decomposition-type-wide) ver))))

(test (equal (decomposition-type-counts *v16*)
             '(1097027 13253 720 240 240 1230 20 171 238 82 122 5 26 286
               64 249 35 104)))
(test (equal (decomposition-type-counts *v17*)
             '(1097026 13253 720 240 240 1230 20 171 238 82 122 5 26 286
               64 250 35 104)))
(test (equal (decomposition-type-counts *v18*)
             '(1096958 13253 721 240 240 1231 20 171 238 82 122 5 26 286
               68 308 39 104)))

(test (equal (+ 1097027 13253 720 240 240 1230 20 171 238 82 122 5 26 286
                64 249 35 104)
             #x110000))
(test (equal (+ 1097026 13253 720 240 240 1230 20 171 238 82 122 5 26 286
                64 250 35 104)
             #x110000))
(test (equal (+ 1096958 13253 721 240 240 1231 20 171 238 82 122 5 26 286
                68 308 39 104)
             #x110000))
