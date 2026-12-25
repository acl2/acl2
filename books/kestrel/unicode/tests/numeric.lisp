; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of Numeric_Type and Numeric_Value (book numeric.lisp).
;
; The first part has examples of the type and of the value of code points.
; The second part counts the code points of each type,
; for each supported version.
; The third part checks that no code point has the value 5/3.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../numeric")

(include-book "kestrel/data/tmap/rlookup" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro test (form)
  `(assert-event ,form))

(defconst *v16* (version-v16.0.0))
(defconst *v17* (version-v17.0.0))
(defconst *v18* (version-v18.0.0))

(defmacro test-numeric (cp ver type value)
  `(progn
     (test (equal (code-point-numeric-type ,cp ,ver) ,type))
     (test (equal (code-point-numeric-value ,cp ,ver) ,value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Letters, punctuation, unassigned code points and surrogates
; have the type None and no value.

(test-numeric #x0041 *v16* (numeric-type-none) nil)
(test-numeric #x002E *v16* (numeric-type-none) nil)
(test-numeric #x0378 *v16* (numeric-type-none) nil)
(test-numeric #xD800 *v16* (numeric-type-none) nil)
(test-numeric #x10FFFF *v16* (numeric-type-none) nil)

; Decimal digits of three systems; zero is a value, not the absence of one.

(test-numeric #x0030 *v16* (numeric-type-decimal) 0)
(test-numeric #x0039 *v16* (numeric-type-decimal) 9)
(test-numeric #x0660 *v16* (numeric-type-decimal) 0)
(test-numeric #x0667 *v16* (numeric-type-decimal) 7)
(test-numeric #xFF15 *v16* (numeric-type-decimal) 5)

; Digits that are not decimal digits:
; a superscript, a subscript and a circled digit.

(test-numeric #x00B2 *v16* (numeric-type-digit) 2)
(test-numeric #x2082 *v16* (numeric-type-digit) 2)
(test-numeric #x2460 *v16* (numeric-type-digit) 1)

; Fractions.  The values are rational numbers in lowest terms;
; U+2189 VULGAR FRACTION ZERO THIRDS has the value 0.

(test-numeric #x00BC *v16* (numeric-type-numeric) 1/4)
(test-numeric #x00BD *v16* (numeric-type-numeric) 1/2)
(test-numeric #x2152 *v16* (numeric-type-numeric) 1/10)
(test-numeric #x2189 *v16* (numeric-type-numeric) 0)
(test-numeric #x0D58 *v16* (numeric-type-numeric) 1/160)
(test-numeric #x11FC0 *v16* (numeric-type-numeric) 1/320)
(test-numeric #x109F6 *v16* (numeric-type-numeric) 1/12)

; The one value below zero.

(test-numeric #x0F33 *v16* (numeric-type-numeric) -1/2)

; Numbers that are not digits: Roman, Tamil, Hangzhou, cuneiform, Mayan.

(test-numeric #x2167 *v16* (numeric-type-numeric) 8)
(test-numeric #x2181 *v16* (numeric-type-numeric) 5000)
(test-numeric #x0BF2 *v16* (numeric-type-numeric) 1000)
(test-numeric #x3038 *v16* (numeric-type-numeric) 10)
(test-numeric #x12432 *v16* (numeric-type-numeric) 216000)
(test-numeric #x12433 *v16* (numeric-type-numeric) 432000)
(test-numeric #x1D2E0 *v16* (numeric-type-numeric) 0)

; Ideographs, whose values come from the Unihan database,
; and are not in UnicodeData.txt.

(test-numeric #x3007 *v16* (numeric-type-numeric) 0)
(test-numeric #x4E94 *v16* (numeric-type-numeric) 5)
(test-numeric #x5104 *v16* (numeric-type-numeric) 100000000)
(test-numeric #x4EAC *v16* (numeric-type-numeric) 10000000000000000)
(test-numeric #xF9B2 *v16* (numeric-type-numeric) 0)

; The value of U+5146 is not the same in 16.0.0 and in the later versions.

(test-numeric #x5146 *v16* (numeric-type-numeric) 1000000)
(test-numeric #x5146 *v17* (numeric-type-numeric) 1000000000000)
(test-numeric #x5146 *v18* (numeric-type-numeric) 1000000000000)

; U+12038 CUNEIFORM SIGN ASH, a letter, is numeric from 17.0.0 on,
; and the ideograph U+32403 from 18.0.0 on.

(test-numeric #x12038 *v16* (numeric-type-none) nil)
(test-numeric #x12038 *v17* (numeric-type-numeric) 1)
(test-numeric #x12226 *v17* (numeric-type-numeric) 1/2)
(test-numeric #x32403 *v17* (numeric-type-none) nil)
(test-numeric #x32403 *v18* (numeric-type-numeric) 200)

; U+11DE0, a decimal digit that 17.0.0 adds.

(test-numeric #x11DE0 *v16* (numeric-type-none) nil)
(test-numeric #x11DE0 *v17* (numeric-type-decimal) 0)

; The names of the values.

(test (equal (numeric-type-name (numeric-type-none)) "None"))
(test (equal (numeric-type-name (numeric-type-decimal)) "Decimal"))
(test (equal (numeric-type-name (numeric-type-digit)) "Digit"))
(test (equal (numeric-type-name (numeric-type-numeric)) "Numeric"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The number of code points of each type, for each version.
; The four numbers of a version add up to the number of code points,
; and the last three to the number of code points that have a value.

(defmacro test-counts (ver none decimal digit numeric)
  `(progn
     (test (equal (range-list-size
                   (numeric-type-ranges (numeric-type-none) ,ver))
                  ,none))
     (test (equal (range-list-size
                   (numeric-type-ranges (numeric-type-decimal) ,ver))
                  ,decimal))
     (test (equal (range-list-size
                   (numeric-type-ranges (numeric-type-digit) ,ver))
                  ,digit))
     (test (equal (range-list-size
                   (numeric-type-ranges (numeric-type-numeric) ,ver))
                  ,numeric))
     (test (equal (+ ,none ,decimal ,digit ,numeric) #x110000))
     (test (equal (tmap::size (numeric-values ,ver))
                  (+ ,decimal ,digit ,numeric)))))

(test-counts *v16* 1112110 760 128 1114)
(test-counts *v17* 1112089 770 128 1125)
(test-counts *v18* 1111764 770 128 1450)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The example of a repeating fraction of rule UAX44-LM1
; (UAX #44, Section 5.9.1) is 5/3: no code point has that value.
; U+2154 VULGAR FRACTION TWO THIRDS has the value 2/3.

(defmacro test-no-five-thirds (ver)
  `(progn
     (test (tset::emptyp (tmap::rlookup 5/3 (numeric-values ,ver))))
     (test (tset::in #x2154 (tmap::rlookup 2/3 (numeric-values ,ver))))))

(test-no-five-thirds *v16*)
(test-no-five-thirds *v17*)
(test-no-five-thirds *v18*)
