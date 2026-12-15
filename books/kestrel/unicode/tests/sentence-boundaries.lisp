; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the sentence boundaries on texts that are not in
; SentenceBreakTest.txt, in each supported version of Unicode.
;
; Each test gives a text, its sentences, and the rules that decide
; the positions inside the text, from left to right.
; The texts and their results are the same in the three versions.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../sentence-boundaries")
(include-book "sentence-break-test") ; for sentence-boundary-rule-kinds

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Check that a text has the given sentences and rules in a version,
; that its pieces by its rules are its sentences,
; and that it has a sentence ender if it has more than one sentence.

(define sentences-ok ((cps code-point-listp)
                      (sentences code-point-list-listp)
                      (kinds symbol-listp)
                      (ver versionp))
  :returns (yes/no booleanp)
  (b* ((rules (sentence-boundary-rules cps ver)))
    (and (equal (sentences cps ver) sentences)
         (equal (sentence-boundary-rule-kinds rules) kinds)
         (equal (sentence-pieces cps rules) sentences)
         (or (has-sentence-ender-p cps ver)
             (<= (len sentences) 1))))
  :hooks nil)

(defmacro test (cps sentences kinds)
  `(progn
     (assert-event
      (sentences-ok ',cps ',sentences ',kinds (version-v16.0.0)))
     (assert-event
      (sentences-ok ',cps ',sentences ',kinds (version-v17.0.0)))
     (assert-event
      (sentences-ok ',cps ',sentences ',kinds (version-v18.0.0)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The empty text has no sentence.
(test ()
      ()
      ())

; A text of one code point is one sentence.
(test (#x0061)
      ((#x0061))
      ())

; The first text of UAX #29, Section 5: the rules make a boundary
; after the space that follows the closing quotation mark.
(test (#x0048 #x0065 #x0020 #x0073 #x0061 #x0069 #x0064 #x002C #x0020 #x201C
       #x0041 #x0072 #x0065 #x0020 #x0079 #x006F #x0075 #x0020 #x0067 #x006F
       #x0069 #x006E #x0067 #x003F #x201D #x0020 #x004A #x006F #x0068 #x006E
       #x0020 #x0073 #x0068 #x006F #x006F #x006B #x0020 #x0068 #x0069 #x0073
       #x0020 #x0068 #x0065 #x0061 #x0064 #x002E)
      ((#x0048 #x0065 #x0020 #x0073 #x0061 #x0069 #x0064 #x002C #x0020 #x201C
        #x0041 #x0072 #x0065 #x0020 #x0079 #x006F #x0075 #x0020 #x0067 #x006F
        #x0069 #x006E #x0067 #x003F #x201D #x0020)
       (#x004A #x006F #x0068 #x006E #x0020 #x0073 #x0068 #x006F #x006F #x006B
        #x0020 #x0068 #x0069 #x0073 #x0020 #x0068 #x0065 #x0061 #x0064 #x002E))
      (:sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998
       :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998
       :sb998 :sb998 :sb998 :sb9 :sb9 :sb11 :sb998 :sb998 :sb998 :sb998 :sb998
       :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998
       :sb998 :sb998 :sb998 :sb998))

; SB3 and SB4: no boundary between CR and LF, and one after LF.
(test (#x0061 #x000D #x000A #x0062)
      ((#x0061 #x000D #x000A)
       (#x0062))
      (:sb998 :sb3 :sb4))

; SB4: a boundary after each line feed, also before another one.
(test (#x0061 #x000A #x000A #x0062)
      ((#x0061 #x000A)
       (#x000A)
       (#x0062))
      (:sb998 :sb4 :sb4))

; SB4: a boundary after U+2029 PARAGRAPH SEPARATOR and after
; U+0085 NEXT LINE.
(test (#x0061 #x2029 #x0062 #x0085 #x0063)
      ((#x0061 #x2029)
       (#x0062 #x0085)
       (#x0063))
      (:sb998 :sb4 :sb998 :sb4))

; SB4 comes before SB5: a boundary after a line feed,
; also before U+0308 COMBINING DIAERESIS.
(test (#x0061 #x000A #x0308 #x0062)
      ((#x0061 #x000A)
       (#x0308 #x0062))
      (:sb998 :sb4 :sb998))

; SB5 and SB998: a text that starts with U+0308 is one sentence.
(test (#x0308 #x0061)
      ((#x0308 #x0061))
      (:sb998))

; SB5: U+0308 and U+00AD SOFT HYPHEN after a full stop are ignored;
; the boundary is before the uppercase letter.
(test (#x0061 #x002E #x0308 #x00AD #x0020 #x0042)
      ((#x0061 #x002E #x0308 #x00AD #x0020)
       (#x0042))
      (:sb998 :sb5 :sb5 :sb9 :sb11))

; SB6: no boundary between a full stop and a digit.
(test (#x0061 #x002E #x0031)
      ((#x0061 #x002E #x0031))
      (:sb998 :sb6))

; A full stop, a space and a digit: SB6 does not apply,
; and there is a boundary after the space.
(test (#x004E #x006F #x002E #x0020 #x0035)
      ((#x004E #x006F #x002E #x0020)
       (#x0035))
      (:sb998 :sb998 :sb9 :sb11))

; SB7: no boundary after a full stop between an uppercase or lowercase
; letter and an uppercase letter.
(test (#x0061 #x002E #x0042)
      ((#x0061 #x002E #x0042))
      (:sb998 :sb7))

; SB8: a lowercase letter after the spaces keeps the sentence going,
; also after a digit and a comma.
(test (#x0061 #x002E #x0020 #x0031 #x002C #x0020 #x0062)
      ((#x0061 #x002E #x0020 #x0031 #x002C #x0020 #x0062))
      (:sb998 :sb8 :sb8 :sb998 :sb998 :sb998))

; SB8: a letter that is not lowercase before the lowercase letter
; ends the search, and SB11 makes a boundary.
(test (#x0061 #x002E #x0020 #x05D0 #x0062)
      ((#x0061 #x002E #x0020)
       (#x05D0 #x0062))
      (:sb998 :sb9 :sb11 :sb998))

; SB8 does not apply after U+0021 EXCLAMATION MARK, an STerm.
(test (#x0061 #x0021 #x0020 #x0062)
      ((#x0061 #x0021 #x0020)
       (#x0062))
      (:sb998 :sb9 :sb11))

; SB8a: no boundary before a comma or another terminator.
(test (#x0061 #x002E #x002C #x0020 #x0042 #x003F #x0021 #x0020 #x0063)
      ((#x0061 #x002E #x002C #x0020 #x0042 #x003F #x0021 #x0020)
       (#x0063))
      (:sb998 :sb8a :sb998 :sb998 :sb998 :sb8a :sb9 :sb11))

; SB8a: three full stops and a lowercase letter, one sentence.
(test (#x0057 #x0061 #x0069 #x0074 #x002E #x002E #x002E #x0020 #x0077 #x0068
       #x0061 #x0074)
      ((#x0057 #x0061 #x0069 #x0074 #x002E #x002E #x002E #x0020 #x0077 #x0068
        #x0061 #x0074))
      (:sb998 :sb998 :sb998 :sb998 :sb8a :sb8a :sb8 :sb8 :sb998 :sb998 :sb998))

; SB8a, SB9 and SB11: three full stops and an uppercase letter,
; two sentences.
(test (#x0057 #x0061 #x0069 #x0074 #x002E #x002E #x002E #x0020 #x0057 #x0068
       #x0061 #x0074)
      ((#x0057 #x0061 #x0069 #x0074 #x002E #x002E #x002E #x0020)
       (#x0057 #x0068 #x0061 #x0074))
      (:sb998 :sb998 :sb998 :sb998 :sb8a :sb8a :sb9 :sb11 :sb998 :sb998 :sb998))

; SB9 and SB10: the closing punctuation, the spaces and the line feed
; after a full stop stay in its sentence.
(test (#x0061 #x002E #x201D #x0029 #x0020 #x0020 #x000A #x0042)
      ((#x0061 #x002E #x201D #x0029 #x0020 #x0020 #x000A)
       (#x0042))
      (:sb998 :sb9 :sb9 :sb9 :sb10 :sb10 :sb4))

; SB9: a space between the closing punctuation marks ends the run
; that SB9 keeps, and SB11 makes a boundary after the spaces.
(test (#x0061 #x002E #x0029 #x0020 #x0029 #x0020 #x0042)
      ((#x0061 #x002E #x0029 #x0020)
       (#x0029 #x0020 #x0042))
      (:sb998 :sb9 :sb9 :sb11 :sb998 :sb998))

; U+2024 ONE DOT LEADER is an ATerm, and U+3002 IDEOGRAPHIC FULL STOP
; an STerm.
(test (#x0061 #x2024 #x0020 #x0042 #x3002 #x4E00)
      ((#x0061 #x2024 #x0020)
       (#x0042 #x3002)
       (#x4E00))
      (:sb998 :sb9 :sb11 :sb998 :sb11))

; U+00A0 NO-BREAK SPACE is an Sp.
(test (#x0061 #x002E #x00A0 #x0042)
      ((#x0061 #x002E #x00A0)
       (#x0042))
      (:sb998 :sb9 :sb11))

; U+FF11 FULLWIDTH DIGIT ONE is Numeric: SB6.
(test (#x0061 #x002E #xFF11)
      ((#x0061 #x002E #xFF11))
      (:sb998 :sb6))

; A text without paragraph separators and terminators is one sentence.
(test (#x0061 #x002C #x0020 #x0062 #x0020 #x0028 #x0063 #x0029 #x0020 #x4E00
       #x0020 #x0031)
      ((#x0061 #x002C #x0020 #x0062 #x0020 #x0028 #x0063 #x0029 #x0020 #x4E00
        #x0020 #x0031))
      (:sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998 :sb998
       :sb998))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The boundaries at the ends of a text:
; none in the empty text, one at the start and one at the end otherwise.

(assert-event (not (sentence-boundary-p nil nil (version-v18.0.0))))
(assert-event (sentence-boundary-p nil '(#x0061) (version-v18.0.0)))
(assert-event (sentence-boundary-p '(#x0061) nil (version-v18.0.0)))

; The sentence enders: the paragraph separators and the terminators.

(assert-event (sentence-ender-p #x000A (version-v18.0.0)))
(assert-event (sentence-ender-p #x002E (version-v18.0.0)))
(assert-event (sentence-ender-p #x0021 (version-v18.0.0)))
(assert-event (not (sentence-ender-p #x002C (version-v18.0.0))))
(assert-event (not (sentence-ender-p #x0020 (version-v18.0.0))))
(assert-event (not (has-sentence-ender-p '(#x0061 #x002C #x0020 #x0062)
                                         (version-v18.0.0))))
(assert-event (has-sentence-ender-p '(#x0061 #x002E #x0062)
                                    (version-v18.0.0)))
