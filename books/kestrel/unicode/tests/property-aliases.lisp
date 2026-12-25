; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the aliases of the properties and of their values,
; and of their loose matching (UAX #44, Sections 5.8 and 5.9.3),
; in each supported version of Unicode;
; and of the numerals of the matching of numeric values
; (UAX #44, Section 5.9.1).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../property-aliases")
(include-book "../general-category-tables")
(include-book "../line-break-tables")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Check a form, in which the variable ver is the version,
; in every supported version.

(defmacro test (form)
  `(progn
     (assert-event (let ((ver (version-v16.0.0))) ,form))
     (assert-event (let ((ver (version-v17.0.0))) ,form))
     (assert-event (let ((ver (version-v18.0.0))) ,form))))

(defconst *v16* (version-v16.0.0))
(defconst *v17* (version-v17.0.0))
(defconst *v18* (version-v18.0.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The numbers of lines of the two files, and of the values of four
; properties.

(assert-event (equal (len (property-alias-lines *v16*)) 142))
(assert-event (equal (len (property-alias-lines *v17*)) 145))
(assert-event (equal (len (property-alias-lines *v18*)) 152))

(assert-event (equal (len (property-value-alias-lines *v16*)) 1179))
(assert-event (equal (len (property-value-alias-lines *v17*)) 1194))
(assert-event (equal (len (property-value-alias-lines *v18*)) 1215))

(assert-event (equal (len (property-values "sc" *v16*)) 172))
(assert-event (equal (len (property-values "sc" *v17*)) 176))
(assert-event (equal (len (property-values "sc" *v18*)) 179))

(assert-event (equal (len (property-values "blk" *v16*)) 339))
(assert-event (equal (len (property-values "blk" *v17*)) 347))
(assert-event (equal (len (property-values "blk" *v18*)) 354))

; The 30 values of General_Category and its 8 groups of values.
(test (equal (len (property-values "gc" ver)) 38))

; Canonical_Combining_Class has lines for 58 of its 255 numbers.
(test (equal (len (property-values "ccc" ver)) 58))

; A string property has no lines for its values.
(test (equal (property-values "dm" ver) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Properties.

(test (equal (property-with-alias "scx" ver) '("scx" "Script_Extensions")))
(test (equal (property-with-alias "Script_Extensions" ver)
             '("scx" "Script_Extensions")))
(test (equal (property-with-alias "script_extensions" ver) nil))
(test (equal (property-with-loose-alias "script extensions" ver)
             '("scx" "Script_Extensions")))

; A property with three aliases.
(test (equal (property-with-loose-alias "wspace" ver)
             '("WSpace" "White_Space" "space")))
(test (equal (property-with-loose-alias "is white space" ver)
             '("WSpace" "White_Space" "space")))
(test (equal (property-with-alias "space" ver)
             '("WSpace" "White_Space" "space")))

; A property whose two names are the same.
(test (equal (property-with-alias "kEH_Cat" ver) '("kEH_Cat" "kEH_Cat")))

; A property that is new in Unicode 18.0.0.
(assert-event (equal (property-with-alias "kSEAL_CCZSrc" *v16*) nil))
(assert-event (equal (property-with-alias "kSEAL_CCZSrc" *v17*) nil))
(assert-event (equal (property-with-alias "kSEAL_CCZSrc" *v18*)
                     '("kSEAL_CCZSrc" "kSEAL_CCZSrc")))

; No property has an empty name.
(test (equal (property-with-loose-alias "" ver) nil))
(test (equal (property-with-loose-alias "is" ver) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Values.

(test (equal (property-value-with-alias "gc" "Lu" ver)
             '("Lu" "Uppercase_Letter")))
(test (equal (property-value-with-loose-alias "gc" "uppercase letter" ver)
             '("Lu" "Uppercase_Letter")))
(test (equal (property-value-with-alias "gc" "LC" ver)
             '("LC" "Cased_Letter")))
(test (equal (property-value-with-alias "blk" "ASCII" ver)
             '("ASCII" "Basic_Latin")))
(test (equal (property-value-with-alias "WSpace" "T" ver)
             '("Y" "Yes" "T" "True")))
(test (equal (property-value-with-loose-alias "WSpace" "FALSE" ver)
             '("N" "No" "F" "False")))
(test (equal (property-value-with-alias "InCB" "Linker" ver)
             '("Linker" "Linker")))

; The lines of Canonical_Combining_Class start with the number.
(test (equal (property-value-with-alias "ccc" "CCC10" ver)
             '("10" "CCC10" "CCC10")))
(test (equal (property-value-short-name
              "ccc" (property-value-with-alias "ccc" "230" ver))
             "A"))
(test (equal (property-value-long-name
              "ccc" (property-value-with-alias "ccc" "230" ver))
             "Above"))
(test (equal (property-value-short-name
              "gc" (property-value-with-alias "gc" "Lu" ver))
             "Lu"))
(test (equal (property-value-long-name
              "gc" (property-value-with-alias "gc" "Lu" ver))
             "Uppercase_Letter"))
(assert-event (equal (property-value-short-name "gc" nil) ""))
(assert-event (equal (property-value-long-name "gc" '("Lu")) ""))

; The names of this library for two values are the short and the long
; names of the file.
(test (equal (property-value-short-name
              "gc" (property-value-with-loose-alias "gc" "isUppercaseLetter"
                                                    ver))
             (general-category-abbreviation
              (general-category-uppercase-letter))))
(test (equal (property-value-with-alias "lb" (line-break-name (line-break-is))
                                        ver)
             (list (line-break-name (line-break-is))
                   (line-break-long-name (line-break-is)))))

; Values that are new in Unicode 17.0.0.
(assert-event (equal (property-value-with-alias "sc" "Tols" *v16*) nil))
(assert-event (equal (property-value-with-alias "sc" "Tols" *v17*)
                     '("Tols" "Tolong_Siki")))
(assert-event (equal (property-value-with-alias "sc" "Tols" *v18*)
                     '("Tols" "Tolong_Siki")))
(assert-event (equal (property-value-with-alias "jg" "Thin_Noon" *v16*) nil))
(assert-event (equal (property-value-with-alias "jg" "Thin_Noon" *v17*)
                     '("Thin_Noon" "Thin_Noon")))

; A value of Age for each version.
(assert-event (equal (property-value-with-alias "age" "18.0" *v17*) nil))
(assert-event (equal (property-value-with-alias "age" "18.0" *v18*)
                     '("18.0" "V18_0")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rule for an initial `is'.

(test (equal (property-value-with-loose-alias "sc" "Is_Greek" ver)
             '("Grek" "Greek")))
(test (equal (property-value-with-alias-key "sc" "Is_Greek" ver) nil))
(test (equal (property-value-with-alias-key "sc" "g r e e k" ver)
             '("Grek" "Greek")))

; `is' is removed once.
(test (equal (property-value-with-loose-alias "sc" "isisGreek" ver) nil))

; The two values whose alias is IS, and the value Iso.
(test (equal (property-value-with-loose-alias "lb" "IS" ver)
             '("IS" "Infix_Numeric")))
(test (equal (property-value-with-loose-alias "lb" "isIS" ver)
             '("IS" "Infix_Numeric")))
(test (equal (property-value-with-loose-alias "lb" "" ver) nil))
(test (equal (property-value-with-loose-alias "ccc" "is" ver)
             '("240" "IS" "Iota_Subscript")))
(test (equal (property-value-with-loose-alias "dt" "Iso" ver)
             '("Iso" "Isolated" "iso")))
(test (equal (property-value-with-loose-alias "dt" "olated" ver)
             '("Iso" "Isolated" "iso")))
(test (equal (property-value-with-alias-key "dt" "olated" ver) nil))

; White space with the codes 133 and 160 is ignored too.
(assert-event
 (equal (symbolic-value-key
         (coerce (list #\a (code-char 133) #\_ (code-char 160) #\B)
                 'string))
        "ab"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Numerals (UAX #44, Section 5.9.1, rule UAX44-LM1).
; The examples of the rule: 01.00 is 1, and 10/6 is 5/3.
; 1.666667 is the number that it writes, which is not 5/3.

(assert-event
 (and (equal (numeral-value "1") 1)
      (equal (numeral-value "01.00") 1)
      (equal (numeral-value "0230") 230)
      (equal (numeral-value "230.0") 230)
      (equal (numeral-value "10/6") 5/3)
      (equal (numeral-value "5/3") 5/3)
      (equal (numeral-value "-0.5") -1/2)
      (equal (numeral-value "-1/2") -1/2)
      (equal (numeral-value "0") 0)
      (equal (numeral-value "-0") 0)
      (equal (numeral-value "1.666667") 1666667/1000000)))

; Strings that are not numerals: no digit before or after the full stop
; or the slash, a denominator that is zero, a plus sign, a space,
; an exponent, two full stops or two slashes, and a name.

(assert-event
 (and (not (numeral-value ""))
      (not (numeral-value "-"))
      (not (numeral-value "1."))
      (not (numeral-value ".5"))
      (not (numeral-value "1/"))
      (not (numeral-value "1/0"))
      (not (numeral-value "+1"))
      (not (numeral-value "1 0"))
      (not (numeral-value " 1"))
      (not (numeral-value "1e2"))
      (not (numeral-value "1.2.3"))
      (not (numeral-value "1/2/3"))
      (not (numeral-value "1.5/2"))
      (not (numeral-value "CCC10"))))

(assert-event
 (and (numerals-match-p "01.00" "1")
      (numerals-match-p "10/6" "5/3")
      (numerals-match-p "-0.50" "-1/2")
      (not (numerals-match-p "1.666667" "5/3"))
      (not (numerals-match-p "1" "2"))
      (not (numerals-match-p "A" "A"))))
