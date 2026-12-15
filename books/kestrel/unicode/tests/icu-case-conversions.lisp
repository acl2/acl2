; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the case conversions of the book icu-case-conversions,
; in each supported version of Unicode.
; The results are those that the crate icu_casemap of ICU4X gives,
; in its version 2.4.0
; (see the section "Validation" of ../README.md).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../icu-case-conversions")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Check a form, in which the variable ver is the version,
; in every supported version.

(defmacro test (form)
  `(progn
     (assert-event (let ((ver (version-v16.0.0))) ,form))
     (assert-event (let ((ver (version-v17.0.0))) ,form))
     (assert-event (let ((ver (version-v18.0.0))) ,form))))

(defconst *root* (icu-case-language-root))
(defconst *greek* (icu-case-language-greek))
(defconst *dutch* (icu-case-language-dutch))
(defconst *armenian* (icu-case-language-armenian))
(defconst *turkish*
  (icu-case-language-special-casing (casing-language-turkish)))

(defconst *none* (icu-leading-adjustment-none))
(defconst *auto* (icu-leading-adjustment-auto))
(defconst *to-cased* (icu-leading-adjustment-to-cased))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The uppercase for Greek, and the default uppercase, of the same strings.

(test (equal (icu-to-uppercase
              '(#x03AC #x03B4 #x03B9 #x03BA #x03BF #x03C2)
              *greek* ver)
             '(#x0391 #x0394 #x0399 #x039A #x039F #x03A3)))
(test (equal (icu-to-uppercase
              '(#x03AC #x03B4 #x03B9 #x03BA #x03BF #x03C2)
              *root* ver)
             '(#x0386 #x0394 #x0399 #x039A #x039F #x03A3)))

(test (equal (icu-to-uppercase
              '(#x039C #x03AC #x03B9 #x03BF #x03C2)
              *greek* ver)
             '(#x039C #x0391 #x03AA #x039F #x03A3)))
(test (equal (icu-to-uppercase
              '(#x039C #x03AC #x03B9 #x03BF #x03C2)
              *root* ver)
             '(#x039C #x0386 #x0399 #x039F #x03A3)))

(test (equal (icu-to-uppercase
              '(#x03AC #x03C5 #x03BB #x03BF #x03C2)
              *greek* ver)
             '(#x0391 #x03AB #x039B #x039F #x03A3)))
(test (equal (icu-to-uppercase
              '(#x03AC #x03C5 #x03BB #x03BF #x03C2)
              *root* ver)
             '(#x0386 #x03A5 #x039B #x039F #x03A3)))

(test (equal (icu-to-uppercase
              '(#x039C #x03B1 #x0390 #x03BF #x03C5)
              *greek* ver)
             '(#x039C #x0391 #x03AA #x039F #x03A5)))
(test (equal (icu-to-uppercase
              '(#x039C #x03B1 #x0390 #x03BF #x03C5)
              *root* ver)
             '(#x039C #x0391 #x0399 #x0308 #x0301 #x039F #x03A5)))

(test (equal (icu-to-uppercase '(#x03AE) *greek* ver) '(#x0389)))
(test (equal (icu-to-uppercase '(#x03AE) *root* ver) '(#x0389)))

(test (equal (icu-to-uppercase
              '(#x03AE #x03BB #x03B9 #x03BF #x03C2)
              *greek* ver)
             '(#x0397 #x039B #x0399 #x039F #x03A3)))
(test (equal (icu-to-uppercase
              '(#x03AE #x03BB #x03B9 #x03BF #x03C2)
              *root* ver)
             '(#x0389 #x039B #x0399 #x039F #x03A3)))

(test (equal (icu-to-uppercase '(#x03B1 #x0301 #x03B9) *greek* ver)
             '(#x0391 #x0399 #x0308)))
(test (equal (icu-to-uppercase '(#x03B1 #x0301 #x03B9) *root* ver)
             '(#x0391 #x0301 #x0399)))

(test (equal (icu-to-uppercase '(#x1FB3) *greek* ver) '(#x0391 #x0399)))
(test (equal (icu-to-uppercase '(#x1FB3) *root* ver) '(#x0391 #x0399)))

(test (equal (icu-to-uppercase '(#x1FB4) *greek* ver) '(#x0391 #x0399)))
(test (equal (icu-to-uppercase '(#x1FB4) *root* ver) '(#x0386 #x0399)))

(test (equal (icu-to-uppercase '(#x03AC) *greek* ver) '(#x0391)))
(test (equal (icu-to-uppercase '(#x03AC) *root* ver) '(#x0386)))

(test (equal (icu-to-uppercase
              '(#x03C1 #x03C9 #x03BC #x03AD #x03B9 #x03BA #x03B1)
              *greek* ver)
             '(#x03A1 #x03A9 #x039C #x0395 #x03AA #x039A #x0391)))
(test (equal (icu-to-uppercase
              '(#x03C1 #x03C9 #x03BC #x03AD #x03B9 #x03BA #x03B1)
              *root* ver)
             '(#x03A1 #x03A9 #x039C #x0388 #x0399 #x039A #x0391)))

(test (equal (icu-to-uppercase
              '(#x03A4 #x03BF #x0020 #x03AD #x03BD #x03B1 #x0020 #x03AE #x0020
                #x03C4 #x03BF #x0020 #x03AC #x03BB #x03BB #x03BF #x002E)
              *greek* ver)
             '(#x03A4 #x039F #x0020 #x0395 #x039D #x0391 #x0020 #x0389 #x0020
               #x03A4 #x039F #x0020 #x0391 #x039B #x039B #x039F #x002E)))
(test (equal (icu-to-uppercase
              '(#x03A4 #x03BF #x0020 #x03AD #x03BD #x03B1 #x0020 #x03AE #x0020
                #x03C4 #x03BF #x0020 #x03AC #x03BB #x03BB #x03BF #x002E)
              *root* ver)
             '(#x03A4 #x039F #x0020 #x0388 #x039D #x0391 #x0020 #x0389 #x0020
               #x03A4 #x039F #x0020 #x0386 #x039B #x039B #x039F #x002E)))

(test (equal (icu-to-uppercase '(#x1F22) *greek* ver) '(#x0389)))
(test (equal (icu-to-uppercase '(#x1F22) *root* ver) '(#x1F2A)))

(test (equal (icu-to-uppercase '(#x1FE5) *greek* ver) '(#x03A1)))
(test (equal (icu-to-uppercase '(#x1FE5) *root* ver) '(#x1FEC)))

(test (equal (icu-to-uppercase
              '(#x03C0 #x03C1 #x03BF #x03CB #x03C0 #x03CC #x03B8 #x03B5 #x03C3
                #x03B7)
              *greek* ver)
             '(#x03A0 #x03A1 #x039F #x03AB #x03A0 #x039F #x0398 #x0395 #x03A3
               #x0397)))
(test (equal (icu-to-uppercase
              '(#x03C0 #x03C1 #x03BF #x03CB #x03C0 #x03CC #x03B8 #x03B5 #x03C3
                #x03B7)
              *root* ver)
             '(#x03A0 #x03A1 #x039F #x03AB #x03A0 #x038C #x0398 #x0395 #x03A3
               #x0397)))

(test (equal (icu-to-uppercase '(#x03B0) *greek* ver) '(#x03AB)))
(test (equal (icu-to-uppercase '(#x03B0) *root* ver) '(#x03A5 #x0308 #x0301)))

(test (equal (icu-to-uppercase '(#x03C5 #x0308 #x0301) *greek* ver)
             '(#x03A5 #x0308)))
(test (equal (icu-to-uppercase '(#x03C5 #x0308 #x0301) *root* ver)
             '(#x03A5 #x0308 #x0301)))

(test (equal (icu-to-uppercase '(#x03AC #x03CA) *greek* ver) '(#x0391 #x03AA)))
(test (equal (icu-to-uppercase '(#x03AC #x03CA) *root* ver) '(#x0386 #x03AA)))

(test (equal (icu-to-uppercase '(#x03B1 #x03CA #x0301) *greek* ver)
             '(#x0391 #x03AA)))
(test (equal (icu-to-uppercase '(#x03B1 #x03CA #x0301) *root* ver)
             '(#x0391 #x03AA #x0301)))

(test (equal (icu-to-uppercase
              '(#x1F21 #x0020 #x1F00 #x03BD #x03B1 #x03B3 #x03BD #x03CE #x03C1
                #x03B9 #x03C3 #x03B7)
              *greek* ver)
             '(#x0397 #x0020 #x0391 #x039D #x0391 #x0393 #x039D #x03A9 #x03A1
               #x0399 #x03A3 #x0397)))
(test (equal (icu-to-uppercase
              '(#x1F21 #x0020 #x1F00 #x03BD #x03B1 #x03B3 #x03BD #x03CE #x03C1
                #x03B9 #x03C3 #x03B7)
              *root* ver)
             '(#x1F29 #x0020 #x1F08 #x039D #x0391 #x0393 #x039D #x038F #x03A1
               #x0399 #x03A3 #x0397)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The uppercase of U+0587 ARMENIAN SMALL LIGATURE ECH YIWN.

(test (equal (icu-to-uppercase '(#x0587) *armenian* ver) '(#x0535 #x054E)))
(test (equal (icu-to-uppercase '(#x0587) *root* ver) '(#x0535 #x0552)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The titlecase of a segment, with every combination of the options:
; the adjustment, and whether the rest is made lowercase.

(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *dutch* *none* t ver)
             '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *dutch* *none* nil ver)
             '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *dutch* *auto* t ver)
             '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *dutch* *auto* nil ver)
             '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *dutch* *to-cased* t ver)
             '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *dutch* *to-cased* nil ver)
             '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *root* *none* t ver)
             '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *root* *none* nil ver)
             '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *root* *auto* t ver)
             '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *root* *auto* nil ver)
             '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *root* *to-cased* t ver)
             '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B)
              *root* *to-cased* nil ver)
             '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B)))
(test (equal (icu-titlecase-segment '(#x0587) *armenian* *none* t ver)
             '(#x0535 #x057E)))
(test (equal (icu-titlecase-segment '(#x0587) *armenian* *none* nil ver)
             '(#x0535 #x057E)))
(test (equal (icu-titlecase-segment '(#x0587) *armenian* *auto* t ver)
             '(#x0535 #x057E)))
(test (equal (icu-titlecase-segment '(#x0587) *armenian* *auto* nil ver)
             '(#x0535 #x057E)))
(test (equal (icu-titlecase-segment '(#x0587) *armenian* *to-cased* t ver)
             '(#x0535 #x057E)))
(test (equal (icu-titlecase-segment '(#x0587) *armenian* *to-cased* nil ver)
             '(#x0535 #x057E)))
(test (equal (icu-titlecase-segment '(#x0587) *root* *none* t ver)
             '(#x0535 #x0582)))
(test (equal (icu-titlecase-segment '(#x0587) *root* *none* nil ver)
             '(#x0535 #x0582)))
(test (equal (icu-titlecase-segment '(#x0587) *root* *auto* t ver)
             '(#x0535 #x0582)))
(test (equal (icu-titlecase-segment '(#x0587) *root* *auto* nil ver)
             '(#x0535 #x0582)))
(test (equal (icu-titlecase-segment '(#x0587) *root* *to-cased* t ver)
             '(#x0535 #x0582)))
(test (equal (icu-titlecase-segment '(#x0587) *root* *to-cased* nil ver)
             '(#x0535 #x0582)))
(test (equal (icu-titlecase-segment
              '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)
              *root* *none* t ver)
             '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)))
(test (equal (icu-titlecase-segment
              '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)
              *root* *none* nil ver)
             '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)))
(test (equal (icu-titlecase-segment
              '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)
              *root* *auto* t ver)
             '(#x0027 #x0054 #x0077 #x0069 #x0078 #x0074)))
(test (equal (icu-titlecase-segment
              '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)
              *root* *auto* nil ver)
             '(#x0027 #x0054 #x0077 #x0069 #x0078 #x0074)))
(test (equal (icu-titlecase-segment
              '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)
              *root* *to-cased* t ver)
             '(#x0027 #x0054 #x0077 #x0069 #x0078 #x0074)))
(test (equal (icu-titlecase-segment
              '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074)
              *root* *to-cased* nil ver)
             '(#x0027 #x0054 #x0077 #x0069 #x0078 #x0074)))
(test (equal (icu-titlecase-segment
              '(#x0034 #x0039 #x0065 #x0072 #x0073)
              *root* *none* t ver)
             '(#x0034 #x0039 #x0065 #x0072 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0034 #x0039 #x0065 #x0072 #x0073)
              *root* *none* nil ver)
             '(#x0034 #x0039 #x0065 #x0072 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0034 #x0039 #x0065 #x0072 #x0073)
              *root* *auto* t ver)
             '(#x0034 #x0039 #x0065 #x0072 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0034 #x0039 #x0065 #x0072 #x0073)
              *root* *auto* nil ver)
             '(#x0034 #x0039 #x0065 #x0072 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0034 #x0039 #x0065 #x0072 #x0073)
              *root* *to-cased* t ver)
             '(#x0034 #x0039 #x0045 #x0072 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0034 #x0039 #x0065 #x0072 #x0073)
              *root* *to-cased* nil ver)
             '(#x0034 #x0039 #x0045 #x0072 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0073 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F #x0042)
              *root* *none* t ver)
             '(#x0053 #x0070 #x006F #x006E #x0067 #x0065 #x0062 #x006F
               #x0062)))
(test (equal (icu-titlecase-segment
              '(#x0073 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F #x0042)
              *root* *none* nil ver)
             '(#x0053 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F
               #x0042)))
(test (equal (icu-titlecase-segment
              '(#x0073 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F #x0042)
              *root* *auto* t ver)
             '(#x0053 #x0070 #x006F #x006E #x0067 #x0065 #x0062 #x006F
               #x0062)))
(test (equal (icu-titlecase-segment
              '(#x0073 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F #x0042)
              *root* *auto* nil ver)
             '(#x0053 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F
               #x0042)))
(test (equal (icu-titlecase-segment
              '(#x0073 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F #x0042)
              *root* *to-cased* t ver)
             '(#x0053 #x0070 #x006F #x006E #x0067 #x0065 #x0062 #x006F
               #x0062)))
(test (equal (icu-titlecase-segment
              '(#x0073 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F #x0042)
              *root* *to-cased* nil ver)
             '(#x0053 #x0070 #x004F #x006E #x0067 #x0065 #x0042 #x006F
               #x0042)))
(test (equal (icu-titlecase-segment '(#x0049 #x0307) *turkish* *none* t ver)
             '(#x0049 #x0307)))
(test (equal (icu-titlecase-segment '(#x0049 #x0307) *turkish* *none* nil ver)
             '(#x0049 #x0307)))
(test (equal (icu-titlecase-segment '(#x0049 #x0307) *turkish* *auto* t ver)
             '(#x0049 #x0307)))
(test (equal (icu-titlecase-segment '(#x0049 #x0307) *turkish* *auto* nil ver)
             '(#x0049 #x0307)))
(test (equal (icu-titlecase-segment
              '(#x0049 #x0307)
              *turkish* *to-cased* t ver)
             '(#x0049 #x0307)))
(test (equal (icu-titlecase-segment
              '(#x0049 #x0307)
              *turkish* *to-cased* nil ver)
             '(#x0049 #x0307)))
(test (equal (icu-titlecase-segment
              '(#x0061 #x0049 #x0307)
              *turkish* *none* t ver)
             '(#x0041 #x0069)))
(test (equal (icu-titlecase-segment
              '(#x0061 #x0049 #x0307)
              *turkish* *none* nil ver)
             '(#x0041 #x0049 #x0307)))
(test (equal (icu-titlecase-segment
              '(#x0061 #x0049 #x0307)
              *turkish* *auto* t ver)
             '(#x0041 #x0069)))
(test (equal (icu-titlecase-segment
              '(#x0061 #x0049 #x0307)
              *turkish* *auto* nil ver)
             '(#x0041 #x0049 #x0307)))
(test (equal (icu-titlecase-segment
              '(#x0061 #x0049 #x0307)
              *turkish* *to-cased* t ver)
             '(#x0041 #x0069)))
(test (equal (icu-titlecase-segment
              '(#x0061 #x0049 #x0307)
              *turkish* *to-cased* nil ver)
             '(#x0041 #x0049 #x0307)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0053)
              *dutch* *none* t ver)
             '(#x0049 #x004A #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0053)
              *dutch* *none* nil ver)
             '(#x0049 #x004A #x0053)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0053)
              *dutch* *auto* t ver)
             '(#x0049 #x004A #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0053)
              *dutch* *auto* nil ver)
             '(#x0049 #x004A #x0053)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0053)
              *dutch* *to-cased* t ver)
             '(#x0049 #x004A #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0053)
              *dutch* *to-cased* nil ver)
             '(#x0049 #x004A #x0053)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0301 #x006A #x0301 #x0053)
              *dutch* *none* t ver)
             '(#x0049 #x0301 #x004A #x0301 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0301 #x006A #x0301 #x0053)
              *dutch* *none* nil ver)
             '(#x0049 #x0301 #x004A #x0301 #x0053)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0301 #x006A #x0301 #x0053)
              *dutch* *auto* t ver)
             '(#x0049 #x0301 #x004A #x0301 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0301 #x006A #x0301 #x0053)
              *dutch* *auto* nil ver)
             '(#x0049 #x0301 #x004A #x0301 #x0053)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0301 #x006A #x0301 #x0053)
              *dutch* *to-cased* t ver)
             '(#x0049 #x0301 #x004A #x0301 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0301 #x006A #x0301 #x0053)
              *dutch* *to-cased* nil ver)
             '(#x0049 #x0301 #x004A #x0301 #x0053)))
(test (equal (icu-titlecase-segment
              '(#x00ED #x006A #x0301 #x0053)
              *dutch* *none* t ver)
             '(#x00CD #x004A #x0301 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x00ED #x006A #x0301 #x0053)
              *dutch* *none* nil ver)
             '(#x00CD #x004A #x0301 #x0053)))
(test (equal (icu-titlecase-segment
              '(#x00ED #x006A #x0301 #x0053)
              *dutch* *auto* t ver)
             '(#x00CD #x004A #x0301 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x00ED #x006A #x0301 #x0053)
              *dutch* *auto* nil ver)
             '(#x00CD #x004A #x0301 #x0053)))
(test (equal (icu-titlecase-segment
              '(#x00ED #x006A #x0301 #x0053)
              *dutch* *to-cased* t ver)
             '(#x00CD #x004A #x0301 #x0073)))
(test (equal (icu-titlecase-segment
              '(#x00ED #x006A #x0301 #x0053)
              *dutch* *to-cased* nil ver)
             '(#x00CD #x004A #x0301 #x0053)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0300)
              *dutch* *none* t ver)
             '(#x0049 #x006A #x0300)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0300)
              *dutch* *none* nil ver)
             '(#x0049 #x006A #x0300)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0300)
              *dutch* *auto* t ver)
             '(#x0049 #x006A #x0300)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0300)
              *dutch* *auto* nil ver)
             '(#x0049 #x006A #x0300)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0300)
              *dutch* *to-cased* t ver)
             '(#x0049 #x006A #x0300)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x006A #x0300)
              *dutch* *to-cased* nil ver)
             '(#x0049 #x006A #x0300)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
              *turkish* *none* t ver)
             '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
              *turkish* *none* nil ver)
             '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
              *turkish* *auto* t ver)
             '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
              *turkish* *auto* nil ver)
             '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
              *turkish* *to-cased* t ver)
             '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)))
(test (equal (icu-titlecase-segment
              '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
              *turkish* *to-cased* nil ver)
             '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lowercase for Turkish removes the dot after the letter I,
; where the titlecase above keeps it.

(test (equal (icu-to-lowercase '(#x0049 #x0307) *turkish* ver) '(#x0069)))
(test (equal (icu-to-lowercase '(#x0049 #x0307) *root* ver)
             '(#x0069 #x0307)))

; The Turkish name of Istanbul, which starts with
; U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE,
; or with U+0049 U+0307, which is canonically equivalent.
; The titlecase keeps both spellings, in Turkish and in Azerbaijani.

(defconst *istanbul-precomposed*
  '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))

(defconst *istanbul-decomposed*
  '(#x0049 #x0307 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))

(defconst *azerbaijani*
  (icu-case-language-special-casing (casing-language-azerbaijani)))

(test (equal (icu-titlecase-segment *istanbul-precomposed* *turkish* *auto* t
                                    ver)
             *istanbul-precomposed*))
(test (equal (icu-titlecase-segment *istanbul-decomposed* *turkish* *auto* t
                                    ver)
             *istanbul-decomposed*))
(test (equal (icu-titlecase-segment *istanbul-precomposed* *azerbaijani*
                                    *auto* t ver)
             *istanbul-precomposed*))
(test (equal (icu-titlecase-segment *istanbul-decomposed* *azerbaijani*
                                    *auto* t ver)
             *istanbul-decomposed*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The case closure.  The code points are compared as sets.

(define same-set ((x true-listp) (y true-listp))
  :returns (yes/no booleanp)
  (and (subsetp-equal x y)
       (subsetp-equal y x)
       (no-duplicatesp-equal x))
  :hooks nil)

(test (same-set (icu-case-closure-code-points #x0073 ver) '(#x0053 #x017F)))
(test (same-set (icu-case-closure-code-points #x004B ver) '(#x006B #x212A)))
(test (same-set (icu-case-closure-code-points #x03C3 ver)
                '(#x03A3 #x03C2)))
(test (same-set (icu-case-closure-code-points #x0345 ver)
                '(#x0399 #x03B9 #x1FBE)))
(test (same-set (icu-case-closure-code-points #x01C5 ver)
                '(#x01C4 #x01C6)))
(test (same-set (icu-case-closure-code-points #x10D0 ver) '(#x1C90)))
(test (equal (icu-case-closure-code-points #x0049 ver) '(#x0069)))
(test (equal (icu-case-closure-code-points #x0130 ver) nil))
(test (equal (icu-case-closure-code-points #x0131 ver) nil))
(test (equal (icu-case-closure-code-points #x0031 ver) nil))

; U+01C5 and U+10D0 are their own simple titlecase mappings,
; and are not in their own case closures (see above).

(test (equal (simple-titlecase-mapping #x01C5 ver) #x01C5))
(test (equal (simple-titlecase-mapping #x10D0 ver) #x10D0))
(test (not (member-equal #x01C5 (icu-case-closure-code-points #x01C5 ver))))
(test (not (member-equal #x10D0 (icu-case-closure-code-points #x10D0 ver))))

(test (equal (icu-case-closure-string #x00DF ver) '(#x0073 #x0073)))
(test (equal (icu-case-closure-string #x0130 ver) '(#x0069 #x0307)))
(test (equal (icu-case-closure-string #xFB03 ver) '(#x0066 #x0066 #x0069)))
(test (equal (icu-case-closure-string #x0073 ver) nil))

(test (same-set (icu-string-case-closure '(#x0066 #x0066 #x0069) ver)
                '(#xFB03)))
(test (same-set (icu-string-case-closure '(#x0073 #x0074) ver)
                '(#xFB05 #xFB06)))
(test (same-set (icu-string-case-closure '(#x03B1 #x03B9) ver)
                '(#x1FB3 #x1FBC)))
(test (same-set (icu-string-case-closure '(#x0069 #x0307) ver) '(#x0130)))
(test (equal (icu-string-case-closure '(#x0073) ver) nil))
(test (equal (icu-string-case-closure '(#x0061 #x0062) ver) nil))
(test (equal (icu-string-case-closure nil ver) nil))

; U+1DF95 LATIN SMALL LIGATURE LONG S WITH DESCENDER S is new
; in Unicode 18.0.0.

(assert-event
 (same-set (icu-string-case-closure '(#x0073 #x0073) (version-v16.0.0))
           '(#x00DF #x1E9E)))
(assert-event
 (same-set (icu-string-case-closure '(#x0073 #x0073) (version-v17.0.0))
           '(#x00DF #x1E9E)))
(assert-event
 (same-set (icu-string-case-closure '(#x0073 #x0073) (version-v18.0.0))
           '(#x00DF #x1E9E #x1DF95)))
