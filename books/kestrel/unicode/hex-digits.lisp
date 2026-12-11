; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "versions")
(include-book "ranges")

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ hex-digits
  :parents (unicode)
  :short "The @('ASCII_Hex_Digit') and @('Hex_Digit') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('ASCII_Hex_Digit') has the ASCII characters
     that are commonly used to write numbers in base sixteen:
     the digits 0 to 9, the letters A to F and the letters a to f.
     @('Hex_Digit') has those,
     and their compatibility equivalents
     whose @('Decomposition_Type') is @('Wide'),
     which are the fullwidth forms of the same digits and letters
     [UAX #44, Section 5.1, Table 9].
     In these names @('Hex') is short for `hexadecimal'.
     We take the two properties from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.")
   (xdoc::p
    "The first property has 22 code points and the second 44.
     They are the same in all the supported versions:
     see the theorems with names ending in @('alt-def'),
     which list their ranges.
     The Unicode Standard does not promise that;
     the theorems are checked again when a version is added.")
   (xdoc::p
    "A decimal digit of another script,
     such as U+0660 ARABIC-INDIC DIGIT ZERO, has neither property:
     see @(see hex-digit-examples).
     The theorem that @('Hex_Digit') is what the description above says,
     with the decompositions, is in @(see hex-digit-relations)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ascii-hex-digit-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('ASCII_Hex_Digit') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *ascii-hex-digit-v16.0.0*
                :v17.0.0 *ascii-hex-digit-v17.0.0*
                :v18.0.0 *ascii-hex-digit-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled ascii-hex-digit-ranges-alt-def
    (equal (ascii-hex-digit-ranges ver)
           (list (range #x0030 #x0039) ; DIGIT ZERO to DIGIT NINE
                 (range #x0041 #x0046) ; LATIN CAPITAL LETTER A to F
                 (range #x0061 #x0066)))) ; LATIN SMALL LETTER A to F

  (defrule ascii-hex-digit-ranges-same-in-all-versions
    (equal (ascii-hex-digit-ranges ver1)
           (ascii-hex-digit-ranges ver2))
    :rule-classes nil
    :enable ascii-hex-digit-ranges-alt-def
    :disable ascii-hex-digit-ranges))

;;;;;;;;;;;;;;;;;;;;

(define hex-digit-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Hex_Digit') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *hex-digit-v16.0.0*
                :v17.0.0 *hex-digit-v17.0.0*
                :v18.0.0 *hex-digit-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled hex-digit-ranges-alt-def
    (equal (hex-digit-ranges ver)
           (append (ascii-hex-digit-ranges ver)
                   (list (range #xFF10 #xFF19) ; FULLWIDTH DIGIT ZERO to NINE
                         (range #xFF21 #xFF26) ; FULLWIDTH LATIN CAPITAL ...
                         (range #xFF41 #xFF46)))) ; FULLWIDTH LATIN SMALL ...
    :enable ascii-hex-digit-ranges)

  (defrule hex-digit-ranges-same-in-all-versions
    (equal (hex-digit-ranges ver1)
           (hex-digit-ranges ver2))
    :rule-classes nil
    :enable (hex-digit-ranges-alt-def
             ascii-hex-digit-ranges-alt-def)
    :disable (hex-digit-ranges
              ascii-hex-digit-ranges)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ascii-hex-digit-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('ASCII_Hex_Digit') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (ascii-hex-digit-ranges ver))
  :hooks (:fix)

  ///

  (defruled ascii-hex-digit-p-alt-def
    (equal (ascii-hex-digit-p cp ver)
           (b* ((cp (code-point-fix cp)))
             (or (and (<= #x0030 cp) (<= cp #x0039))
                 (and (<= #x0041 cp) (<= cp #x0046))
                 (and (<= #x0061 cp) (<= cp #x0066)))))
    :enable (ascii-hex-digit-ranges-alt-def
             code-point-in-range-p)
    :disable ascii-hex-digit-ranges))

;;;;;;;;;;;;;;;;;;;;

(define hex-digit-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Hex_Digit') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (hex-digit-ranges ver))
  :hooks (:fix)

  ///

  (defrule hex-digit-p-when-ascii-hex-digit-p
    (implies (ascii-hex-digit-p cp ver)
             (hex-digit-p cp ver))
    :enable (ascii-hex-digit-p
             hex-digit-ranges-alt-def)
    :disable (hex-digit-ranges
              ascii-hex-digit-ranges))

  (defruled hex-digit-p-alt-def
    (equal (hex-digit-p cp ver)
           (b* ((cp (code-point-fix cp)))
             (or (ascii-hex-digit-p cp ver)
                 (and (<= #xFF10 cp) (<= cp #xFF19))
                 (and (<= #xFF21 cp) (<= cp #xFF26))
                 (and (<= #xFF41 cp) (<= cp #xFF46)))))
    :enable (ascii-hex-digit-p
             hex-digit-ranges-alt-def
             code-point-in-range-p)
    :disable (hex-digit-ranges
              ascii-hex-digit-ranges)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection hex-digit-examples
  :short "Examples of the @('ASCII_Hex_Digit') and @('Hex_Digit')
          properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     The digit 7 and the letters F and f have both properties;
     the letters G and g have neither.
     U+FF21 FULLWIDTH LATIN CAPITAL LETTER A has @('Hex_Digit')
     and not @('ASCII_Hex_Digit').
     U+0660 ARABIC-INDIC DIGIT ZERO
     and U+1D7CE MATHEMATICAL BOLD DIGIT ZERO have neither."))

  (defrule hex-digit-p-examples
    (and (ascii-hex-digit-p #x0037 ver)
         (ascii-hex-digit-p #x0046 ver)
         (ascii-hex-digit-p #x0066 ver)
         (not (hex-digit-p #x0047 ver))
         (not (hex-digit-p #x0067 ver))
         (hex-digit-p #xFF21 ver)
         (not (ascii-hex-digit-p #xFF21 ver))
         (not (hex-digit-p #x0660 ver))
         (not (hex-digit-p #x1D7CE ver)))
    :rule-classes nil
    :enable (hex-digit-p-alt-def
             ascii-hex-digit-p-alt-def)))
