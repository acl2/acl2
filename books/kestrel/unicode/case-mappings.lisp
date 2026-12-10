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
(include-book "maps")

(include-book "data/v16.0.0/case-mappings")
(include-book "data/v17.0.0/case-mappings")
(include-book "data/v18.0.0/case-mappings")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-mappings
  :parents (unicode)
  :short "The simple and full case mappings of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every code point has an uppercase, a lowercase and a titlecase mapping.
     The titlecase mapping is the form of a character
     at the start of a word whose other letters are lowercase.
     For most characters it is the uppercase mapping;
     for some digraphs it is not:
     the uppercase mapping of
     U+01C6 LATIN SMALL LETTER DZ WITH CARON is
     U+01C4 LATIN CAPITAL LETTER DZ WITH CARON,
     and its titlecase mapping is
     U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON.")
   (xdoc::p
    "The simple case mappings map a code point to a code point.
     They are the properties
     @('Simple_Uppercase_Mapping'), @('Simple_Lowercase_Mapping')
     and @('Simple_Titlecase_Mapping'),
     in the fields 12, 13 and 14
     of the file @('UnicodeData.txt')
     of the Unicode Character Database
     [UAX #44, Section 5.3, Table 9].
     A code point whose field is empty maps to itself
     [UAX #44, Section 4.2.11],
     except that a code point whose field 14 is empty
     has its @('Simple_Uppercase_Mapping')
     as its @('Simple_Titlecase_Mapping')
     [UAX #44, Section 5.3, Table 9].
     For example, the field 12 of U+01C4 is empty
     and its field 14 is U+01C5.")
   (xdoc::p
    "The full case mappings map a code point to a sequence of code points.
     They are the properties
     @('Uppercase_Mapping'), @('Lowercase_Mapping')
     and @('Titlecase_Mapping').
     They are the mappings of the file @('SpecialCasing.txt')
     of the Unicode Character Database,
     and the simple case mappings
     of the code points that this file does not have
     [Unicode, Section 3.13.1].
     For example, the uppercase mapping of
     U+00DF LATIN SMALL LETTER SHARP S
     is two U+0053 LATIN CAPITAL LETTER S,
     and its simple uppercase mapping is U+00DF itself.")
   (xdoc::p
    "Some lines of @('SpecialCasing.txt') have a list of conditions:
     the mappings of the line apply
     only when all the conditions are true.
     A condition is a casing context
     [Unicode, Section 3.13.1, D138 and Table 3-17]
     or a language.
     The full case mappings are the mappings of the lines
     without conditions.
     The case conversions use the lines
     whose only condition is the casing context @('Final_Sigma'):
     see @(see case-conversions).
     The lines whose conditions include a language,
     which is Lithuanian, Turkish or Azerbaijani,
     tailor the case mappings for that language:
     see @(see tailored-case-conversions).")
   (xdoc::p
    "We take the mappings from the files
     @('UnicodeData.txt') and @('SpecialCasing.txt')
     of the Unicode Character Database, for each supported version.
     A theorem here checks that the full case mappings
     agree with the simple case mappings:
     see @(see case-mappings-agree)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-uppercase-mappings ((ver versionp))
  :returns (map simple-case-mapping-mapp)
  :short "The map from code points to their @('Simple_Uppercase_Mapping'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The map has the code points
     whose field 12 of @('UnicodeData.txt') is not empty."))
  (version-case ver
                :v16.0.0 *simple-uppercase-mapping-v16.0.0*
                :v17.0.0 *simple-uppercase-mapping-v17.0.0*
                :v18.0.0 *simple-uppercase-mapping-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define simple-lowercase-mappings ((ver versionp))
  :returns (map simple-case-mapping-mapp)
  :short "The map from code points to their @('Simple_Lowercase_Mapping'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The map has the code points
     whose field 13 of @('UnicodeData.txt') is not empty."))
  (version-case ver
                :v16.0.0 *simple-lowercase-mapping-v16.0.0*
                :v17.0.0 *simple-lowercase-mapping-v17.0.0*
                :v18.0.0 *simple-lowercase-mapping-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define simple-titlecase-mappings ((ver versionp))
  :returns (map simple-case-mapping-mapp)
  :short "The map from code points to their @('Simple_Titlecase_Mapping'),
          for the code points whose field 14 of @('UnicodeData.txt')
          is not empty, in a version of Unicode."
  (version-case ver
                :v16.0.0 *simple-titlecase-mapping-v16.0.0*
                :v17.0.0 *simple-titlecase-mapping-v17.0.0*
                :v18.0.0 *simple-titlecase-mapping-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define special-casings ((ver versionp))
  :returns (map special-casing-mapp)
  :short "The map from code points to the mappings
          of the lines of @('SpecialCasing.txt') without conditions,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *special-casing-v16.0.0*
                :v17.0.0 *special-casing-v17.0.0*
                :v18.0.0 *special-casing-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-uppercase-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-p)
  :short "The @('Simple_Uppercase_Mapping') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that is not in the map maps to itself."))
  (or (simple-case-mapping-map-lookup cp (simple-uppercase-mappings ver))
      (code-point-fix cp))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define simple-lowercase-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-p)
  :short "The @('Simple_Lowercase_Mapping') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that is not in the map maps to itself."))
  (or (simple-case-mapping-map-lookup cp (simple-lowercase-mappings ver))
      (code-point-fix cp))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define simple-titlecase-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-p)
  :short "The @('Simple_Titlecase_Mapping') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that is not in the map
     has its @('Simple_Uppercase_Mapping')."))
  (or (simple-case-mapping-map-lookup cp (simple-titlecase-mappings ver))
      (simple-uppercase-mapping cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define uppercase-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-listp)
  :short "The @('Uppercase_Mapping') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the uppercase mapping
     of the line of @('SpecialCasing.txt') without conditions
     for the code point, if there is one,
     and otherwise its @('Simple_Uppercase_Mapping')."))
  (b* ((casing? (special-casing-map-lookup cp (special-casings ver)))
       ((when casing?) (special-casing->upper casing?)))
    (list (simple-uppercase-mapping cp ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lowercase-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-listp)
  :short "The @('Lowercase_Mapping') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the lowercase mapping
     of the line of @('SpecialCasing.txt') without conditions
     for the code point, if there is one,
     and otherwise its @('Simple_Lowercase_Mapping')."))
  (b* ((casing? (special-casing-map-lookup cp (special-casings ver)))
       ((when casing?) (special-casing->lower casing?)))
    (list (simple-lowercase-mapping cp ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define titlecase-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-listp)
  :short "The @('Titlecase_Mapping') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the titlecase mapping
     of the line of @('SpecialCasing.txt') without conditions
     for the code point, if there is one,
     and otherwise its @('Simple_Titlecase_Mapping')."))
  (b* ((casing? (special-casing-map-lookup cp (special-casings ver)))
       ((when casing?) (special-casing->title casing?)))
    (list (simple-titlecase-mapping cp ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-mappings-agree
  :short "When a full case mapping is a single code point,
          it is the simple case mapping."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard obtains the full case mappings
     from the mappings of @('SpecialCasing.txt')
     and from the simple case mappings,
     excluding the simple case mappings that would conflict
     [Unicode, Section 3.13.1].
     The mappings of @('SpecialCasing.txt') without conditions
     that are a single code point
     are the simple case mappings,
     so the two kinds of mappings agree
     wherever a full mapping is a single code point.
     For example, the lowercase mapping of
     U+1F88 GREEK CAPITAL LETTER ALPHA WITH PSILI AND PROSGEGRAMMENI
     in @('SpecialCasing.txt') is its simple lowercase mapping,
     U+1F80 GREEK SMALL LETTER ALPHA WITH PSILI AND YPOGEGRAMMENI,
     and its uppercase mapping there has two code points.
     We prove this by checking it on every code point, for each version;
     so adding a version checks it for that version.")
   (xdoc::p
    "The theorems are disabled by default:
     each one rewrites a mapping under a hypothesis about that mapping."))

  (local
   (define single-mapping-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (or (not (equal (len (uppercase-mapping cp ver)) 1))
              (equal (uppercase-mapping cp ver)
                     (list (simple-uppercase-mapping cp ver))))
          (or (not (equal (len (lowercase-mapping cp ver)) 1))
              (equal (lowercase-mapping cp ver)
                     (list (simple-lowercase-mapping cp ver))))
          (or (not (equal (len (titlecase-mapping cp ver)) 1))
              (equal (titlecase-mapping cp ver)
                     (list (simple-titlecase-mapping cp ver)))))
     :hooks nil))

  (local
   (std::deflist single-mapping-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (single-mapping-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel single-mapping-ok-listp-of-all-code-points
    (single-mapping-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable single-mapping-ok-listp-of-cons)

  (defrulel single-mapping-ok-holds
    (single-mapping-ok cp ver)
    :rule-classes nil
    :use (:instance
          single-mapping-ok-when-member-equal-of-single-mapping-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable single-mapping-ok)

  (defruled uppercase-mapping-when-single
    (implies (equal (len (uppercase-mapping cp ver)) 1)
             (equal (uppercase-mapping cp ver)
                    (list (simple-uppercase-mapping cp ver))))
    :enable single-mapping-ok
    :use single-mapping-ok-holds)

  (defruled lowercase-mapping-when-single
    (implies (equal (len (lowercase-mapping cp ver)) 1)
             (equal (lowercase-mapping cp ver)
                    (list (simple-lowercase-mapping cp ver))))
    :enable single-mapping-ok
    :use single-mapping-ok-holds)

  (defruled titlecase-mapping-when-single
    (implies (equal (len (titlecase-mapping cp ver)) 1)
             (equal (titlecase-mapping cp ver)
                    (list (simple-titlecase-mapping cp ver))))
    :enable single-mapping-ok
    :use single-mapping-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-mappings-examples
  :short "Examples of simple and full case mappings."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version:")
   (xdoc::ul
    (xdoc::li
     "U+00DF LATIN SMALL LETTER SHARP S is lowercase
      and has no single uppercase code point:
      its simple uppercase mapping is itself,
      its uppercase mapping is two U+0053 LATIN CAPITAL LETTER S,
      and its titlecase mapping is U+0053
      followed by U+0073 LATIN SMALL LETTER S.")
    (xdoc::li
     "The titlecase mapping of
      U+01C4 LATIN CAPITAL LETTER DZ WITH CARON is
      U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON,
      and its uppercase mapping is itself.")
    (xdoc::li
     "The lowercase mapping of
      U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE is
      U+0069 LATIN SMALL LETTER I
      followed by U+0307 COMBINING DOT ABOVE;
      its simple lowercase mapping is U+0069.")
    (xdoc::li
     "The uppercase mapping of
      U+FB03 LATIN SMALL LIGATURE FFI is
      the three letters F, F and I,
      and its titlecase mapping is
      F followed by the small letters f and i."))
   (xdoc::p
    "The mappings of some code points change from a version to the next.
     The uppercase mapping of
     U+A7D3 LATIN SMALL LETTER DOUBLE THORN
     is itself in Unicode 16.0.0;
     Unicode 17.0.0 adds U+A7D2 LATIN CAPITAL LETTER DOUBLE THORN,
     which is its uppercase mapping in 17.0.0 and 18.0.0."))

  (defrule case-mappings-of-u+00df-example
    (and (equal (simple-uppercase-mapping #x00DF ver) #x00DF)
         (equal (uppercase-mapping #x00DF ver) '(#x0053 #x0053))
         (equal (titlecase-mapping #x00DF ver) '(#x0053 #x0073))
         (equal (lowercase-mapping #x00DF ver) '(#x00DF)))
    :rule-classes nil
    :enable (simple-uppercase-mapping
             simple-uppercase-mappings
             uppercase-mapping
             titlecase-mapping
             lowercase-mapping
             special-casings))

  (defrule case-mappings-of-u+01c4-example
    (and (equal (titlecase-mapping #x01C4 ver) '(#x01C5))
         (equal (uppercase-mapping #x01C4 ver) '(#x01C4)))
    :rule-classes nil
    :enable (simple-uppercase-mapping
             simple-uppercase-mappings
             simple-titlecase-mapping
             simple-titlecase-mappings
             uppercase-mapping
             titlecase-mapping
             special-casings))

  (defrule case-mappings-of-u+0130-example
    (and (equal (lowercase-mapping #x0130 ver) '(#x0069 #x0307))
         (equal (simple-lowercase-mapping #x0130 ver) #x0069))
    :rule-classes nil
    :enable (simple-lowercase-mapping
             simple-lowercase-mappings
             lowercase-mapping
             special-casings))

  (defrule case-mappings-of-u+fb03-example
    (and (equal (uppercase-mapping #xFB03 ver) '(#x0046 #x0046 #x0049))
         (equal (titlecase-mapping #xFB03 ver) '(#x0046 #x0066 #x0069)))
    :rule-classes nil
    :enable (uppercase-mapping
             titlecase-mapping
             special-casings))

  (defrule uppercase-mapping-of-u+a7d3-example
    (and (equal (uppercase-mapping #xA7D3 (version-v16.0.0)) '(#xA7D3))
         (equal (uppercase-mapping #xA7D3 (version-v17.0.0)) '(#xA7D2))
         (equal (uppercase-mapping #xA7D3 (version-v18.0.0)) '(#xA7D2)))
    :rule-classes nil))
