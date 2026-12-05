; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "indic-syllabic-category")
(include-book "indic-conjunct-break")
(include-book "scripts")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ indic-conjunct-break-derivation
  :parents (indic-conjunct-break-property)
  :short "How @('Indic_Conjunct_Break') is derived from other properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "Unicode Standard Annex #44, Unicode Character Database,
     which we cite as [UAX #44],
     says how the values of @('Indic_Conjunct_Break') (@('InCB'))
     are derived from
     @('Indic_Syllabic_Category') (@('InSC'),
     see @(see indic-syllabic-category-property)),
     @('Grapheme_Cluster_Break')
     (see @(see grapheme-cluster-break-property))
     and the scripts of the code points
     (see @(see scripts)),
     as sets of code points in the notation of UnicodeSet.
     The derivation is in the entry of the property
     in [UAX #44, revision 34, Table 9] for Unicode 16.0.0,
     and in [UAX #44, Section 5.3.1]
     in revisions 36 and 38, for Unicode 17.0.0 and 18.0.0:")
   (xdoc::ul
    (xdoc::li
     "The virama scripts are the scripts whose conjuncts
      are made with a sign whose @('InSC') is @('Virama'):
      Bengali, Devanagari, Gujarati, Malayalam, Oriya and Telugu,
      and also Balinese and Javanese from Unicode 17.0.0 on.")
    (xdoc::li
     "The invisible stacker scripts are the scripts whose conjuncts
      are made with a sign whose @('InSC') is @('Invisible_Stacker'):
      none in Unicode 16.0.0,
      and from Unicode 17.0.0 on
      Chakma, Dives Akuru, Kawi, Kharoshthi, Khmer, Meetei Mayek,
      Myanmar, Soyombo, Sundanese, Tai Tham, Tulu-Tigalari
      and Zanabazar Square.")
    (xdoc::li
     "The conjunct linking scripts are those of the two sets.
      A code point is in a set of scripts
      if its @('Script') is one of them,
      in Unicode 16.0.0 and 17.0.0,
      and if one of them is in its @('Script_Extensions'),
      in Unicode 18.0.0.")
    (xdoc::li
     "The linkers are the code points of the conjunct linking scripts
      whose @('InSC') is @('Virama'),
      or, from Unicode 17.0.0 on, @('Invisible_Stacker'),
      or, from Unicode 18.0.0 on, @('Consonant_With_Stacker').")
    (xdoc::li
     "The consonants are the code points of the conjunct linking scripts
      whose @('InSC') is @('Consonant'),
      the code points of the invisible stacker scripts
      whose @('InSC') is @('Vowel_Independent'),
      and, from Unicode 17.0.0 on,
      U+1B0B BALINESE LETTER RA REPA TEDUNG
      and U+1B0C BALINESE LETTER LA LENGA.")
    (xdoc::li
     "The code points whose @('InCB') is @('Extend')
      are those whose @('Grapheme_Cluster_Break') is
      @('Extend') or @('ZWJ'),
      except the linkers, the consonants,
      and U+200C ZERO WIDTH NON-JOINER.")
    (xdoc::li
     "Every other code point has the value @('None')."))
   (xdoc::p
    "In each supported version,
     the ranges of the code points that have each value
     of @('Indic_Conjunct_Break') other than @('None')
     are those of the derivation of that version:
     see @(see indic-conjunct-break-derivation-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define script-list-ranges ((scripts script-listp) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points of some scripts,
          in the sense of the derivation of @('Indic_Conjunct_Break')
          of a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "In Unicode 16.0.0 and 17.0.0, these are the code points
     whose @('Script') is one of the scripts:
     the derivation writes @('\\p{sc=X}') for script @('X').
     In Unicode 18.0.0, they are the code points
     whose @('Script_Extensions') has one of the scripts:
     the derivation writes @('\\p{scx=X}')."))
  (if (endp scripts)
      nil
    (ranges-union (version-case ver
                                :v16.0.0 (script-ranges (car scripts) ver)
                                :v17.0.0 (script-ranges (car scripts) ver)
                                :v18.0.0 (script-extensions-ranges
                                          (car scripts) ver))
                  (script-list-ranges (cdr scripts) ver)))
  :verify-guards :after-returns
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define virama-script-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points of the virama scripts,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the set @('viramaScripts') of [UAX #44, Section 5.3.1];
     see @(see indic-conjunct-break-derivation)."))
  (script-list-ranges
   (version-case ver
                 :v16.0.0 (list (script-bengali)
                                (script-devanagari)
                                (script-gujarati)
                                (script-malayalam)
                                (script-oriya)
                                (script-telugu))
                 :v17.0.0 (list (script-balinese)
                                (script-bengali)
                                (script-devanagari)
                                (script-gujarati)
                                (script-javanese)
                                (script-malayalam)
                                (script-oriya)
                                (script-telugu))
                 :v18.0.0 (list (script-balinese)
                                (script-bengali)
                                (script-devanagari)
                                (script-gujarati)
                                (script-javanese)
                                (script-malayalam)
                                (script-oriya)
                                (script-telugu)))
   ver)
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define invisible-stacker-script-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points of the invisible stacker scripts,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the set @('invisibleStackerScripts')
     of [UAX #44, Section 5.3.1], which is empty in Unicode 16.0.0;
     see @(see indic-conjunct-break-derivation)."))
  (b* ((scripts (list (script-chakma)
                      (script-dives-akuru)
                      (script-kawi)
                      (script-kharoshthi)
                      (script-khmer)
                      (script-tai-tham)
                      (script-meetei-mayek)
                      (script-myanmar)
                      (script-soyombo)
                      (script-sundanese)
                      (script-tulu-tigalari)
                      (script-zanabazar-square))))
    (version-case ver
                  :v16.0.0 nil
                  :v17.0.0 (script-list-ranges scripts ver)
                  :v18.0.0 (script-list-ranges scripts ver)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define conjunct-linking-script-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points of the conjunct linking scripts,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the set @('conjunctLinkingScripts')
     of [UAX #44, Section 5.3.1]:
     the virama scripts and the invisible stacker scripts."))
  (ranges-union (virama-script-ranges ver)
                (invisible-stacker-script-ranges ver))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define derived-linker-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Linker')
          by the derivation of a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are the code points of the conjunct linking scripts
     whose @('Indic_Syllabic_Category') is @('Virama'),
     or, from Unicode 17.0.0 on, @('Invisible_Stacker'),
     or, from Unicode 18.0.0 on, @('Consonant_With_Stacker')."))
  (b* ((virama (indic-syllabic-category-ranges
                (indic-syllabic-category-virama) ver))
       (stacker (indic-syllabic-category-ranges
                 (indic-syllabic-category-invisible-stacker) ver))
       (with-stacker (indic-syllabic-category-ranges
                      (indic-syllabic-category-consonant-with-stacker) ver)))
    (ranges-intersection
     (conjunct-linking-script-ranges ver)
     (version-case ver
                   :v16.0.0 virama
                   :v17.0.0 (ranges-union virama stacker)
                   :v18.0.0 (ranges-union (ranges-union virama stacker)
                                          with-stacker))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define derived-consonant-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Consonant')
          by the derivation of a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are the code points of the conjunct linking scripts
     whose @('Indic_Syllabic_Category') is @('Consonant'),
     the code points of the invisible stacker scripts
     whose @('Indic_Syllabic_Category') is @('Vowel_Independent'),
     and, from Unicode 17.0.0 on, U+1B0B and U+1B0C."))
  (ranges-union
   (ranges-union
    (ranges-intersection (conjunct-linking-script-ranges ver)
                         (indic-syllabic-category-ranges
                          (indic-syllabic-category-consonant) ver))
    (ranges-intersection (invisible-stacker-script-ranges ver)
                         (indic-syllabic-category-ranges
                          (indic-syllabic-category-vowel-independent) ver)))
   (version-case ver
                 :v16.0.0 nil
                 :v17.0.0 (list (range #x1B0B #x1B0C))
                 :v18.0.0 (list (range #x1B0B #x1B0C))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define derived-extend-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Extend')
          by the derivation of a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are the code points whose @('Grapheme_Cluster_Break')
     is @('Extend') or @('ZWJ'),
     except the linkers, the consonants,
     and U+200C ZERO WIDTH NON-JOINER."))
  (ranges-difference
   (ranges-difference
    (ranges-difference
     (ranges-union (grapheme-cluster-break-ranges
                    (grapheme-cluster-break-extend) ver)
                   (grapheme-cluster-break-ranges
                    (grapheme-cluster-break-zwj) ver))
     (derived-linker-ranges ver))
    (derived-consonant-ranges ver))
   (list (range #x200C #x200C)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection indic-conjunct-break-derivation-theorems
  :short "The values of @('Indic_Conjunct_Break')
          are those of its derivation, in each supported version."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each theorem is proved by evaluation on the tables, for each version:
     the ranges of the code points that have the value
     are equal to the ranges that the derivation computes
     with the operations of @(see range-operations).
     The code points whose value is @('None') are the others,
     because @(tsee code-point-indic-conjunct-break)
     gives @('None') to the code points that are in none of the three lists
     (see @(see indic-conjunct-break-theorems))."))

  (defrule indic-conjunct-break-linker-ranges-derivation
    (equal (indic-conjunct-break-linker-ranges ver)
           (derived-linker-ranges ver))
    :enable (indic-conjunct-break-linker-ranges
             derived-linker-ranges
             conjunct-linking-script-ranges
             virama-script-ranges
             invisible-stacker-script-ranges
             script-list-ranges
             script-ranges
             script-runs
             script-extensions-ranges
             script-extensions-runs
             indic-syllabic-category-ranges
             indic-syllabic-category-runs))

  (defrule indic-conjunct-break-consonant-ranges-derivation
    (equal (indic-conjunct-break-consonant-ranges ver)
           (derived-consonant-ranges ver))
    :enable (indic-conjunct-break-consonant-ranges
             derived-consonant-ranges
             conjunct-linking-script-ranges
             virama-script-ranges
             invisible-stacker-script-ranges
             script-list-ranges
             script-ranges
             script-runs
             script-extensions-ranges
             script-extensions-runs
             indic-syllabic-category-ranges
             indic-syllabic-category-runs))

  (defrule indic-conjunct-break-extend-ranges-derivation
    (equal (indic-conjunct-break-extend-ranges ver)
           (derived-extend-ranges ver))
    :enable (indic-conjunct-break-extend-ranges
             derived-extend-ranges
             derived-linker-ranges
             derived-consonant-ranges
             conjunct-linking-script-ranges
             virama-script-ranges
             invisible-stacker-script-ranges
             script-list-ranges
             script-ranges
             script-runs
             script-extensions-ranges
             script-extensions-runs
             indic-syllabic-category-ranges
             indic-syllabic-category-runs
             grapheme-cluster-break-ranges
             grapheme-cluster-break-runs)))
