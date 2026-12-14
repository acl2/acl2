; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-brackets")
(include-book "bidi-class")
(include-book "general-category")
(include-book "range-trees")
(include-book "data/v16.0.0/bidi-mirroring")
(include-book "data/v17.0.0/bidi-mirroring")
(include-book "data/v18.0.0/bidi-mirroring")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-mirroring
  :parents (unicode)
  :short "The mirrored characters and their mirroring glyphs:
          the properties @('Bidi_Mirrored') and @('Bidi_Mirroring_Glyph')."
  :long
  (xdoc::topstring
   (xdoc::p
    "When a character such as a parenthesis
     is displayed in text that runs from right to left,
     it is drawn as its mirror image:
     an opening parenthesis opens toward the left
     [UAX #9, rule L4 and Section 7].
     The characters whose glyph is to be mirrored
     are those with the property @('Bidi_Mirrored')
     [Unicode, Section 4.7]: see @(tsee bidi-mirrored-p).")
   (xdoc::p
    "The property @('Bidi_Mirroring_Glyph') helps to draw the mirror image:
     for a character, it is another character
     whose usual glyph is the mirror image of the usual glyph of the first.
     The @('Bidi_Mirroring_Glyph') of U+0028 LEFT PARENTHESIS
     is U+0029 RIGHT PARENTHESIS.
     Most code points have none.
     The property is informative.
     Every character with a @('Bidi_Mirroring_Glyph')
     has @('Bidi_Mirrored');
     some characters with @('Bidi_Mirrored'),
     such as U+222B INTEGRAL,
     have no character with the mirrored glyph
     and so no @('Bidi_Mirroring_Glyph').")
   (xdoc::p
    "We take @('Bidi_Mirrored') from field 9
     of the file @('UnicodeData.txt')
     of the Unicode Character Database, for each supported version,
     and @('Bidi_Mirroring_Glyph') from the file @('BidiMirroring.txt').
     The tool that generates the tables checks that field 9
     agrees with the file @('extracted/DerivedBinaryProperties.txt').
     There are 554 code points with @('Bidi_Mirrored')
     in Unicode 16.0.0 and 17.0.0, and 570 in 18.0.0;
     428 of them have a mirroring glyph
     in 16.0.0 and 17.0.0, and 438 in 18.0.0."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-mirrored-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Bidi_Mirrored') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *bidi-mirrored-v16.0.0*
                :v17.0.0 *bidi-mirrored-v17.0.0*
                :v18.0.0 *bidi-mirrored-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree bidi-mirrored-tree
  :ranges (bidi-mirrored-ranges ver)
  :enable (bidi-mirrored-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Bidi_Mirrored') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define bidi-mirrored-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Bidi_Mirrored') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character with this property is drawn as its mirror image
     in text that runs from right to left [UAX #9, rule L4].
     U+0028 LEFT PARENTHESIS, U+003C LESS-THAN SIGN
     and U+222B INTEGRAL have it."))
  (mbe :logic (code-point-in-ranges-p cp (bidi-mirrored-ranges ver))
       :exec (code-point-in-range-tree-p cp (bidi-mirrored-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-mirroring-glyphs ((ver versionp))
  :returns (map mirroring-mapp)
  :short "The map from the code points that have a mirroring glyph
          to that glyph, in a version of Unicode."
  (version-case ver
                :v16.0.0 *bidi-mirroring-v16.0.0*
                :v17.0.0 *bidi-mirroring-v17.0.0*
                :v18.0.0 *bidi-mirroring-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-bidi-mirroring-glyph ((cp code-point-p) (ver versionp))
  :returns (mirror? code-point-option-p)
  :short "The @('Bidi_Mirroring_Glyph') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil') for a code point that has none."))
  (mirroring-map-lookup cp (bidi-mirroring-glyphs ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-mirror-code-point ((cp code-point-p) (ver versionp))
  :returns (mirror code-point-p)
  :short "The code point that is displayed for a code point
          at a level from right to left, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the mirroring glyph of the code point if it has one
     (see @(see bidi-mirroring)), and the code point itself otherwise
     [UAX #9, rule L4]."))
  (b* ((glyph? (code-point-bidi-mirroring-glyph cp ver)))
    (if glyph?
        (code-point-fix glyph?)
      (code-point-fix cp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-mirror-code-points ((cps code-point-listp) (ver versionp))
  :returns (mirrors code-point-listp)
  :short "The code points that are displayed for the code points of a list
          at a level from right to left, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee bidi-mirror-code-point).
     The order of the list is kept."))
  (if (endp cps)
      nil
    (cons (bidi-mirror-code-point (car cps) ver)
          (bidi-mirror-code-points (cdr cps) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-mirroring-theorems
  :short "The mirroring glyph of a mirroring glyph is the first code point,
          the partner of a paired bracket is its mirroring glyph,
          a mirroring glyph is a scalar value,
          and the code points with a mirroring glyph,
          and the paired brackets, have @('Bidi_Mirrored')."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the code points with a mirroring glyph come in pairs,
     and each paired bracket (see @(see bidi-paired-brackets))
     is the mirror image of its partner.
     No mirroring glyph is a surrogate code point,
     so replacing characters by their mirroring glyphs
     keeps a list of scalar values a list of scalar values.")
   (xdoc::p
    "A code point with a mirroring glyph has @('Bidi_Mirrored'),
     and so has its mirroring glyph.
     A paired bracket has @('Bidi_Mirrored'):
     this is a row of the table of
     [Stability, Property Value Stability],
     whose other half, that a paired bracket
     has the bidirectional class @('ON'),
     is in @(see bidi-brackets-are-neutral).
     In the supported versions,
     every code point with @('Bidi_Mirrored')
     has the bidirectional class @('ON') (@('Other_Neutral')),
     and is assigned.")
   (xdoc::p
    "We prove these by checking them on every code point,
     for each version;
     so adding a version checks them for that version."))

  (local
   (define mirror-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((mirror? (code-point-bidi-mirroring-glyph cp ver))
          (bracket? (code-point-bidi-bracket cp ver)))
       (and (or (not mirror?)
                (equal (code-point-bidi-mirroring-glyph mirror? ver)
                       (code-point-fix cp)))
            (or (not mirror?)
                (scalar-value-p mirror?))
            (or (not bracket?)
                (equal mirror?
                       (bidi-bracket-case bracket?
                                          :open bracket?.partner
                                          :close bracket?.partner)))
            (or (not mirror?)
                (bidi-mirrored-p cp ver))
            (or (not bracket?)
                (bidi-mirrored-p cp ver))
            (or (not (bidi-mirrored-p cp ver))
                (and (equal (code-point-bidi-class cp ver)
                            (bidi-class-other-neutral))
                     (assigned-p cp ver)))))
     :hooks nil))

  (local
   (std::deflist mirror-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (mirror-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel mirror-ok-listp-of-all-code-points
    (mirror-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable mirror-ok-listp-of-cons)

  (defrulel mirror-ok-holds
    (mirror-ok cp ver)
    :rule-classes nil
    :use (:instance mirror-ok-when-member-equal-of-mirror-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable mirror-ok)

  (defrule code-point-bidi-mirroring-glyph-of-code-point-bidi-mirroring-glyph
    (b* ((mirror? (code-point-bidi-mirroring-glyph cp ver)))
      (implies mirror?
               (equal (code-point-bidi-mirroring-glyph mirror? ver)
                      (code-point-fix cp))))
    :enable mirror-ok
    :use mirror-ok-holds)

  (defrule scalar-value-p-of-code-point-bidi-mirroring-glyph
    (b* ((mirror? (code-point-bidi-mirroring-glyph cp ver)))
      (implies mirror?
               (scalar-value-p mirror?)))
    :enable mirror-ok
    :use mirror-ok-holds)

  (defrule code-point-bidi-mirroring-glyph-when-bracket
    (b* ((bracket? (code-point-bidi-bracket cp ver)))
      (implies bracket?
               (equal (code-point-bidi-mirroring-glyph cp ver)
                      (bidi-bracket-case bracket?
                                         :open bracket?.partner
                                         :close bracket?.partner))))
    :enable mirror-ok
    :use mirror-ok-holds)

  (defrule bidi-mirrored-p-when-code-point-bidi-mirroring-glyph
    (implies (code-point-bidi-mirroring-glyph cp ver)
             (bidi-mirrored-p cp ver))
    :enable mirror-ok
    :use mirror-ok-holds)

  (defrule bidi-mirrored-p-of-code-point-bidi-mirroring-glyph
    (b* ((mirror? (code-point-bidi-mirroring-glyph cp ver)))
      (implies mirror?
               (bidi-mirrored-p mirror? ver)))
    :disable
    (bidi-mirrored-p-when-code-point-bidi-mirroring-glyph
     code-point-bidi-mirroring-glyph-of-code-point-bidi-mirroring-glyph)
    :use ((:instance bidi-mirrored-p-when-code-point-bidi-mirroring-glyph
                     (cp (code-point-bidi-mirroring-glyph cp ver)))
          code-point-bidi-mirroring-glyph-of-code-point-bidi-mirroring-glyph))

  (defrule bidi-mirrored-p-when-code-point-bidi-bracket
    (implies (code-point-bidi-bracket cp ver)
             (bidi-mirrored-p cp ver))
    :enable mirror-ok
    :use mirror-ok-holds)

  (defrule code-point-bidi-class-when-bidi-mirrored-p
    (implies (bidi-mirrored-p cp ver)
             (equal (code-point-bidi-class cp ver)
                    (bidi-class-other-neutral)))
    :enable mirror-ok
    :use mirror-ok-holds)

  (defrule assigned-p-when-bidi-mirrored-p
    (implies (bidi-mirrored-p cp ver)
             (assigned-p cp ver))
    :enable mirror-ok
    :use mirror-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-mirrored-across-versions
  :short "A code point that is assigned in a version of Unicode
          has @('Bidi_Mirrored') in a later version
          exactly when it has it in that version."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a fact about the supported versions,
     in the order of @(tsee version<=),
     not a promise of the Unicode Standard.
     It is proved by evaluation on the tables, for each pair of versions:
     each range of the property in the earlier version
     is within such a range of the later one,
     and each range of the later one
     is within the ranges of the earlier one
     and of the code points that are not assigned in the earlier one.
     The 16 code points that Unicode 18.0.0 adds to the property
     are assigned in that version.")
   (xdoc::p
    "The rule is disabled by default:
     it has a version in its hypotheses
     that is not in its left side."))

  (defrulel bidi-mirrored-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (bidi-mirrored-ranges ver1)
                                     (bidi-mirrored-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             bidi-mirrored-ranges))

  (defrulel bidi-mirrored-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (bidi-mirrored-ranges ver2)
              (ranges-union
               (bidi-mirrored-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             bidi-mirrored-ranges
             general-category-ranges
             general-category-runs))

  (defruled bidi-mirrored-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (bidi-mirrored-p cp ver2)
                    (bidi-mirrored-p cp ver1)))
    :enable (bidi-mirrored-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (bidi-mirrored-ranges ver2))
                    (sups (ranges-union
                           (bidi-mirrored-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1))))))
