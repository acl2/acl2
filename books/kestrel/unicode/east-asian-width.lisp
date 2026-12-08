; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "east-asian-width-tables")
(include-book "general-category")
(include-book "emoji")

(include-book "data/v16.0.0/east-asian-width")
(include-book "data/v17.0.0/east-asian-width")
(include-book "data/v18.0.0/east-asian-width")

(local (include-book "std/lists/top" :dir :system)) ; for DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ east-asian-width-property
  :parents (unicode)
  :short "The @('East_Asian_Width') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "East Asian Width [UAX #11] classifies characters
     by how wide they are in East Asian legacy character sets
     and in East Asian typography:
     fullwidth (@('F')), halfwidth (@('H')), wide (@('W')),
     narrow (@('Na')), ambiguous (@('A')), which is wide in some contexts
     and narrow in others, and neutral (@('N')),
     which is every other character.
     See @(see east-asian-width-tables) for the values.
     We take the property from the file @('EastAsianWidth.txt')
     of the Unicode Character Database, for each supported version.
     [UAX #11] says that the property is informative,
     and that the width of a character on a display
     is not always the one that the property suggests:
     a combining mark, for example, has the value of the characters
     that it is usually applied to.
     For widths on a display, see @(see display-width).")
   (xdoc::p
    "The property is not stable:
     a later version can give a code point another value."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define east-asian-width-runs ((ver versionp))
  :returns (runs east-asian-width-run-listp)
  :short "The @('East_Asian_Width') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *east-asian-width-v16.0.0*
                :v17.0.0 *east-asian-width-v17.0.0*
                :v18.0.0 *east-asian-width-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule east-asian-width-runs-cover-all-code-points
    (east-asian-width-run-list-covers-p
     0 #x10FFFF (east-asian-width-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree east-asian-width-tree
  :runs (east-asian-width-runs ver)
  :runs-name east-asian-width
  :enable (east-asian-width-runs)
  :short "The search tree of the runs of @('East_Asian_Width'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-east-asian-width ((cp code-point-p) (ver versionp))
  :returns (value east-asian-width-p)
  :short "The @('East_Asian_Width') of a code point,
          in a version of Unicode."
  (mbe :logic (east-asian-width-run-list-lookup
               cp (east-asian-width-runs ver))
       :exec (east-asian-width-range-tree-lookup
              cp (east-asian-width-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define east-asian-width-ranges ((value east-asian-width-p)
                                 (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('East_Asian_Width'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (east-asian-width-run-list-ranges value (east-asian-width-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-east-asian-width-ranges
    (equal (code-point-in-ranges-p cp (east-asian-width-ranges value ver))
           (equal (code-point-east-asian-width cp ver)
                  (east-asian-width-fix value)))
    :enable (code-point-east-asian-width
             code-point-in-east-asian-width-run-list-ranges))

  (defruled equal-of-code-point-east-asian-width
    (equal (equal (code-point-east-asian-width cp ver) value)
           (and (east-asian-width-p value)
                (code-point-in-ranges-p
                 cp (east-asian-width-ranges value ver))))
    :enable code-point-in-east-asian-width-ranges
    :disable east-asian-width-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection east-asian-width-theorems
  :short "The statements of [UAX #11] about the values
          of some classes of code points,
          checked on every code point for each version."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #11] says that the wide characters include
     the characters that have @('Emoji_Presentation'),
     except the regional indicators (ED4);
     that the private-use characters,
     whose @('General_Category') is @('Co'), are ambiguous
     (ED6 and Section 6.1),
     and so is U+FFFD REPLACEMENT CHARACTER (Section 4.2);
     and that the unassigned code points,
     whose @('General_Category') is @('Cn'),
     are wide in the ranges U+F900 to U+FAFF,
     U+20000 to U+2FFFD and U+30000 to U+3FFFD,
     and neutral elsewhere (Section 6.1).
     The regional indicators are neutral.
     Those are the ranges of the revision of [UAX #11] for Unicode 18.0.0;
     the revision for Unicode 17.0.0 also names
     the blocks from U+3400 to U+4DBF and from U+4E00 to U+9FFF,
     which have no unassigned code point in the supported versions,
     and ends the other two ranges at U+2FFFF and U+3FFFF,
     where the four noncharacters U+2FFFE, U+2FFFF, U+3FFFE and U+3FFFF,
     whose @('General_Category') is @('Cn'), are neutral.")
   (xdoc::p
    "The theorems are proved by checking them on every code point,
     for each version; so adding a version checks them for that version."))

  (define wide-unassigned-range-p ((cp code-point-p))
    :returns (yes/no booleanp)
    :short "Check if a code point is in one of the ranges
            where the unassigned code points are wide [UAX #11, Section 6.1]."
    (b* ((cp (code-point-fix cp)))
      (or (and (<= #xF900 cp) (<= cp #xFAFF))
          (and (<= #x20000 cp) (<= cp #x2FFFD))
          (and (<= #x30000 cp) (<= cp #x3FFFD))))
    :hooks (:fix))

  (local
   (define east-asian-width-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((value (code-point-east-asian-width cp ver))
          (gc (code-point-general-category cp ver)))
       (and (or (not (emoji-presentation-p cp ver))
                (regional-indicator-p cp ver)
                (equal value (east-asian-width-wide)))
            (or (not (regional-indicator-p cp ver))
                (equal value (east-asian-width-neutral)))
            (or (not (equal gc (general-category-private-use)))
                (equal value (east-asian-width-ambiguous)))
            (or (not (equal gc (general-category-unassigned)))
                (equal value
                       (if (wide-unassigned-range-p cp)
                           (east-asian-width-wide)
                         (east-asian-width-neutral))))))
     :hooks nil))

  (local
   (std::deflist east-asian-width-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (east-asian-width-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel east-asian-width-ok-listp-of-all-code-points
    (east-asian-width-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable east-asian-width-ok-listp-of-cons)

  (defrulel east-asian-width-ok-holds
    (east-asian-width-ok cp ver)
    :rule-classes nil
    :use (:instance
          east-asian-width-ok-when-member-equal-of-east-asian-width-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable east-asian-width-ok)

  (defrule east-asian-width-when-emoji-presentation-p
    (implies (and (emoji-presentation-p cp ver)
                  (not (regional-indicator-p cp ver)))
             (equal (code-point-east-asian-width cp ver)
                    (east-asian-width-wide)))
    :enable east-asian-width-ok
    :use east-asian-width-ok-holds)

  (defrule east-asian-width-when-regional-indicator-p
    (implies (regional-indicator-p cp ver)
             (equal (code-point-east-asian-width cp ver)
                    (east-asian-width-neutral)))
    :enable east-asian-width-ok
    :use east-asian-width-ok-holds)

  (defrule east-asian-width-when-private-use
    (implies (equal (code-point-general-category cp ver)
                    (general-category-private-use))
             (equal (code-point-east-asian-width cp ver)
                    (east-asian-width-ambiguous)))
    :enable east-asian-width-ok
    :use east-asian-width-ok-holds)

  (defrule east-asian-width-when-unassigned
    (implies (equal (code-point-general-category cp ver)
                    (general-category-unassigned))
             (equal (code-point-east-asian-width cp ver)
                    (if (wide-unassigned-range-p cp)
                        (east-asian-width-wide)
                      (east-asian-width-neutral))))
    :enable east-asian-width-ok
    :use east-asian-width-ok-holds)

  (defrule east-asian-width-of-u+fffd
    (equal (code-point-east-asian-width #xFFFD ver)
           (east-asian-width-ambiguous))
    :enable (version-fix-in-terms-of-version-case
             code-point-east-asian-width
             east-asian-width-runs)))
