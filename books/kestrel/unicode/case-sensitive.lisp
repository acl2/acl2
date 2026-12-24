; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "case-mappings")
(include-book "case-folding")
(include-book "lowercase")

(include-book "std/util/defconsts" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-sensitive
  :parents (unicode unspecified-behavior)
  :short "The code points that are case sensitive,
          a property of [ICU]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Case_Sensitive') property is not a property of Unicode:
     [ICU] defines it, and says that a character has it
     if it is the source of a case mapping
     or is in the target of a case mapping.
     Here the case mappings are the six of @(see case-mappings),
     simple and full, to uppercase, lowercase and titlecase,
     and the two case foldings of @(see case-folding),
     simple and full;
     and the source of a mapping is a code point
     that the mapping does not map to itself.
     So a code point is case sensitive
     if one of these eight mappings changes it,
     or if it is one of the code points to which
     one of these mappings maps a code point that it changes.
     The mappings that depend on the context or on the language
     (see @(see casing-contexts) and @(see tailored-case-conversions))
     do not count.
     That these are the mappings that [ICU] means
     is not in its documentation:
     we have compared the property that is defined here
     with the one of the ICU library, on every code point.")
   (xdoc::p
    "A case sensitive code point need not be a letter:
     U+0307 COMBINING DOT ABOVE is case sensitive,
     and the full lowercase mapping of
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE ends with it.
     And a lowercase letter need not be case sensitive:
     U+00AA FEMININE ORDINAL INDICATOR
     has the @('Lowercase') property and is not
     (see @(see case-sensitive-examples)).")
   (xdoc::p
    "The set of the case sensitive code points is computed
     from the tables of the mappings when this book is certified,
     as a map from each of its code points to a witness
     (see @(tsee witness-map)):
     a code point that some mapping changes,
     and that is the code point itself or is mapped to it.
     Two theorems say that the map has exactly the code points
     of the definition above."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define case-mapping-changes ((cp code-point-p) (ver versionp))
  :returns (cps code-point-listp)
  :short "A code point and the code points
          that its case mappings and case foldings map it to,
          if one of them changes it,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the property @('Case_Sensitive') of [ICU]
     (see @(see case-sensitive)).
     If each of the eight mappings maps the code point to itself,
     the result is the empty list.
     Otherwise the result has the code point,
     which is the source of a mapping,
     and then the code points of its eight mappings,
     which are the targets:
     the simple uppercase, lowercase and titlecase mappings,
     the simple case folding,
     the full uppercase, lowercase and titlecase mappings,
     and the full case folding."))
  (b* ((cp (code-point-fix cp))
       (simple-upper (simple-uppercase-mapping cp ver))
       (simple-lower (simple-lowercase-mapping cp ver))
       (simple-title (simple-titlecase-mapping cp ver))
       (simple-fold (simple-case-folding cp ver))
       (upper (uppercase-mapping cp ver))
       (lower (lowercase-mapping cp ver))
       (title (titlecase-mapping cp ver))
       (fold (full-case-folding cp ver))
       ((when (and (equal simple-upper cp)
                   (equal simple-lower cp)
                   (equal simple-title cp)
                   (equal simple-fold cp)
                   (equal upper (list cp))
                   (equal lower (list cp))
                   (equal title (list cp))
                   (equal fold (list cp))))
        nil))
    (list* cp
           simple-upper
           simple-lower
           simple-title
           simple-fold
           (append upper lower title fold)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define case-sensitive-witnesses ((cps code-point-listp)
                                  (ver versionp)
                                  (map witness-mapp))
  :returns (new-map witness-mapp :hints (("Goal" :induct t)))
  :short "Add to a map of witnesses
          the case sensitive code points of [ICU]
          that the code points of a list are witnesses of,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each code point of the list that a case mapping or case folding changes
     is the witness of itself
     and of the code points of its mappings
     (see @(tsee case-mapping-changes)),
     unless they are in the map already."))
  (b* ((map (witness-map-fix map))
       ((when (endp cps)) map)
       (cp (code-point-fix (car cps)))
       (map (witness-map-add (case-mapping-changes cp ver) cp map)))
    (case-sensitive-witnesses (cdr cps) ver map))
  :hooks nil
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-sensitive-tables
  :short "The maps from the case sensitive code points of [ICU]
          to their witnesses, for each version."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each map we check that it has the type
     of the maps of witnesses.")
   (xdoc::p
    "The maps are defined with @(tsee defconsts), not @(tsee defconst):
     they are computed when this book is certified
     and kept in its certificate,
     so they are not computed again each time the book is included."))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defconsts *case-sensitive-witnesses-v16.0.0*
    (case-sensitive-witnesses (all-code-points)
                              (version-v16.0.0)
                              (tmap::empty)))

  (defconsts *case-sensitive-witnesses-v17.0.0*
    (case-sensitive-witnesses (all-code-points)
                              (version-v17.0.0)
                              (tmap::empty)))

  (defconsts *case-sensitive-witnesses-v18.0.0*
    (case-sensitive-witnesses (all-code-points)
                              (version-v18.0.0)
                              (tmap::empty)))

  (assert-event
   (and (witness-mapp *case-sensitive-witnesses-v16.0.0*)
        (witness-mapp *case-sensitive-witnesses-v17.0.0*)
        (witness-mapp *case-sensitive-witnesses-v18.0.0*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define case-sensitive-witness-map ((ver versionp))
  :returns (map witness-mapp)
  :short "The map from the case sensitive code points of [ICU]
          to their witnesses, in a version of Unicode."
  (version-case ver
                :v16.0.0 *case-sensitive-witnesses-v16.0.0*
                :v17.0.0 *case-sensitive-witnesses-v17.0.0*
                :v18.0.0 *case-sensitive-witnesses-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define case-sensitive-witness ((cp code-point-p) (ver versionp))
  :returns (witness? code-point-option-p)
  :short "A code point that shows that a code point
          is case sensitive in the sense of [ICU],
          if there is one, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil') if the code point is not case sensitive.
     Otherwise it is a code point that a case mapping
     or a case folding changes,
     and that is the given code point or is mapped to it:
     see @(tsee case-mapping-changes)."))
  (witness-map-lookup cp (case-sensitive-witness-map ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define case-sensitive-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the property @('Case_Sensitive')
          of [ICU], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if a case mapping or a case folding changes it,
     or maps to it a code point that it changes:
     see @(see case-sensitive)."))
  (and (case-sensitive-witness cp ver) t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-sensitive-theorems
  :short "A code point is case sensitive in the sense of [ICU]
          exactly when it is a source or in a target
          of a case mapping or of a case folding."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that the code points
     of @(tsee case-mapping-changes), for any code point,
     are case sensitive:
     the code point itself, if one of its mappings changes it,
     and then the code points of its mappings.
     The second theorem says that a case sensitive code point
     is among the code points of @(tsee case-mapping-changes)
     for some code point, namely its witness.
     The third is the case of the first for the source of a mapping.")
   (xdoc::p
    "We prove them by checking them on every code point, for each version;
     so adding a version checks them for that version."))

  (local
   (std::deflist case-sensitive-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (case-sensitive-p x ver)))

  (defrulel case-sensitive-listp-of-version-fix
    (equal (case-sensitive-listp x (version-fix ver))
           (case-sensitive-listp x ver))
    :induct t
    :enable case-sensitive-listp)

  (local
   (define case-sensitive-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (case-sensitive-listp (case-mapping-changes cp ver) ver)
          (or (not (case-sensitive-witness cp ver))
              (and (member-equal (code-point-fix cp)
                                 (case-mapping-changes
                                  (case-sensitive-witness cp ver)
                                  ver))
                   t)))
     :hooks nil))

  (local
   (std::deflist case-sensitive-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (case-sensitive-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel case-sensitive-ok-listp-of-all-code-points
    (case-sensitive-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable case-sensitive-ok-listp-of-cons)

  (defrulel case-sensitive-ok-holds
    (case-sensitive-ok cp ver)
    :rule-classes nil
    :use (:instance
          case-sensitive-ok-when-member-equal-of-case-sensitive-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable case-sensitive-ok)

  (defrule case-sensitive-p-when-member-equal-of-case-mapping-changes
    (implies (member-equal x (case-mapping-changes cp ver))
             (case-sensitive-p x ver))
    :enable case-sensitive-ok
    :use case-sensitive-ok-holds)

  (defrule member-equal-of-case-mapping-changes-of-case-sensitive-witness
    (implies (case-sensitive-p cp ver)
             (member-equal (code-point-fix cp)
                           (case-mapping-changes
                            (case-sensitive-witness cp ver)
                            ver)))
    :enable (case-sensitive-ok
             case-sensitive-p)
    :use case-sensitive-ok-holds)

  (defrule case-sensitive-p-when-case-mapping-changes
    (implies (case-mapping-changes cp ver)
             (case-sensitive-p cp ver))
    :use (:instance case-sensitive-p-when-member-equal-of-case-mapping-changes
                    (x (code-point-fix cp)))
    :enable case-mapping-changes
    :disable case-sensitive-p-when-member-equal-of-case-mapping-changes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-sensitive-examples
  :short "Examples of code points that are case sensitive
          in the sense of [ICU], and of code points that are not."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version, these are case sensitive:
     U+0041 LATIN CAPITAL LETTER A and U+0061 LATIN SMALL LETTER A;
     U+00DF LATIN SMALL LETTER SHARP S,
     whose full uppercase mapping is two letters;
     U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON,
     which is a titlecase letter;
     U+03C2 GREEK SMALL LETTER FINAL SIGMA;
     U+0345 COMBINING GREEK YPOGEGRAMMENI, which is a nonspacing mark
     with an uppercase mapping;
     U+2160 ROMAN NUMERAL ONE, which is a letter number,
     and U+24B6 CIRCLED LATIN CAPITAL LETTER A, which is a symbol;
     and three code points that no mapping changes
     and that are in mappings of other code points:
     U+0307 COMBINING DOT ABOVE, U+0300 COMBINING GRAVE ACCENT
     and U+02BC MODIFIER LETTER APOSTROPHE.
     The witness of U+0307 is
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE,
     whose full lowercase mapping is the letter i and U+0307.")
   (xdoc::p
    "These are not case sensitive:
     U+0030 DIGIT ZERO and U+0020 SPACE;
     U+00AA FEMININE ORDINAL INDICATOR
     and U+02B0 MODIFIER LETTER SMALL H,
     which have the @('Lowercase') property;
     U+4E00, which is a CJK unified ideograph;
     and U+0303 COMBINING TILDE."))

  (defrulel case-sensitive-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (case-sensitive-p #x0041 ver)
           (case-sensitive-p #x0061 ver)
           (case-sensitive-p #x00DF ver)
           (case-sensitive-p #x01C5 ver)
           (case-sensitive-p #x03C2 ver)
           (case-sensitive-p #x0345 ver)
           (case-sensitive-p #x2160 ver)
           (case-sensitive-p #x24B6 ver)
           (case-sensitive-p #x0307 ver)
           (case-sensitive-p #x0300 ver)
           (case-sensitive-p #x02BC ver)
           (equal (case-mapping-changes #x0307 ver) nil)
           (equal (case-sensitive-witness #x0307 ver) #x0130)
           (equal (lowercase-mapping #x0130 ver) '(#x0069 #x0307))
           (lowercase-p #x00AA ver)
           (lowercase-p #x02B0 ver)
           (not (case-sensitive-p #x0030 ver))
           (not (case-sensitive-p #x0020 ver))
           (not (case-sensitive-p #x00AA ver))
           (not (case-sensitive-p #x02B0 ver))
           (not (case-sensitive-p #x4E00 ver))
           (not (case-sensitive-p #x0303 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule case-sensitive-examples
    (and (case-sensitive-p #x0041 ver)
         (case-sensitive-p #x0061 ver)
         (case-sensitive-p #x00DF ver)
         (case-sensitive-p #x01C5 ver)
         (case-sensitive-p #x03C2 ver)
         (case-sensitive-p #x0345 ver)
         (case-sensitive-p #x2160 ver)
         (case-sensitive-p #x24B6 ver)
         (case-sensitive-p #x0307 ver)
         (case-sensitive-p #x0300 ver)
         (case-sensitive-p #x02BC ver)
         (equal (case-mapping-changes #x0307 ver) nil)
         (equal (case-sensitive-witness #x0307 ver) #x0130)
         (equal (lowercase-mapping #x0130 ver) '(#x0069 #x0307))
         (lowercase-p #x00AA ver)
         (lowercase-p #x02B0 ver)
         (not (case-sensitive-p #x0030 ver))
         (not (case-sensitive-p #x0020 ver))
         (not (case-sensitive-p #x00AA ver))
         (not (case-sensitive-p #x02B0 ver))
         (not (case-sensitive-p #x4E00 ver))
         (not (case-sensitive-p #x0303 ver)))
    :rule-classes nil
    :use case-sensitive-examples-at-version-fix))
