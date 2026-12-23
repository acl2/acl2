; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "combining-classes")
(include-book "composing-pairs")

(include-book "std/util/defconsts" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ segment-starters
  :parents (normalization unspecified-behavior)
  :short "The code points that are segment starters,
          a property of [ICU]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Segment_Starter') property is not a property of Unicode:
     [ICU] defines it.
     A character has it if its @('Canonical_Combining_Class') is 0
     and it is not in the canonical decomposition of any character
     at a place other than the first.
     Here the canonical decomposition is the full one
     (see @(tsee decomposition)),
     which includes that of the Hangul syllables.
     [ICU] gives the purpose:
     a text is cut before each segment starter
     to enumerate the texts that are canonically equivalent to it.")
   (xdoc::p
    "A starter (see @(tsee starter-p)) need not be a segment starter:
     U+1161 HANGUL JUNGSEONG A and U+11A8 HANGUL JONGSEONG KIYEOK
     are starters, and they come second and third in the decomposition
     of U+AC01 HANGUL SYLLABLE GAG;
     U+0BBE TAMIL VOWEL SIGN AA is a starter,
     and it comes second in the decomposition
     of U+0BCA TAMIL VOWEL SIGN O
     (see @(see segment-starter-examples)).")
   (xdoc::p
    "The set of the code points that are in a canonical decomposition
     after its first code point is computed
     from the tables of the decompositions when this book is certified,
     as a map from each of its code points to a witness
     (see @(tsee witness-map)):
     a code point whose decomposition has it after the first place.
     Two theorems say that the map has exactly those code points.
     We have compared the property that is defined here
     with the one of the ICU library, on every code point."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define decomposition-trailer-witnesses ((cps code-point-listp)
                                         (ver versionp)
                                         (map witness-mapp))
  :returns (new-map witness-mapp :hints (("Goal" :induct t)))
  :short "Add to a map of witnesses
          the code points that the canonical decompositions
          of the code points of a list have after their first code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the property @('Segment_Starter') of [ICU]
     (see @(see segment-starters)).
     Each code point of the list is the witness
     of the code points of its canonical decomposition
     other than the first,
     unless they are in the map already."))
  (b* ((map (witness-map-fix map))
       ((when (endp cps)) map)
       (cp (code-point-fix (car cps)))
       (map (witness-map-add (cdr (decomposition cp nil ver)) cp map)))
    (decomposition-trailer-witnesses (cdr cps) ver map))
  :hooks nil
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-trailer-tables
  :short "The maps from the code points
          that canonical decompositions have after their first code points
          to their witnesses, for each version."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are for the property @('Segment_Starter') of [ICU]
     (see @(see segment-starters)).
     For each map we check that it has the type
     of the maps of witnesses.")
   (xdoc::p
    "The maps are defined with @(tsee defconsts), not @(tsee defconst):
     they are computed when this book is certified
     and kept in its certificate,
     so they are not computed again each time the book is included."))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defconsts *decomposition-trailer-witnesses-v16.0.0*
    (decomposition-trailer-witnesses (all-code-points)
                                     (version-v16.0.0)
                                     (tmap::empty)))

  (defconsts *decomposition-trailer-witnesses-v17.0.0*
    (decomposition-trailer-witnesses (all-code-points)
                                     (version-v17.0.0)
                                     (tmap::empty)))

  (defconsts *decomposition-trailer-witnesses-v18.0.0*
    (decomposition-trailer-witnesses (all-code-points)
                                     (version-v18.0.0)
                                     (tmap::empty)))

  (assert-event
   (and (witness-mapp *decomposition-trailer-witnesses-v16.0.0*)
        (witness-mapp *decomposition-trailer-witnesses-v17.0.0*)
        (witness-mapp *decomposition-trailer-witnesses-v18.0.0*))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define decomposition-trailer-witness-map ((ver versionp))
  :returns (map witness-mapp)
  :short "The map from the code points
          that canonical decompositions have after their first code points
          to their witnesses, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the property @('Segment_Starter') of [ICU]
     (see @(see segment-starters))."))
  (version-case ver
                :v16.0.0 *decomposition-trailer-witnesses-v16.0.0*
                :v17.0.0 *decomposition-trailer-witnesses-v17.0.0*
                :v18.0.0 *decomposition-trailer-witnesses-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define decomposition-trailer-witness ((cp code-point-p) (ver versionp))
  :returns (witness? code-point-option-p)
  :short "A code point whose canonical decomposition
          has a given code point after its first code point,
          if there is one, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the property @('Segment_Starter') of [ICU]
     (see @(see segment-starters)).
     The result is @('nil') if there is no such code point."))
  (witness-map-lookup cp (decomposition-trailer-witness-map ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define decomposition-trailer-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is in the canonical decomposition
          of some code point, after its first code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the property @('Segment_Starter') of [ICU]
     (see @(see segment-starters))."))
  (and (decomposition-trailer-witness cp ver) t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define segment-starter-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the property @('Segment_Starter')
          of [ICU], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is a starter
     and no canonical decomposition has it after its first code point:
     see @(see segment-starters)."))
  (and (starter-p cp ver)
       (not (decomposition-trailer-p cp ver)))
  :hooks (:fix)

  ///

  (defrule starter-p-when-segment-starter-p
    (implies (segment-starter-p cp ver)
             (starter-p cp ver))
    :rule-classes (:rewrite :forward-chaining)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection segment-starter-theorems
  :short "The code points that are after the first place
          of a canonical decomposition are exactly
          the ones that the map of witnesses has;
          and a segment starter of [ICU]
          does not compose with a code point before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that the code points
     of the canonical decomposition of any code point,
     other than the first,
     satisfy @(tsee decomposition-trailer-p);
     so they are not segment starters, which is the second theorem.
     The third theorem says that a code point
     that satisfies @(tsee decomposition-trailer-p)
     is in the canonical decomposition of its witness,
     after the first code point.")
   (xdoc::p
    "The last theorem relates the property to composition:
     a segment starter is not the second code point
     of a pair that composes
     (see @(tsee composes-with-previous-p)).")
   (xdoc::p
    "We prove them by checking them on every code point, for each version;
     so adding a version checks them for that version."))

  (local
   (std::deflist decomposition-trailer-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (decomposition-trailer-p x ver)))

  (defrulel decomposition-trailer-listp-of-version-fix
    (equal (decomposition-trailer-listp x (version-fix ver))
           (decomposition-trailer-listp x ver))
    :induct t
    :enable decomposition-trailer-listp)

  (local
   (define segment-starter-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (decomposition-trailer-listp (cdr (decomposition cp nil ver)) ver)
          (or (not (decomposition-trailer-witness cp ver))
              (and (member-equal (code-point-fix cp)
                                 (cdr (decomposition
                                       (decomposition-trailer-witness cp ver)
                                       nil
                                       ver)))
                   t))
          (or (not (segment-starter-p cp ver))
              (not (composes-with-previous-p cp ver))))
     :hooks nil))

  (local
   (std::deflist segment-starter-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (segment-starter-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel segment-starter-ok-listp-of-all-code-points
    (segment-starter-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable segment-starter-ok-listp-of-cons)

  (defrulel segment-starter-ok-holds
    (segment-starter-ok cp ver)
    :rule-classes nil
    :use (:instance
          segment-starter-ok-when-member-equal-of-segment-starter-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable segment-starter-ok)

  (defrule decomposition-trailer-p-when-member-equal-of-cdr-of-decomposition
    (implies (member-equal x (cdr (decomposition cp nil ver)))
             (decomposition-trailer-p x ver))
    :enable segment-starter-ok
    :use segment-starter-ok-holds)

  (defrule not-segment-starter-p-when-member-equal-of-cdr-of-decomposition
    (implies (member-equal x (cdr (decomposition cp nil ver)))
             (not (segment-starter-p x ver)))
    :enable segment-starter-p)

  (defrule member-equal-of-decomposition-of-decomposition-trailer-witness
    (implies (decomposition-trailer-p cp ver)
             (member-equal (code-point-fix cp)
                           (cdr (decomposition
                                 (decomposition-trailer-witness cp ver)
                                 nil
                                 ver))))
    :enable (segment-starter-ok
             decomposition-trailer-p)
    :use segment-starter-ok-holds)

  (defrule not-composes-with-previous-p-when-segment-starter-p
    (implies (segment-starter-p cp ver)
             (not (composes-with-previous-p cp ver)))
    :enable segment-starter-ok
    :use segment-starter-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection segment-starter-examples
  :short "Examples of code points that are segment starters
          in the sense of [ICU], and of code points that are not."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version, these are segment starters:
     U+0020 SPACE and U+0061 LATIN SMALL LETTER A;
     U+00E9 LATIN SMALL LETTER E WITH ACUTE,
     which has a decomposition and is in none;
     U+1100 HANGUL CHOSEONG KIYEOK, which is a Hangul leading consonant;
     and the Hangul syllables U+AC00 and U+AC01.")
   (xdoc::p
    "These are not:
     U+0301 COMBINING ACUTE ACCENT, which is not a starter;
     U+1161 HANGUL JUNGSEONG A and U+11A8 HANGUL JONGSEONG KIYEOK,
     which are starters, and whose witness is
     the first Hangul syllable that has them,
     U+AC00 for the first and U+AC01 for the second;
     and U+0BBE TAMIL VOWEL SIGN AA, which is a starter
     and whose witness is U+0BCA TAMIL VOWEL SIGN O."))

  (defrulel segment-starter-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (segment-starter-p #x0020 ver)
           (segment-starter-p #x0061 ver)
           (segment-starter-p #x00E9 ver)
           (segment-starter-p #x1100 ver)
           (segment-starter-p #xAC00 ver)
           (segment-starter-p #xAC01 ver)
           (not (segment-starter-p #x0301 ver))
           (not (starter-p #x0301 ver))
           (not (segment-starter-p #x1161 ver))
           (starter-p #x1161 ver)
           (equal (decomposition-trailer-witness #x1161 ver) #xAC00)
           (not (segment-starter-p #x11A8 ver))
           (starter-p #x11A8 ver)
           (equal (decomposition-trailer-witness #x11A8 ver) #xAC01)
           (not (segment-starter-p #x0BBE ver))
           (starter-p #x0BBE ver)
           (equal (decomposition-trailer-witness #x0BBE ver) #x0BCA)
           (equal (decomposition #xAC01 nil ver) '(#x1100 #x1161 #x11A8))
           (equal (decomposition #x0BCA nil ver) '(#x0BC6 #x0BBE))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule segment-starter-examples
    (and (segment-starter-p #x0020 ver)
         (segment-starter-p #x0061 ver)
         (segment-starter-p #x00E9 ver)
         (segment-starter-p #x1100 ver)
         (segment-starter-p #xAC00 ver)
         (segment-starter-p #xAC01 ver)
         (not (segment-starter-p #x0301 ver))
         (not (starter-p #x0301 ver))
         (not (segment-starter-p #x1161 ver))
         (starter-p #x1161 ver)
         (equal (decomposition-trailer-witness #x1161 ver) #xAC00)
         (not (segment-starter-p #x11A8 ver))
         (starter-p #x11A8 ver)
         (equal (decomposition-trailer-witness #x11A8 ver) #xAC01)
         (not (segment-starter-p #x0BBE ver))
         (starter-p #x0BBE ver)
         (equal (decomposition-trailer-witness #x0BBE ver) #x0BCA)
         (equal (decomposition #xAC01 nil ver) '(#x1100 #x1161 #x11A8))
         (equal (decomposition #x0BCA nil ver) '(#x0BC6 #x0BBE)))
    :rule-classes nil
    :use segment-starter-examples-at-version-fix))
