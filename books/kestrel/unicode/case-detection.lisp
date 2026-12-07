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
(include-book "range-trees")
(include-book "range-operations")
(include-book "normalization")
(include-book "word-break")
(include-book "case-conversions")
(include-book "case-folding")

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-detection
  :parents (unicode)
  :short "The properties @('Changes_When_Lowercased'),
          @('Changes_When_Uppercased'), @('Changes_When_Titlecased'),
          @('Changes_When_Casemapped') and @('Changes_When_Casefolded')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard defines when a string X
     is lowercase, uppercase or titlecase
     with the case conversions (see @(see case-conversions)),
     applied to the Normalization Form D (NFD) Y of X
     (see @(see normalization)):
     X is lowercase when toLowercase(Y) is Y,
     uppercase when toUppercase(Y) is Y,
     and titlecase when toTitlecase(Y) is Y.
     X is cased when it is not lowercase, not uppercase or not titlecase
     [Unicode, Section 3.13.4, D139, D140, D141 and D143],
     and it is case-folded when toCasefold(Y) is Y
     (see @(see case-folding))
     [Unicode, Section 3.13.4, D142].
     The definitions use the NFD
     because converting the case of a string in NFD
     character by character gives a string in NFD.")
   (xdoc::p
    "For each definition there is a property of code points.
     @('Changes_When_Lowercased') holds for a code point C
     when toLowercase changes the NFD of C,
     @('Changes_When_Uppercased') when toUppercase does,
     and @('Changes_When_Titlecased') when toTitlecase does.
     @('Changes_When_Casemapped') holds
     when one of the other three holds,
     and @('Changes_When_Casefolded') holds
     when toCasefold changes the NFD of C.
     For example, U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON
     changes when it is lowercased or uppercased,
     and does not change when it is titlecased.")
   (xdoc::p
    "These are derived properties.
     We take them from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version.
     Theorems here check that they are what the definitions say:
     see @(see case-change-derivation),
     @(see changes-when-casemapped-derivation)
     and @(see changes-when-casefolded-derivation)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define changes-when-lowercased-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Changes_When_Lowercased') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *changes-when-lowercased-v16.0.0*
                :v17.0.0 *changes-when-lowercased-v17.0.0*
                :v18.0.0 *changes-when-lowercased-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree changes-when-lowercased-tree
  :ranges (changes-when-lowercased-ranges ver)
  :enable (changes-when-lowercased-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Changes_When_Lowercased') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define changes-when-lowercased-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Changes_When_Lowercased') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (changes-when-lowercased-ranges ver))
       :exec (code-point-in-range-tree-p cp
                                         (changes-when-lowercased-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define changes-when-uppercased-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Changes_When_Uppercased') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *changes-when-uppercased-v16.0.0*
                :v17.0.0 *changes-when-uppercased-v17.0.0*
                :v18.0.0 *changes-when-uppercased-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree changes-when-uppercased-tree
  :ranges (changes-when-uppercased-ranges ver)
  :enable (changes-when-uppercased-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Changes_When_Uppercased') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define changes-when-uppercased-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Changes_When_Uppercased') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (changes-when-uppercased-ranges ver))
       :exec (code-point-in-range-tree-p cp
                                         (changes-when-uppercased-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define changes-when-titlecased-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Changes_When_Titlecased') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *changes-when-titlecased-v16.0.0*
                :v17.0.0 *changes-when-titlecased-v17.0.0*
                :v18.0.0 *changes-when-titlecased-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree changes-when-titlecased-tree
  :ranges (changes-when-titlecased-ranges ver)
  :enable (changes-when-titlecased-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Changes_When_Titlecased') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define changes-when-titlecased-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Changes_When_Titlecased') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (changes-when-titlecased-ranges ver))
       :exec (code-point-in-range-tree-p cp
                                         (changes-when-titlecased-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define changes-when-casemapped-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Changes_When_Casemapped') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *changes-when-casemapped-v16.0.0*
                :v17.0.0 *changes-when-casemapped-v17.0.0*
                :v18.0.0 *changes-when-casemapped-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree changes-when-casemapped-tree
  :ranges (changes-when-casemapped-ranges ver)
  :enable (changes-when-casemapped-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Changes_When_Casemapped') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define changes-when-casemapped-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Changes_When_Casemapped') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (changes-when-casemapped-ranges ver))
       :exec (code-point-in-range-tree-p cp
                                         (changes-when-casemapped-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define changes-when-casefolded-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Changes_When_Casefolded') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *changes-when-casefolded-v16.0.0*
                :v17.0.0 *changes-when-casefolded-v17.0.0*
                :v18.0.0 *changes-when-casefolded-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree changes-when-casefolded-tree
  :ranges (changes-when-casefolded-ranges ver)
  :enable (changes-when-casefolded-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Changes_When_Casefolded') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define changes-when-casefolded-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Changes_When_Casefolded') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (changes-when-casefolded-ranges ver))
       :exec (code-point-in-range-tree-p cp
                                         (changes-when-casefolded-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-change-derivation
  :short "@('Changes_When_Lowercased'), @('Changes_When_Uppercased')
          and @('Changes_When_Titlecased')
          are what [Unicode, Section 3.13.4] defines."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedCoreProperties.txt') defines
     @('Changes_When_Lowercased') for X as
     toLowercase(toNFD(X)) not being toNFD(X),
     and the other two properties in the same way,
     with toUppercase and toTitlecase.")
   (xdoc::p
    "The conversion toTitlecase finds the word boundaries
     [UAX #29, Section 4.1].
     In the NFD of a code point
     that has more than one code point,
     the first code point is not
     @('CR'), @('LF') or @('Newline')
     and the others have the @('Word_Break') value @('Extend'),
     or all the code points have the value @('ALetter').
     The latter are the NFD of the precomposed Hangul syllables
     and of three vowel signs of the Kirat Rai script,
     U+16D68..U+16D6A, which are sequences of other vowel signs.
     By the rules WB4 and WB5 of the word boundaries,
     there is no boundary in these sequences;
     so the NFD of a code point is one word,
     and its toTitlecase is its @(tsee to-titlecase-word).")
   (xdoc::p
    "We prove these facts by checking them on every code point,
     for each version;
     so adding a version checks them for that version.
     The theorems are disabled by default:
     they rewrite a property to a computation."))

  (local
   (define extend-p ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (code-point-word-break cp ver) (word-break-extend))
     :hooks nil))

  (local
   (std::deflist extend-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (extend-p x ver)))

  (local
   (define aletter-p ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (code-point-word-break cp ver) (word-break-aletter))
     :hooks nil))

  (local
   (std::deflist aletter-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (aletter-p x ver)))

  (local
   (define one-word-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     (or (endp (cdr cps))
         (and (not (member-equal (code-point-word-break (car cps) ver)
                                 (list (word-break-cr)
                                       (word-break-lf)
                                       (word-break-newline))))
              (extend-listp (cdr cps) ver))
         (aletter-listp cps ver))
     :hooks nil))

  (local
   (define case-change-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((nfd (nfd (list cp) ver)))
       (and (equal (changes-when-lowercased-p cp ver)
                   (not (equal (to-lowercase nfd ver) nfd)))
            (equal (changes-when-uppercased-p cp ver)
                   (not (equal (to-uppercase nfd ver) nfd)))
            (equal (changes-when-titlecased-p cp ver)
                   (not (equal (to-titlecase-word nfd ver) nfd)))
            (one-word-p nfd (version-fix ver))))
     :hooks nil))

  (local
   (std::deflist case-change-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (case-change-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel case-change-ok-listp-of-all-code-points
    (case-change-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable case-change-ok-listp-of-cons)

  (defrulel case-change-ok-holds
    (case-change-ok cp ver)
    :rule-classes nil
    :use (:instance case-change-ok-when-member-equal-of-case-change-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable case-change-ok)

  (defruled changes-when-lowercased-p-in-terms-of-to-lowercase
    (equal (changes-when-lowercased-p cp ver)
           (not (equal (to-lowercase (nfd (list cp) ver) ver)
                       (nfd (list cp) ver))))
    :enable case-change-ok
    :use case-change-ok-holds)

  (defruled changes-when-uppercased-p-in-terms-of-to-uppercase
    (equal (changes-when-uppercased-p cp ver)
           (not (equal (to-uppercase (nfd (list cp) ver) ver)
                       (nfd (list cp) ver))))
    :enable case-change-ok
    :use case-change-ok-holds)

  (defruled changes-when-titlecased-p-in-terms-of-to-titlecase-word
    (equal (changes-when-titlecased-p cp ver)
           (not (equal (to-titlecase-word (nfd (list cp) ver) ver)
                       (nfd (list cp) ver))))
    :enable case-change-ok
    :use case-change-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection changes-when-casemapped-derivation
  :short "@('Changes_When_Casemapped') is the union of
          @('Changes_When_Lowercased'), @('Changes_When_Uppercased')
          and @('Changes_When_Titlecased'),
          as [Unicode, Section 3.13.4, D143] defines it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedCoreProperties.txt') defines the property this way.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of the other three."))

  (defrulel changes-when-casemapped-ranges-in-terms-of-other-properties
    (equal (changes-when-casemapped-ranges ver)
           (ranges-union
            (ranges-union (changes-when-lowercased-ranges ver)
                          (changes-when-uppercased-ranges ver))
            (changes-when-titlecased-ranges ver)))
    :enable (changes-when-casemapped-ranges
             changes-when-lowercased-ranges
             changes-when-uppercased-ranges
             changes-when-titlecased-ranges))

  (defruled changes-when-casemapped-p-in-terms-of-other-properties
    (equal (changes-when-casemapped-p cp ver)
           (or (changes-when-lowercased-p cp ver)
               (changes-when-uppercased-p cp ver)
               (changes-when-titlecased-p cp ver)))
    :enable (changes-when-casemapped-p
             changes-when-lowercased-p
             changes-when-uppercased-p
             changes-when-titlecased-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection changes-when-casefolded-derivation
  :short "@('Changes_When_Casefolded') is
          what [Unicode, Section 3.13.4, D142] defines."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedCoreProperties.txt') defines
     @('Changes_When_Casefolded') for X as
     toCasefold(toNFD(X)) not being toNFD(X).
     We prove it by checking it on every code point, for each version;
     so adding a version checks it for that version.
     The theorem is disabled by default:
     it rewrites the property to a computation."))

  (local
   (define casefold-change-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((nfd (nfd (list cp) ver)))
       (equal (changes-when-casefolded-p cp ver)
              (not (equal (to-casefold nfd ver) nfd))))
     :hooks nil))

  (local
   (std::deflist casefold-change-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (casefold-change-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel casefold-change-ok-listp-of-all-code-points
    (casefold-change-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable casefold-change-ok-listp-of-cons)

  (defrulel casefold-change-ok-holds
    (casefold-change-ok cp ver)
    :rule-classes nil
    :use (:instance
          casefold-change-ok-when-member-equal-of-casefold-change-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable casefold-change-ok)

  (defruled changes-when-casefolded-p-in-terms-of-to-casefold
    (equal (changes-when-casefolded-p cp ver)
           (not (equal (to-casefold (nfd (list cp) ver) ver)
                       (nfd (list cp) ver))))
    :enable casefold-change-ok
    :use casefold-change-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-detection-examples
  :short "Examples of the properties of case detection."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version.
     U+00DF LATIN SMALL LETTER SHARP S
     changes when it is uppercased, titlecased or case-folded,
     to two code points,
     and does not change when it is lowercased.
     U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON
     changes when it is lowercased, uppercased or case-folded,
     and does not change when it is titlecased."))

  (defrule case-detection-of-u+00df-example
    (and (not (changes-when-lowercased-p #x00DF ver))
         (changes-when-uppercased-p #x00DF ver)
         (changes-when-titlecased-p #x00DF ver)
         (changes-when-casemapped-p #x00DF ver)
         (changes-when-casefolded-p #x00DF ver))
    :rule-classes nil
    :enable (changes-when-casefolded-p
             changes-when-casefolded-ranges
             changes-when-lowercased-p
             changes-when-lowercased-ranges
             changes-when-uppercased-p
             changes-when-uppercased-ranges
             changes-when-titlecased-p
             changes-when-titlecased-ranges
             changes-when-casemapped-p
             changes-when-casemapped-ranges))

  (defrule case-detection-of-u+01c5-example
    (and (changes-when-lowercased-p #x01C5 ver)
         (changes-when-uppercased-p #x01C5 ver)
         (not (changes-when-titlecased-p #x01C5 ver))
         (changes-when-casemapped-p #x01C5 ver)
         (changes-when-casefolded-p #x01C5 ver))
    :rule-classes nil
    :enable (changes-when-casefolded-p
             changes-when-casefolded-ranges
             changes-when-lowercased-p
             changes-when-lowercased-ranges
             changes-when-uppercased-p
             changes-when-uppercased-ranges
             changes-when-titlecased-p
             changes-when-titlecased-ranges
             changes-when-casemapped-p
             changes-when-casemapped-ranges)))
