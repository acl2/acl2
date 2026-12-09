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
(include-book "case-conversions")

(include-book "data/v16.0.0/case-folding")
(include-book "data/v17.0.0/case-folding")
(include-book "data/v18.0.0/case-folding")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-folding
  :parents (unicode)
  :short "The simple and full case foldings of code points and strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "Case folding maps a string to one in which differences of case are gone,
     for caseless matching (see @(see caseless-matching)).
     It is based on the full case mappings, without their contexts,
     and is mostly the lowercase mapping;
     but some characters fold to their uppercase mapping,
     such as the lowercase Cherokee letters,
     so a folded string is not always lowercase
     [Unicode, Section 3.13.3].")
   (xdoc::p
    "The property @('Case_Folding') maps a code point
     to a sequence of code points,
     and the property @('Simple_Case_Folding') maps it to a code point.
     They are given by the file @('CaseFolding.txt')
     of the Unicode Character Database:
     @('Case_Folding') by its lines with the status @('C') and @('F'),
     and @('Simple_Case_Folding') by those with the status @('C') and @('S')
     [Unicode, Section 3.13.3].
     A line with the status @('F') has two or three code points;
     a code point that has no such line
     has its @('Simple_Case_Folding') as its @('Case_Folding'),
     and a code point that the file does not list folds to itself.
     For example, the @('Case_Folding') of
     U+00DF LATIN SMALL LETTER SHARP S
     is two U+0073 LATIN SMALL LETTER S,
     and its @('Simple_Case_Folding') is itself.
     The lines with the status @('T') are foldings for Turkic languages,
     in which U+0049 LATIN CAPITAL LETTER I
     folds to U+0131 LATIN SMALL LETTER DOTLESS I;
     like the case mappings tailored for a language
     (see @(see case-mappings)), they are not in this library.")
   (xdoc::p
    "The default case folding of a string, toCasefold,
     maps each character to its @('Case_Folding') [Unicode, R4];
     the simple case folding of a string
     maps each character to its @('Simple_Case_Folding').
     Theorems here check, for each version,
     that the two foldings agree where @('Case_Folding') is one code point,
     that folding a folded string does not change it,
     and how folding relates to the case conversions:
     see @(see case-folding-theorems).
     The case foldings of a string of assigned characters
     are the same in every later version:
     see @(see case-folding-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-case-foldings ((ver versionp))
  :returns (map simple-case-mapping-mapp)
  :short "The map from code points to their @('Simple_Case_Folding'),
          for the code points of the lines of @('CaseFolding.txt')
          with the status @('C') or @('S'), in a version of Unicode."
  (version-case ver
                :v16.0.0 *simple-case-folding-v16.0.0*
                :v17.0.0 *simple-case-folding-v17.0.0*
                :v18.0.0 *simple-case-folding-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define full-case-foldings ((ver versionp))
  :returns (map case-folding-mapp)
  :short "The map from code points to their @('Case_Folding'),
          for the code points of the lines of @('CaseFolding.txt')
          with the status @('F'), in a version of Unicode."
  (version-case ver
                :v16.0.0 *full-case-folding-v16.0.0*
                :v17.0.0 *full-case-folding-v17.0.0*
                :v18.0.0 *full-case-folding-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-case-folding ((cp code-point-p) (ver versionp))
  :returns (folding code-point-p)
  :short "The @('Simple_Case_Folding') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that is not in the map folds to itself."))
  (or (simple-case-mapping-map-lookup cp (simple-case-foldings ver))
      (code-point-fix cp))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define full-case-folding ((cp code-point-p) (ver versionp))
  :returns (folding code-point-listp)
  :short "The @('Case_Folding') of a code point, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the mapping of the line of @('CaseFolding.txt')
     with the status @('F') for the code point, if there is one,
     and otherwise its @('Simple_Case_Folding')."))
  (or (case-folding-map-lookup cp (full-case-foldings ver))
      (list (simple-case-folding cp ver)))
  :hooks (:fix)

  ///

  (defrule true-listp-of-full-case-folding
    (true-listp (full-case-folding cp ver))
    :rule-classes :type-prescription
    :use code-point-listp-of-full-case-folding
    :disable code-point-listp-of-full-case-folding))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define to-casefold ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case folding toCasefold(X) of a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its @('Case_Folding')
     [Unicode, Section 3.13.3, R4]."))
  (if (endp cps)
      nil
    (append (full-case-folding (car cps) ver)
            (to-casefold (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-casefold
    :hints (("Goal"
             :induct (to-casefold cps ver)
             :expand ((to-casefold cps ver)
                      (to-casefold (code-point-list-fix cps) ver)))))

  (defrule to-casefold-of-nil
    (equal (to-casefold nil ver) nil))

  (defrule to-casefold-of-cons
    (equal (to-casefold (cons cp cps) ver)
           (append (full-case-folding cp ver)
                   (to-casefold cps ver))))

  (defrule to-casefold-of-append
    (equal (to-casefold (append cps1 cps2) ver)
           (append (to-casefold cps1 ver)
                   (to-casefold cps2 ver)))
    :induct (to-casefold cps1 ver)))

;;;;;;;;;;;;;;;;;;;;

(define to-simple-casefold ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The simple case folding of a string, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its @('Simple_Case_Folding'),
     so the result has as many code points as the string
     [Unicode, Section 3.13.3]."))
  (if (endp cps)
      nil
    (cons (simple-case-folding (car cps) ver)
          (to-simple-casefold (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-simple-casefold
    :hints (("Goal"
             :induct (to-simple-casefold cps ver)
             :expand ((to-simple-casefold cps ver)
                      (to-simple-casefold (code-point-list-fix cps) ver)))))

  (defrule len-of-to-simple-casefold
    (equal (len (to-simple-casefold cps ver))
           (len cps))
    :induct (to-simple-casefold cps ver)
    :enable len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-folding-theorems
  :short "Theorems about the case foldings,
          checked on every code point for each version."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the @('Case_Folding') of a code point is one code point,
     it is the @('Simple_Case_Folding').
     Folding a folded string, with either folding, does not change it.")
   (xdoc::p
    "The Unicode Standard says that two strings
     that are case variants of each other
     under toUppercase, toLowercase or toTitlecase
     fold to the same string [Unicode, Section 3.13.3],
     and the file @('CaseFolding.txt') says that
     folding with @('Case_Folding') eliminates the differences of case.
     The theorems here say that
     the folding of the lowercase mapping of a code point
     is the folding of the code point,
     and that the same holds for the uppercase and titlecase mappings
     of every code point except U+0131 LATIN SMALL LETTER DOTLESS I:
     its uppercase and titlecase mapping is
     U+0049 LATIN CAPITAL LETTER I,
     which folds to U+0069 LATIN SMALL LETTER I,
     and U+0131 folds to itself.
     So toLowercase does not change the folding of a string,
     with the casing context @('Final_Sigma') included,
     and toUppercase and toTitlecase do not change it
     when the string does not contain U+0131.
     The foldings with the status @('T'), for Turkic languages,
     fold U+0049 to U+0131;
     the default foldings have no mapping for U+0131.")
   (xdoc::p
    "The first theorems are proved by checking them on every code point,
     for each version; so adding a version checks them for that version."))

  (local
   (define case-folding-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((folding (full-case-folding cp ver))
          (simple (simple-case-folding cp ver)))
       (and (or (not (equal (len folding) 1))
                (equal folding (list simple)))
            (equal (to-casefold folding ver) folding)
            (equal (simple-case-folding simple ver) simple)
            (equal (to-casefold (lowercase-mapping cp ver) ver) folding)
            (or (equal (code-point-fix cp) #x0131)
                (and (equal (to-casefold (uppercase-mapping cp ver) ver)
                            folding)
                     (equal (to-casefold (titlecase-mapping cp ver) ver)
                            folding)))))
     :hooks nil))

  (local
   (std::deflist case-folding-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (case-folding-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel case-folding-ok-listp-of-all-code-points
    (case-folding-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable case-folding-ok-listp-of-cons)

  (defrulel case-folding-ok-holds
    (case-folding-ok cp ver)
    :rule-classes nil
    :use (:instance case-folding-ok-when-member-equal-of-case-folding-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable case-folding-ok)

  (defruled full-case-folding-when-single
    (implies (equal (len (full-case-folding cp ver)) 1)
             (equal (full-case-folding cp ver)
                    (list (simple-case-folding cp ver))))
    :enable case-folding-ok
    :use case-folding-ok-holds)

  (defrule to-casefold-of-full-case-folding
    (equal (to-casefold (full-case-folding cp ver) ver)
           (full-case-folding cp ver))
    :enable case-folding-ok
    :use case-folding-ok-holds)

  (defrule simple-case-folding-of-simple-case-folding
    (equal (simple-case-folding (simple-case-folding cp ver) ver)
           (simple-case-folding cp ver))
    :enable case-folding-ok
    :use case-folding-ok-holds)

  (defrule to-casefold-of-lowercase-mapping
    (equal (to-casefold (lowercase-mapping cp ver) ver)
           (full-case-folding cp ver))
    :enable case-folding-ok
    :use case-folding-ok-holds)

  (defrule to-casefold-of-uppercase-mapping
    (implies (not (equal (code-point-fix cp) #x0131))
             (equal (to-casefold (uppercase-mapping cp ver) ver)
                    (full-case-folding cp ver)))
    :enable case-folding-ok
    :use case-folding-ok-holds)

  (defrule to-casefold-of-titlecase-mapping
    (implies (not (equal (code-point-fix cp) #x0131))
             (equal (to-casefold (titlecase-mapping cp ver) ver)
                    (full-case-folding cp ver)))
    :enable case-folding-ok
    :use case-folding-ok-holds)

  (defrule case-folding-of-u+0131
    (and (equal (uppercase-mapping #x0131 ver) '(#x0049))
         (equal (titlecase-mapping #x0131 ver) '(#x0049))
         (equal (full-case-folding #x0049 ver) '(#x0069))
         (equal (full-case-folding #x0131 ver) '(#x0131)))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             uppercase-mapping
             titlecase-mapping
             special-casings
             simple-uppercase-mapping
             simple-uppercase-mappings
             simple-titlecase-mapping
             simple-titlecase-mappings
             full-case-folding
             full-case-foldings
             simple-case-folding
             simple-case-foldings))

  (defrule to-casefold-of-to-casefold
    (equal (to-casefold (to-casefold cps ver) ver)
           (to-casefold cps ver))
    :induct (to-casefold cps ver)
    :enable to-casefold)

  (defrule to-simple-casefold-of-to-simple-casefold
    (equal (to-simple-casefold (to-simple-casefold cps ver) ver)
           (to-simple-casefold cps ver))
    :induct (to-simple-casefold cps ver)
    :enable to-simple-casefold)

  (defrulel full-case-folding-of-small-sigmas
    (and (equal (full-case-folding #x03C2 ver)
                (full-case-folding #x03A3 ver))
         (equal (full-case-folding #x03C3 ver)
                (full-case-folding #x03A3 ver)))
    :enable (version-fix-in-terms-of-version-case
             full-case-folding
             full-case-foldings
             simple-case-folding
             simple-case-foldings))

  (defrulel to-casefold-of-lowercase-mapping-in-context-when-code-point-p
    (implies (code-point-p cp)
             (equal (to-casefold
                     (lowercase-mapping-in-context cp before after ver)
                     ver)
                    (full-case-folding cp ver)))
    :cases ((equal cp #x03A3)))

  (defrulel to-casefold-of-lowercase-mapping-in-context
    (equal (to-casefold (lowercase-mapping-in-context cp before after ver)
                        ver)
           (full-case-folding cp ver))
    :use (:instance
          to-casefold-of-lowercase-mapping-in-context-when-code-point-p
          (cp (code-point-fix cp))))

  (defrulel to-casefold-of-to-lowercase-from
    (equal (to-casefold (to-lowercase-from before cps ver) ver)
           (to-casefold cps ver))
    :induct (to-lowercase-from before cps ver)
    :enable (to-lowercase-from to-casefold))

  (defrule to-casefold-of-to-lowercase
    (equal (to-casefold (to-lowercase cps ver) ver)
           (to-casefold cps ver))
    :enable to-lowercase)

  (defrule to-casefold-of-to-uppercase
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (equal (to-casefold (to-uppercase cps ver) ver)
                    (to-casefold cps ver)))
    :induct (to-uppercase cps ver)
    :enable (to-uppercase to-casefold code-point-list-fix))

  (defrulel to-casefold-of-to-titlecase-word-from
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (equal (to-casefold (to-titlecase-word-from before cps ver) ver)
                    (to-casefold cps ver)))
    :induct (to-titlecase-word-from before cps ver)
    :enable (to-titlecase-word-from to-casefold code-point-list-fix))

  (defrule to-casefold-of-to-titlecase-word
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (equal (to-casefold (to-titlecase-word cps ver) ver)
                    (to-casefold cps ver)))
    :enable to-titlecase-word)

  (defrulel to-casefold-of-to-titlecase-from
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (equal (to-casefold (to-titlecase-from before cps titled ver)
                                 ver)
                    (to-casefold cps ver)))
    :induct (to-titlecase-from before cps titled ver)
    :enable (to-titlecase-from to-casefold code-point-list-fix))

  (defrule to-casefold-of-to-titlecase
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (equal (to-casefold (to-titlecase cps ver) ver)
                    (to-casefold cps ver)))
    :enable to-titlecase))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-folding-examples
  :short "Examples of case folding."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version:")
   (xdoc::ul
    (xdoc::li
     "U+00DF LATIN SMALL LETTER SHARP S folds to two U+0073,
      and its simple case folding is itself;
      so the case folding of the letters F and u followed by U+00DF
      is that of `FUSS',
      as the file @('CaseFolding.txt') says.")
    (xdoc::li
     "U+1E9E LATIN CAPITAL LETTER SHARP S folds to two U+0073,
      and its simple case folding is U+00DF.")
    (xdoc::li
     "U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE folds to
      U+0069 LATIN SMALL LETTER I followed by U+0307 COMBINING DOT ABOVE,
      and has no simple case folding other than itself.")
    (xdoc::li
     "U+13A0 CHEROKEE LETTER A folds to itself,
      and U+AB70 CHEROKEE SMALL LETTER A folds to U+13A0:
      the lowercase Cherokee letters fold to the uppercase ones.")
    (xdoc::li
     "U+03C2 GREEK SMALL LETTER FINAL SIGMA
      and U+03A3 GREEK CAPITAL LETTER SIGMA
      fold to U+03C3 GREEK SMALL LETTER SIGMA."))
   (xdoc::p
    "The foldings of some code points change from a version to the next.
     Unicode 18.0.0 adds
     U+1DF95 LATIN SMALL LIGATURE LONG S WITH DESCENDER S,
     which folds to two U+0073 and whose simple case folding is U+00DF;
     in the earlier versions it is not assigned,
     and folds to itself."))

  (defrule case-folding-of-sharp-s-examples
    (and (equal (full-case-folding #x00DF ver) '(#x0073 #x0073))
         (equal (simple-case-folding #x00DF ver) #x00DF)
         (equal (to-casefold '(#x0046 #x0075 #x00DF) ver)
                (to-casefold '(#x0046 #x0055 #x0053 #x0053) ver))
         (equal (full-case-folding #x1E9E ver) '(#x0073 #x0073))
         (equal (simple-case-folding #x1E9E ver) #x00DF))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             full-case-folding
             full-case-foldings
             simple-case-folding
             simple-case-foldings
             to-casefold))

  (defrule case-folding-of-other-examples
    (and (equal (full-case-folding #x0130 ver) '(#x0069 #x0307))
         (equal (simple-case-folding #x0130 ver) #x0130)
         (equal (full-case-folding #x13A0 ver) '(#x13A0))
         (equal (full-case-folding #xAB70 ver) '(#x13A0))
         (equal (full-case-folding #x03C2 ver) '(#x03C3))
         (equal (full-case-folding #x03A3 ver) '(#x03C3)))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             full-case-folding
             full-case-foldings
             simple-case-folding
             simple-case-foldings))

  (defrule case-folding-of-u+1df95-example
    (and (equal (full-case-folding #x1DF95 (version-v17.0.0)) '(#x1DF95))
         (equal (full-case-folding #x1DF95 (version-v18.0.0))
                '(#x0073 #x0073))
         (equal (simple-case-folding #x1DF95 (version-v18.0.0)) #x00DF))
    :rule-classes nil
    :enable (full-case-folding
             full-case-foldings
             simple-case-folding
             simple-case-foldings)))
