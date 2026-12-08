; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "case-folding")
(include-book "normalization")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ caseless-matching
  :parents (unicode)
  :short "Default caseless matching of strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two strings are a caseless match
     when their default case foldings, toCasefold, are equal
     (see @(see case-folding))
     [Unicode, Section 3.13.5, D144].
     Case folding does not preserve the normalization forms
     (see @(see normalization)),
     so the Standard also defines the canonical caseless match,
     which compares the NFD of the case foldings of the NFD of the strings
     [Unicode, D145],
     and the compatibility caseless match,
     which folds and decomposes once more, with NFKD
     [Unicode, D146].")
   (xdoc::p
    "For example, U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE
     folds to U+00E5 LATIN SMALL LETTER A WITH RING ABOVE,
     and the letter A followed by U+030A COMBINING RING ABOVE
     folds to the letter a followed by U+030A:
     the two strings are not a caseless match,
     and they are a canonical caseless match.
     U+3392 SQUARE MHZ is a compatibility caseless match
     for the string `MHz', and not a canonical caseless match for it.")
   (xdoc::p
    "A string is a caseless match for its toLowercase,
     and for its toUppercase and its toTitlecase
     when it does not contain U+0131 LATIN SMALL LETTER DOTLESS I:
     see @(see case-folding-theorems).")
   (xdoc::p
    "The identifier caseless match [Unicode, D147]
     uses the mapping @('NFKC_Casefold')
     of the file @('DerivedNormalizationProps.txt'),
     which is not in this library."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define caseless-match-p ((x code-point-listp)
                          (y code-point-listp)
                          (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two strings are a caseless match [Unicode, D144],
          in a version of Unicode."
  (equal (to-casefold x ver)
         (to-casefold y ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define canonical-caseless-match-p ((x code-point-listp)
                                    (y code-point-listp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two strings are a canonical caseless match
          [Unicode, D145], in a version of Unicode."
  (equal (nfd (to-casefold (nfd x ver) ver) ver)
         (nfd (to-casefold (nfd y ver) ver) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define compatibility-caseless-match-p ((x code-point-listp)
                                        (y code-point-listp)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two strings are a compatibility caseless match
          [Unicode, D146], in a version of Unicode."
  (b* ((x (nfkd (to-casefold (nfkd (to-casefold (nfd x ver) ver) ver) ver)
                ver))
       (y (nfkd (to-casefold (nfkd (to-casefold (nfd y ver) ver) ver) ver)
                ver)))
    (equal x y))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection caseless-matching-theorems
  :short "Theorems about caseless matching."
  :long
  (xdoc::topstring
   (xdoc::p
    "A string is a caseless match for its toLowercase,
     with the casing context @('Final_Sigma'),
     and for its toUppercase and its toTitlecase
     when it does not contain U+0131 LATIN SMALL LETTER DOTLESS I:
     the theorems in @(see case-folding-theorems) say why.
     For toTitlecase, there is a theorem
     about @(tsee to-titlecase) and one
     about @(tsee to-titlecase-word), its form for one word."))

  (defrule caseless-match-p-of-to-lowercase
    (caseless-match-p (to-lowercase cps ver) cps ver)
    :enable caseless-match-p)

  (defrule caseless-match-p-of-to-uppercase
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (caseless-match-p (to-uppercase cps ver) cps ver))
    :enable caseless-match-p)

  (defrule caseless-match-p-of-to-titlecase-word
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (caseless-match-p (to-titlecase-word cps ver) cps ver))
    :enable caseless-match-p)

  (defrule caseless-match-p-of-to-titlecase
    (implies (not (member-equal #x0131 (code-point-list-fix cps)))
             (caseless-match-p (to-titlecase cps ver) cps ver))
    :enable caseless-match-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection caseless-matching-examples
  :short "Examples of caseless matching."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version.
     They are the examples of [Unicode, Section 3.13.5]:
     U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE
     and the letter A followed by U+030A COMBINING RING ABOVE
     are a canonical caseless match and not a caseless match;
     U+3392 SQUARE MHZ and the string `MHz'
     are a compatibility caseless match
     and not a canonical caseless match.
     The strings `heiss' and `hei' followed by
     U+00DF LATIN SMALL LETTER SHARP S
     are a caseless match;
     the first is case-folded and the second is not,
     as the example of [Unicode, Section 3.13.4, D142] says
     (their NFD is themselves)."))

  (defruled caseless-matching-of-u+00c5-example
    (and (not (caseless-match-p '(#x00C5) '(#x0041 #x030A) ver))
         (canonical-caseless-match-p '(#x00C5) '(#x0041 #x030A) ver))
    :use lemma
    :prep-lemmas
    ((defrule lemma
       (and (not (caseless-match-p '(#x00C5) '(#x0041 #x030A)
                                   (version-fix ver)))
            (canonical-caseless-match-p '(#x00C5) '(#x0041 #x030A)
                                        (version-fix ver)))
       :rule-classes nil
       :enable version-fix-in-terms-of-version-case)))

  (defruled caseless-matching-of-u+3392-example
    (and (compatibility-caseless-match-p '(#x3392) '(#x004D #x0048 #x007A)
                                         ver)
         (not (canonical-caseless-match-p '(#x3392) '(#x004D #x0048 #x007A)
                                          ver)))
    :use lemma
    :prep-lemmas
    ((defrule lemma
       (and (compatibility-caseless-match-p '(#x3392)
                                            '(#x004D #x0048 #x007A)
                                            (version-fix ver))
            (not (canonical-caseless-match-p '(#x3392)
                                             '(#x004D #x0048 #x007A)
                                             (version-fix ver))))
       :rule-classes nil
       :enable version-fix-in-terms-of-version-case)))

  (defruled caseless-matching-of-heiss-example
    (and (caseless-match-p '(#x0068 #x0065 #x0069 #x0073 #x0073)
                           '(#x0068 #x0065 #x0069 #x00DF)
                           ver)
         (equal (to-casefold '(#x0068 #x0065 #x0069 #x0073 #x0073) ver)
                '(#x0068 #x0065 #x0069 #x0073 #x0073))
         (not (equal (to-casefold '(#x0068 #x0065 #x0069 #x00DF) ver)
                     '(#x0068 #x0065 #x0069 #x00DF))))
    :use lemma
    :prep-lemmas
    ((defrule lemma
       (and (caseless-match-p '(#x0068 #x0065 #x0069 #x0073 #x0073)
                              '(#x0068 #x0065 #x0069 #x00DF)
                              (version-fix ver))
            (equal (to-casefold '(#x0068 #x0065 #x0069 #x0073 #x0073)
                                (version-fix ver))
                   '(#x0068 #x0065 #x0069 #x0073 #x0073))
            (not (equal (to-casefold '(#x0068 #x0065 #x0069 #x00DF)
                                     (version-fix ver))
                        '(#x0068 #x0065 #x0069 #x00DF))))
       :rule-classes nil
       :enable version-fix-in-terms-of-version-case))))
