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
(include-book "nfkc-case-folding")
(include-book "xid")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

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
    "The identifier caseless match compares
     the toNFKC_Casefold of the NFD of the strings
     (see @(see nfkc-case-folding))
     [Unicode, D147].
     The Standard says that the mapping @('NFKC_Casefold')
     incorporates the results of repeated case folding and NFKD,
     so that it simplifies caseless matching for identifiers,
     and that it removes the default ignorable code points,
     which should not make a difference when comparing identifiers.
     For a code point that is not default ignorable,
     the NFKD of its mapping is the form
     that the compatibility caseless match compares,
     so for such code points alone the two matches agree:
     see @(see caseless-matching-theorems).
     For strings they do not always agree,
     and default ignorable code points can make a difference.
     U+0345 COMBINING GREEK YPOGEGRAMMENI is not a starter,
     and its mapping is U+03B9 GREEK SMALL LETTER IOTA, a starter.
     NFD puts the code points that follow U+0345
     and are not starters before it,
     but not past a starter:
     with U+034F COMBINING GRAPHEME JOINER,
     a default ignorable starter,
     between U+0345 and such a code point,
     the code point stays after U+0345,
     and since the mapping of U+034F is empty,
     it follows U+03B9 in the result.
     So two identifiers that differ only by U+034F
     are not always an identifier caseless match,
     while [UAX #31, Section 2.3] says that
     an implementation that compares identifiers
     with the identifier caseless match
     ignores the default ignorable code points:
     see @(see caseless-matching-examples)."))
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

;;;;;;;;;;;;;;;;;;;;

(define identifier-caseless-match-p ((x code-point-listp)
                                     (y code-point-listp)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two strings are an identifier caseless match
          [Unicode, D147], in a version of Unicode."
  (equal (to-nfkc-casefold (nfd x ver) ver)
         (to-nfkc-casefold (nfd y ver) ver))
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
     about @(tsee to-titlecase-word), its form for one word.")
   (xdoc::p
    "Two canonical equivalents are an identifier caseless match.
     Two code points alone are an identifier caseless match
     exactly when their @('NFKC_Casefold') mappings are equal;
     if neither of them is default ignorable,
     this is also when they are a compatibility caseless match.
     These two theorems follow from facts
     that we check on every code point, for each version:
     the toNFKC_Casefold of the NFD of a code point alone
     is its @('NFKC_Casefold') mapping;
     and for a code point that is not default ignorable,
     the NFKD of that mapping is the form
     that the compatibility caseless match compares."))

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
    :enable caseless-match-p)

  (defrule identifier-caseless-match-p-when-canonical-equivalent-p
    (implies (canonical-equivalent-p x y ver)
             (identifier-caseless-match-p x y ver))
    :enable (identifier-caseless-match-p
             canonical-equivalent-p))

  (local
   (define identifier-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (mapping (nfkc-casefold cp ver))
          (nfd (nfd (list cp) ver)))
       (and (equal (to-nfkc-casefold nfd ver) mapping)
            (or (default-ignorable-p cp ver)
                (equal (nfkd mapping ver)
                       (nfkd (to-casefold (nfkd (to-casefold nfd ver) ver)
                                          ver)
                             ver)))))
     :hooks nil))

  (local
   (std::deflist identifier-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (identifier-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel identifier-ok-listp-of-all-code-points
    (identifier-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable identifier-ok-listp-of-cons)

  (defrulel identifier-ok-holds
    (identifier-ok cp ver)
    :enable identifier-ok
    :use (:instance identifier-ok-when-member-equal-of-identifier-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defrule to-nfkc-casefold-of-nfd-of-code-point
    (equal (to-nfkc-casefold (nfd (list cp) ver) ver)
           (nfkc-casefold cp ver))
    :enable identifier-ok
    :disable identifier-ok-holds
    :use identifier-ok-holds)

  (defruled nfkd-of-nfkc-casefold
    (implies (not (default-ignorable-p cp ver))
             (equal (nfkd (nfkc-casefold cp ver) ver)
                    (nfkd (to-casefold
                           (nfkd (to-casefold (nfd (list cp) ver) ver) ver)
                           ver)
                          ver)))
    :enable identifier-ok
    :disable identifier-ok-holds
    :use identifier-ok-holds)

  (defrule identifier-caseless-match-p-of-code-points
    (equal (identifier-caseless-match-p (list cp1) (list cp2) ver)
           (equal (nfkc-casefold cp1 ver)
                  (nfkc-casefold cp2 ver)))
    :enable identifier-caseless-match-p)

  (defrulel nfkd-of-to-casefold-of-nfkd-of-to-casefold-of-nfd-of-code-point
    (implies (not (default-ignorable-p cp ver))
             (equal (nfkd (to-casefold
                           (nfkd (to-casefold (nfd (list cp) ver) ver) ver)
                           ver)
                          ver)
                    (nfkd (nfkc-casefold cp ver) ver)))
    :enable nfkd-of-nfkc-casefold)

  (defrulel equal-of-nfkd-and-nfkd-when-nfkc-memberp
    (implies (and (nfkc-memberp cps1 ver)
                  (nfkc-memberp cps2 ver))
             (equal (equal (nfkd cps1 ver) (nfkd cps2 ver))
                    (equal (code-point-list-fix cps1)
                           (code-point-list-fix cps2))))
    :enable compatibility-equivalent-p
    :use compatibility-equivalent-p-in-terms-of-nfkc)

  (defrule compatibility-caseless-match-p-of-code-points
    (implies (and (not (default-ignorable-p cp1 ver))
                  (not (default-ignorable-p cp2 ver)))
             (equal (compatibility-caseless-match-p (list cp1) (list cp2) ver)
                    (identifier-caseless-match-p (list cp1) (list cp2) ver)))
    :enable compatibility-caseless-match-p))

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
     (their NFD is themselves).")
   (xdoc::p
    "These pairs are identifier caseless matches:
     U+212A KELVIN SIGN and the letter k;
     U+FB01 LATIN SMALL LIGATURE FI and the string `FI';
     the string `ab' and the string of the letter A,
     U+00AD SOFT HYPHEN and the letter B;
     and U+3392 SQUARE MHZ and the string `MHz'.")
   (xdoc::p
    "Two identifiers that differ only by a default ignorable code point
     are not always an identifier caseless match
     (see @(see caseless-matching)).
     U+03B1 GREEK SMALL LETTER ALPHA,
     U+0345 COMBINING GREEK YPOGEGRAMMENI,
     U+034F COMBINING GRAPHEME JOINER
     and U+0301 COMBINING ACUTE ACCENT
     form an identifier (see @(tsee xid-identifier-p)),
     and so do the same code points without U+034F,
     which is default ignorable.
     The NFD of the first string is the string itself,
     and toNFKC_Casefold maps it to U+03B1 followed by
     U+03AF GREEK SMALL LETTER IOTA WITH TONOS:
     the acute accent is on the iota.
     The NFD of the second string puts U+0301 before U+0345,
     and toNFKC_Casefold maps it to
     U+03AC GREEK SMALL LETTER ALPHA WITH TONOS
     followed by U+03B9 GREEK SMALL LETTER IOTA:
     the acute accent is on the alpha.
     So the two identifiers are not an identifier caseless match.")
   (xdoc::p
    "Strings without default ignorable code points
     can be a compatibility caseless match
     and not an identifier caseless match.
     U+037A GREEK YPOGEGRAMMENI followed by U+064E ARABIC FATHA,
     and a space followed by U+064E and U+0345,
     are an example.
     The compatibility decomposition of U+037A is
     a space followed by U+0345,
     which the compatibility caseless match puts after U+064E
     before it folds U+0345 to U+03B9;
     the @('NFKC_Casefold') of U+037A is
     a space followed by U+03B9,
     which stays before U+064E."))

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
       :enable version-fix-in-terms-of-version-case)))

  (defrulel identifier-caseless-matching-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (identifier-caseless-match-p '(#x212A) '(#x006B) ver)
           (identifier-caseless-match-p '(#xFB01) '(#x0046 #x0049) ver)
           (identifier-caseless-match-p '(#x0061 #x0062)
                                        '(#x0041 #x00AD #x0042)
                                        ver)
           (identifier-caseless-match-p '(#x3392) '(#x004D #x0048 #x007A)
                                        ver)
           (xid-identifier-p '(#x03B1 #x0345 #x034F #x0301) ver)
           (xid-identifier-p '(#x03B1 #x0345 #x0301) ver)
           (equal (remove-default-ignorable '(#x03B1 #x0345 #x034F #x0301)
                                            ver)
                  '(#x03B1 #x0345 #x0301))
           (equal (nfd '(#x03B1 #x0345 #x034F #x0301) ver)
                  '(#x03B1 #x0345 #x034F #x0301))
           (equal (to-nfkc-casefold '(#x03B1 #x0345 #x034F #x0301) ver)
                  '(#x03B1 #x03AF))
           (equal (nfd '(#x03B1 #x0345 #x0301) ver)
                  '(#x03B1 #x0301 #x0345))
           (equal (to-nfkc-casefold '(#x03B1 #x0301 #x0345) ver)
                  '(#x03AC #x03B9))
           (not (identifier-caseless-match-p '(#x03B1 #x0345 #x034F #x0301)
                                             '(#x03B1 #x0345 #x0301)
                                             ver))
           (equal (remove-default-ignorable '(#x037A #x064E) ver)
                  '(#x037A #x064E))
           (equal (remove-default-ignorable '(#x0020 #x064E #x0345) ver)
                  '(#x0020 #x064E #x0345))
           (compatibility-caseless-match-p '(#x037A #x064E)
                                           '(#x0020 #x064E #x0345)
                                           ver)
           (not (identifier-caseless-match-p '(#x037A #x064E)
                                             '(#x0020 #x064E #x0345)
                                             ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule identifier-caseless-matching-examples
    (and (identifier-caseless-match-p '(#x212A) '(#x006B) ver)
         (identifier-caseless-match-p '(#xFB01) '(#x0046 #x0049) ver)
         (identifier-caseless-match-p '(#x0061 #x0062)
                                      '(#x0041 #x00AD #x0042)
                                      ver)
         (identifier-caseless-match-p '(#x3392) '(#x004D #x0048 #x007A) ver)
         (xid-identifier-p '(#x03B1 #x0345 #x034F #x0301) ver)
         (xid-identifier-p '(#x03B1 #x0345 #x0301) ver)
         (equal (remove-default-ignorable '(#x03B1 #x0345 #x034F #x0301) ver)
                '(#x03B1 #x0345 #x0301))
         (equal (nfd '(#x03B1 #x0345 #x034F #x0301) ver)
                '(#x03B1 #x0345 #x034F #x0301))
         (equal (to-nfkc-casefold '(#x03B1 #x0345 #x034F #x0301) ver)
                '(#x03B1 #x03AF))
         (equal (nfd '(#x03B1 #x0345 #x0301) ver)
                '(#x03B1 #x0301 #x0345))
         (equal (to-nfkc-casefold '(#x03B1 #x0301 #x0345) ver)
                '(#x03AC #x03B9))
         (not (identifier-caseless-match-p '(#x03B1 #x0345 #x034F #x0301)
                                           '(#x03B1 #x0345 #x0301)
                                           ver))
         (equal (remove-default-ignorable '(#x037A #x064E) ver)
                '(#x037A #x064E))
         (equal (remove-default-ignorable '(#x0020 #x064E #x0345) ver)
                '(#x0020 #x064E #x0345))
         (compatibility-caseless-match-p '(#x037A #x064E)
                                         '(#x0020 #x064E #x0345)
                                         ver)
         (not (identifier-caseless-match-p '(#x037A #x064E)
                                           '(#x0020 #x064E #x0345)
                                           ver)))
    :rule-classes nil
    :use identifier-caseless-matching-examples-at-version-fix))
