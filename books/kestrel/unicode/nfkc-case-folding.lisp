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
(include-book "default-ignorable")

(include-book "data/v16.0.0/nfkc-casefold")
(include-book "data/v17.0.0/nfkc-casefold")
(include-book "data/v18.0.0/nfkc-casefold")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ nfkc-case-folding
  :parents (unicode)
  :short "The mappings @('NFKC_Casefold') and @('NFKC_Simple_Casefold')
          of code points, and toNFKC_Casefold of strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "For caseless matching of identifiers,
     the Unicode Standard defines a form of case folding
     that also maps characters to their NFKC equivalents
     and removes the code points that have the property
     @('Default_Ignorable_Code_Point') (see @(see default-ignorable))
     [Unicode, Section 3.13.3].
     The property @('NFKC_Casefold'), abbreviated @('NFKC_CF'),
     maps a code point to its folding of this form,
     a sequence of code points, which may be empty.
     The operation toNFKC_Casefold(X) on a string
     maps each character to its @('NFKC_Casefold')
     and puts the result in Normalization Form C (NFC)
     (see @(see normalization))
     [Unicode, R5].
     The identifier caseless match is defined with it
     (see @(see caseless-matching)).")
   (xdoc::p
    "The mapping is given by the file @('DerivedNormalizationProps.txt')
     of the Unicode Character Database,
     with the mapping @('NFKC_Simple_Casefold'),
     abbreviated @('NFKC_SCF'),
     which is derived in the same way
     from @('Simple_Case_Folding') instead of @('Case_Folding')
     (see @(see case-folding)),
     and with the binary property @('Changes_When_NFKC_Casefolded'),
     abbreviated @('CWKCF'),
     which the file defines as @('cp != NFKC_Casefold(cp)').
     A code point that the file does not list maps to itself.
     For example, the @('NFKC_Casefold') of
     U+1E9E LATIN CAPITAL LETTER SHARP S
     is two U+0073 LATIN SMALL LETTER S,
     its @('NFKC_Simple_Casefold') is
     U+00DF LATIN SMALL LETTER SHARP S,
     and both mappings of U+00AD SOFT HYPHEN are empty.
     The Standard defines no operation on strings
     with @('NFKC_Simple_Casefold').")
   (xdoc::p
    "The file says how the two mappings are derived:
     by applying NFKC, case folding
     and the removal of the default ignorable code points,
     until the result is stable.
     It does not say that the result is put in NFC at the end,
     and the mappings need that.
     Theorems here check, on every code point and for each version,
     that each mapping is the result
     of one round of these steps followed by NFC,
     and that a further round leaves it unchanged:
     see @(see nfkc-casefold-derivation).")
   (xdoc::p
    "Other theorems check, in the same way,
     that the mappings are empty
     exactly for the default ignorable code points,
     that they are in Normalization Form KC (NFKC),
     that @('Changes_When_NFKC_Casefolded')
     is what the file defines it to be,
     and that U+0345 COMBINING GREEK YPOGEGRAMMENI
     is the only code point that is not a starter
     and whose @('NFKC_Casefold') starts with a starter.
     A string in NFC none of whose code points has
     @('Changes_When_NFKC_Casefolded')
     is unchanged by toNFKC_Casefold:
     see @(see nfkc-case-folding-theorems).")
   (xdoc::p
    "The Standard promises that toNFKC_Casefold
     of a string of code points that have @('XID_Continue')
     is the same in every later version;
     in the supported versions,
     this holds for every string of assigned code points:
     see @(see case-folding-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfkc-casefolds ((ver versionp))
  :returns (map nfkc-casefold-mapp)
  :short "The map from the code points
          that the file @('DerivedNormalizationProps.txt') lists
          for @('NFKC_Casefold') to their mappings,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfkc-casefold-v16.0.0*
                :v17.0.0 *nfkc-casefold-v17.0.0*
                :v18.0.0 *nfkc-casefold-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-simple-casefolds ((ver versionp))
  :returns (map nfkc-casefold-mapp)
  :short "The map from the code points
          that the file @('DerivedNormalizationProps.txt') lists
          for @('NFKC_Simple_Casefold') to their mappings,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfkc-simple-casefold-v16.0.0*
                :v17.0.0 *nfkc-simple-casefold-v17.0.0*
                :v18.0.0 *nfkc-simple-casefold-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-casefold ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-listp)
  :short "The @('NFKC_Casefold') mapping of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that the file does not list maps to itself.
     The mapping is empty exactly for the code points
     that have the property @('Default_Ignorable_Code_Point'):
     see @(see nfkc-case-folding-theorems)."))
  (nfkc-casefold-map-lookup cp (nfkc-casefolds ver))
  :hooks (:fix)

  ///

  (defrule true-listp-of-nfkc-casefold
    (true-listp (nfkc-casefold cp ver))
    :rule-classes :type-prescription
    :use code-point-listp-of-nfkc-casefold
    :disable code-point-listp-of-nfkc-casefold))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-simple-casefold ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-listp)
  :short "The @('NFKC_Simple_Casefold') mapping of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that the file does not list maps to itself.
     The mapping is empty exactly for the code points
     that have the property @('Default_Ignorable_Code_Point'):
     see @(see nfkc-case-folding-theorems)."))
  (nfkc-casefold-map-lookup cp (nfkc-simple-casefolds ver))
  :hooks (:fix)

  ///

  (defrule true-listp-of-nfkc-simple-casefold
    (true-listp (nfkc-simple-casefold cp ver))
    :rule-classes :type-prescription
    :use code-point-listp-of-nfkc-simple-casefold
    :disable code-point-listp-of-nfkc-simple-casefold))

;;;;;;;;;;;;;;;;;;;;

(define changes-when-nfkc-casefolded-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the property @('Changes_When_NFKC_Casefolded'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *changes-when-nfkc-casefolded-v16.0.0*
                :v17.0.0 *changes-when-nfkc-casefolded-v17.0.0*
                :v18.0.0 *changes-when-nfkc-casefolded-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define changes-when-nfkc-casefolded-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the property
          @('Changes_When_NFKC_Casefolded'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedNormalizationProps.txt') defines it
     as @('cp != NFKC_Casefold(cp)').
     The theorem
     @('changes-when-nfkc-casefolded-p-in-terms-of-nfkc-casefold')
     in @(see nfkc-case-folding-theorems)
     checks that its table agrees."))
  (code-point-in-ranges-p cp (changes-when-nfkc-casefolded-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist changes-when-nfkc-casefolded-free-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if no code point of a list has the property
          @('Changes_When_NFKC_Casefolded'),
          in a version of Unicode."
  (not (changes-when-nfkc-casefolded-p x ver))

  ///

  (fty::deffixequiv changes-when-nfkc-casefolded-free-p
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (changes-when-nfkc-casefolded-free-p x ver)
             :in-theory (enable changes-when-nfkc-casefolded-free-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfkc-casefold-each ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "Map each code point of a list to its @('NFKC_Casefold'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the first step of toNFKC_Casefold:
     see @(tsee to-nfkc-casefold)."))
  (if (endp cps)
      nil
    (append (nfkc-casefold (car cps) ver)
            (nfkc-casefold-each (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv nfkc-casefold-each
    :hints (("Goal"
             :induct (nfkc-casefold-each cps ver)
             :expand ((nfkc-casefold-each cps ver)
                      (nfkc-casefold-each (code-point-list-fix cps) ver)))))

  (defrule nfkc-casefold-each-of-nil
    (equal (nfkc-casefold-each nil ver) nil))

  (defrule nfkc-casefold-each-of-cons
    (equal (nfkc-casefold-each (cons cp cps) ver)
           (append (nfkc-casefold cp ver)
                   (nfkc-casefold-each cps ver))))

  (defrule nfkc-casefold-each-of-append
    (equal (nfkc-casefold-each (append cps1 cps2) ver)
           (append (nfkc-casefold-each cps1 ver)
                   (nfkc-casefold-each cps2 ver)))
    :induct (nfkc-casefold-each cps1 ver)))

;;;;;;;;;;;;;;;;;;;;

(define to-nfkc-casefold ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The operation toNFKC_Casefold(X) on a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its @('NFKC_Casefold'),
     and the result is put in Normalization Form C (NFC)
     [Unicode, Section 3.13.3, R5].
     The file @('DerivedNormalizationProps.txt') says that
     the last step is needed because characters may interact:
     for example, the letter A maps to the letter a,
     and U+030A COMBINING RING ABOVE to itself,
     so toNFKC_Casefold maps the two to their NFC,
     U+00E5 LATIN SMALL LETTER A WITH RING ABOVE
     (see @(see nfkc-case-folding-examples)).
     The identifier caseless match
     compares the toNFKC_Casefold of the NFD of two strings:
     see @(see caseless-matching)."))
  (nfc (nfkc-casefold-each cps ver) ver)
  :hooks (:fix)

  ///

  (defrule nfc-memberp-of-to-nfkc-casefold
    (nfc-memberp (to-nfkc-casefold cps ver) ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfkc-casefold-round ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "One round of the derivation of @('NFKC_Casefold'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The round puts the list in Normalization Form KC (NFKC),
     applies toCasefold (see @(tsee to-casefold)),
     removes the default ignorable code points
     (see @(tsee remove-default-ignorable))
     and puts the result in Normalization Form C (NFC).
     See @(see nfkc-casefold-derivation)."))
  (nfc (remove-default-ignorable (to-casefold (nfkc cps ver) ver) ver)
       ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-simple-casefold-round ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "One round of the derivation of @('NFKC_Simple_Casefold'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The round is that of @(tsee nfkc-casefold-round),
     with the simple case folding of the list
     (see @(tsee to-simple-casefold))
     instead of toCasefold.
     See @(see nfkc-casefold-derivation)."))
  (nfc (remove-default-ignorable (to-simple-casefold (nfkc cps ver) ver)
                                 ver)
       ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The facts about single code points of the two sections below
; are checked on every code point, for each version.

(local
 (define nfkc-casefold-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((cp (code-point-fix cp))
        (cf (nfkc-casefold cp ver))
        (scf (nfkc-simple-casefold cp ver))
        (same (equal cf (list cp))))
     (and (equal (nfkc-casefold-round (list cp) ver) cf)
          (or same
              (equal (nfkc-casefold-round cf ver) cf))
          (equal (nfkc-simple-casefold-round (list cp) ver) scf)
          (or (equal scf (list cp))
              (equal (nfkc-simple-casefold-round scf ver) scf))
          (equal (consp cf) (not (default-ignorable-p cp ver)))
          (equal (consp scf) (not (default-ignorable-p cp ver)))
          (nfkc-memberp cf ver)
          (nfkc-memberp scf ver)
          (equal (changes-when-nfkc-casefolded-p cp ver)
                 (not same))))
   :hooks nil))

(local
 (std::deflist nfkc-casefold-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (nfkc-casefold-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel nfkc-casefold-ok-listp-of-all-code-points
  (nfkc-casefold-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable nfkc-casefold-ok-listp-of-cons)

(defrulel nfkc-casefold-ok-holds
  (nfkc-casefold-ok cp ver)
  :enable nfkc-casefold-ok
  :use (:instance nfkc-casefold-ok-when-member-equal-of-nfkc-casefold-ok-listp
                  (acl2::a (code-point-fix cp))
                  (x (all-code-points))
                  (ver (version-fix ver))))

(local
 (define starter-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (or (starter-p cp ver)
       (equal (code-point-fix cp) #x0345)
       (b* ((mapping (nfkc-casefold cp ver)))
         (and (consp mapping)
              (not (starter-p (car mapping) ver)))))
   :hooks (:fix)))

(local
 (std::deflist starter-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (starter-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel starter-ok-listp-of-all-code-points
  (starter-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable starter-ok-listp-of-cons)

(defrulel starter-ok-holds
  (starter-ok cp ver)
  :use (:instance starter-ok-when-member-equal-of-starter-ok-listp
                  (acl2::a (code-point-fix cp))
                  (x (all-code-points))
                  (ver (version-fix ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection nfkc-casefold-derivation
  :short "Each of the two mappings is the stable result of its derivation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedNormalizationProps.txt') says that
     @('NFKC_Casefold') is constructed by applying NFKC,
     case folding and the removal of the default ignorable code points,
     and that this is repeated until a stable result is produced;
     @('NFKC_Simple_Casefold') is constructed in the same way
     with the simple case folding.
     We check, on every code point and for each version,
     that one round of these three steps followed by NFC
     maps the code point to its mapping,
     and that a round leaves the mapping unchanged.
     So repeating the round from the code point,
     as the file describes,
     gives the mapping after one round.
     The rounds are @(tsee nfkc-casefold-round)
     and @(tsee nfkc-simple-casefold-round).")
   (xdoc::p
    "The last step, NFC, is needed.
     Without it, the steps map
     U+01F0 LATIN SMALL LETTER J WITH CARON,
     whose @('Case_Folding') is
     U+006A LATIN SMALL LETTER J followed by U+030C COMBINING CARON,
     to these two code points, which they leave unchanged;
     the mapping of U+01F0 is U+01F0 itself, their NFC.
     NFC is also the last step of toNFKC_Casefold
     (see @(tsee to-nfkc-casefold))."))

  (defrule nfkc-casefold-round-of-code-point
    (equal (nfkc-casefold-round (list cp) ver)
           (nfkc-casefold cp ver))
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule nfkc-casefold-round-of-nfkc-casefold
    (equal (nfkc-casefold-round (nfkc-casefold cp ver) ver)
           (nfkc-casefold cp ver))
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule nfkc-simple-casefold-round-of-code-point
    (equal (nfkc-simple-casefold-round (list cp) ver)
           (nfkc-simple-casefold cp ver))
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule nfkc-simple-casefold-round-of-nfkc-simple-casefold
    (equal (nfkc-simple-casefold-round (nfkc-simple-casefold cp ver) ver)
           (nfkc-simple-casefold cp ver))
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrulel nfkc-casefold-derivation-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (remove-default-ignorable
                   (to-casefold (nfkc '(#x01F0) ver) ver)
                   ver)
                  '(#x006A #x030C))
           (equal (remove-default-ignorable
                   (to-casefold (nfkc '(#x006A #x030C) ver) ver)
                   ver)
                  '(#x006A #x030C))
           (equal (nfc '(#x006A #x030C) ver)
                  '(#x01F0))
           (equal (nfkc-casefold #x01F0 ver)
                  '(#x01F0))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule nfkc-casefold-derivation-example
    (and (equal (remove-default-ignorable
                 (to-casefold (nfkc '(#x01F0) ver) ver)
                 ver)
                '(#x006A #x030C))
         (equal (remove-default-ignorable
                 (to-casefold (nfkc '(#x006A #x030C) ver) ver)
                 ver)
                '(#x006A #x030C))
         (equal (nfc '(#x006A #x030C) ver)
                '(#x01F0))
         (equal (nfkc-casefold #x01F0 ver)
                '(#x01F0)))
    :rule-classes nil
    :use nfkc-casefold-derivation-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection nfkc-case-folding-theorems
  :short "Theorems about the two mappings and toNFKC_Casefold."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems about the mappings of a code point
     are checked on every code point, for each version.
     The mappings are empty exactly for the code points
     that have the property @('Default_Ignorable_Code_Point')
     (see @(tsee default-ignorable-p)),
     which is what the Standard says that they remove.
     They are in Normalization Form KC (NFKC),
     so toNFKC_Casefold of a code point alone is its mapping.
     And a code point has @('Changes_When_NFKC_Casefolded')
     exactly when its @('NFKC_Casefold') is not the code point itself,
     as the file @('DerivedNormalizationProps.txt') defines it;
     this theorem is disabled.")
   (xdoc::p
    "So a string none of whose code points
     has @('Changes_When_NFKC_Casefolded')
     is unchanged by the mapping of each code point,
     and if it is also in NFC,
     it is unchanged by toNFKC_Casefold.
     The second hypothesis is needed:
     no code point of U+0061 LATIN SMALL LETTER A
     followed by U+0301 COMBINING ACUTE ACCENT
     has @('Changes_When_NFKC_Casefolded'),
     and toNFKC_Casefold maps the string to its NFC,
     U+00E1 LATIN SMALL LETTER A WITH ACUTE.")
   (xdoc::p
    "The @('NFKC_Casefold') of a code point that is not a starter
     starts with a code point that is not a starter,
     except for U+0345 COMBINING GREEK YPOGEGRAMMENI,
     whose mapping is U+03B9 GREEK SMALL LETTER IOTA, a starter
     (see @(see nfkc-case-folding-examples)).
     This is why default ignorable code points can make a difference
     to the identifier caseless match (see @(see caseless-matching))."))

  (defrule consp-of-nfkc-casefold
    (equal (consp (nfkc-casefold cp ver))
           (not (default-ignorable-p cp ver)))
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule consp-of-nfkc-simple-casefold
    (equal (consp (nfkc-simple-casefold cp ver))
           (not (default-ignorable-p cp ver)))
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule nfkc-memberp-of-nfkc-casefold
    (nfkc-memberp (nfkc-casefold cp ver) ver)
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule nfkc-memberp-of-nfkc-simple-casefold
    (nfkc-memberp (nfkc-simple-casefold cp ver) ver)
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule to-nfkc-casefold-of-code-point
    (equal (to-nfkc-casefold (list cp) ver)
           (nfkc-casefold cp ver))
    :enable to-nfkc-casefold)

  (defrule not-starter-p-of-car-of-nfkc-casefold
    (implies (and (not (starter-p cp ver))
                  (not (equal (code-point-fix cp) #x0345)))
             (not (starter-p (car (nfkc-casefold cp ver)) ver)))
    :enable starter-ok
    :disable starter-ok-holds
    :use starter-ok-holds)

  (defruled changes-when-nfkc-casefolded-p-in-terms-of-nfkc-casefold
    (equal (changes-when-nfkc-casefolded-p cp ver)
           (not (equal (nfkc-casefold cp ver)
                       (list (code-point-fix cp)))))
    :enable nfkc-casefold-ok
    :disable nfkc-casefold-ok-holds
    :use nfkc-casefold-ok-holds)

  (defrule nfkc-casefold-each-when-changes-when-nfkc-casefolded-free-p
    (implies (changes-when-nfkc-casefolded-free-p cps ver)
             (equal (nfkc-casefold-each cps ver)
                    (code-point-list-fix cps)))
    :induct (len cps)
    :enable (changes-when-nfkc-casefolded-free-p
             changes-when-nfkc-casefolded-p-in-terms-of-nfkc-casefold
             nfkc-casefold-each
             len))

  (defrule to-nfkc-casefold-when-changes-when-nfkc-casefolded-free-p
    (implies (and (changes-when-nfkc-casefolded-free-p cps ver)
                  (nfc-memberp cps ver))
             (equal (to-nfkc-casefold cps ver)
                    (code-point-list-fix cps)))
    :enable to-nfkc-casefold)

  (defrulel to-nfkc-casefold-needs-nfc-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (changes-when-nfkc-casefolded-free-p '(#x0061 #x0301) ver)
           (equal (to-nfkc-casefold '(#x0061 #x0301) ver)
                  '(#x00E1))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule to-nfkc-casefold-needs-nfc-example
    (and (changes-when-nfkc-casefolded-free-p '(#x0061 #x0301) ver)
         (equal (to-nfkc-casefold '(#x0061 #x0301) ver)
                '(#x00E1)))
    :rule-classes nil
    :use to-nfkc-casefold-needs-nfc-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection nfkc-case-folding-examples
  :short "Examples of the two mappings and of toNFKC_Casefold."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version.
     U+1E9E LATIN CAPITAL LETTER SHARP S maps to
     two U+0073 LATIN SMALL LETTER S by @('NFKC_Casefold'),
     and to U+00DF LATIN SMALL LETTER SHARP S
     by @('NFKC_Simple_Casefold').
     U+FB01 LATIN SMALL LIGATURE FI maps to the letters f and i,
     U+212B ANGSTROM SIGN to U+00E5 LATIN SMALL LETTER A WITH RING ABOVE,
     U+3392 SQUARE MHZ to the letters m, h and z,
     and U+0345 COMBINING GREEK YPOGEGRAMMENI,
     a combining mark,
     to U+03B9 GREEK SMALL LETTER IOTA, a starter,
     by both mappings.
     U+00AD SOFT HYPHEN maps to nothing.")
   (xdoc::p
    "toNFKC_Casefold maps the string `Hei' followed by U+00DF
     to the string `heiss',
     the letter A followed by U+030A COMBINING RING ABOVE
     to U+00E5,
     and the letter a followed by U+00AD and the letter b
     to the string `ab'."))

  (defrulel nfkc-case-folding-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (nfkc-casefold #x1E9E ver)
                  '(#x0073 #x0073))
           (equal (nfkc-simple-casefold #x1E9E ver)
                  '(#x00DF))
           (equal (nfkc-casefold #xFB01 ver)
                  '(#x0066 #x0069))
           (equal (nfkc-casefold #x212B ver)
                  '(#x00E5))
           (equal (nfkc-casefold #x3392 ver)
                  '(#x006D #x0068 #x007A))
           (equal (nfkc-casefold #x0345 ver)
                  '(#x03B9))
           (equal (nfkc-simple-casefold #x0345 ver)
                  '(#x03B9))
           (not (starter-p #x0345 ver))
           (starter-p #x03B9 ver)
           (equal (nfkc-casefold #x00AD ver)
                  nil)
           (equal (to-nfkc-casefold '(#x0048 #x0065 #x0069 #x00DF) ver)
                  '(#x0068 #x0065 #x0069 #x0073 #x0073))
           (equal (to-nfkc-casefold '(#x0041 #x030A) ver)
                  '(#x00E5))
           (equal (to-nfkc-casefold '(#x0061 #x00AD #x0062) ver)
                  '(#x0061 #x0062))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule nfkc-case-folding-examples
    (and (equal (nfkc-casefold #x1E9E ver)
                '(#x0073 #x0073))
         (equal (nfkc-simple-casefold #x1E9E ver)
                '(#x00DF))
         (equal (nfkc-casefold #xFB01 ver)
                '(#x0066 #x0069))
         (equal (nfkc-casefold #x212B ver)
                '(#x00E5))
         (equal (nfkc-casefold #x3392 ver)
                '(#x006D #x0068 #x007A))
         (equal (nfkc-casefold #x0345 ver)
                '(#x03B9))
         (equal (nfkc-simple-casefold #x0345 ver)
                '(#x03B9))
         (not (starter-p #x0345 ver))
         (starter-p #x03B9 ver)
         (equal (nfkc-casefold #x00AD ver)
                nil)
         (equal (to-nfkc-casefold '(#x0048 #x0065 #x0069 #x00DF) ver)
                '(#x0068 #x0065 #x0069 #x0073 #x0073))
         (equal (to-nfkc-casefold '(#x0041 #x030A) ver)
                '(#x00E5))
         (equal (to-nfkc-casefold '(#x0061 #x00AD #x0062) ver)
                '(#x0061 #x0062)))
    :rule-classes nil
    :use nfkc-case-folding-examples-at-version-fix))
