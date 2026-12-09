; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "caseless-matching")
(include-book "normalization-across-versions")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-folding-across-versions
  :parents (case-folding)
  :short "The case foldings of text whose characters are assigned
          in a version of Unicode are the same in every later version,
          and so are its caseless matches."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard promises that caseless matching
     of strings used for identifiers is stable
     [Stability, Case Folding Stability],
     in two statements.
     For a string of characters that are assigned in a version,
     toCasefold of its NFKC form
     (see @(tsee to-casefold) and @(see normalization))
     is the same in every later version.
     For a string of characters
     that have @('XID_Continue') in a version (see @(see xid)),
     toNFKC_Casefold of the string
     (see @(tsee to-nfkc-casefold))
     is the same in every later version.
     The second statement is also in [Unicode, Section 3.13.3]
     and [UAX #31, Section 2.3],
     which say that the values of @('Default_Ignorable_Code_Point'),
     from which @('NFKC_Casefold') is derived,
     are not guaranteed to be stable,
     and that the derivation will be changed as necessary
     to keep the mapping stable for default identifiers.")
   (xdoc::p
    "Here both statements are theorems about the supported versions,
     in the order of @(tsee version<=).
     The library proves more:
     toCasefold, its simple variant and toNFKC_Casefold
     of every string of code points
     that are assigned in the earlier version
     (see @(tsee assigned-listp))
     are the same in the later version,
     without NFKC for toCasefold;
     the strings of code points that have @('XID_Continue')
     are among them.
     The four caseless matches of two such strings
     (see @(see caseless-matching))
     are the same in the later version too.")
   (xdoc::p
    "The theorems follow from facts that we check on every code point,
     for each version or pair of versions:
     the @('Case_Folding'), @('Simple_Case_Folding'),
     @('NFKC_Casefold') and @('NFKC_Simple_Casefold')
     of a code point that is assigned in the earlier version
     consist of code points that are assigned there,
     and they are the same in the later version;
     and a code point that has @('XID_Continue') is assigned.
     The normalization forms of the strings are the same
     by the stability of normalization
     (see @(see normalization-across-versions)).")
   (xdoc::p
    "The hypothesis is needed.
     A code point that is not assigned in a version
     maps to itself in that version,
     or to nothing by @('NFKC_Casefold') if it is default ignorable,
     and it may map to something else once it is assigned.
     For example,
     U+A7CE LATIN CAPITAL LETTER PHARYNGEAL VOICED FRICATIVE
     is not assigned in Unicode 16.0.0,
     where it folds to itself;
     in Unicode 17.0.0 and 18.0.0 it folds to
     U+A7CF LATIN SMALL LETTER PHARYNGEAL VOICED FRICATIVE.")
   (xdoc::p
    "The rules here that compare versions are disabled by default:
     they have a version in their hypotheses
     that is not in their left sides.
     They rewrite a term about the later version
     to the same term about the earlier version."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-foldings-of-assigned-code-points
  :short "The case foldings of a code point
          that is assigned in a version of Unicode
          consist of assigned code points;
          those of one that is not assigned
          are the code point itself,
          or nothing for @('NFKC_Casefold') and @('NFKC_Simple_Casefold')."
  :long
  (xdoc::topstring
   (xdoc::p
    "We check this on every code point, for each version,
     for the four mappings @('Case_Folding'), @('Simple_Case_Folding'),
     @('NFKC_Casefold') and @('NFKC_Simple_Casefold').
     The check also checks that a code point
     that has @('XID_Continue') is assigned."))

  (local
   (define assigned-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (cf (nfkc-casefold cp ver))
          (scf (nfkc-simple-casefold cp ver)))
       (if (assigned-p cp ver)
           (and (assigned-listp (full-case-folding cp ver) ver)
                (assigned-p (simple-case-folding cp ver) ver)
                (assigned-listp cf ver)
                (assigned-listp scf ver))
         (and (not (xid-continue-p cp ver))
              (equal (full-case-folding cp ver) (list cp))
              (equal (simple-case-folding cp ver) cp)
              (equal cf (if (default-ignorable-p cp ver) nil (list cp)))
              (equal scf cf))))
     :hooks nil))

  (local
   (std::deflist assigned-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (assigned-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel assigned-ok-listp-of-all-code-points
    (assigned-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable assigned-ok-listp-of-cons)

  (defrulel assigned-ok-holds
    (assigned-ok cp ver)
    :enable assigned-ok
    :use (:instance assigned-ok-when-member-equal-of-assigned-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defrule assigned-listp-of-full-case-folding
    (implies (assigned-p cp ver)
             (assigned-listp (full-case-folding cp ver) ver))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defrule assigned-p-of-simple-case-folding
    (implies (assigned-p cp ver)
             (assigned-p (simple-case-folding cp ver) ver))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defrule assigned-listp-of-nfkc-casefold
    (implies (assigned-p cp ver)
             (assigned-listp (nfkc-casefold cp ver) ver))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defrule assigned-listp-of-nfkc-simple-casefold
    (implies (assigned-p cp ver)
             (assigned-listp (nfkc-simple-casefold cp ver) ver))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defruled full-case-folding-when-not-assigned-p
    (implies (not (assigned-p cp ver))
             (equal (full-case-folding cp ver)
                    (list (code-point-fix cp))))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defruled simple-case-folding-when-not-assigned-p
    (implies (not (assigned-p cp ver))
             (equal (simple-case-folding cp ver)
                    (code-point-fix cp)))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defruled nfkc-casefold-when-not-assigned-p
    (implies (not (assigned-p cp ver))
             (equal (nfkc-casefold cp ver)
                    (if (default-ignorable-p cp ver)
                        nil
                      (list (code-point-fix cp)))))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defruled nfkc-simple-casefold-when-not-assigned-p
    (implies (not (assigned-p cp ver))
             (equal (nfkc-simple-casefold cp ver)
                    (if (default-ignorable-p cp ver)
                        nil
                      (list (code-point-fix cp)))))
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defrule assigned-p-when-xid-continue-p
    (implies (xid-continue-p cp ver)
             (assigned-p cp ver))
    :rule-classes (:rewrite :forward-chaining)
    :enable assigned-ok
    :disable assigned-ok-holds
    :use assigned-ok-holds)

  (defrule assigned-listp-when-xid-continue-listp
    (implies (xid-continue-listp cps ver)
             (assigned-listp cps ver))
    :induct (len cps)
    :enable (assigned-listp
             xid-continue-listp
             len))

  (defrule assigned-listp-of-to-casefold
    (implies (assigned-listp cps ver)
             (assigned-listp (to-casefold cps ver) ver))
    :induct (len cps)
    :enable (assigned-listp
             to-casefold
             len))

  (defrule assigned-listp-of-to-simple-casefold
    (implies (assigned-listp cps ver)
             (assigned-listp (to-simple-casefold cps ver) ver))
    :induct (len cps)
    :enable (assigned-listp
             to-simple-casefold
             len))

  (defrule assigned-listp-of-nfkc-casefold-each
    (implies (assigned-listp cps ver)
             (assigned-listp (nfkc-casefold-each cps ver) ver))
    :induct (len cps)
    :enable (assigned-listp
             nfkc-casefold-each
             len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-foldings-across-versions
  :short "The case foldings of a code point that is assigned
          in a version of Unicode,
          and of a list of such code points,
          are the same in every later version."
  :long
  (xdoc::topstring
   (xdoc::p
    "We check the facts about code points on every code point,
     for each pair of versions,
     for the four mappings @('Case_Folding'), @('Simple_Case_Folding'),
     @('NFKC_Casefold') and @('NFKC_Simple_Casefold').
     The check looks first at whether the mappings are the same,
     and only if they are not at whether the code point is assigned,
     which takes longer."))

  (local
   (define later-ok ((cp code-point-p) (ver1 versionp) (ver2 versionp))
     :returns (yes/no booleanp)
     (or (not (version<= ver1 ver2))
         (and (equal (full-case-folding cp ver2)
                     (full-case-folding cp ver1))
              (equal (simple-case-folding cp ver2)
                     (simple-case-folding cp ver1))
              (equal (nfkc-casefold cp ver2)
                     (nfkc-casefold cp ver1))
              (equal (nfkc-simple-casefold cp ver2)
                     (nfkc-simple-casefold cp ver1)))
         (not (assigned-p cp ver1)))
     :hooks nil))

  (local
   (std::deflist later-ok-listp (x ver1 ver2)
     :guard (and (code-point-listp x)
                 (versionp ver1)
                 (versionp ver2))
     (later-ok x ver1 ver2)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel later-ok-listp-of-all-code-points
    (later-ok-listp (all-code-points) (version-fix ver1) (version-fix ver2))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable later-ok-listp-of-cons)

  (defrulel later-ok-holds
    (later-ok cp ver1 ver2)
    :enable later-ok
    :use (:instance later-ok-when-member-equal-of-later-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver1 (version-fix ver1))
                    (ver2 (version-fix ver2))))

  (defruled full-case-folding-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (full-case-folding cp ver2)
                    (full-case-folding cp ver1)))
    :enable later-ok
    :disable later-ok-holds
    :use later-ok-holds)

  (defruled simple-case-folding-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (simple-case-folding cp ver2)
                    (simple-case-folding cp ver1)))
    :enable later-ok
    :disable later-ok-holds
    :use later-ok-holds)

  (defruled nfkc-casefold-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (nfkc-casefold cp ver2)
                    (nfkc-casefold cp ver1)))
    :enable later-ok
    :disable later-ok-holds
    :use later-ok-holds)

  (defruled nfkc-simple-casefold-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (nfkc-simple-casefold cp ver2)
                    (nfkc-simple-casefold cp ver1)))
    :enable later-ok
    :disable later-ok-holds
    :use later-ok-holds)

  (defruled to-casefold-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp cps ver1))
             (equal (to-casefold cps ver2)
                    (to-casefold cps ver1)))
    :induct (len cps)
    :enable (to-casefold
             full-case-folding-of-later-version
             assigned-listp
             len))

  (defruled to-simple-casefold-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp cps ver1))
             (equal (to-simple-casefold cps ver2)
                    (to-simple-casefold cps ver1)))
    :induct (len cps)
    :enable (to-simple-casefold
             simple-case-folding-of-later-version
             assigned-listp
             len))

  (defruled nfkc-casefold-each-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp cps ver1))
             (equal (nfkc-casefold-each cps ver2)
                    (nfkc-casefold-each cps ver1)))
    :induct (len cps)
    :enable (nfkc-casefold-each
             nfkc-casefold-of-later-version
             assigned-listp
             len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-folding-stability
  :short "The two statements of [Stability, Case Folding Stability],
          and the caseless matches across versions."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see case-folding-across-versions).
     The two statements of the policy are
     @('to-casefold-of-nfkc-of-later-version')
     and @('to-nfkc-casefold-of-later-version-when-xid-continue-listp');
     the theorems before them hold
     for every list of assigned code points."))

  (defruled to-casefold-of-nfkc-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp cps ver1))
             (equal (to-casefold (nfkc cps ver2) ver2)
                    (to-casefold (nfkc cps ver1) ver1)))
    :enable (nfkc-of-later-version
             to-casefold-of-later-version))

  (defruled to-nfkc-casefold-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp cps ver1))
             (equal (to-nfkc-casefold cps ver2)
                    (to-nfkc-casefold cps ver1)))
    :enable (to-nfkc-casefold
             nfkc-casefold-each-of-later-version
             nfc-of-later-version))

  (defruled to-nfkc-casefold-of-later-version-when-xid-continue-listp
    (implies (and (version<= ver1 ver2)
                  (xid-continue-listp cps ver1))
             (equal (to-nfkc-casefold cps ver2)
                    (to-nfkc-casefold cps ver1)))
    :enable to-nfkc-casefold-of-later-version)

  (defruled caseless-match-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp x ver1)
                  (assigned-listp y ver1))
             (equal (caseless-match-p x y ver2)
                    (caseless-match-p x y ver1)))
    :enable (caseless-match-p
             to-casefold-of-later-version))

  (defruled canonical-caseless-match-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp x ver1)
                  (assigned-listp y ver1))
             (equal (canonical-caseless-match-p x y ver2)
                    (canonical-caseless-match-p x y ver1)))
    :enable (canonical-caseless-match-p
             nfd-of-later-version
             to-casefold-of-later-version))

  (defruled compatibility-caseless-match-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp x ver1)
                  (assigned-listp y ver1))
             (equal (compatibility-caseless-match-p x y ver2)
                    (compatibility-caseless-match-p x y ver1)))
    :enable (compatibility-caseless-match-p
             nfd-of-later-version
             nfkd-of-later-version
             to-casefold-of-later-version))

  (defruled identifier-caseless-match-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-listp x ver1)
                  (assigned-listp y ver1))
             (equal (identifier-caseless-match-p x y ver2)
                    (identifier-caseless-match-p x y ver1)))
    :enable (identifier-caseless-match-p
             nfd-of-later-version
             to-nfkc-casefold-of-later-version)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-folding-across-versions-example
  :short "An example of a code point whose case foldings change
          when it is assigned."
  :long
  (xdoc::topstring
   (xdoc::p
    "U+A7CE LATIN CAPITAL LETTER PHARYNGEAL VOICED FRICATIVE
     is not assigned in Unicode 16.0.0, where it folds to itself,
     and it is assigned in Unicode 17.0.0,
     where it folds to
     U+A7CF LATIN SMALL LETTER PHARYNGEAL VOICED FRICATIVE,
     by @('Case_Folding') and by @('NFKC_Casefold'),
     as it does in Unicode 18.0.0."))

  (defrule case-folding-across-versions-example
    (and (not (assigned-p #xA7CE (version-v16.0.0)))
         (equal (full-case-folding #xA7CE (version-v16.0.0))
                '(#xA7CE))
         (equal (nfkc-casefold #xA7CE (version-v16.0.0))
                '(#xA7CE))
         (assigned-p #xA7CE (version-v17.0.0))
         (equal (full-case-folding #xA7CE (version-v17.0.0))
                '(#xA7CF))
         (equal (nfkc-casefold #xA7CE (version-v17.0.0))
                '(#xA7CF))
         (equal (full-case-folding #xA7CE (version-v18.0.0))
                '(#xA7CF))
         (equal (nfkc-casefold #xA7CE (version-v18.0.0))
                '(#xA7CF)))
    :rule-classes nil))
