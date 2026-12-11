; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "xid")
(include-book "id")
(include-book "normalization")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ identifier-closure
  :parents (unicode)
  :short "Identifiers are closed under normalization."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 5.1.3] says that
     the identifiers that are defined with
     the @('XID_Start') and @('XID_Continue') properties
     are closed under the four normalization forms:
     if a string is an identifier,
     so is each of its four normalized forms.
     This is what these two properties are for:
     they are derived from @('ID_Start') and @('ID_Continue'),
     where @('ID') is short for `identifier',
     so as to make it hold (see @(see xid)).
     It also says that, for the two canonical forms, the reverse holds:
     if the form of a string
     in Normalization Form D (NFD) or in Normalization Form C (NFC)
     is an identifier, so is the string;
     and that for the two compatibility forms the reverse does not hold.")
   (xdoc::p
    "Here we prove both statements,
     for the @('XID') identifiers of @(tsee xid-identifier-p)
     and for the four normalization forms of @(see normalization),
     which are NFD, NFC,
     and the two compatibility forms NFKD and NFKC,
     in every supported version of Unicode.
     So a tool that normalizes the identifiers that it reads
     does not turn an identifier into something else;
     and if it normalizes to NFC before it checks for identifiers,
     it accepts the same strings as if it checked first.")
   (xdoc::p
    "We also prove the same for the lists of code points
     that all have @('XID_Continue') (see @(tsee xid-continue-listp)),
     which are what can follow the first code point of an identifier.")
   (xdoc::p
    "The proof has two layers.
     The first layer consists of facts about single code points,
     which we prove by checking them on every code point, for each version;
     so adding a version checks them for that version.
     The second layer follows the definitions of the normalization forms:
     see @(see identifier-closure-under-decomposition)
     and @(see identifier-closure-under-composition).")
   (xdoc::p
    "The examples that [UAX #31] gives
     of strings that are not identifiers
     and whose compatibility forms are identifiers
     are in @(see reverse-normalization-closure).")
   (xdoc::p
    "Two consequences follow.
     A canonical equivalent of an identifier is an identifier:
     see @(see identifier-closure-under-canonical-equivalence).
     And the closure extends to the languages whose identifiers
     can also start with a dollar sign or an underscore:
     see @(see identifier-closure-with-optional-start)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The checks below take tables of ranges.
;; These rules turn what they say about the tables of the two properties
;; into statements about the properties.

(defrulel code-point-in-ranges-p-of-xid-start-ranges
  (equal (code-point-in-ranges-p cp (xid-start-ranges ver))
         (xid-start-p cp ver))
  :enable xid-start-p)

(defrulel code-point-in-ranges-p-of-xid-continue-ranges
  (equal (code-point-in-ranges-p cp (xid-continue-ranges ver))
         (xid-continue-p cp ver))
  :enable xid-continue-p)

(defrulel code-points-in-ranges-p-of-xid-continue-ranges
  (equal (code-points-in-ranges-p cps (xid-continue-ranges ver))
         (xid-continue-listp cps ver))
  :induct t
  :enable (code-points-in-ranges-p
           xid-continue-listp))

(defrulel true-listp-of-decomposition-map-lookup
  (scalar-value-listp (decomposition-map-lookup cp map))
  :rule-classes ((:type-prescription
                  :corollary (true-listp (decomposition-map-lookup cp map)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection xid-start-starters
  :short "A code point that can start an identifier is a starter."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if a code point has the @('XID_Start') property
     (see @(tsee xid-start-p)),
     its canonical combining class is 0.
     So canonical ordering does not move
     the first code point of an identifier.
     We prove it by checking it on every code point, for each version."))

  (local
   (define starter-ok ((cp code-point-p)
                       (map combining-class-mapp)
                       (start range-listp))
     :returns (yes/no booleanp)
     (or (equal (combining-class-map-lookup cp map) 0)
         (not (code-point-in-ranges-p cp start)))
     :hooks nil))

  (local
   (std::deflist starter-ok-listp (x map start)
     :guard (and (code-point-listp x)
                 (combining-class-mapp map)
                 (range-listp start))
     (starter-ok x map start)))

  (local (comp t))

  (defrulel starter-ok-listp-of-all-code-points
    (starter-ok-listp (all-code-points)
                      (canonical-combining-class-map ver)
                      (xid-start-ranges ver))
    :enable (canonical-combining-class-map
             xid-start-ranges
             (:e all-code-points))
    :disable starter-ok-listp-of-cons)

  (defrule canonical-combining-class-when-xid-start-p
    (implies (xid-start-p cp ver)
             (equal (canonical-combining-class cp ver)
                    0))
    :enable (canonical-combining-class
             starter-ok)
    :use (:instance starter-ok-when-member-equal-of-starter-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (map (canonical-combining-class-map ver))
                    (start (xid-start-ranges ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection xid-of-canonical-decomposition
  :short "A code point can continue an identifier
          exactly when its canonical decomposition
          consists of code points that can;
          it can start an identifier
          exactly when its canonical decomposition is an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here a code point can continue an identifier
     if it has the @('XID_Continue') property,
     it can start one if it has the @('XID_Start') property,
     and an identifier is an @('XID') identifier:
     see @(see xid) for these names.")
   (xdoc::p
    "We prove it by checking it on every code point, for each version.
     The check looks at the ranges of the two properties
     only for the code points that have decompositions other than themselves,
     which keeps it fast."))

  (local
   (define canonical-ok ((cp code-point-p)
                         (full decomposition-mapp)
                         (start range-listp)
                         (continue range-listp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (cps (if (hangul-syllable-p cp)
                   (hangul-syllable-decomposition cp)
                 (decomposition-map-lookup cp full))))
       (or (not (consp cps))
           (and (equal (code-point-in-ranges-p cp continue)
                       (code-points-in-ranges-p cps continue))
                (equal (code-point-in-ranges-p cp start)
                       (and (code-point-in-ranges-p (car cps) start)
                            (code-points-in-ranges-p (cdr cps) continue))))))
     :hooks nil))

  (local
   (std::deflist canonical-ok-listp (x full start continue)
     :guard (and (code-point-listp x)
                 (decomposition-mapp full)
                 (range-listp start)
                 (range-listp continue))
     (canonical-ok x full start continue)))

  (local (comp t))

  (defrulel canonical-ok-listp-of-all-code-points
    (canonical-ok-listp (all-code-points)
                        (canonical-decompositions ver)
                        (xid-start-ranges ver)
                        (xid-continue-ranges ver))
    :enable (canonical-decompositions
             xid-start-ranges
             xid-continue-ranges
             (:e all-code-points))
    :disable canonical-ok-listp-of-cons)

  (defrule xid-continue-listp-of-canonical-decomposition
    (equal (xid-continue-listp (decomposition cp nil ver) ver)
           (xid-continue-p cp ver))
    :enable (decomposition
             canonical-ok)
    :use (:instance canonical-ok-when-member-equal-of-canonical-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (full (canonical-decompositions ver))
                    (start (xid-start-ranges ver))
                    (continue (xid-continue-ranges ver))))

  (defrule xid-identifier-p-of-canonical-decomposition
    (equal (xid-identifier-p (decomposition cp nil ver) ver)
           (xid-start-p cp ver))
    :enable (decomposition
             canonical-ok
             xid-identifier-p)
    :use (:instance canonical-ok-when-member-equal-of-canonical-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (full (canonical-decompositions ver))
                    (start (xid-start-ranges ver))
                    (continue (xid-continue-ranges ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection xid-of-compatibility-decomposition
  :short "The compatibility decomposition
          of a code point that can continue an identifier
          consists of code points that can;
          the compatibility decomposition
          of a code point that can start an identifier
          is an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "The terms are those of @(see xid-of-canonical-decomposition).
     Unlike for the canonical decompositions,
     the converses do not hold.
     For example, U+2122 TRADE MARK SIGN cannot be in an identifier,
     but its compatibility decomposition, which is @('TM'), is an identifier.")
   (xdoc::p
    "We prove it by checking it on every code point, for each version."))

  (local
   (define compatibility-ok ((cp code-point-p)
                             (full decomposition-mapp)
                             (start range-listp)
                             (continue range-listp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (cps (if (hangul-syllable-p cp)
                   (hangul-syllable-decomposition cp)
                 (decomposition-map-lookup cp full))))
       (or (not (consp cps))
           (and (or (not (code-point-in-ranges-p cp continue))
                    (code-points-in-ranges-p cps continue))
                (or (not (code-point-in-ranges-p cp start))
                    (code-point-in-ranges-p (car cps) start)))))
     :hooks nil))

  (local
   (std::deflist compatibility-ok-listp (x full start continue)
     :guard (and (code-point-listp x)
                 (decomposition-mapp full)
                 (range-listp start)
                 (range-listp continue))
     (compatibility-ok x full start continue)))

  (local (comp t))

  (defrulel compatibility-ok-listp-of-all-code-points
    (compatibility-ok-listp (all-code-points)
                            (compatibility-decompositions ver)
                            (xid-start-ranges ver)
                            (xid-continue-ranges ver))
    :enable (compatibility-decompositions
             xid-start-ranges
             xid-continue-ranges
             (:e all-code-points))
    :disable compatibility-ok-listp-of-cons)

  (defrule xid-continue-listp-of-compatibility-decomposition
    (implies (xid-continue-p cp ver)
             (xid-continue-listp (decomposition cp t ver) ver))
    :enable (decomposition
             compatibility-ok)
    :use (:instance compatibility-ok-when-member-equal-of-compatibility-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (full (compatibility-decompositions ver))
                    (start (xid-start-ranges ver))
                    (continue (xid-continue-ranges ver))))

  (defrule xid-identifier-p-of-compatibility-decomposition
    (implies (xid-start-p cp ver)
             (xid-identifier-p (decomposition cp t ver) ver))
    :enable (decomposition
             compatibility-ok
             xid-identifier-p)
    :use (:instance compatibility-ok-when-member-equal-of-compatibility-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (full (compatibility-decompositions ver))
                    (start (xid-start-ranges ver))
                    (continue (xid-continue-ranges ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-closure-under-decomposition
  :short "The two decomposed normalization forms, NFD and NFKD,
          take identifiers to identifiers;
          NFD takes only identifiers to identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here NFD and NFKD are Normalization Forms D and KD
     (see @(tsee nfd) and @(tsee nfkd)),
     and an identifier is an @('XID') identifier
     (see @(tsee xid-identifier-p)).")
   (xdoc::p
    "The first statement is the closure
     of [UAX #31, Section 5.1.3, Figure 5], for these two forms.
     The second one is the reverse closure of Figure 7 there, for NFD;
     it does not hold for NFKD
     (see @(see xid-of-compatibility-decomposition)).
     The same holds for the lists of code points
     that can continue an identifier
     (see @(tsee xid-continue-listp)).")
   (xdoc::p
    "The decomposed forms are obtained in two steps.
     Decomposition replaces each code point with its decomposition,
     so what it does follows from
     what the decomposition of a code point is like
     (see @(see xid-of-canonical-decomposition)
     and @(see xid-of-compatibility-decomposition)).
     Canonical ordering only rearranges the code points,
     and it leaves the first one where it is if that is a starter,
     which the first code point of an identifier is
     (see @(see xid-start-starters));
     so a list is an identifier exactly when its canonical ordering is."))

  ;; Decomposition.

  (defrule xid-continue-listp-of-canonical-decompose
    (equal (xid-continue-listp (decompose cps nil ver) ver)
           (xid-continue-listp cps ver))
    :induct t
    :enable decompose)

  (defrule xid-identifier-p-of-canonical-decompose
    (equal (xid-identifier-p (decompose cps nil ver) ver)
           (xid-identifier-p cps ver))
    :enable xid-identifier-p
    :expand (decompose cps nil ver))

  (defrule xid-continue-listp-of-compatibility-decompose
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (decompose cps t ver) ver))
    :induct t
    :enable decompose)

  (defrule xid-identifier-p-of-compatibility-decompose
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (decompose cps t ver) ver))
    :enable xid-identifier-p
    :expand (decompose cps t ver))

  ;; Canonical ordering.

  (defrule xid-continue-listp-of-canonical-order-insert
    (equal (xid-continue-listp (canonical-order-insert cp cps ver) ver)
           (and (xid-continue-p cp ver)
                (xid-continue-listp cps ver)))
    :induct t
    :enable canonical-order-insert)

  (defrule xid-continue-listp-of-canonical-order
    (equal (xid-continue-listp (canonical-order cps ver) ver)
           (xid-continue-listp cps ver))
    :induct t
    :enable canonical-order)

  (defrulel not-xid-identifier-p-of-canonical-order-insert
    (implies (not (equal (canonical-combining-class cp ver) 0))
             (not (xid-identifier-p (canonical-order-insert cp cps ver)
                                    ver)))
    :expand (canonical-order-insert cp cps ver))

  (defrule xid-identifier-p-of-canonical-order
    (equal (xid-identifier-p (canonical-order cps ver) ver)
           (xid-identifier-p cps ver))
    :enable xid-identifier-p
    :expand (canonical-order cps ver))

  ;; The two forms.

  (defrule xid-continue-listp-of-nfd
    (equal (xid-continue-listp (nfd cps ver) ver)
           (xid-continue-listp cps ver))
    :enable nfd)

  (defrule xid-identifier-p-of-nfd
    (equal (xid-identifier-p (nfd cps ver) ver)
           (xid-identifier-p cps ver))
    :enable nfd)

  (defrule xid-continue-listp-of-nfkd
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (nfkd cps ver) ver))
    :enable nfkd)

  (defrule xid-identifier-p-of-nfkd
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (nfkd cps ver) ver))
    :enable nfkd))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-closure-under-composition
  :short "The two composed normalization forms, NFC and NFKC,
          take identifiers to identifiers;
          NFC takes only identifiers to identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here NFC and NFKC are Normalization Forms C and KC
     (see @(tsee nfc) and @(tsee nfkc)),
     and an identifier is an @('XID') identifier
     (see @(tsee xid-identifier-p)).")
   (xdoc::p
    "The first statement is the closure
     of [UAX #31, Section 5.1.3, Figure 5], for these two forms.
     The second one is the reverse closure of Figure 7 there, for NFC;
     it does not hold for NFKC.
     The same holds for the lists of code points
     that can continue an identifier
     (see @(tsee xid-continue-listp)).")
   (xdoc::p
    "The composed forms are obtained from the decomposed ones
     by canonical composition.
     We do not need to look at how canonical composition works:
     it can be undone by NFD, which is Normalization Form D
     (see @(see canonical-composition-theorems)),
     and NFD neither makes nor unmakes identifiers
     (see @(see identifier-closure-under-decomposition)).
     So a list that is fully decomposed and canonically ordered
     is an identifier exactly when its canonical composition is."))

  ;; Canonical composition.
  ;; We use the theorem about NFD on the canonical composition of the list.
  ;; (That theorem is disabled in these two proofs,
  ;; because as a rule it would rewrite its own instance to true.)

  (defrule xid-continue-listp-of-canonical-compose
    (implies (and (undecomposable-listp cps nil ver)
                  (canonically-ordered-p cps ver))
             (equal (xid-continue-listp (canonical-compose cps ver) ver)
                    (xid-continue-listp cps ver)))
    :use (:instance xid-continue-listp-of-nfd
                    (cps (canonical-compose cps ver)))
    :disable xid-continue-listp-of-nfd)

  (defrule xid-identifier-p-of-canonical-compose
    (implies (and (undecomposable-listp cps nil ver)
                  (canonically-ordered-p cps ver))
             (equal (xid-identifier-p (canonical-compose cps ver) ver)
                    (xid-identifier-p cps ver)))
    :use (:instance xid-identifier-p-of-nfd
                    (cps (canonical-compose cps ver)))
    :disable xid-identifier-p-of-nfd)

  ;; The two forms.

  (defrule xid-continue-listp-of-nfc
    (equal (xid-continue-listp (nfc cps ver) ver)
           (xid-continue-listp cps ver))
    :enable nfc)

  (defrule xid-identifier-p-of-nfc
    (equal (xid-identifier-p (nfc cps ver) ver)
           (xid-identifier-p cps ver))
    :enable nfc)

  (defrule xid-continue-listp-of-nfkc
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (nfkc cps ver) ver))
    :enable nfkc)

  (defrule xid-identifier-p-of-nfkc
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (nfkc cps ver) ver))
    :enable nfkc))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-closure-under-canonical-equivalence
  :short "A canonical equivalent of an identifier is an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two lists of code points are canonical equivalents
     if they have the same form in Normalization Form D (NFD)
     (see @(tsee canonical-equivalent-p)).
     NFD neither makes nor unmakes identifiers
     (see @(see identifier-closure-under-decomposition)),
     where an identifier is an @('XID') identifier
     (see @(tsee xid-identifier-p)).
     So two canonical equivalents are both identifiers, or neither is.
     The same holds for the lists of code points
     that can continue an identifier
     (see @(tsee xid-continue-listp)).")
   (xdoc::p
    "This does not hold for compatibility equivalents
     (see @(tsee compatibility-equivalent-p)).
     For example, the trade mark sign (U+2122)
     is a compatibility equivalent of the two letters TM,
     which are an identifier, but it is not an identifier.")
   (xdoc::p
    "The two theorems are disabled.
     As rewrite rules, they replace the first list by the second one
     when the two lists are known to be canonical equivalents."))

  ;; We use the theorems about NFD on the two lists.
  ;; (Those theorems are disabled in these two proofs,
  ;; because as rules they would rewrite their own instances to true.)

  (defruled xid-continue-listp-when-canonical-equivalent-p
    (implies (canonical-equivalent-p cps1 cps2 ver)
             (equal (xid-continue-listp cps1 ver)
                    (xid-continue-listp cps2 ver)))
    :enable canonical-equivalent-p
    :use ((:instance xid-continue-listp-of-nfd (cps cps1))
          (:instance xid-continue-listp-of-nfd (cps cps2)))
    :disable xid-continue-listp-of-nfd)

  (defruled xid-identifier-p-when-canonical-equivalent-p
    (implies (canonical-equivalent-p cps1 cps2 ver)
             (equal (xid-identifier-p cps1 ver)
                    (xid-identifier-p cps2 ver)))
    :enable canonical-equivalent-p
    :use ((:instance xid-identifier-p-of-nfd (cps cps1))
          (:instance xid-identifier-p-of-nfd (cps cps2)))
    :disable xid-identifier-p-of-nfd))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define reverse-closure-example-ranges ()
  :returns (ranges range-listp)
  :short "The examples of code points that are not in identifiers
          and whose compatibility equivalents are letters or decimal digits
          [UAX #31, Section 5.1.3, Table 8], as a list of ranges."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are 193 code points:
     symbols, and numbers that are not decimal digits.
     See @(see reverse-normalization-closure)."))
  (list (range #x2070 #x2070)   ; SUPERSCRIPT ZERO
        (range #x20A8 #x20A8)   ; RUPEE SIGN
        (range #x2116 #x2116)   ; NUMERO SIGN
        (range #x2120 #x2122)   ; SERVICE MARK to TRADE MARK SIGN
        (range #x2460 #x2473)   ; CIRCLED DIGIT ONE to CIRCLED NUMBER TWENTY
        (range #x3300 #x33A6))  ; SQUARE APAATO to SQUARE KM CUBED

  ///

  (in-theory (disable (:e reverse-closure-example-ranges))))

;;;;;;;;;;;;;;;;;;;;

(defsection reverse-normalization-closure
  :short "The two compatibility normalization forms
          take strings that are not identifiers to identifiers
          [UAX #31, Section 5.1.3, Figure 7]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 5.1.3, Figure 7] has two statements.
     If the form of a string
     in Normalization Form D (NFD) or in Normalization Form C (NFC)
     is an identifier, the string is an identifier:
     these are the theorems
     @('xid-identifier-p-of-nfd') and @('xid-identifier-p-of-nfc'),
     which are equalities.
     For Normalization Forms KD (NFKD) and KC (NFKC) that fails,
     and Table 8 there gives examples of code points
     (see @(tsee reverse-closure-example-ranges)).")
   (xdoc::p
    "Here we prove that the examples are what the table says,
     in every supported version of Unicode.
     None of the code points of the table has @('XID_Continue'),
     so none can be in an identifier;
     the form of each in NFKD and in NFKC
     consists of code points that have @('XID_Continue').
     So the letter a followed by one of them is not an identifier,
     and its forms in NFKD and in NFKC are identifiers.
     For example, the form of the letter a followed by
     U+2122 TRADE MARK SIGN is @('aTM').
     An identifier is an @('XID') identifier
     (see @(tsee xid-identifier-p)).")
   (xdoc::p
    "This is checked on every code point of the table, for each version."))

  (local
   (define reverse-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (not (code-point-in-ranges-p cp (reverse-closure-example-ranges)))
         (b* ((cps (list #x0061 (code-point-fix cp))))
           (and (not (xid-continue-p cp ver))
                (xid-continue-listp (nfkd (list cp) ver) ver)
                (xid-continue-listp (nfkc (list cp) ver) ver)
                (xid-identifier-p (nfkd cps ver) ver)
                (xid-identifier-p (nfkc cps ver) ver))))
     :hooks nil))

  (local
   (std::deflist reverse-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (reverse-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel reverse-ok-listp-of-all-code-points
    (reverse-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points)
             (:e reverse-closure-example-ranges))
    :disable reverse-ok-listp-of-cons)

  (defrulel reverse-ok-holds
    (implies (code-point-p cp)
             (reverse-ok cp ver))
    :rule-classes nil
    :use (:instance reverse-ok-when-member-equal-of-reverse-ok-listp
                    (acl2::a cp)
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable reverse-ok)

  (defrulel reverse-closure-example-when-code-point-p
    (implies (and (code-point-p cp)
                  (code-point-in-ranges-p cp
                                          (reverse-closure-example-ranges)))
             (b* ((cps (list #x0061 cp)))
               (and (not (xid-continue-p cp ver))
                    (xid-continue-listp (nfkd (list cp) ver) ver)
                    (xid-continue-listp (nfkc (list cp) ver) ver)
                    (xid-identifier-p (nfkd cps ver) ver)
                    (xid-identifier-p (nfkc cps ver) ver))))
    :rule-classes nil
    :enable reverse-ok
    :use reverse-ok-holds)

  (defrule not-xid-continue-p-when-reverse-closure-example
    (implies (code-point-in-ranges-p cp (reverse-closure-example-ranges))
             (not (xid-continue-p cp ver)))
    :use (:instance reverse-closure-example-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrule xid-continue-listp-of-compatibility-forms-of-reverse-closure-example
    (implies (code-point-in-ranges-p cp (reverse-closure-example-ranges))
             (and (xid-continue-listp (nfkd (list cp) ver) ver)
                  (xid-continue-listp (nfkc (list cp) ver) ver)))
    :use (:instance reverse-closure-example-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrule reverse-closure-fails-for-compatibility-forms
    (implies (code-point-in-ranges-p cp (reverse-closure-example-ranges))
             (b* ((cps (list #x0061 cp)))
               (and (not (xid-identifier-p cps ver))
                    (xid-identifier-p (nfkd cps ver) ver)
                    (xid-identifier-p (nfkc cps ver) ver))))
    :enable xid-identifier-p
    :use (:instance reverse-closure-example-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrulel reverse-closure-of-trade-mark-sign-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (not (xid-identifier-p '(#x0061 #x2122) ver))
           (equal (nfkd '(#x0061 #x2122) ver) '(#x0061 #x0054 #x004D))
           (equal (nfkc '(#x0061 #x2122) ver) '(#x0061 #x0054 #x004D))
           (equal (nfd '(#x0061 #x2122) ver) '(#x0061 #x2122))
           (equal (nfc '(#x0061 #x2122) ver) '(#x0061 #x2122))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule reverse-closure-of-trade-mark-sign-example
    (and (not (xid-identifier-p '(#x0061 #x2122) ver))
         (equal (nfkd '(#x0061 #x2122) ver) '(#x0061 #x0054 #x004D))
         (equal (nfkc '(#x0061 #x2122) ver) '(#x0061 #x0054 #x004D))
         (equal (nfd '(#x0061 #x2122) ver) '(#x0061 #x2122))
         (equal (nfc '(#x0061 #x2122) ver) '(#x0061 #x2122)))
    :rule-classes nil
    :use reverse-closure-of-trade-mark-sign-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-closure-with-optional-start
  :short "The normalization forms leave alone
          a dollar sign or an underscore at the start of a list,
          and normalize what follows it as if it were not there."
  :long
  (xdoc::topstring
   (xdoc::p
    "The dollar sign and the underscore are
     the two optional characters for the start of an identifier
     of [UAX #31, Section 2.4, Table 3]
     (see @(tsee optional-start-p)).
     In every supported version of Unicode,
     each of the four normalization forms
     (see @(see normalization))
     maps a list of code points that starts with one of the two
     to that code point followed by that form of the rest of the list.
     So such a list is in one of the four forms
     exactly when the rest of the list is.")
   (xdoc::p
    "This extends the closure of identifiers under normalization
     to the languages whose identifiers
     can also start with one of these two code points,
     which do not have the @('XID_Start') property
     (see @(see xid) for the name).
     In such a language, what follows the first code point of an identifier
     is a list of code points that all have @('XID_Continue')
     (see @(tsee xid-continue-listp)).
     These theorems say that the normalized identifier
     starts with the same code point,
     followed by the normalized form of that list;
     and the theorems of @(see identifier-closure-under-decomposition)
     and @(see identifier-closure-under-composition)
     say that this is again a list of code points
     that all have @('XID_Continue').")
   (xdoc::p
    "The theorems follow from three facts about the tables,
     which are proved by evaluation for each version:
     neither of the two code points has a decomposition mapping;
     both are starters;
     and neither composes with any code point after it.
     So the code points after the first one are
     decomposed, reordered and composed among themselves.
     (The non-starters right after it stay where they are,
     as they do at the start of a list.)"))

  (defrulel canonical-compose-from-starter-when-optional-start-p
    (implies (optional-start-p starter)
             (equal (canonical-compose-from-starter starter
                                                    pending
                                                    last-ccc
                                                    cps
                                                    ver)
                    (cons starter
                          (append (rev (code-point-list-fix pending))
                                  (canonical-compose cps ver)))))
    :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
    :enable (optional-start-p
             canonical-compose-from-starter
             canonical-compose
             composition-of-dollar-sign
             composition-of-underscore))

  (defrule nfd-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfd (cons cp cps) ver)
                    (cons cp (nfd cps ver))))
    :enable (optional-start-p
             nfd
             decompose
             decomposition-when-below-a0
             canonical-order
             canonical-combining-class-when-below-300))

  (defrule nfc-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfc (cons cp cps) ver)
                    (cons cp (nfc cps ver))))
    :enable (optional-start-p
             nfc
             canonical-compose
             canonical-combining-class-when-below-300))

  (defrule nfkd-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfkd (cons cp cps) ver)
                    (cons cp (nfkd cps ver))))
    :enable (optional-start-p
             nfkd
             decompose
             decomposition-when-below-a0
             canonical-order
             canonical-combining-class-when-below-300))

  (defrule nfkc-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfkc (cons cp cps) ver)
                    (cons cp (nfkc cps ver))))
    :enable (optional-start-p
             nfkc
             canonical-compose
             canonical-combining-class-when-below-300))

  (defrule nfd-memberp-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfd-memberp (cons cp cps) ver)
                    (nfd-memberp cps ver)))
    :enable (optional-start-p
             nfd-memberp))

  (defrule nfc-memberp-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfc-memberp (cons cp cps) ver)
                    (nfc-memberp cps ver)))
    :enable (optional-start-p
             nfc-memberp))

  (defrule nfkd-memberp-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfkd-memberp (cons cp cps) ver)
                    (nfkd-memberp cps ver)))
    :enable (optional-start-p
             nfkd-memberp))

  (defrule nfkc-memberp-of-cons-when-optional-start-p
    (implies (optional-start-p cp)
             (equal (nfkc-memberp (cons cp cps) ver)
                    (nfkc-memberp cps ver)))
    :enable (optional-start-p
             nfkc-memberp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection xid-derivation
  :short "@('XID_Start') and @('XID_Continue') are
          @('ID_Start') and @('ID_Continue')
          less the code points whose NFKC form
          is not made of code points that have those."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 5.1.3] says that
     @('XID_Start') and @('XID_Continue') are derived
     from @('ID_Start') and @('ID_Continue')
     so that identifiers are closed under Normalization Form KC (NFKC),
     and lists the code points that the derivation takes out;
     that list is in @(see id-and-xid).
     The file @('DerivedCoreProperties.txt') says no more:
     the two properties are @('ID_Start') and @('ID_Continue')
     `modified for closure under NFKx'.")
   (xdoc::p
    "Here we prove a formula for the derivation, for each version.
     A code point has @('XID_Continue') exactly when
     it has @('ID_Continue') and
     every code point of its NFKC form has @('ID_Continue').
     A code point has @('XID_Start') exactly when
     it has @('ID_Start'),
     the first code point of its NFKC form has @('ID_Start'),
     and the other code points of that form have @('ID_Continue').
     So the two properties are what is left of
     @('ID_Start') and @('ID_Continue')
     when the code points are taken out
     whose NFKC form, taken alone, is not an identifier
     or a part of one in the sense of those two properties.")
   (xdoc::p
    "Both are checked on every code point, for each version."))

  (local
   (define xid-derivation-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((form (nfkc (list cp) ver)))
       (and (equal (xid-continue-p cp ver)
                   (and (id-continue-p cp ver)
                        (id-continue-listp form ver)))
            (equal (xid-start-p cp ver)
                   (and (id-start-p cp ver)
                        (consp form)
                        (id-start-p (car form) ver)
                        (id-continue-listp (cdr form) ver)))))
     :hooks (:fix)))

  (local
   (std::deflist xid-derivation-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (xid-derivation-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel xid-derivation-ok-listp-of-all-code-points
    (xid-derivation-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable xid-derivation-ok-listp-of-cons)

  (defrulel xid-derivation-ok-holds
    (xid-derivation-ok cp ver)
    :use (:instance
          xid-derivation-ok-when-member-equal-of-xid-derivation-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver))))

  (defruled xid-continue-p-in-terms-of-id-continue-p-and-nfkc
    (equal (xid-continue-p cp ver)
           (and (id-continue-p cp ver)
                (id-continue-listp (nfkc (list cp) ver) ver)))
    :enable xid-derivation-ok
    :disable xid-derivation-ok-holds
    :use xid-derivation-ok-holds)

  (defruled xid-start-p-in-terms-of-id-start-p-and-nfkc
    (equal (xid-start-p cp ver)
           (b* ((form (nfkc (list cp) ver)))
             (and (id-start-p cp ver)
                  (consp form)
                  (id-start-p (car form) ver)
                  (id-continue-listp (cdr form) ver))))
    :enable xid-derivation-ok
    :disable xid-derivation-ok-holds
    :use xid-derivation-ok-holds))
