; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "identifier-profiles")
(include-book "identifier-closure")
(include-book "normalization")
(include-book "case-folding")
(include-book "case-detection")
(include-book "string-case-detection")
(include-book "caseless-matching")
(include-book "quick-check")
(include-book "quick-check-theorems")
(include-book "quick-check-algorithm-theorems")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ identifier-comparison
  :parents (unicode)
  :short "The comparison of identifiers under normalization and case
          [UAX #31, Section 5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two identifiers can look the same and be different lists of code points:
     a letter with an accent can be one code point or two,
     and a language whose identifiers are not sensitive to case
     takes @('A') and @('a') as the same.
     [UAX #31, Section 5] says that a language
     that takes normalization and case into account has two choices,
     to treat the variants as equivalent or to disallow them,
     and it has two requirements for each choice:")
   (xdoc::ul
    (xdoc::li
     "UAX31-R4, Equivalent Normalized Identifiers:
      the language names a Normalization Form,
      and two identifiers with the same form in it are equivalent.
      See @(tsee equivalent-normalized-identifiers-p).")
    (xdoc::li
     "UAX31-R5, Equivalent Case-Insensitive Identifiers:
      the language names simple or full case folding,
      and two identifiers with the same folding are equivalent.
      See @(tsee equivalent-case-insensitive-identifiers-p).")
    (xdoc::li
     "UAX31-R6, Filtered Normalized Identifiers:
      the allowed identifiers are those that are in the Normalization Form.
      See @(tsee filtered-normalized-identifier-p).")
    (xdoc::li
     "UAX31-R7, Filtered Case-Insensitive Identifiers:
      the allowed identifiers are those that are in the case folded form.
      See @(tsee filtered-case-insensitive-identifier-p)."))
   (xdoc::p
    "UAX31-R4 and UAX31-R6 let the language
     exclude some characters from normalization,
     and the requirements then do not apply
     to the identifiers that have those characters.
     The functions here have no such exclusions.")
   (xdoc::p
    "The four functions are short:
     the normalization forms and the case foldings
     are defined elsewhere in this library
     (see @(see normalization) and @(see case-folding)).
     The theorems here are about what [UAX #31] says of them.
     With Normalization Form C or D,
     the identifiers that UAX31-R4 makes equivalent
     are the canonical equivalents;
     with KC or KD, they are the compatibility equivalents.
     The normalization of a default identifier
     is an identifier that UAX31-R6 allows.
     The notes of UAX31-R6 and UAX31-R7
     describe the two filters with a property of code points;
     for each we prove what the property gives and what it does not:
     see @(see filtered-normalized-identifier-theorems)
     and @(see filtered-case-insensitive-identifier-theorems).")
   (xdoc::p
    "[UAX #31, Section 5] also describes the comparison
     that folds case and compatibility at once,
     with the operation toNFKC_Casefold after a canonical decomposition.
     That relation is the identifier caseless match of [Unicode, D147]:
     see @(tsee identifier-caseless-match-p)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum normalization-form
  :short "Fixtype of the four Normalization Forms [UAX #15]."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are Normalization Form C (NFC), D (NFD), KC (NFKC) and KD (NFKD):
     see @(see normalization).
     A language that meets requirement UAX31-R4 or UAX31-R6
     of [UAX #31] names one of them.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     such as @('(normalization-form-nfc)').
     The recognizer of the type is @('normalization-form-p'),
     its fixer is @('normalization-form-fix'),
     and its equivalence is @('normalization-form-equiv').
     The function @('normalization-form-kind')
     returns the keyword of a value, such as @(':nfc'),
     and the macro @('normalization-form-case')
     distinguishes the values by their keywords."))
  (:nfc ())
  (:nfd ())
  (:nfkc ())
  (:nfkd ())
  :pred normalization-form-p)

;;;;;;;;;;;;;;;;;;;;

(define to-normalization-form ((cps code-point-listp)
                               (form normalization-form-p)
                               (ver versionp))
  :returns (new-cps code-point-listp)
  :short "Put a list of code points in a Normalization Form,
          in a version of Unicode."
  (normalization-form-case form
                           :nfc (nfc cps ver)
                           :nfd (nfd cps ver)
                           :nfkc (nfkc cps ver)
                           :nfkd (nfkd cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define in-normalization-form-p ((cps code-point-listp)
                                 (form normalization-form-p)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is in a Normalization Form,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if putting it in the form leaves it unchanged:
     see the theorem @('in-normalization-form-p-alt-def')."))
  (normalization-form-case form
                           :nfc (nfc-memberp cps ver)
                           :nfd (nfd-memberp cps ver)
                           :nfkc (nfkc-memberp cps ver)
                           :nfkd (nfkd-memberp cps ver))
  :hooks (:fix)

  ///

  (defruled in-normalization-form-p-alt-def
    (equal (in-normalization-form-p cps form ver)
           (equal (to-normalization-form cps form ver)
                  (code-point-list-fix cps)))
    :enable (to-normalization-form
             nfc-memberp
             nfd-memberp
             nfkc-memberp
             nfkd-memberp))

  (defrule in-normalization-form-p-of-to-normalization-form
    (in-normalization-form-p (to-normalization-form cps form ver) form ver)
    :enable to-normalization-form))

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum case-folding-kind
  :short "Fixtype of the two kinds of case folding
          [Unicode, Section 3.13.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Simple case folding maps each character to one character
     (see @(tsee to-simple-casefold));
     full case folding can map a character to several
     (see @(tsee to-casefold)).
     A language that meets requirement UAX31-R5 or UAX31-R7
     of [UAX #31] names one of the two.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Its two values have the constructors
     @('(case-folding-kind-simple)') and @('(case-folding-kind-full)').
     The recognizer of the type is @('case-folding-kind-p'),
     its fixer is @('case-folding-kind-fix'),
     and its equivalence is @('case-folding-kind-equiv').
     The function @('case-folding-kind-kind')
     returns the keyword of a value, @(':simple') or @(':full'),
     and the macro @('case-folding-kind-case')
     distinguishes the values by their keywords."))
  (:simple ())
  (:full ())
  :pred case-folding-kind-p)

;;;;;;;;;;;;;;;;;;;;

(define to-case-folded-form ((cps code-point-listp)
                             (kind case-folding-kind-p)
                             (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The case folding of a list of code points, simple or full,
          in a version of Unicode."
  (case-folding-kind-case kind
                          :simple (to-simple-casefold cps ver)
                          :full (to-casefold cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define in-case-folded-form-p ((cps code-point-listp)
                               (kind case-folding-kind-p)
                               (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is in case folded form,
          for simple or full case folding, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if the case folding leaves it unchanged.
     This is not the predicate isCasefolded
     of [Unicode, Section 3.13.4, D142],
     which is about the canonical decomposition of the string
     (see @(tsee casefolded-string-p)):
     see @(see filtered-case-insensitive-identifier-theorems)
     for how the two differ."))
  (equal (to-case-folded-form cps kind ver)
         (code-point-list-fix cps))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define equivalent-normalized-identifiers-p ((x code-point-listp)
                                             (y code-point-listp)
                                             (form normalization-form-p)
                                             (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two identifiers are equivalent under a Normalization Form
          [UAX #31, UAX31-R4], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are if they have the same form in that Normalization Form.
     The function does not ask that its arguments be identifiers.
     [UAX #31, UAX31-R4] adds that with Normalization Form KC
     the identifiers are those of
     @('XID_Start') and @('XID_Continue'),
     which are the default
     (see @(tsee default-identifier-classes))."))
  (equal (to-normalization-form x form ver)
         (to-normalization-form y form ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define equivalent-case-insensitive-identifiers-p ((x code-point-listp)
                                                   (y code-point-listp)
                                                   (kind case-folding-kind-p)
                                                   (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two identifiers are equivalent under case folding
          [UAX #31, UAX31-R5], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are if they have the same case folding,
     simple or full as the language specifies.
     The function does not ask that its arguments be identifiers.
     With full case folding this is
     the caseless match of [Unicode, D144]
     (see @(tsee caseless-match-p))."))
  (equal (to-case-folded-form x kind ver)
         (to-case-folded-form y kind ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define filtered-normalized-identifier-p ((cps code-point-listp)
                                          (classes identifier-classes-p)
                                          (form normalization-form-p)
                                          (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an identifier
          that is allowed under a Normalization Form
          [UAX #31, UAX31-R6], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is an identifier for the lexical classes
     (see @(tsee identifier-syntax-p)),
     and it is in the Normalization Form.
     [UAX #31, UAX31-R6] adds that with Normalization Form KC
     the classes are those of @('XID_Start') and @('XID_Continue')."))
  (and (identifier-syntax-p cps classes)
       (in-normalization-form-p cps form ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define filtered-case-insensitive-identifier-p ((cps code-point-listp)
                                                (classes identifier-classes-p)
                                                (kind case-folding-kind-p)
                                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an identifier
          that is allowed under case folding
          [UAX #31, UAX31-R7], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is an identifier for the lexical classes
     (see @(tsee identifier-syntax-p)),
     and it is in case folded form,
     for simple or full case folding as the language specifies."))
  (and (identifier-syntax-p cps classes)
       (in-case-folded-form-p cps kind ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection equivalent-identifiers-theorems
  :short "Theorems about the identifiers that are equivalent
          under normalization or under case folding."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each of the two relations is an equivalence:
     it is reflexive, symmetric and transitive.
     The theorems of transitivity are disabled by default:
     they have a variable in their hypotheses
     that is not in their conclusions.")
   (xdoc::p
    "Under Normalization Form C and under Normalization Form D,
     the equivalent identifiers are the canonical equivalents
     (see @(tsee canonical-equivalent-p));
     under KC and under KD, they are the compatibility equivalents
     (see @(tsee compatibility-equivalent-p)).
     So a language can name either form of a pair
     and have the same equivalent identifiers.
     The forms differ in which identifiers UAX31-R6 allows.")
   (xdoc::p
    "An identifier is equivalent to its normalization.
     The normalization of a default identifier is a default identifier,
     in each of the four forms [UAX #31, Section 5.1.3]:
     that is proved in @(see identifier-closure).")
   (xdoc::p
    "Under full case folding the equivalent identifiers
     are those of the caseless match of [Unicode, D144]."))

  (defrule equivalent-normalized-identifiers-p-reflexive
    (equivalent-normalized-identifiers-p x x form ver)
    :enable equivalent-normalized-identifiers-p)

  (defrule equivalent-normalized-identifiers-p-symmetric
    (equal (equivalent-normalized-identifiers-p x y form ver)
           (equivalent-normalized-identifiers-p y x form ver))
    :enable equivalent-normalized-identifiers-p)

  (defruled equivalent-normalized-identifiers-p-transitive
    (implies (and (equivalent-normalized-identifiers-p x y form ver)
                  (equivalent-normalized-identifiers-p y z form ver))
             (equivalent-normalized-identifiers-p x z form ver))
    :enable equivalent-normalized-identifiers-p)

  (defrulel equal-of-nfc-and-nfc
    (equal (equal (nfc x ver) (nfc y ver))
           (canonical-equivalent-p x y ver))
    :enable canonical-equivalent-p-in-terms-of-nfc)

  (defrulel equal-of-nfd-and-nfd
    (equal (equal (nfd x ver) (nfd y ver))
           (canonical-equivalent-p x y ver))
    :enable canonical-equivalent-p)

  (defrulel equal-of-nfkc-and-nfkc
    (equal (equal (nfkc x ver) (nfkc y ver))
           (compatibility-equivalent-p x y ver))
    :enable compatibility-equivalent-p-in-terms-of-nfkc)

  (defrulel equal-of-nfkd-and-nfkd
    (equal (equal (nfkd x ver) (nfkd y ver))
           (compatibility-equivalent-p x y ver))
    :enable compatibility-equivalent-p)

  (defruled equivalent-normalized-identifiers-p-in-terms-of-equivalence
    (equal (equivalent-normalized-identifiers-p x y form ver)
           (normalization-form-case
            form
            :nfc (canonical-equivalent-p x y ver)
            :nfd (canonical-equivalent-p x y ver)
            :nfkc (compatibility-equivalent-p x y ver)
            :nfkd (compatibility-equivalent-p x y ver)))
    :enable (equivalent-normalized-identifiers-p
             to-normalization-form))

  (defrule equivalent-normalized-identifiers-p-of-to-normalization-form
    (equivalent-normalized-identifiers-p
     (to-normalization-form cps form ver) cps form ver)
    :enable (equivalent-normalized-identifiers-p
             to-normalization-form))

  (defrule xid-identifier-p-of-to-normalization-form
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (to-normalization-form cps form ver) ver))
    :enable to-normalization-form)

  (defrule equivalent-case-insensitive-identifiers-p-reflexive
    (equivalent-case-insensitive-identifiers-p x x kind ver)
    :enable equivalent-case-insensitive-identifiers-p)

  (defrule equivalent-case-insensitive-identifiers-p-symmetric
    (equal (equivalent-case-insensitive-identifiers-p x y kind ver)
           (equivalent-case-insensitive-identifiers-p y x kind ver))
    :enable equivalent-case-insensitive-identifiers-p)

  (defruled equivalent-case-insensitive-identifiers-p-transitive
    (implies (and (equivalent-case-insensitive-identifiers-p x y kind ver)
                  (equivalent-case-insensitive-identifiers-p y z kind ver))
             (equivalent-case-insensitive-identifiers-p x z kind ver))
    :enable equivalent-case-insensitive-identifiers-p)

  (defruled equivalent-case-insensitive-identifiers-p-when-full
    (implies (case-folding-kind-case kind :full)
             (equal (equivalent-case-insensitive-identifiers-p x y kind ver)
                    (caseless-match-p x y ver)))
    :enable (equivalent-case-insensitive-identifiers-p
             to-case-folded-form
             caseless-match-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection filtered-normalized-identifier-theorems
  :short "Theorems about the identifiers that are allowed
          under a Normalization Form."
  :long
  (xdoc::topstring
   (xdoc::p
    "The normalization of a default identifier
     is allowed under the Normalization Form:
     it is a default identifier, and it is in the form.
     So a language that meets UAX31-R6
     can accept an identifier by normalizing it.")
   (xdoc::p
    "A note of [UAX #31, UAX31-R6] says that the filtering
     involves disallowing the characters whose
     @('NFKC_Quick_Check') is @('No'),
     or equivalently those that Normalization Form KC changes.
     The two sets are indeed the same:
     see the theorem @('nfkc-changes-p-in-terms-of-quick-check').
     No identifier that is allowed has such a character:
     see the theorem
     @('nfkc-quick-check-is-not-no-when-in-normalization-form-p'),
     and the one for Normalization Form C.
     Disallowing those characters is not the whole filter.
     The letter a followed by U+0301 COMBINING ACUTE ACCENT
     is a default identifier,
     neither of its code points has the value @('No'),
     and it is not in Normalization Form KC, nor in C:
     the mark has the value @('Maybe'),
     and it composes with the letter.
     See the theorem @('filtered-normalized-identifier-p-examples').
     [UAX #15, Section 9] gives the check for a whole string,
     which is in @(see quick-check-algorithm)."))

  (defrule filtered-normalized-identifier-p-of-to-normalization-form
    (implies (xid-identifier-p cps ver)
             (filtered-normalized-identifier-p
              (to-normalization-form cps form ver)
              (default-identifier-classes ver)
              form
              ver))
    :enable filtered-normalized-identifier-p)

  (defruled nfc-quick-check-is-not-no-when-in-normalization-form-p
    (implies (and (in-normalization-form-p cps (normalization-form-nfc) ver)
                  (member-equal cp (code-point-list-fix cps)))
             (not (quick-check-value-case (nfc-quick-check cp ver) :no)))
    :enable (in-normalization-form-p
             nfc-memberp)
    :use nfc-quick-check-is-not-no-when-member-equal-of-nfc)

  (defruled nfkc-quick-check-is-not-no-when-in-normalization-form-p
    (implies (and (in-normalization-form-p cps (normalization-form-nfkc) ver)
                  (member-equal cp (code-point-list-fix cps)))
             (not (quick-check-value-case (nfkc-quick-check cp ver) :no)))
    :enable (in-normalization-form-p
             nfkc-memberp)
    :use nfkc-quick-check-is-not-no-when-member-equal-of-nfkc)

  (defrulel filtered-normalized-identifier-p-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (classes (default-identifier-classes ver))
         (nfc (normalization-form-nfc))
         (nfd (normalization-form-nfd))
         (nfkc (normalization-form-nfkc))
         (a-acute '(#x00E1))
         (a-and-acute '(#x0061 #x0301)))
      (and (filtered-normalized-identifier-p a-acute classes nfc ver)
           (filtered-normalized-identifier-p a-acute classes nfkc ver)
           (not (filtered-normalized-identifier-p a-acute classes nfd ver))
           (xid-identifier-p a-and-acute ver)
           (filtered-normalized-identifier-p a-and-acute classes nfd ver)
           (not (filtered-normalized-identifier-p a-and-acute classes nfc
                                                  ver))
           (not (filtered-normalized-identifier-p a-and-acute classes nfkc
                                                  ver))
           (equal (nfkc-quick-check #x0061 ver) (quick-check-value-yes))
           (equal (nfkc-quick-check #x0301 ver) (quick-check-value-maybe))
           (equal (nfc-quick-check #x0061 ver) (quick-check-value-yes))
           (equal (nfc-quick-check #x0301 ver) (quick-check-value-maybe))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule filtered-normalized-identifier-p-examples
    (b* ((classes (default-identifier-classes ver))
         (nfc (normalization-form-nfc))
         (nfd (normalization-form-nfd))
         (nfkc (normalization-form-nfkc))
         (a-acute '(#x00E1))
         (a-and-acute '(#x0061 #x0301)))
      (and (filtered-normalized-identifier-p a-acute classes nfc ver)
           (filtered-normalized-identifier-p a-acute classes nfkc ver)
           (not (filtered-normalized-identifier-p a-acute classes nfd ver))
           (xid-identifier-p a-and-acute ver)
           (filtered-normalized-identifier-p a-and-acute classes nfd ver)
           (not (filtered-normalized-identifier-p a-and-acute classes nfc
                                                  ver))
           (not (filtered-normalized-identifier-p a-and-acute classes nfkc
                                                  ver))
           (equal (nfkc-quick-check #x0061 ver) (quick-check-value-yes))
           (equal (nfkc-quick-check #x0301 ver) (quick-check-value-maybe))
           (equal (nfc-quick-check #x0061 ver) (quick-check-value-yes))
           (equal (nfc-quick-check #x0301 ver) (quick-check-value-maybe))))
    :rule-classes nil
    :disable identifier-syntax-p-of-default-identifier-classes
    :use filtered-normalized-identifier-p-examples-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define changes-when-casefolded-exceptions ()
  :returns (cps code-point-listp)
  :short "The code points that full case folding changes
          and that do not have the @('Changes_When_Casefolded') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This list is this library's own.
     It has 24 code points.
     The theorem
     @('full-case-folding-unchanged-in-terms-of-changes-when-casefolded')
     proves that, in every supported version,
     the code points that full case folding changes
     are those that have the property and these 24.
     The case folding of each is a canonical equivalent of it:
     see the theorem
     @('canonical-equivalent-p-of-full-case-folding-of-exception').
     A code point has the property
     when case folding changes its canonical decomposition,
     and not when it changes the code point as it stands
     (see @(see case-detection)).
     See @(see filtered-case-insensitive-identifier-theorems)."))
  '(#x01F0   ; LATIN SMALL LETTER J WITH CARON
    #x0390   ; GREEK SMALL LETTER IOTA WITH DIALYTIKA AND TONOS
    #x03B0   ; GREEK SMALL LETTER UPSILON WITH DIALYTIKA AND TONOS
    #x1E96   ; LATIN SMALL LETTER H WITH LINE BELOW
    #x1E97   ; LATIN SMALL LETTER T WITH DIAERESIS
    #x1E98   ; LATIN SMALL LETTER W WITH RING ABOVE
    #x1E99   ; LATIN SMALL LETTER Y WITH RING ABOVE
    #x1F50   ; GREEK SMALL LETTER UPSILON WITH PSILI
    #x1F52   ; GREEK SMALL LETTER UPSILON WITH PSILI AND VARIA
    #x1F54   ; GREEK SMALL LETTER UPSILON WITH PSILI AND OXIA
    #x1F56   ; GREEK SMALL LETTER UPSILON WITH PSILI AND PERISPOMENI
    #x1FB6   ; GREEK SMALL LETTER ALPHA WITH PERISPOMENI
    #x1FBE   ; GREEK PROSGEGRAMMENI
    #x1FC6   ; GREEK SMALL LETTER ETA WITH PERISPOMENI
    #x1FD2   ; GREEK SMALL LETTER IOTA WITH DIALYTIKA AND VARIA
    #x1FD3   ; GREEK SMALL LETTER IOTA WITH DIALYTIKA AND OXIA
    #x1FD6   ; GREEK SMALL LETTER IOTA WITH PERISPOMENI
    #x1FD7   ; GREEK SMALL LETTER IOTA WITH DIALYTIKA AND PERISPOMENI
    #x1FE2   ; GREEK SMALL LETTER UPSILON WITH DIALYTIKA AND VARIA
    #x1FE3   ; GREEK SMALL LETTER UPSILON WITH DIALYTIKA AND OXIA
    #x1FE4   ; GREEK SMALL LETTER RHO WITH PSILI
    #x1FE6   ; GREEK SMALL LETTER UPSILON WITH PERISPOMENI
    #x1FE7   ; GREEK SMALL LETTER UPSILON WITH DIALYTIKA AND PERISPOMENI
    #x1FF6)  ; GREEK SMALL LETTER OMEGA WITH PERISPOMENI

  ///

  (in-theory (disable (:e changes-when-casefolded-exceptions))))

;;;;;;;;;;;;;;;;;;;;

(defsection filtered-case-insensitive-identifier-theorems
  :short "Theorems about the identifiers that are allowed
          under case folding."
  :long
  (xdoc::topstring
   (xdoc::p
    "A note of [UAX #31, UAX31-R7] says that, with full case folding,
     the filtering involves disallowing the characters
     that have the @('Changes_When_Casefolded') property.
     A list that is in case folded form has no such character:
     see the theorem
     @('changes-when-casefolded-free-p-when-in-case-folded-form-p').
     Disallowing those characters is not the whole filter.
     Full case folding also changes 24 code points
     that do not have the property
     (see @(tsee changes-when-casefolded-exceptions)).
     For example, U+01F0 LATIN SMALL LETTER J WITH CARON
     folds to the letter j followed by U+030C COMBINING CARON,
     and it does not have the property,
     because its canonical decomposition is that same pair,
     which case folding leaves as it is.
     A list of code points is in case folded form
     exactly when it has no code point with the property
     and none of the 24:
     see the theorem
     @('in-case-folded-form-p-in-terms-of-changes-when-casefolded').")
   (xdoc::p
    "Each of the 24 is a canonical equivalent of its case folding.
     A list that is in Normalization Form D
     is in case folded form exactly when
     it has no code point with the property:
     see the theorem @('in-case-folded-form-p-when-nfd-memberp').
     For such a list, to be in case folded form
     is the predicate isCasefolded
     of [Unicode, Section 3.13.4, D142],
     which is defined with that Normalization Form
     (see @(tsee casefolded-string-p)).
     It is not so in Normalization Form C:
     U+01F0 is in that form.")
   (xdoc::p
    "The note is about full case folding.
     With simple case folding the property says less:
     U+00DF LATIN SMALL LETTER SHARP S has it
     and simple case folding leaves that letter unchanged.")
   (xdoc::p
    "The theorem about each code point
     is checked on every code point, for each version."))

  (local
   (define fold-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (equal (equal (full-case-folding cp ver)
                        (list (code-point-fix cp)))
                 (and (not (changes-when-casefolded-p cp ver))
                      (not (member (code-point-fix cp)
                                   (changes-when-casefolded-exceptions)))))
          (or (not (member (code-point-fix cp)
                           (changes-when-casefolded-exceptions)))
              (canonical-equivalent-p (list cp)
                                      (full-case-folding cp ver)
                                      ver)))
     :hooks nil))

  (local
   (std::deflist fold-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (fold-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel fold-ok-listp-of-all-code-points
    (fold-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points)
             (:e changes-when-casefolded-exceptions))
    :disable fold-ok-listp-of-cons)

  (defrulel fold-ok-holds
    (fold-ok cp ver)
    :rule-classes nil
    :use (:instance fold-ok-when-member-equal-of-fold-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable fold-ok)

  (defruled full-case-folding-unchanged-in-terms-of-changes-when-casefolded
    (equal (equal (full-case-folding cp ver)
                  (list (code-point-fix cp)))
           (and (not (changes-when-casefolded-p cp ver))
                (not (member (code-point-fix cp)
                             (changes-when-casefolded-exceptions)))))
    :enable fold-ok
    :use fold-ok-holds)

  (defrule canonical-equivalent-p-of-full-case-folding-of-exception
    (implies (member (code-point-fix cp)
                     (changes-when-casefolded-exceptions))
             (canonical-equivalent-p (list cp)
                                     (full-case-folding cp ver)
                                     ver))
    :enable fold-ok
    :use fold-ok-holds)

  ;; A concatenation that is one element longer is not the shorter list.

  (defrulel len-of-to-casefold-lower-bound
    (<= (len cps)
        (len (to-casefold cps ver)))
    :rule-classes :linear
    :induct (to-casefold cps ver)
    :enable (to-casefold len))

  (defrulel not-equal-of-append-when-len
    (implies (and (consp m)
                  (<= (len r) (len rr)))
             (not (equal (append m rr) r)))
    :rule-classes nil
    :cases ((equal (len (append m rr)) (len r)))
    :enable len)

  (defruledl equal-of-append-and-cons-when-len
    (implies (and (consp m)
                  (true-listp m)
                  (<= (len r) (len rr)))
             (equal (equal (append m rr) (cons c r))
                    (and (equal m (list c))
                         (equal rr r))))
    :cases ((consp (cdr m)))
    :enable append
    :use (:instance not-equal-of-append-when-len (m (cdr m))))

  (defrulel to-casefold-unchanged-in-terms-of-changes-when-casefolded
    (equal (equal (to-casefold cps ver)
                  (code-point-list-fix cps))
           (and (changes-when-casefolded-free-p cps ver)
                (not (intersectp-equal
                      (code-point-list-fix cps)
                      (changes-when-casefolded-exceptions)))))
    :induct (to-casefold cps ver)
    :enable (to-casefold
             code-point-list-fix
             changes-when-casefolded-free-p
             equal-of-append-and-cons-when-len
             full-case-folding-unchanged-in-terms-of-changes-when-casefolded))

  (defruled in-case-folded-form-p-in-terms-of-changes-when-casefolded
    (implies (case-folding-kind-case kind :full)
             (equal (in-case-folded-form-p cps kind ver)
                    (and (changes-when-casefolded-free-p cps ver)
                         (not (intersectp-equal
                               (code-point-list-fix cps)
                               (changes-when-casefolded-exceptions))))))
    :enable (in-case-folded-form-p
             to-case-folded-form))

  (defrule changes-when-casefolded-free-p-when-in-case-folded-form-p
    (implies (and (case-folding-kind-case kind :full)
                  (in-case-folded-form-p cps kind ver))
             (changes-when-casefolded-free-p cps ver))
    :enable in-case-folded-form-p-in-terms-of-changes-when-casefolded)

  (defruled in-case-folded-form-p-when-nfd-memberp
    (implies (and (case-folding-kind-case kind :full)
                  (nfd-memberp cps ver))
             (and (equal (in-case-folded-form-p cps kind ver)
                         (changes-when-casefolded-free-p cps ver))
                  (equal (in-case-folded-form-p cps kind ver)
                         (casefolded-string-p cps ver))))
    :enable (in-case-folded-form-p
             to-case-folded-form
             casefolded-string-p
             nfd-memberp)
    :disable to-casefold-unchanged-in-terms-of-changes-when-casefolded
    :use casefolded-string-p-in-terms-of-changes-when-casefolded)

  (defrulel filtered-case-insensitive-identifier-p-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (classes (default-identifier-classes ver))
         (simple (case-folding-kind-simple))
         (full (case-folding-kind-full)))
      (and (filtered-case-insensitive-identifier-p '(#x0061 #x0062)
                                                   classes full ver)
           (not (filtered-case-insensitive-identifier-p '(#x0041 #x0062)
                                                        classes full ver))
           (xid-identifier-p '(#x01F0) ver)
           (not (changes-when-casefolded-p #x01F0 ver))
           (equal (to-casefold '(#x01F0) ver) '(#x006A #x030C))
           (equal (nfd '(#x01F0) ver) '(#x006A #x030C))
           (nfc-memberp '(#x01F0) ver)
           (not (filtered-case-insensitive-identifier-p '(#x01F0)
                                                        classes full ver))
           (filtered-case-insensitive-identifier-p '(#x006A #x030C)
                                                   classes full ver)
           (changes-when-casefolded-p #x00DF ver)
           (filtered-case-insensitive-identifier-p '(#x00DF)
                                                   classes simple ver)
           (not (filtered-case-insensitive-identifier-p '(#x00DF)
                                                        classes full ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule filtered-case-insensitive-identifier-p-examples
    (b* ((classes (default-identifier-classes ver))
         (simple (case-folding-kind-simple))
         (full (case-folding-kind-full)))
      (and (filtered-case-insensitive-identifier-p '(#x0061 #x0062)
                                                   classes full ver)
           (not (filtered-case-insensitive-identifier-p '(#x0041 #x0062)
                                                        classes full ver))
           (xid-identifier-p '(#x01F0) ver)
           (not (changes-when-casefolded-p #x01F0 ver))
           (equal (to-casefold '(#x01F0) ver) '(#x006A #x030C))
           (equal (nfd '(#x01F0) ver) '(#x006A #x030C))
           (nfc-memberp '(#x01F0) ver)
           (not (filtered-case-insensitive-identifier-p '(#x01F0)
                                                        classes full ver))
           (filtered-case-insensitive-identifier-p '(#x006A #x030C)
                                                   classes full ver)
           (changes-when-casefolded-p #x00DF ver)
           (filtered-case-insensitive-identifier-p '(#x00DF)
                                                   classes simple ver)
           (not (filtered-case-insensitive-identifier-p '(#x00DF)
                                                        classes full ver))))
    :rule-classes nil
    :disable identifier-syntax-p-of-default-identifier-classes
    :use filtered-case-insensitive-identifier-p-examples-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection equivalent-identifiers-examples
  :short "Examples of identifiers that are equivalent
          under normalization or under case folding."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "U+00E1 LATIN SMALL LETTER A WITH ACUTE,
      and the letter a followed by U+0301 COMBINING ACUTE ACCENT,
      are equivalent under each of the four Normalization Forms.")
    (xdoc::li
     "U+FB01 LATIN SMALL LIGATURE FI and the letters @('fi')
      are equivalent under Normalization Forms KC and KD,
      and not under C or D.")
    (xdoc::li
     "@('Ab') and @('aB') are equivalent
      under simple and under full case folding.
      U+00DF LATIN SMALL LETTER SHARP S and @('ss')
      are equivalent under full case folding and not under simple.")))

  (defrulel equivalent-identifiers-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (nfc (normalization-form-nfc))
         (nfd (normalization-form-nfd))
         (nfkc (normalization-form-nfkc))
         (nfkd (normalization-form-nfkd))
         (simple (case-folding-kind-simple))
         (full (case-folding-kind-full))
         (a-acute '(#x00E1))
         (a-and-acute '(#x0061 #x0301))
         (fi-ligature '(#xFB01))
         (fi '(#x0066 #x0069)))
      (and (equivalent-normalized-identifiers-p a-acute a-and-acute nfc ver)
           (equivalent-normalized-identifiers-p a-acute a-and-acute nfd ver)
           (equivalent-normalized-identifiers-p a-acute a-and-acute nfkc ver)
           (equivalent-normalized-identifiers-p a-acute a-and-acute nfkd ver)
           (equivalent-normalized-identifiers-p fi-ligature fi nfkc ver)
           (equivalent-normalized-identifiers-p fi-ligature fi nfkd ver)
           (not (equivalent-normalized-identifiers-p fi-ligature fi nfc ver))
           (not (equivalent-normalized-identifiers-p fi-ligature fi nfd ver))
           (equivalent-case-insensitive-identifiers-p
            '(#x0041 #x0062) '(#x0061 #x0042) simple ver)
           (equivalent-case-insensitive-identifiers-p
            '(#x0041 #x0062) '(#x0061 #x0042) full ver)
           (equivalent-case-insensitive-identifiers-p
            '(#x00DF) '(#x0073 #x0073) full ver)
           (not (equivalent-case-insensitive-identifiers-p
                 '(#x00DF) '(#x0073 #x0073) simple ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule equivalent-identifiers-examples
    (b* ((nfc (normalization-form-nfc))
         (nfd (normalization-form-nfd))
         (nfkc (normalization-form-nfkc))
         (nfkd (normalization-form-nfkd))
         (simple (case-folding-kind-simple))
         (full (case-folding-kind-full))
         (a-acute '(#x00E1))
         (a-and-acute '(#x0061 #x0301))
         (fi-ligature '(#xFB01))
         (fi '(#x0066 #x0069)))
      (and (equivalent-normalized-identifiers-p a-acute a-and-acute nfc ver)
           (equivalent-normalized-identifiers-p a-acute a-and-acute nfd ver)
           (equivalent-normalized-identifiers-p a-acute a-and-acute nfkc ver)
           (equivalent-normalized-identifiers-p a-acute a-and-acute nfkd ver)
           (equivalent-normalized-identifiers-p fi-ligature fi nfkc ver)
           (equivalent-normalized-identifiers-p fi-ligature fi nfkd ver)
           (not (equivalent-normalized-identifiers-p fi-ligature fi nfc ver))
           (not (equivalent-normalized-identifiers-p fi-ligature fi nfd ver))
           (equivalent-case-insensitive-identifiers-p
            '(#x0041 #x0062) '(#x0061 #x0042) simple ver)
           (equivalent-case-insensitive-identifiers-p
            '(#x0041 #x0062) '(#x0061 #x0042) full ver)
           (equivalent-case-insensitive-identifiers-p
            '(#x00DF) '(#x0073 #x0073) full ver)
           (not (equivalent-case-insensitive-identifiers-p
                 '(#x00DF) '(#x0073 #x0073) simple ver))))
    :rule-classes nil
    :use equivalent-identifiers-examples-at-version-fix))
