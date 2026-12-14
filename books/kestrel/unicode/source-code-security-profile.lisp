; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "visibly-mixed-script-chunks")
(include-book "joining-control-contexts")
(include-book "join-controls")

(include-book "std/util/define-sk" :dir :system)
(include-book "kestrel/fty/deffixequiv-sk" :dir :system)

(local (include-book "normalization-members"))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ source-code-security-profile
  :parents (unicode)
  :short "The General Security Profile for the identifiers of source code
          [UTS #55, Section 5.1.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 5.1.3] asks that a tool be able to warn
     about the identifiers that are not in
     the General Security Profile for Identifiers [UTS #39, Section 3.1]
     (see @(tsee general-security-profile-p)),
     with two changes.
     The profile is to allow
     U+200C ZERO WIDTH NON-JOINER (ZWNJ) and U+200D ZERO WIDTH JOINER (ZWJ),
     which the spelling of words of some languages needs
     and which are not allowed in the General Security Profile
     (see @(see join-controls));
     and it is to apply the conditions on where they may be
     [UTS #39, Section 3.1.1]
     (see @(tsee joining-controls-allowed-p)),
     which test the identifier in Normalization Form C (NFC).
     @(tsee source-code-security-profile-p) is that profile.")
   (xdoc::p
    "The profile with the two code points allowed has a quantifier,
     as the General Security Profile has:
     see @(tsee security-profile-with-join-controls-p).
     @(see source-code-security-profile-theorems) gives
     conditions that are enough for a list to be in the profile,
     and relates the profile to the General Security Profile.
     @(see source-code-security-profile-examples) has
     the examples of the specification."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define source-code-allowed-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is allowed in the identifiers of source code,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that the profile of
     [UTS #55, Section 5.1.3] allows:
     those whose @('Identifier_Status') is @('Allowed')
     (see @(tsee identifier-allowed-p)),
     and the two join controls,
     U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER
     (see @(tsee join-control-p)).
     The profile allows the join controls only where
     they satisfy conditions on their contexts:
     see @(tsee source-code-security-profile-p)."))
  (or (identifier-allowed-p cp ver)
      (join-control-p cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist source-code-allowed-listp (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if every code point of a list
          satisfies @(tsee source-code-allowed-p),
          in a version of Unicode."
  (source-code-allowed-p x ver)

  ///

  (fty::deffixequiv source-code-allowed-listp
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (source-code-allowed-listp x ver)
             :in-theory (enable source-code-allowed-listp)))))

;;;;;;;;;;;;;;;;;;;;

(std::define-sk security-profile-with-join-controls-p ((cps code-point-listp)
                                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points
          is in the General Security Profile for Identifiers
          modified to allow the join controls,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee general-security-profile-p)
     with the join controls allowed too
     (see @(tsee source-code-allowed-p)) [UTS #55, Section 5.1.3]:
     a list is in this profile
     when some canonically equivalent list
     has only such code points.
     It does not have the conditions on the contexts
     of the join controls:
     @(tsee source-code-security-profile-p) adds them.")
   (xdoc::p
    "This predicate is not executable, because of the quantifier."))
  (exists (allowed)
          (and (code-point-listp allowed)
               (source-code-allowed-listp allowed ver)
               (canonical-equivalent-p allowed cps ver)))

  ///

  (fty::deffixequiv-sk security-profile-with-join-controls-p
    :args ((cps code-point-listp) (ver versionp))))

;;;;;;;;;;;;;;;;;;;;

(define source-code-security-profile-p ((cps code-point-listp)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points
          is in the General Security Profile for the identifiers
          of source code, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the profile of [UTS #55, Section 5.1.3]:
     the list is in the General Security Profile
     modified to allow the join controls
     (see @(tsee security-profile-with-join-controls-p)),
     and the join controls of its form in Normalization Form C (NFC)
     satisfy the conditions of [UTS #39, Section 3.1.1]
     (see @(tsee joining-controls-allowed-p)).
     This predicate is not executable, because of the first conjunct:
     see @(see source-code-security-profile-theorems)."))
  (and (security-profile-with-join-controls-p cps ver)
       (joining-controls-allowed-p (nfc cps ver) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection source-code-security-profile-theorems
  :short "Conditions that are enough for a list of code points
          to be in the General Security Profile for source code,
          and how that profile relates to the General Security Profile."
  :long
  (xdoc::topstring
   (xdoc::p
    "A list is in the profile for source code
     (see @(tsee source-code-security-profile-p))
     if its join controls, in its form in Normalization Form C (NFC),
     satisfy the conditions on their contexts,
     and its code points, or those of its NFC form,
     are allowed or are join controls.
     Those two conditions can be evaluated.
     Two canonically equivalent lists
     are both in the profile or both out of it.")
   (xdoc::p
    "Every list in the General Security Profile
     (see @(tsee general-security-profile-p))
     is in the profile for source code:
     the code points of its form in Normalization Form D (NFD)
     satisfy @(tsee allowed-decomposition-p)
     (see @(see general-security-profile-necessary-condition)),
     which the join controls do not,
     so its NFC form has no join control.
     A list whose NFD form has no join control
     is in the General Security Profile
     exactly when it is in that profile modified to allow the join controls
     (see @(tsee security-profile-with-join-controls-p)):
     a canonically equivalent list has the same NFD form,
     so it has no join control either.
     This is how a list is shown not to be in the profile for source code
     when its join controls are not what keeps it out:
     see @(see source-code-security-profile-examples)."))

  (defrule source-code-allowed-listp-when-identifier-allowed-listp
    (implies (identifier-allowed-listp cps ver)
             (source-code-allowed-listp cps ver))
    :induct (identifier-allowed-listp cps ver)
    :enable (identifier-allowed-listp
             source-code-allowed-listp
             source-code-allowed-p))

  (defrule security-profile-with-join-controls-p-when-general-security-profile-p
    (implies (general-security-profile-p cps ver)
             (security-profile-with-join-controls-p cps ver))
    :enable general-security-profile-p
    :use (:instance security-profile-with-join-controls-p-suff
                    (allowed (general-security-profile-p-witness cps ver))))

  (defrule source-code-security-profile-p-when-allowed
    (implies (and (source-code-allowed-listp cps ver)
                  (joining-controls-allowed-p (nfc cps ver) ver))
             (source-code-security-profile-p cps ver))
    :enable source-code-security-profile-p
    :use (:instance security-profile-with-join-controls-p-suff
                    (allowed (code-point-list-fix cps))))

  (defruled source-code-security-profile-p-when-nfc-is-allowed
    (implies (and (source-code-allowed-listp (nfc cps ver) ver)
                  (joining-controls-allowed-p (nfc cps ver) ver))
             (source-code-security-profile-p cps ver))
    :enable source-code-security-profile-p
    :use (:instance security-profile-with-join-controls-p-suff
                    (allowed (nfc cps ver))))

  ;; Canonically equivalent lists.

  (defrulel security-profile-with-join-controls-p-when-equivalent-lemma
    (implies (and (canonical-equivalent-p cps1 cps2 ver)
                  (security-profile-with-join-controls-p cps1 ver))
             (security-profile-with-join-controls-p cps2 ver))
    :rule-classes nil
    :enable security-profile-with-join-controls-p
    :use ((:instance security-profile-with-join-controls-p-suff
                     (allowed (security-profile-with-join-controls-p-witness
                               cps1 ver))
                     (cps cps2))
          (:instance canonical-equivalent-p-transitive
                     (cps1 (security-profile-with-join-controls-p-witness
                            cps1 ver))
                     (cps2 cps1)
                     (cps3 cps2))))

  (defruled source-code-security-profile-p-when-canonical-equivalent-p
    (implies (canonical-equivalent-p cps1 cps2 ver)
             (equal (source-code-security-profile-p cps1 ver)
                    (source-code-security-profile-p cps2 ver)))
    :enable (source-code-security-profile-p
             canonical-equivalent-p-in-terms-of-nfc)
    :use (security-profile-with-join-controls-p-when-equivalent-lemma
          (:instance
           security-profile-with-join-controls-p-when-equivalent-lemma
           (cps1 cps2)
           (cps2 cps1))))

  ;; The join controls.

  (defrulel join-control-facts-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (undecomposable-p #x200C nil ver)
           (undecomposable-p #x200D nil ver)
           (not (allowed-decomposition-p #x200C ver))
           (not (allowed-decomposition-p #x200D ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel join-control-facts
    (and (undecomposable-p #x200C nil ver)
         (undecomposable-p #x200D nil ver)
         (not (allowed-decomposition-p #x200C ver))
         (not (allowed-decomposition-p #x200D ver)))
    :use join-control-facts-at-version-fix)

  (defrulel not-member-equal-of-join-controls-when-allowed-decomposition-listp
    (implies (allowed-decomposition-listp x ver)
             (and (not (member-equal #x200C x))
                  (not (member-equal #x200D x))))
    :induct (allowed-decomposition-listp x ver)
    :enable allowed-decomposition-listp)

  (defrulel joining-controls-allowed-from-p-when-no-join-controls
    (implies (and (not (member-equal #x200C (code-point-list-fix after)))
                  (not (member-equal #x200D (code-point-list-fix after))))
             (joining-controls-allowed-from-p before after ver))
    :induct (joining-controls-allowed-from-p before after ver)
    :enable (joining-controls-allowed-from-p
             code-point-list-fix))

  (defrule source-code-security-profile-p-when-general-security-profile-p
    (implies (general-security-profile-p cps ver)
             (source-code-security-profile-p cps ver))
    :enable (source-code-security-profile-p
             joining-controls-allowed-p
             member-equal-of-nfd-when-member-equal-of-nfc)
    :use allowed-decomposition-listp-of-nfd-when-general-security-profile-p)

  (defrulel member-equal-of-decompose-when-undecomposable-p
    (implies (and (undecomposable-p a nil ver)
                  (member-equal a (code-point-list-fix cps)))
             (member-equal a (decompose cps nil ver)))
    :induct (decompose cps nil ver)
    :enable (decompose
             code-point-list-fix
             decomposition-when-undecomposable-p))

  (defrulel member-equal-of-nfd-when-undecomposable-p
    (implies (and (undecomposable-p a nil ver)
                  (member-equal a (code-point-list-fix cps)))
             (member-equal a (nfd cps ver)))
    :enable nfd)

  (defrulel identifier-allowed-listp-when-no-join-controls
    (implies (and (source-code-allowed-listp cps ver)
                  (not (member-equal #x200C (code-point-list-fix cps)))
                  (not (member-equal #x200D (code-point-list-fix cps))))
             (identifier-allowed-listp cps ver))
    :induct (identifier-allowed-listp cps ver)
    :enable (identifier-allowed-listp
             source-code-allowed-listp
             source-code-allowed-p
             join-control-p-alt-def
             code-point-list-fix))

  (defrulel general-security-profile-p-when-no-join-controls
    (implies (and (security-profile-with-join-controls-p cps ver)
                  (not (member-equal #x200C (nfd cps ver)))
                  (not (member-equal #x200D (nfd cps ver))))
             (general-security-profile-p cps ver))
    :enable (security-profile-with-join-controls-p
             canonical-equivalent-p)
    :use ((:instance general-security-profile-p-suff
                     (allowed (security-profile-with-join-controls-p-witness
                               cps ver)))
          (:instance member-equal-of-nfd-when-undecomposable-p
                     (a #x200C)
                     (cps (security-profile-with-join-controls-p-witness
                           cps ver)))
          (:instance member-equal-of-nfd-when-undecomposable-p
                     (a #x200D)
                     (cps (security-profile-with-join-controls-p-witness
                           cps ver)))))

  (defruled security-profile-with-join-controls-p-when-no-join-controls
    (implies (and (not (member-equal #x200C (nfd cps ver)))
                  (not (member-equal #x200D (nfd cps ver))))
             (equal (security-profile-with-join-controls-p cps ver)
                    (general-security-profile-p cps ver)))
    :cases ((general-security-profile-p cps ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection source-code-security-profile-examples
  :short "The examples of [UTS #55, Section 5.1.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "The Persian word for update,
      U+0628 U+0647 U+200C U+0631 U+0648 U+0632
      (BEH, HEH, ZWNJ, REH, WAW, ZAIN),
      is in the profile for source code,
      and not in the General Security Profile, because of its ZWNJ.
      Without the ZWNJ, it is a different word, a name.")
    (xdoc::li
     "The word @('Version') with a ZWNJ after its first letter,
      as a programmer who has a key for that character may type it,
      is not in the profile for source code:
      the ZWNJ does not satisfy the conditions on its context,
      because the letter V does not join.")
    (xdoc::li
     "The Persian word with one more ZWNJ,
      between U+0648 WAW and U+0632 ZAIN,
      is not in the profile for source code:
      WAW does not join to the letter after it.")
    (xdoc::li
     "U+01C3 LATIN LETTER RETROFLEX CLICK,
      which looks like an exclamation mark,
      is not in the profile for source code,
      nor in the General Security Profile.")))

  (defconst *source-code-profile-example-persian*
    '(#x0628 #x0647 #x200C #x0631 #x0648 #x0632))

  (defconst *source-code-profile-example-version*
    '(#x0056 #x200C #x0065 #x0072 #x0073 #x0069 #x006F #x006E))

  (defconst *source-code-profile-example-persian-two-zwnj*
    '(#x0628 #x0647 #x200C #x0631 #x0648 #x200C #x0632))

  (defrulel source-code-security-profile-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (source-code-security-profile-p
            *source-code-profile-example-persian* ver)
           (not (general-security-profile-p
                 *source-code-profile-example-persian* ver))
           (not (source-code-security-profile-p
                 *source-code-profile-example-version* ver))
           (not (source-code-security-profile-p
                 *source-code-profile-example-persian-two-zwnj* ver))
           (not (source-code-security-profile-p '(#x01C3) ver))
           (not (general-security-profile-p '(#x01C3) ver))))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             source-code-security-profile-p
             security-profile-with-join-controls-p-when-no-join-controls)
    :use ((:instance source-code-security-profile-p-when-allowed
                     (cps *source-code-profile-example-persian*)
                     (ver (version-fix ver)))
          (:instance
           allowed-decomposition-listp-of-nfd-when-general-security-profile-p
           (cps *source-code-profile-example-persian*)
           (ver (version-fix ver)))
          (:instance
           allowed-decomposition-listp-of-nfd-when-general-security-profile-p
           (cps '(#x01C3))
           (ver (version-fix ver)))))

  (defrule source-code-security-profile-examples
    (and (source-code-security-profile-p
          *source-code-profile-example-persian* ver)
         (not (general-security-profile-p
               *source-code-profile-example-persian* ver))
         (not (source-code-security-profile-p
               *source-code-profile-example-version* ver))
         (not (source-code-security-profile-p
               *source-code-profile-example-persian-two-zwnj* ver))
         (not (source-code-security-profile-p '(#x01C3) ver))
         (not (general-security-profile-p '(#x01C3) ver)))
    :rule-classes nil
    :use source-code-security-profile-examples-at-version-fix))
