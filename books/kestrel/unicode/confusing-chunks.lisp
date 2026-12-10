; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "identifier-chunks")
(include-book "restriction-levels")
(include-book "bidi-skeleton")
(include-book "potential-mixed-script-confusables")

(include-book "std/util/define-sk" :dir :system)
(include-book "kestrel/fty/deffixequiv-sk" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ confusing-identifier-chunks
  :parents (unicode)
  :short "Confusing identifier chunks,
          of Unicode Source Code Handling."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier of a program often mixes scripts on purpose:
     a technical term in Latin letters is followed by a word in Cyrillic.
     So [UTS #55, Section 5.1.2] does not ask
     whether a whole identifier mixes scripts.
     It cuts the identifier into chunks
     (see @(see identifier-word-boundaries)),
     and asks of each chunk whether it is confusing
     [UTS #55, Section 5.1.2.2].
     A chunk X is confusing if both of these hold:")
   (xdoc::ol
    (xdoc::li
     "The restriction level of X is greater than Highly Restrictive
      (see @(see restriction-level-detection)).")
    (xdoc::li
     "There is a string Y such that:
      (a) Y is confusable with X;
      (b) the resolved script set of Y is neither empty nor ALL;
      (c) the resolved script set of Y is a subset of the union
      of the @('Script_Extensions') of the characters of X;
      and (d) Y is in the General Security Profile for Identifiers."))
   (xdoc::p
    "A chunk for which the first holds and the second does not
     is called visibly mixed-script:
     a reader sees that it mixes scripts.
     For example, the chunk of the Cyrillic letters
     U+0421, U+0442, U+0440, U+043E and U+043A
     followed by U+0061 LATIN SMALL LETTER A
     is confusing:
     it is confusable with the Russian word
     that ends in U+0430 CYRILLIC SMALL LETTER A,
     which is all Cyrillic.")
   (xdoc::p
    "The definitions here follow the specification word for word:
     @(tsee confusing-chunk-p) and @(tsee visibly-mixed-script-chunk-p).
     The second condition is about every string Y,
     so these predicates are not executable.
     What is proved is in @(see confusing-chunk-theorems):
     a string Y that satisfies the four conditions
     shows that the second condition holds,
     and three of the four can be checked by evaluation,
     and so can a sufficient condition for the fourth,
     that the characters of Y are all allowed.
     With that, @(see confusing-chunk-examples) proves
     that the three chunks that the specification gives as confusing
     are confusing,
     the third in Unicode 16.0.0 and 17.0.0 only.")
   (xdoc::p
    "The library has no function that decides
     whether a chunk is confusing:
     that needs a search among all the strings
     that are confusable with the chunk,
     with a proof that the search misses none.
     It has a condition that can be evaluated
     and that is enough for a chunk to be visibly mixed-script:
     see @(see visibly-mixed-script-chunks).
     With it, the three chunks that the specification gives
     as visibly mixed-script are proved to be so.")
   (xdoc::p
    "Two things about the conditions as they are written.")
   (xdoc::ul
    (xdoc::li
     "Condition (d) is about a string.
      A string is in the General Security Profile
      when its characters are allowed,
      and canonical equivalence is applied
      [UTS #39, Section 3.1]:
      a string is in the profile
      when a canonically equivalent string
      has only allowed characters.
      See @(tsee general-security-profile-p).")
    (xdoc::li
     "Condition (c) compares a resolved script set
      with a set of values of @('Script_Extensions').
      The elements of a resolved script set are scripts
      and the four writing systems that use several scripts,
      @('Hanb'), @('Hntl'), @('Jpan') and @('Kore')
      (see @(tsee writing-system)),
      which are not values of the @('Script') property.
      So a string whose resolved script set has one of the four
      does not satisfy (c).
      From Unicode 18.0.0 on,
      a resolved script set that has Latin also has @('Hntl')
      (see @(see latin-with-traditional-han)),
      so no string that can be written in Latin satisfies (c):
      see @(see chunk-witnesses-have-scripts-only).
      The specification gives @('micro') followed by
      U+15AF CANADIAN SYLLABICS AIVILIK B as confusing,
      because it is confusable with the Latin @('microb');
      from Unicode 18.0.0 on,
      @('microb') does not satisfy (c) for that chunk,
      and no string satisfies the four conditions for it:
      see @(see visibly-mixed-script-chunk-examples).")))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk general-security-profile-p ((cps code-point-listp)
                                           (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points
          is in the General Security Profile for Identifiers,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The profile allows the characters
     whose @('Identifier_Status') is @('Allowed')
     (see @(tsee identifier-allowed-p)),
     and canonical equivalence is applied
     when a string is tested [UTS #39, Section 3.1]:
     the specification gives the example of the letter u
     followed by a combining diaeresis,
     which is in the profile if those two characters are allowed,
     or if the letter u with diaeresis is.
     So a list is in the profile
     when some canonically equivalent list
     has only allowed code points
     (see @(tsee canonical-equivalent-p)).")
   (xdoc::p
    "This predicate is not executable, because of the quantifier.
     The theorems of @(see general-security-profile-theorems)
     give three conditions that can be evaluated
     and that are each enough:
     that the code points of the list are allowed,
     that those of its Normalization Form C are,
     and that those of its Normalization Form D are.
     None of the three is necessary: see the examples there.
     A condition that can be evaluated
     and that every list in the profile satisfies is in
     @(see general-security-profile-necessary-condition)."))
  (exists (allowed)
          (and (code-point-listp allowed)
               (identifier-allowed-listp allowed ver)
               (canonical-equivalent-p allowed cps ver)))

  ///

  (fty::deffixequiv-sk general-security-profile-p
    :args ((cps code-point-listp) (ver versionp))))

;;;;;;;;;;;;;;;;;;;;

(defsection general-security-profile-theorems
  :short "Conditions that are enough for a list of code points
          to be in the General Security Profile,
          and the profile on canonically equivalent lists."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee general-security-profile-p).
     A list is in the profile
     if its code points are allowed,
     if the code points of its Normalization Form C (NFC) are,
     or if the code points of its Normalization Form D (NFD) are.
     Two canonically equivalent lists
     are both in the profile or both out of it.")
   (xdoc::p
    "The examples, in Unicode 17.0.0:")
   (xdoc::ul
    (xdoc::li
     "U+0114 LATIN CAPITAL LETTER E WITH BREVE is not allowed,
      and it is in the profile:
      its NFD form, the letter E and U+0306 COMBINING BREVE,
      is allowed.")
    (xdoc::li
     "The Hangul jamo U+1100 and U+1161 are not allowed,
      and the two together are in the profile:
      their NFC form, the syllable U+AC00, is allowed.")
    (xdoc::li
     "U+0114 followed by those two jamo is in the profile,
      though neither its NFC form, U+0114 and U+AC00,
      nor its NFD form, the letter E, U+0306 and the two jamo,
      is allowed:
      the letter E, U+0306 and U+AC00 are allowed,
      and that list is canonically equivalent to it.")))

  (defrule general-security-profile-p-when-identifier-allowed-listp
    (implies (identifier-allowed-listp cps ver)
             (general-security-profile-p cps ver))
    :use (:instance general-security-profile-p-suff
                    (allowed (code-point-list-fix cps))))

  (defruled general-security-profile-p-when-nfc-is-allowed
    (implies (identifier-allowed-listp (nfc cps ver) ver)
             (general-security-profile-p cps ver))
    :use (:instance general-security-profile-p-suff
                    (allowed (nfc cps ver))))

  (defruled general-security-profile-p-when-nfd-is-allowed
    (implies (identifier-allowed-listp (nfd cps ver) ver)
             (general-security-profile-p cps ver))
    :use (:instance general-security-profile-p-suff
                    (allowed (nfd cps ver))))

  (defruled general-security-profile-p-when-canonical-equivalent-is-allowed
    (implies (and (identifier-allowed-listp allowed ver)
                  (canonical-equivalent-p allowed cps ver))
             (general-security-profile-p cps ver))
    :use (:instance general-security-profile-p-suff
                    (allowed (code-point-list-fix allowed))))

  (defrulel general-security-profile-p-when-canonical-equivalent-p-lemma
    (implies (and (canonical-equivalent-p cps1 cps2 ver)
                  (general-security-profile-p cps1 ver))
             (general-security-profile-p cps2 ver))
    :rule-classes nil
    :enable general-security-profile-p
    :use ((:instance general-security-profile-p-suff
                     (allowed (general-security-profile-p-witness cps1 ver))
                     (cps cps2))
          (:instance canonical-equivalent-p-transitive
                     (cps1 (general-security-profile-p-witness cps1 ver))
                     (cps2 cps1)
                     (cps3 cps2))))

  (defruled general-security-profile-p-when-canonical-equivalent-p
    (implies (canonical-equivalent-p cps1 cps2 ver)
             (equal (general-security-profile-p cps1 ver)
                    (general-security-profile-p cps2 ver)))
    :use (general-security-profile-p-when-canonical-equivalent-p-lemma
          (:instance
           general-security-profile-p-when-canonical-equivalent-p-lemma
           (cps1 cps2)
           (cps2 cps1))))

  (defrule general-security-profile-examples
    (b* ((ver (version-v17.0.0)))
      (and (not (identifier-allowed-p #x0114 ver))
           (general-security-profile-p '(#x0114) ver)
           (not (identifier-allowed-p #x1100 ver))
           (not (identifier-allowed-p #x1161 ver))
           (general-security-profile-p '(#x1100 #x1161) ver)
           (equal (nfc '(#x0114 #x1100 #x1161) ver)
                  '(#x0114 #xAC00))
           (equal (nfd '(#x0114 #x1100 #x1161) ver)
                  '(#x0045 #x0306 #x1100 #x1161))
           (general-security-profile-p '(#x0114 #x1100 #x1161) ver)))
    :rule-classes nil
    :enable (general-security-profile-p-when-nfc-is-allowed
             general-security-profile-p-when-nfd-is-allowed)
    :use (:instance
          general-security-profile-p-when-canonical-equivalent-is-allowed
          (allowed '(#x0045 #x0306 #xAC00))
          (cps '(#x0114 #x1100 #x1161))
          (ver (version-v17.0.0)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel script-listp-of-append
  (implies (and (script-listp x)
                (script-listp y))
           (script-listp (append x y)))
  :induct (len x)
  :enable (append len))

(define code-point-list-script-extensions ((cps code-point-listp)
                                           (ver versionp))
  :returns (scripts script-listp :hints (("Goal" :induct t)))
  :short "The union of the @('Script_Extensions')
          of the code points of a list, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is a list that stands for a set:
     a script can be in it more than once."))
  (if (endp cps)
      nil
    (append (code-point-script-extensions (car cps) ver)
            (code-point-list-script-extensions (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv code-point-list-script-extensions
    :hints (("Goal"
             :induct (code-point-list-script-extensions cps ver)
             :expand ((code-point-list-script-extensions cps ver)
                      (code-point-list-script-extensions
                       (code-point-list-fix cps) ver))))))

;;;;;;;;;;;;;;;;;;;;

(define script-set-within-scripts-p ((set script-set-p)
                                     (scripts script-listp))
  :returns (yes/no booleanp)
  :short "Check if a set of scripts of mixed-script detection
          is a subset of a set of scripts, given as a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first set is one that mixed-script detection uses
     (see @(tsee script-set)):
     it is ALL, or it has scripts
     and writing systems that use several scripts.
     ALL is not a subset of a list of scripts,
     and neither is a set that has such a writing system,
     which is not a script."))
  (script-set-case set
                   :all nil
                   :of (subsetp-equal set.members
                                      (scripts-to-writing-systems scripts)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define chunk-script-witness-p ((y code-point-listp)
                                (x code-point-listp)
                                (direction paragraph-direction-p)
                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check the conditions (a), (b) and (c)
          on a string Y for an identifier chunk X,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are three of the four conditions
     of [UTS #55, Section 5.1.2.2] on the string Y:
     see @(see confusing-identifier-chunks).")
   (xdoc::ul
    (xdoc::li
     "(a) Y is confusable with X.
      The specification has confusability
      for text from left to right and for text from right to left
      [UTS #55, Section 5.1.1],
      so the direction is an argument:
      see @(tsee bidi-confusable-p).")
    (xdoc::li
     "(b) The resolved script set of Y is neither empty nor ALL:
      see @(tsee resolved-script-set).")
    (xdoc::li
     "(c) The resolved script set of Y is a subset of the union
      of the @('Script_Extensions') of the characters of X:
      see @(tsee script-set-within-scripts-p)
      and @(tsee code-point-list-script-extensions)."))
   (xdoc::p
    "This predicate is executable.
     The fourth condition is in @(tsee chunk-witness-p)."))
  (b* ((set (resolved-script-set y ver)))
    (and (bidi-confusable-p y x direction ver)
         (not (script-set-empty-p set))
         (not (equal (script-set-kind set) :all))
         (script-set-within-scripts-p
          set (code-point-list-script-extensions x ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define chunk-witness-p ((y code-point-listp)
                         (x code-point-listp)
                         (direction paragraph-direction-p)
                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check the four conditions
          on a string Y for an identifier chunk X,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the conditions (a) to (d)
     of [UTS #55, Section 5.1.2.2]:
     the three of @(tsee chunk-script-witness-p),
     and (d), that Y is in the General Security Profile for Identifiers
     (see @(tsee general-security-profile-p)).
     This predicate is not executable, because of (d)."))
  (and (chunk-script-witness-p y x direction ver)
       (general-security-profile-p y ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::define-sk chunk-has-witness-p ((x code-point-listp)
                                    (direction paragraph-direction-p)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if some string satisfies the four conditions
          for an identifier chunk, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the second condition of [UTS #55, Section 5.1.2.2]
     for a chunk to be confusing:
     there is a string Y that satisfies (a) to (d)
     (see @(tsee chunk-witness-p)).
     This predicate is not executable, because of the quantifier."))
  (exists (y)
          (and (code-point-listp y)
               (chunk-witness-p y x direction ver)))

  ///

  (fty::deffixequiv-sk chunk-has-witness-p
    :args ((x code-point-listp)
           (direction paragraph-direction-p)
           (ver versionp))))

;;;;;;;;;;;;;;;;;;;;

(define chunk-above-highly-restrictive-p ((x code-point-listp)
                                          (profile range-listp)
                                          (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the restriction level of an identifier chunk
          is greater than Highly Restrictive,
          with an identifier profile, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the first condition of [UTS #55, Section 5.1.2.2]
     for a chunk to be confusing.
     The levels above Highly Restrictive are
     Moderately Restrictive, Minimally Restrictive and Unrestricted.
     The restriction levels are defined with an identifier profile
     [UTS #39, Section 5.2],
     which is an argument here
     as it is in @(tsee detect-restriction-level)."))
  (< (restriction-level-number (restriction-level-highly-restrictive))
     (restriction-level-number (detect-restriction-level x profile ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define confusing-chunk-p ((x code-point-listp)
                           (profile range-listp)
                           (direction paragraph-direction-p)
                           (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if an identifier chunk is confusing,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the definition of [UTS #55, Section 5.1.2.2]:
     the restriction level of the chunk
     is greater than Highly Restrictive
     (see @(tsee chunk-above-highly-restrictive-p)),
     and some string satisfies the conditions (a) to (d) for it
     (see @(tsee chunk-has-witness-p)).
     This predicate is not executable:
     see @(see confusing-identifier-chunks)."))
  (and (chunk-above-highly-restrictive-p x profile ver)
       (chunk-has-witness-p x direction ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define visibly-mixed-script-chunk-p ((x code-point-listp)
                                      (profile range-listp)
                                      (direction paragraph-direction-p)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if an identifier chunk is visibly mixed-script,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the definition of [UTS #55, Section 5.1.2.2]:
     the restriction level of the chunk
     is greater than Highly Restrictive,
     and no string satisfies the conditions (a) to (d) for it.
     This predicate is not executable:
     see @(see confusing-identifier-chunks)."))
  (and (chunk-above-highly-restrictive-p x profile ver)
       (not (chunk-has-witness-p x direction ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection confusing-chunk-theorems
  :short "A string that satisfies the conditions
          shows that a chunk is confusing;
          a chunk above Highly Restrictive
          is confusing or visibly mixed-script, and not both."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is how a chunk is proved to be confusing:
     its restriction level is computed
     (see @(tsee chunk-above-highly-restrictive-p)),
     and a string Y is given
     for which the conditions (a) to (c) are computed
     (see @(tsee chunk-script-witness-p))
     and whose code points are allowed.
     The second theorem takes a string Y
     that is in the General Security Profile
     without its code points being allowed."))

  (defrule chunk-witness-p-when-identifier-allowed-listp
    (implies (and (chunk-script-witness-p y x direction ver)
                  (identifier-allowed-listp y ver))
             (chunk-witness-p y x direction ver))
    :enable chunk-witness-p)

  (defruled confusing-chunk-p-when-chunk-witness-p
    (implies (and (chunk-above-highly-restrictive-p x profile ver)
                  (chunk-witness-p y x direction ver))
             (confusing-chunk-p x profile direction ver))
    :enable confusing-chunk-p
    :use (:instance chunk-has-witness-p-suff
                    (y (code-point-list-fix y))))

  (defruled confusing-chunk-p-when-allowed-witness
    (implies (and (chunk-above-highly-restrictive-p x profile ver)
                  (chunk-script-witness-p y x direction ver)
                  (identifier-allowed-listp y ver))
             (confusing-chunk-p x profile direction ver))
    :use confusing-chunk-p-when-chunk-witness-p)

  (defrule not-visibly-mixed-script-chunk-p-when-confusing-chunk-p
    (implies (confusing-chunk-p x profile direction ver)
             (not (visibly-mixed-script-chunk-p x profile direction ver)))
    :enable (confusing-chunk-p
             visibly-mixed-script-chunk-p))

  (defruled chunk-above-highly-restrictive-p-in-terms-of-confusing-and-visibly
    (equal (chunk-above-highly-restrictive-p x profile ver)
           (or (confusing-chunk-p x profile direction ver)
               (visibly-mixed-script-chunk-p x profile direction ver)))
    :enable (confusing-chunk-p
             visibly-mixed-script-chunk-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection chunk-witnesses-have-scripts-only
  :short "The resolved script set of a string
          that satisfies the conditions for a chunk
          has only scripts;
          from Unicode 18.0.0 on, it does not have Latin."
  :long
  (xdoc::topstring
   (xdoc::p
    "Condition (c) of [UTS #55, Section 5.1.2.2]
     says that the resolved script set of the string Y
     is a subset of a union of values of @('Script_Extensions'),
     whose elements are scripts.
     So the resolved script set of Y has none of
     @('Hanb'), @('Hntl'), @('Jpan') and @('Kore'),
     the writing systems that use several scripts
     [UTS #39, Section 5.1].
     A string of Han characters has all of them
     in its resolved script set, and so satisfies (c) for no chunk.")
   (xdoc::p
    "From Unicode 18.0.0 on,
     a resolved script set that has Latin has @('Hntl')
     (see @(see latin-with-traditional-han)).
     So from that version on,
     no string whose resolved script set has Latin
     satisfies the conditions for a chunk;
     in particular, no string of ASCII characters does.
     The table of [UTS #55, Section 5.1.2.2]
     gives two chunks as confusable with an all-Latin string;
     from Unicode 18.0.0 on, those two strings
     do not satisfy the conditions as they are written
     (see @(see confusing-chunk-examples)).
     See @(see scripts-with-writing-systems)
     for the scripts that come with a writing system
     in every supported version."))

  (defrulel not-script-set-within-scripts-p-when-not-script
    (implies (and (script-set-in system set)
                  (not (equal (writing-system-kind system) :script)))
             (not (script-set-within-scripts-p set scripts)))
    :enable (script-set-within-scripts-p
             script-set-in)
    :disable member-equal-of-scripts-to-writing-systems-when-not-script
    :use ((:instance
           member-equal-of-scripts-to-writing-systems-when-not-script
           (system (writing-system-fix system)))
          (:instance acl2::subsetp-member
                     (acl2::a (writing-system-fix system))
                     (acl2::x (script-set-of->members set))
                     (acl2::y (scripts-to-writing-systems scripts)))))

  (defrule not-chunk-script-witness-p-when-writing-system-in-resolved-script-set
    (implies (and (script-set-in system (resolved-script-set y ver))
                  (not (equal (writing-system-kind system) :script)))
             (not (chunk-script-witness-p y x direction ver)))
    :rule-classes nil
    :enable chunk-script-witness-p)

  (defrule not-chunk-script-witness-p-when-latin-from-v18.0.0
    (implies (and (version<= (version-v18.0.0) ver)
                  (script-set-in (writing-system-script (script-latin))
                                 (resolved-script-set y ver)))
             (not (chunk-script-witness-p y x direction ver)))
    :rule-classes nil
    :use ((:instance
           traditional-han-with-latin-in-resolved-script-set-when-latin
           (cps y))
          (:instance
           not-chunk-script-witness-p-when-writing-system-in-resolved-script-set
           (system (writing-system-traditional-han-with-latin)))))

  (defrule not-chunk-script-witness-p-when-ascii-from-v18.0.0
    (implies (and (version<= (version-v18.0.0) ver)
                  (ascii-code-point-listp y))
             (not (chunk-script-witness-p y x direction ver)))
    :rule-classes nil
    :use (not-chunk-script-witness-p-when-latin-from-v18.0.0
          (:instance script-set-in-latin-of-resolved-script-set-when-ascii
                     (cps y)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define some-confusing-chunk-p ((chunks code-point-list-listp)
                                (profile range-listp)
                                (direction paragraph-direction-p)
                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a chunk of a list of identifier chunks is confusing,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee confusing-chunk-p).
     This predicate is not executable either."))
  (and (consp chunks)
       (or (confusing-chunk-p (car chunks) profile direction ver)
           (some-confusing-chunk-p (cdr chunks) profile direction ver)))
  :hooks nil

  ///

  (fty::deffixequiv some-confusing-chunk-p
    :hints (("Goal"
             :induct (some-confusing-chunk-p chunks profile direction ver)
             :expand ((some-confusing-chunk-p chunks profile direction ver)
                      (some-confusing-chunk-p
                       (code-point-list-list-fix chunks)
                       profile direction ver)))))

  (defrule some-confusing-chunk-p-when-member-equal
    (implies (and (member-equal chunk chunks)
                  (confusing-chunk-p chunk profile direction ver))
             (some-confusing-chunk-p chunks profile direction ver))
    :induct (len chunks)
    :enable (member-equal len)))

;;;;;;;;;;;;;;;;;;;;

(define identifier-has-confusing-chunk-p ((cps code-point-listp)
                                          (profile range-listp)
                                          (direction paragraph-direction-p)
                                          (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if an identifier has a confusing chunk,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "An implementation of mixed-script detection in identifier chunks
     diagnoses the confusing chunks of the identifiers
     [UTS #55, Section 5.1.2.2].
     The chunks are those of @(tsee identifier-chunks).
     Like that function, this predicate is defined
     for every list of code points.
     It is not executable: see @(tsee confusing-chunk-p)."))
  (some-confusing-chunk-p (identifier-chunks cps ver) profile direction ver)
  :hooks (:fix)

  ///

  (defruled identifier-has-confusing-chunk-p-when-confusing-chunk
    (implies (and (member-equal chunk (identifier-chunks cps ver))
                  (confusing-chunk-p chunk profile direction ver))
             (identifier-has-confusing-chunk-p cps profile direction ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection confusing-chunk-examples
  :short "The identifier chunks that the specification gives as confusing."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table of [UTS #55, Section 5.1.2.2] has six chunks,
     three confusing and three visibly mixed-script.
     All six have a restriction level greater than Highly Restrictive,
     with the General Security Profile:
     see @(see restriction-level-examples).
     Here the direction is from left to right,
     and the profile is the General Security Profile.")
   (xdoc::ul
    (xdoc::li
     "The Cyrillic letters U+0421, U+0442, U+0440, U+043E and U+043A
      followed by U+0061 LATIN SMALL LETTER A:
      confusing in every supported version.
      The string Y is the all-Cyrillic word
      that ends in U+0430 CYRILLIC SMALL LETTER A.")
    (xdoc::li
     "The Greek letters U+039C, U+0399, U+039A and U+03A1
      followed by U+0041 LATIN CAPITAL LETTER A:
      confusing in every supported version.
      The string Y is the all-Greek word
      that ends in U+0391 GREEK CAPITAL LETTER ALPHA.
      The specification also gives the all-Latin @('MIKPA'),
      which satisfies the conditions (a) to (c)
      in Unicode 16.0.0 and 17.0.0 only.")
    (xdoc::li
     "@('micro') followed by U+15AF CANADIAN SYLLABICS AIVILIK B:
      confusing in Unicode 16.0.0 and 17.0.0.
      The string Y is the all-Latin @('microb'),
      which is the one that the specification gives.
      From Unicode 18.0.0 on, @('microb') does not satisfy
      condition (c), because its resolved script set
      has @('Hntl') as well as Latin
      (see @(see chunk-witnesses-have-scripts-only)).
      No other string satisfies the conditions for this chunk
      from Unicode 18.0.0 on:
      see @(see visibly-mixed-script-chunk-examples)."))
   (xdoc::p
    "The three chunks that the specification gives
     as visibly mixed-script are
     U+0394 followed by the letter t;
     U+03BC, U+044D and the letters o and w;
     and @('HTTP') followed by a word in Devanagari.
     That no string satisfies the conditions for them
     is proved in @(see visibly-mixed-script-chunk-examples).")
   (xdoc::p
    "The last conjunct is about an identifier:
     @('HTTP') followed by the first chunk above
     has two chunks, of which the second is confusing."))

  (defrulel confusing-chunk-example-facts-at-version-fix
    (b* ((ver (version-fix ver))
         (ltr (paragraph-direction-left-to-right))
         (gsp (identifier-allowed-ranges ver))
         (stroka '(#x0421 #x0442 #x0440 #x043E #x043A #x0061))
         (stroka-cyrillic '(#x0421 #x0442 #x0440 #x043E #x043A #x0430))
         (mikra '(#x039C #x0399 #x039A #x03A1 #x0041))
         (mikra-greek '(#x039C #x0399 #x039A #x03A1 #x0391))
         (mikra-latin '(#x004D #x0049 #x004B #x0050 #x0041))
         (micro-b '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
         (microb '(#x006D #x0069 #x0063 #x0072 #x006F #x0062))
         (before-v18 (not (version<= (version-v18.0.0) ver))))
      (and (chunk-above-highly-restrictive-p stroka gsp ver)
           (chunk-script-witness-p stroka-cyrillic stroka ltr ver)
           (identifier-allowed-listp stroka-cyrillic ver)
           (chunk-above-highly-restrictive-p mikra gsp ver)
           (chunk-script-witness-p mikra-greek mikra ltr ver)
           (identifier-allowed-listp mikra-greek ver)
           (equal (chunk-script-witness-p mikra-latin mikra ltr ver)
                  before-v18)
           (chunk-above-highly-restrictive-p micro-b gsp ver)
           (equal (chunk-script-witness-p microb micro-b ltr ver)
                  before-v18)
           (identifier-allowed-listp microb ver)
           (equal (identifier-chunks
                   (append '(#x0048 #x0054 #x0054 #x0050) stroka) ver)
                  (list '(#x0048 #x0054 #x0054 #x0050) stroka))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel confusing-chunk-example-facts
    (b* ((ltr (paragraph-direction-left-to-right))
         (gsp (identifier-allowed-ranges ver))
         (stroka '(#x0421 #x0442 #x0440 #x043E #x043A #x0061))
         (stroka-cyrillic '(#x0421 #x0442 #x0440 #x043E #x043A #x0430))
         (mikra '(#x039C #x0399 #x039A #x03A1 #x0041))
         (mikra-greek '(#x039C #x0399 #x039A #x03A1 #x0391))
         (mikra-latin '(#x004D #x0049 #x004B #x0050 #x0041))
         (micro-b '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
         (microb '(#x006D #x0069 #x0063 #x0072 #x006F #x0062))
         (before-v18 (not (version<= (version-v18.0.0) ver))))
      (and (chunk-above-highly-restrictive-p stroka gsp ver)
           (chunk-script-witness-p stroka-cyrillic stroka ltr ver)
           (identifier-allowed-listp stroka-cyrillic ver)
           (chunk-above-highly-restrictive-p mikra gsp ver)
           (chunk-script-witness-p mikra-greek mikra ltr ver)
           (identifier-allowed-listp mikra-greek ver)
           (equal (chunk-script-witness-p mikra-latin mikra ltr ver)
                  before-v18)
           (chunk-above-highly-restrictive-p micro-b gsp ver)
           (equal (chunk-script-witness-p microb micro-b ltr ver)
                  before-v18)
           (identifier-allowed-listp microb ver)
           (equal (identifier-chunks
                   (append '(#x0048 #x0054 #x0054 #x0050) stroka) ver)
                  (list '(#x0048 #x0054 #x0054 #x0050) stroka))))
    :rule-classes nil
    :use confusing-chunk-example-facts-at-version-fix)

  (defrule confusing-chunk-examples
    (b* ((ltr (paragraph-direction-left-to-right))
         (gsp (identifier-allowed-ranges ver))
         (stroka '(#x0421 #x0442 #x0440 #x043E #x043A #x0061))
         (mikra '(#x039C #x0399 #x039A #x03A1 #x0041))
         (mikra-latin '(#x004D #x0049 #x004B #x0050 #x0041))
         (micro-b '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
         (microb '(#x006D #x0069 #x0063 #x0072 #x006F #x0062))
         (before-v18 (not (version<= (version-v18.0.0) ver))))
      (and (confusing-chunk-p stroka gsp ltr ver)
           (confusing-chunk-p mikra gsp ltr ver)
           (equal (chunk-script-witness-p mikra-latin mikra ltr ver)
                  before-v18)
           (implies before-v18
                    (confusing-chunk-p micro-b gsp ltr ver))
           (equal (chunk-script-witness-p microb micro-b ltr ver)
                  before-v18)
           (identifier-has-confusing-chunk-p
            '(#x0048 #x0054 #x0054 #x0050
              #x0421 #x0442 #x0440 #x043E #x043A #x0061)
            gsp ltr ver)))
    :rule-classes nil
    :use (confusing-chunk-example-facts
          (:instance confusing-chunk-p-when-allowed-witness
                     (x '(#x0421 #x0442 #x0440 #x043E #x043A #x0061))
                     (y '(#x0421 #x0442 #x0440 #x043E #x043A #x0430))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance confusing-chunk-p-when-allowed-witness
                     (x '(#x039C #x0399 #x039A #x03A1 #x0041))
                     (y '(#x039C #x0399 #x039A #x03A1 #x0391))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance confusing-chunk-p-when-allowed-witness
                     (x '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
                     (y '(#x006D #x0069 #x0063 #x0072 #x006F #x0062))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance identifier-has-confusing-chunk-p-when-confusing-chunk
                     (chunk '(#x0421 #x0442 #x0440 #x043E #x043A #x0061))
                     (cps '(#x0048 #x0054 #x0054 #x0050
                            #x0421 #x0442 #x0440 #x043E #x043A #x0061))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right))))))
