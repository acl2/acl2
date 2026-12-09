; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "mixed-scripts")
(include-book "identifier-status")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ restriction-level-detection
  :parents (unicode)
  :short "The restriction levels of a string:
          how far the scripts of its characters are mixed."
  :long
  (xdoc::topstring
   (xdoc::p
    "Unicode Security Mechanisms [UTS #39, Section 5.2]
     defines six restriction levels,
     numbered from 1 to 6:
     ASCII-Only, Single Script, Highly Restrictive,
     Moderately Restrictive, Minimally Restrictive and Unrestricted
     (see @(tsee restriction-level)).
     Each level is a set of strings,
     which contains the level before it.
     The restriction level of a string
     is the first level that contains the string.
     An application chooses the levels that it accepts in identifiers;
     for example, it can reject identifiers
     above Moderately Restrictive.")
   (xdoc::p
    "Levels 2 to 4 depend on the scripts of the characters.
     The definitions use the augmented script sets
     of mixed-script detection [UTS #39, Section 5.1]
     (see @(see mixed-script-detection)),
     and say which sets of scripts may cover the string:
     a set of scripts covers a string
     when each character of the string
     has a script of the set in its augmented script set
     (see @(tsee scripts-cover-p)).
     Level 4 also depends on the Recommended scripts
     of Unicode Identifiers and Syntax [UAX #31, Table 5]
     (see @(tsee recommended-scripts)).")
   (xdoc::p
    "Levels 1 to 5 also require each character of the string
     to be in an identifier profile, which the application chooses:
     the General Security Profile for Identifiers
     [UTS #39, Section 3.1], another profile, or none.
     Here a profile is a list of ranges of code points,
     which the functions take as an argument.
     The General Security Profile is
     @('(identifier-allowed-ranges ver)'),
     the code points whose @('Identifier_Status') is @('Allowed')
     (see @(see identifier-status)).
     With no profile, Levels 5 and 6 are the same;
     a list whose one range has every code point
     stands for no profile.
     Section 5.2 tests each character against the profile.
     Section 3.1 tests an identifier against the profile
     up to canonical equivalence,
     which is not the same test,
     and which the functions here do not use.")
   (xdoc::p
    "The specification also requires the string
     to be well-formed according to the syntax of identifiers in force,
     such as the Default Identifier Syntax of [UAX #31]
     (see @(tsee xid-identifier-p)).
     The functions here do not check well-formedness:
     they give a level to every string.")
   (xdoc::p
    "The specification defines the levels as sets of strings,
     and then gives a logical process that computes
     the level of a string
     from the set of the augmented script sets of its characters.
     Here both are defined,
     as @(tsee detect-restriction-level)
     and @(tsee detect-restriction-level-by-process),
     and it is a theorem that they are the same function
     (see @(see restriction-level-process)).")
   (xdoc::p
    "From Unicode 18.0.0 on,
     the augmented script set of a Latin letter has
     the writing system @('Hntl') (traditional Han with Latin),
     which is also in that of a Han character.
     So a string of Latin letters and Han characters
     is single-script, and so Single Script,
     in Unicode 18.0.0;
     in Unicode 16.0.0 and 17.0.0 it is Highly Restrictive."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define recommended-scripts ((ver versionp))
  :returns (scripts script-listp)
  :short "The Recommended scripts of Unicode Identifiers and Syntax,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the scripts of [UAX #31, Table 5]
     in the revision of that specification
     that goes with the version of Unicode,
     in the order of the table.
     The table has two values of the @('Script') property
     that are not scripts in the ordinary sense,
     @('Common') and @('Inherited').")
   (xdoc::p
    "The revision that goes with Unicode 17.0.0
     moved Bopomofo to the Limited Use scripts [UAX #31, Table 7].
     So Unicode 16.0.0 has 31 Recommended scripts,
     and Unicode 17.0.0 and 18.0.0 have 30."))
  (b* ((first (list (script-common)
                    (script-inherited)
                    (script-arabic)
                    (script-armenian)
                    (script-bengali)))
       (rest (list (script-cyrillic)
                   (script-devanagari)
                   (script-ethiopic)
                   (script-georgian)
                   (script-greek)
                   (script-gujarati)
                   (script-gurmukhi)
                   (script-hangul)
                   (script-han)
                   (script-hebrew)
                   (script-hiragana)
                   (script-katakana)
                   (script-kannada)
                   (script-khmer)
                   (script-lao)
                   (script-latin)
                   (script-malayalam)
                   (script-myanmar)
                   (script-oriya)
                   (script-sinhala)
                   (script-tamil)
                   (script-telugu)
                   (script-thaana)
                   (script-thai)
                   (script-tibetan))))
    (version-case ver
                  :v16.0.0 (append first (list (script-bopomofo)) rest)
                  :v17.0.0 (append first rest)
                  :v18.0.0 (append first rest)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection script-set-lemmas
  :short "Lemmas about the sets of scripts of mixed-script detection."

  (defrule script-set-in-when-all
    (implies (equal (script-set-kind set) :all)
             (script-set-in system set))
    :enable script-set-in)

  (defrule not-script-set-empty-p-when-script-set-in
    (implies (script-set-in system set)
             (not (script-set-empty-p set)))
    :enable (script-set-in
             script-set-empty-p
             member-equal))

  (defrule member-equal-of-scripts-to-writing-systems-when-script
    (implies (and (writing-system-p system)
                  (equal (writing-system-kind system) :script))
             (iff (member-equal system (scripts-to-writing-systems scripts))
                  (member-equal (writing-system-script->script system)
                                (script-list-fix scripts))))
    :induct (len scripts)
    :enable (scripts-to-writing-systems
             member-equal
             len))

  (defrule member-equal-of-scripts-to-writing-systems-when-not-script
    (implies (not (equal (writing-system-kind system) :script))
             (not (member-equal system
                                (scripts-to-writing-systems scripts))))
    :induct (len scripts)
    :enable (scripts-to-writing-systems
             member-equal
             len))

  (defruled script-set-in-japanese-of-augment-script-extensions
    (implies (equal system (writing-system-japanese))
             (b* ((set (augment-script-extensions scripts ver))
                  (han (writing-system-script (script-han)))
                  (hiragana (writing-system-script (script-hiragana)))
                  (katakana (writing-system-script (script-katakana))))
               (equal (script-set-in system set)
                      (or (script-set-in han set)
                          (script-set-in hiragana set)
                          (script-set-in katakana set)))))
    :enable (augment-script-extensions
             script-set-in))

  (defruled script-set-in-han-with-bopomofo-of-augment-script-extensions
    (implies (equal system (writing-system-han-with-bopomofo))
             (b* ((set (augment-script-extensions scripts ver))
                  (han (writing-system-script (script-han)))
                  (bopomofo (writing-system-script (script-bopomofo))))
               (equal (script-set-in system set)
                      (or (script-set-in han set)
                          (script-set-in bopomofo set)))))
    :enable (augment-script-extensions
             script-set-in))

  (defruled script-set-in-korean-of-augment-script-extensions
    (implies (equal system (writing-system-korean))
             (b* ((set (augment-script-extensions scripts ver))
                  (han (writing-system-script (script-han)))
                  (hangul (writing-system-script (script-hangul))))
               (equal (script-set-in system set)
                      (or (script-set-in han set)
                          (script-set-in hangul set)))))
    :enable (augment-script-extensions
             script-set-in)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection latin-with-traditional-han
  :short "From Unicode 18.0.0 on,
          a resolved script set that has Latin also has @('Hntl')."
  :long
  (xdoc::topstring
   (xdoc::p
    "From Unicode 18.0.0 on,
     the augmented script set of a character
     whose @('Script_Extensions') has Latin
     also has @('Hntl') (see @(tsee augment-script-extensions)),
     and ALL has every element.
     So a string that can be written in Latin
     can also be written in @('Hntl'),
     and its resolved script set is never @('{Latn}').
     For example, the resolved script set of @('microb')
     is @('{Latn}') in Unicode 16.0.0 and 17.0.0,
     and @('{Latn, Hntl}') in Unicode 18.0.0."))

  (defrule traditional-han-with-latin-in-resolved-script-set-when-latin
    (implies (and (version<= (version-v18.0.0) ver)
                  (script-set-in (writing-system-script (script-latin))
                                 (resolved-script-set cps ver)))
             (script-set-in (writing-system-traditional-han-with-latin)
                            (resolved-script-set cps ver)))
    :rule-classes nil
    :induct (len cps)
    :enable (resolved-script-set
             code-point-augmented-script-set
             augment-script-extensions
             script-set-in
             len))

  (defrule resolved-script-set-of-microb
    (and (equal (resolved-script-set '(#x006D #x0069 #x0063 #x0072 #x006F
                                       #x0062)
                                     (version-v16.0.0))
                (script-set-of (list (writing-system-script (script-latin)))))
         (equal (resolved-script-set '(#x006D #x0069 #x0063 #x0072 #x006F
                                       #x0062)
                                     (version-v17.0.0))
                (script-set-of (list (writing-system-script (script-latin)))))
         (equal (resolved-script-set '(#x006D #x0069 #x0063 #x0072 #x006F
                                       #x0062)
                                     (version-v18.0.0))
                (script-set-of
                 (list (writing-system-script (script-latin))
                       (writing-system-traditional-han-with-latin)))))
    :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define script-set-meets-p ((systems writing-system-listp) (set script-set-p))
  :returns (yes/no booleanp)
  :short "Check if a set of scripts has an element of a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list gives the elements of another set of scripts,
     so this checks if the two sets have an element in common."))
  (and (consp systems)
       (or (script-set-in (car systems) set)
           (script-set-meets-p (cdr systems) set)))
  :hooks (:fix)

  ///

  (defrule script-set-meets-p-of-cons
    (equal (script-set-meets-p (cons system systems) set)
           (or (script-set-in system set)
               (script-set-meets-p systems set))))

  (defrule script-set-meets-p-of-nil
    (not (script-set-meets-p nil set))))

;;;;;;;;;;;;;;;;;;;;

(define scripts-cover-p ((systems writing-system-listp)
                         (cps code-point-listp)
                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a set of scripts covers a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The set of scripts is given by a list of its elements,
     which are scripts
     or writing systems that use several scripts
     (see @(tsee writing-system)).
     It covers the list of code points
     when each code point has an element of the set
     in its augmented script set
     (see @(tsee code-point-augmented-script-set)).
     A code point whose augmented script set is ALL
     has every element of the set.")
   (xdoc::p
    "[UTS #39, Section 5.1] gives the definition in two forms,
     which it says are the same.
     The first is that the intersection of the set
     with the augmented script sets of all the characters is not empty;
     read alone, it could mean that the set meets
     the resolved script set of the string,
     the intersection of all the augmented script sets.
     The second is that every character shares a script with the set.
     The second form, and the example of the specification,
     that @('{Latn, Cyrl}') covers the string
     U+0421 U+0069 U+0072 U+0441 U+006C U+0435
     (``Circle'' with three Cyrillic letters),
     whose resolved script set is empty,
     say that each augmented script set is to meet the set,
     which is the definition here.
     For a set of one element, the two readings agree:
     see @('scripts-cover-p-of-singleton').")
   (xdoc::p
    "The specification then says that @('{Hira}') covers
     U+3006 U+5207 (IDEOGRAPHIC CLOSING MARK, and a Han character),
     which it does not by either reading:
     the augmented script set of U+5207 has no Hiragana.
     @('{Hani}') covers it.
     See @(see restriction-level-examples)."))
  (or (endp cps)
      (and (script-set-meets-p systems
                               (code-point-augmented-script-set (car cps) ver))
           (scripts-cover-p systems (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv scripts-cover-p
    :hints (("Goal"
             :induct (scripts-cover-p systems cps ver)
             :expand ((scripts-cover-p systems cps ver)
                      (scripts-cover-p systems
                                       (code-point-list-fix cps)
                                       ver)))))

  (defrule scripts-cover-p-of-append
    (equal (scripts-cover-p systems (append cps1 cps2) ver)
           (and (scripts-cover-p systems cps1 ver)
                (scripts-cover-p systems cps2 ver)))
    :induct (len cps1)
    :enable (append
             len))

  (defrule scripts-cover-p-of-singleton
    (equal (scripts-cover-p (list system) cps ver)
           (script-set-in system (resolved-script-set cps ver)))
    :induct (len cps)
    :enable (resolved-script-set
             len))

  (defrule single-script-p-when-scripts-cover-p-of-singleton
    (implies (scripts-cover-p (list system) cps ver)
             (single-script-p cps ver))
    :enable single-script-p
    :disable scripts-cover-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ascii-code-point-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is in the ASCII range,
          that is, at most U+007F."
  (< (code-point-fix cp) #x80)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist ascii-code-point-listp (x)
  :guard (code-point-listp x)
  :short "Check if every code point of a list is in the ASCII range."
  (ascii-code-point-p x)

  ///

  (fty::deffixequiv ascii-code-point-listp
    :args ((x code-point-listp))
    :hints (("Goal"
             :induct (ascii-code-point-listp x)
             :in-theory (enable ascii-code-point-listp)))))

;;;;;;;;;;;;;;;;;;;;

(defsection ascii-is-single-script
  :short "A list of code points in the ASCII range is single-script."
  :long
  (xdoc::topstring
   (xdoc::p
    "The augmented script set of a code point in the ASCII range
     has Latin, or is ALL:
     the letters are Latin
     and the other characters are @('Common').
     So Latin is in the resolved script set of such a list.
     We check the first fact on the 128 code points, for each version."))

  (local
   (define ascii-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (script-set-in (writing-system-script (script-latin))
                    (code-point-augmented-script-set cp ver))
     :hooks (:fix)))

  (local
   (std::deflist ascii-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (ascii-ok x ver)))

  (defrulel ascii-ok-listp-of-ascii-code-points
    (ascii-ok-listp (acl2::integers-from-to 0 #x7F) (version-fix ver))
    :enable version-fix-in-terms-of-version-case
    :disable ascii-ok-listp-of-cons)

  (defrulel script-set-in-latin-when-ascii-code-point-p
    (implies (and (ascii-code-point-p cp)
                  (equal system (writing-system-script (script-latin))))
             (script-set-in system (code-point-augmented-script-set cp ver)))
    :enable (ascii-code-point-p
             ascii-ok)
    :disable (ascii-ok-listp-of-cons
              (:e acl2::integers-from-to))
    :use (:instance ascii-ok-when-member-equal-of-ascii-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (acl2::integers-from-to 0 #x7F))
                    (ver (version-fix ver))))

  (defruled script-set-in-latin-of-resolved-script-set-when-ascii
    (implies (ascii-code-point-listp cps)
             (script-set-in (writing-system-script (script-latin))
                            (resolved-script-set cps ver)))
    :induct (len cps)
    :enable (ascii-code-point-listp
             resolved-script-set
             len))

  (defrule single-script-p-when-ascii-code-point-listp
    (implies (ascii-code-point-listp cps)
             (single-script-p cps ver))
    :enable single-script-p
    :use script-set-in-latin-of-resolved-script-set-when-ascii))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum restriction-level
  :short "Fixtype of the restriction levels."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the six levels of [UTS #39, Section 5.2],
     in their order, from the most restrictive to the least:
     ASCII-Only, Single Script, Highly Restrictive,
     Moderately Restrictive, Minimally Restrictive and Unrestricted.
     The specification numbers them from 1 to 6:
     see @(tsee restriction-level-number).
     See @(tsee restriction-level-qualifies-p)
     for the strings that each level contains."))
  (:ascii-only ())
  (:single-script ())
  (:highly-restrictive ())
  (:moderately-restrictive ())
  (:minimally-restrictive ())
  (:unrestricted ())
  :pred restriction-level-p)

;;;;;;;;;;;;;;;;;;;;

(define restriction-level-number ((level restriction-level-p))
  :returns (number posp :rule-classes (:rewrite :type-prescription))
  :short "The number of a restriction level, from 1 to 6."
  (restriction-level-case level
                          :ascii-only 1
                          :single-script 2
                          :highly-restrictive 3
                          :moderately-restrictive 4
                          :minimally-restrictive 5
                          :unrestricted 6)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define highly-restrictive-cover-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is covered by one of the sets
          that Highly Restrictive allows, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #39, Section 5.2] gives three sets, each in two forms:
     Latin, Han, Hiragana and Katakana,
     or equivalently, Latin and Japanese (@('Jpan'));
     Latin, Han and Bopomofo,
     or equivalently, Latin and Han with Bopomofo (@('Hanb'));
     and Latin, Han and Hangul,
     or equivalently, Latin and Korean (@('Kore')).
     We use the second forms,
     which are those of the logical process
     (see @(see restriction-level-process)).
     The two forms of each set cover the same strings:
     see @(see highly-restrictive-forms)."))
  (or (scripts-cover-p (list (writing-system-script (script-latin))
                             (writing-system-japanese))
                       cps
                       ver)
      (scripts-cover-p (list (writing-system-script (script-latin))
                             (writing-system-han-with-bopomofo))
                       cps
                       ver)
      (scripts-cover-p (list (writing-system-script (script-latin))
                             (writing-system-korean))
                       cps
                       ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection highly-restrictive-forms
  :short "The two forms of each set of scripts of Highly Restrictive
          cover the same strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the equivalence that [UTS #39, Section 5.2] states.
     It holds because an augmented script set
     that is not ALL has @('Jpan')
     exactly when it has Han, Hiragana or Katakana;
     @('Hanb') exactly when it has Han or Bopomofo;
     and @('Kore') exactly when it has Han or Hangul."))

  (defrule scripts-cover-p-of-latin-han-hiragana-katakana
    (equal (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-script (script-han))
                                  (writing-system-script (script-hiragana))
                                  (writing-system-script (script-katakana)))
                            cps
                            ver)
           (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-japanese))
                            cps
                            ver))
    :rule-classes nil
    :induct (len cps)
    :enable (scripts-cover-p
             len
             code-point-augmented-script-set
             script-set-in-japanese-of-augment-script-extensions))

  (defrule scripts-cover-p-of-latin-han-bopomofo
    (equal (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-script (script-han))
                                  (writing-system-script (script-bopomofo)))
                            cps
                            ver)
           (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-han-with-bopomofo))
                            cps
                            ver))
    :rule-classes nil
    :induct (len cps)
    :enable (scripts-cover-p
             len
             code-point-augmented-script-set
             script-set-in-han-with-bopomofo-of-augment-script-extensions))

  (defrule scripts-cover-p-of-latin-han-hangul
    (equal (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-script (script-han))
                                  (writing-system-script (script-hangul)))
                            cps
                            ver)
           (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-korean))
                            cps
                            ver))
    :rule-classes nil
    :induct (len cps)
    :enable (scripts-cover-p
             len
             code-point-augmented-script-set
             script-set-in-korean-of-augment-script-extensions)))

;;;;;;;;;;;;;;;;;;;;

(define latin-and-script-cover-p ((scripts script-listp)
                                  (cps code-point-listp)
                                  (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if Latin and one script of a list,
          other than Latin, Cyrillic and Greek,
          cover a list of code points, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "With the Recommended scripts as the list,
     this is the condition of Moderately Restrictive
     [UTS #39, Section 5.2]:
     the string is covered by Latin and one other Recommended script,
     which is not Cyrillic or Greek."))
  (and (consp scripts)
       (or (and (not (member-equal (script-fix (car scripts))
                                   (list (script-latin)
                                         (script-cyrillic)
                                         (script-greek))))
                (scripts-cover-p
                 (list (writing-system-script (script-latin))
                       (writing-system-script (car scripts)))
                 cps
                 ver))
           (latin-and-script-cover-p (cdr scripts) cps ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define restriction-level-qualifies-p ((level restriction-level-p)
                                       (cps code-point-listp)
                                       (profile range-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points qualifies as a restriction level,
          with an identifier profile, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the definitions of the levels
     [UTS #39, Section 5.2].
     For the levels from 1 to 5,
     each code point must be in the profile.")
   (xdoc::ul
    (xdoc::li
     "ASCII-Only: all the code points are in the ASCII range.")
    (xdoc::li
     "Single Script: the list qualifies as ASCII-Only,
      or is single-script (see @(tsee single-script-p)).")
    (xdoc::li
     "Highly Restrictive: the list qualifies as Single Script,
      or is covered by one of three sets of scripts
      (see @(tsee highly-restrictive-cover-p)).")
    (xdoc::li
     "Moderately Restrictive: the list qualifies as Highly Restrictive,
      or is covered by Latin and one other Recommended script,
      other than Cyrillic and Greek
      (see @(tsee latin-and-script-cover-p)
      and @(tsee recommended-scripts)).")
    (xdoc::li
     "Minimally Restrictive: the code points are in the profile;
      there is no restriction on the scripts.")
    (xdoc::li
     "Unrestricted: there is no restriction."))
   (xdoc::p
    "A list of code points in the ASCII range is single-script
     (see @(see ascii-is-single-script)),
     so the first case of Single Script is part of the second.
     The specification states it all the same, and so do we.
     The levels are nested:
     see @('restriction-level-qualifies-p-when-<=')."))
  (b* ((level (restriction-level-fix level)))
    (restriction-level-case
     level
     :ascii-only (and (code-points-in-ranges-p cps profile)
                      (ascii-code-point-listp cps))
     :single-script (and (code-points-in-ranges-p cps profile)
                         (or (ascii-code-point-listp cps)
                             (single-script-p cps ver)))
     :highly-restrictive (and (code-points-in-ranges-p cps profile)
                              (or (ascii-code-point-listp cps)
                                  (single-script-p cps ver)
                                  (highly-restrictive-cover-p cps ver)))
     :moderately-restrictive (and (code-points-in-ranges-p cps profile)
                                  (or (ascii-code-point-listp cps)
                                      (single-script-p cps ver)
                                      (highly-restrictive-cover-p cps ver)
                                      (latin-and-script-cover-p
                                       (recommended-scripts ver)
                                       cps
                                       ver)))
     :minimally-restrictive (code-points-in-ranges-p cps profile)
     :unrestricted t))
  :hooks (:fix)

  ///

  (defrule restriction-level-qualifies-p-when-<=
    (implies (and (restriction-level-qualifies-p level1 cps profile ver)
                  (<= (restriction-level-number level1)
                      (restriction-level-number level2)))
             (restriction-level-qualifies-p level2 cps profile ver))
    :enable restriction-level-number))

;;;;;;;;;;;;;;;;;;;;

(define detect-restriction-level ((cps code-point-listp)
                                  (profile range-listp)
                                  (ver versionp))
  :returns (level restriction-level-p)
  :short "The restriction level of a list of code points,
          with an identifier profile, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the first level, in the order from 1 to 6,
     that the list qualifies as
     (see @(tsee restriction-level-qualifies-p)).
     Every list qualifies as Unrestricted.
     The theorems below say that the list qualifies as its level
     and as no level before it.")
   (xdoc::p
    "The specification computes the level by a logical process,
     which is @(tsee detect-restriction-level-by-process):
     see @(see restriction-level-process)."))
  (cond ((restriction-level-qualifies-p (restriction-level-ascii-only)
                                        cps profile ver)
         (restriction-level-ascii-only))
        ((restriction-level-qualifies-p (restriction-level-single-script)
                                        cps profile ver)
         (restriction-level-single-script))
        ((restriction-level-qualifies-p (restriction-level-highly-restrictive)
                                        cps profile ver)
         (restriction-level-highly-restrictive))
        ((restriction-level-qualifies-p
          (restriction-level-moderately-restrictive)
          cps profile ver)
         (restriction-level-moderately-restrictive))
        ((restriction-level-qualifies-p
          (restriction-level-minimally-restrictive)
          cps profile ver)
         (restriction-level-minimally-restrictive))
        (t (restriction-level-unrestricted)))
  :hooks (:fix)

  ///

  (defrule restriction-level-qualifies-p-of-detect-restriction-level
    (restriction-level-qualifies-p (detect-restriction-level cps profile ver)
                                   cps profile ver)
    :enable restriction-level-qualifies-p)

  (defrule restriction-level-number-of-detect-restriction-level-<=
    (implies (restriction-level-qualifies-p level cps profile ver)
             (<= (restriction-level-number
                  (detect-restriction-level cps profile ver))
                 (restriction-level-number level)))
    :rule-classes :linear
    :enable (restriction-level-qualifies-p
             restriction-level-number)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ restriction-level-process
  :parents (restriction-level-detection)
  :short "The logical process that computes the restriction level
          of a string."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #39, Section 5.2] says that the restriction level of a string
     is determined by the following logical process:")
   (xdoc::ol
    (xdoc::li
     "If the string has a character outside the identifier profile,
      return Unrestricted.")
    (xdoc::li
     "If no character of the string is above U+007F,
      return ASCII-Only.")
    (xdoc::li
     "Compute the set of script sets (SOSS) of the string:
      the set of the augmented script sets of its characters.")
    (xdoc::li
     "If the SOSS is empty, or the intersection of its entries is not empty,
      return Single Script.")
    (xdoc::li
     "Remove from the SOSS the entries that contain Latin.")
    (xdoc::li
     "If @('{Kore}'), @('{Hanb}') or @('{Jpan}') covers the SOSS,
      return Highly Restrictive.
      A set of scripts covers a SOSS
      when it has an element in common with each entry.")
    (xdoc::li
     "If the intersection of the entries of the SOSS
      contains a Recommended script other than Cyrillic and Greek,
      return Moderately Restrictive.")
    (xdoc::li
     "Otherwise, return Minimally Restrictive."))
   (xdoc::p
    "Here the SOSS is a list with the augmented script set
     of each character, in order (see @(tsee set-of-script-sets)).
     The list may have duplicates, as a set does not;
     no step of the process depends on them.")
   (xdoc::p
    "The theorem @('detect-restriction-level-by-process-correct')
     says that the process computes the levels
     as they are defined (see @(tsee detect-restriction-level)),
     for every string, identifier profile and version.
     The scripts of step 7 include Latin,
     which the definition of Moderately Restrictive leaves out.
     This makes no difference:
     after step 5 no entry of the SOSS contains Latin,
     and after step 4 at least one entry is left,
     so the intersection of the entries does not contain Latin."))
  :order-subtopics t)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist script-set-list
  :short "Fixtype of lists of sets of scripts."
  :elt-type script-set
  :true-listp t
  :elementp-of-nil nil
  :pred script-set-listp)

;;;;;;;;;;;;;;;;;;;;

(define set-of-script-sets ((cps code-point-listp) (ver versionp))
  :returns (sets script-set-listp)
  :parents (restriction-level-process)
  :short "The set of script sets (SOSS) of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the list of the augmented script sets of the code points,
     in order [UTS #39, Section 5.1].
     The specification makes it a set, for efficiency;
     the list stands for that set."))
  (cond ((endp cps) nil)
        (t (cons (code-point-augmented-script-set (car cps) ver)
                 (set-of-script-sets (cdr cps) ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define script-set-list-intersection ((sets script-set-listp))
  :returns (set script-set-p)
  :parents (restriction-level-process)
  :short "The intersection of the sets of scripts of a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "The intersection of no sets is ALL."))
  (cond ((endp sets) (script-set-all))
        (t (script-set-intersect (car sets)
                                 (script-set-list-intersection (cdr sets)))))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define remove-latin-script-sets ((sets script-set-listp))
  :returns (new-sets script-set-listp)
  :parents (restriction-level-process)
  :short "Remove from a list of sets of scripts the sets that contain Latin."
  :long
  (xdoc::topstring
   (xdoc::p
    "ALL contains Latin, so it is removed."))
  (cond ((endp sets) nil)
        ((script-set-in (writing-system-script (script-latin)) (car sets))
         (remove-latin-script-sets (cdr sets)))
        (t (cons (script-set-fix (car sets))
                 (remove-latin-script-sets (cdr sets)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define scripts-cover-sets-p ((systems writing-system-listp)
                              (sets script-set-listp))
  :returns (yes/no booleanp)
  :parents (restriction-level-process)
  :short "Check if a set of scripts covers a list of sets of scripts."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check if the set of scripts, given by a list of its elements,
     has an element in common with each set of the list."))
  (or (endp sets)
      (and (script-set-meets-p systems (car sets))
           (scripts-cover-sets-p systems (cdr sets))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define script-set-in-some-p ((scripts script-listp) (set script-set-p))
  :returns (yes/no booleanp)
  :parents (restriction-level-process)
  :short "Check if a set of scripts contains a script of a list,
          other than Cyrillic and Greek."
  :long
  (xdoc::topstring
   (xdoc::p
    "With the Recommended scripts as the list,
     this is the test of step 7 of the process."))
  (and (consp scripts)
       (or (and (not (member-equal (script-fix (car scripts))
                                   (list (script-cyrillic)
                                         (script-greek))))
                (script-set-in (writing-system-script (car scripts)) set))
           (script-set-in-some-p (cdr scripts) set)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define detect-restriction-level-by-process ((cps code-point-listp)
                                             (profile range-listp)
                                             (ver versionp))
  :returns (level restriction-level-p)
  :parents (restriction-level-process)
  :short "The restriction level of a list of code points,
          with an identifier profile, in a version of Unicode,
          computed by the logical process of the specification."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see restriction-level-process) for the steps."))
  (b* (((unless (code-points-in-ranges-p cps profile))
        (restriction-level-unrestricted))
       ((when (ascii-code-point-listp cps))
        (restriction-level-ascii-only))
       (soss (set-of-script-sets cps ver))
       ((when (or (endp soss)
                  (not (script-set-empty-p
                        (script-set-list-intersection soss)))))
        (restriction-level-single-script))
       (soss (remove-latin-script-sets soss))
       ((when (or (scripts-cover-sets-p (list (writing-system-korean)) soss)
                  (scripts-cover-sets-p
                   (list (writing-system-han-with-bopomofo)) soss)
                  (scripts-cover-sets-p (list (writing-system-japanese)) soss)))
        (restriction-level-highly-restrictive))
       ((when (script-set-in-some-p (recommended-scripts ver)
                                    (script-set-list-intersection soss)))
        (restriction-level-moderately-restrictive)))
    (restriction-level-minimally-restrictive))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection detect-restriction-level-by-process-theorems
  :parents (restriction-level-process)
  :short "The logical process computes the restriction levels."
  :long
  (xdoc::topstring
   (xdoc::p
    "The proof goes through the steps of the process.
     The intersection of the SOSS is the resolved script set.
     After the entries that contain Latin are removed,
     a set of scripts @($S$) covers the SOSS
     exactly when @($S$) with Latin added covers the string;
     and a script is in the intersection of the SOSS
     exactly when that script and Latin cover the string.
     The three sets of step 6, with Latin added,
     are the sets of Highly Restrictive.
     In step 7, Latin and Latin cover a string
     only if it is single-script,
     and so only before step 4 returns."))

  (defrule script-set-list-intersection-of-set-of-script-sets
    (equal (script-set-list-intersection (set-of-script-sets cps ver))
           (resolved-script-set cps ver))
    :induct (len cps)
    :enable (script-set-list-intersection
             set-of-script-sets
             resolved-script-set
             len))

  (defrule consp-of-set-of-script-sets
    (equal (consp (set-of-script-sets cps ver))
           (consp cps))
    :expand (set-of-script-sets cps ver))

  (defrule scripts-cover-sets-p-of-remove-latin-script-sets
    (equal (scripts-cover-sets-p systems
                                 (remove-latin-script-sets
                                  (set-of-script-sets cps ver)))
           (scripts-cover-p (cons (writing-system-script (script-latin))
                                  systems)
                            cps
                            ver))
    :induct (len cps)
    :enable (scripts-cover-sets-p
             remove-latin-script-sets
             set-of-script-sets
             scripts-cover-p
             len))

  (defrule script-set-in-of-intersection-of-remove-latin-script-sets
    (equal (script-set-in system
                          (script-set-list-intersection
                           (remove-latin-script-sets
                            (set-of-script-sets cps ver))))
           (scripts-cover-p (list (writing-system-script (script-latin))
                                  system)
                            cps
                            ver))
    :induct (len cps)
    :enable (script-set-list-intersection
             remove-latin-script-sets
             set-of-script-sets
             scripts-cover-p
             len))

  (defrulel writing-system-script-when-latin
    (implies (equal (script-fix script) (script-latin))
             (equal (writing-system-script script)
                    (writing-system-script (script-latin))))
    :enable writing-system-script)

  (defrulel not-scripts-cover-p-of-latin-and-latin
    (implies (and (not (single-script-p cps ver))
                  (equal systems (list (writing-system-script (script-latin))
                                       (writing-system-script (script-latin)))))
             (not (scripts-cover-p systems cps ver)))
    :enable single-script-p
    :prep-lemmas
    ((defrule lemma
       (equal (scripts-cover-p (list system system) cps ver)
              (scripts-cover-p (list system) cps ver))
       :induct (len cps)
       :enable (scripts-cover-p
                resolved-script-set
                len))))

  (defrule script-set-in-some-p-of-intersection-of-remove-latin-script-sets
    (implies (not (single-script-p cps ver))
             (equal (script-set-in-some-p
                     scripts
                     (script-set-list-intersection
                      (remove-latin-script-sets
                       (set-of-script-sets cps ver))))
                    (latin-and-script-cover-p scripts cps ver)))
    :induct (len scripts)
    :enable (script-set-in-some-p
             latin-and-script-cover-p
             member-equal
             len))

  (defrule detect-restriction-level-by-process-correct
    (equal (detect-restriction-level-by-process cps profile ver)
           (detect-restriction-level cps profile ver))
    :enable (detect-restriction-level-by-process
             detect-restriction-level
             restriction-level-qualifies-p
             highly-restrictive-cover-p
             single-script-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection restriction-level-examples
  :short "Examples of covering and of restriction levels."
  :long
  (xdoc::topstring
   (xdoc::p
    "The strings are the examples of [UTS #39, Sections 5.1 and 5.2],
     and a few more.
     Unless said otherwise,
     the profile is the General Security Profile,
     and the result is the same in each supported version of Unicode.")
   (xdoc::ul
    (xdoc::li
     "@('{Latn, Cyrl}') covers ``Circle'' written with
      the Cyrillic letters U+0421, U+0441 and U+0435
      in place of C, c and e.
      @('{Hira}') does not cover U+3006 U+5207,
      as Section 5.1 says it does, and @('{Hani}') covers it.")
    (xdoc::li
     "``Circle'' and ``Circ1e'' are ASCII-Only.
      ``Circle'' written all in Cyrillic letters
      (U+0421 U+0456 U+0433 U+0441 U+04C0 U+0435)
      is Single Script,
      and so are U+3006 U+5207 and U+306D U+30AC
      (Han, and Hiragana with Katakana).
      ``Circle'' with three Cyrillic letters is Minimally Restrictive.
      ``Circle'' with five mathematical sans-serif letters
      (U+1D5C2 and so on) is Unrestricted:
      those letters are not in the profile;
      with no profile, it is Single Script.")
    (xdoc::li
     "The examples that Section 5.2 gives for Minimally Restrictive,
      ``Omega'', ``TeX'', ``HALF-LIFE'' and ``Toys-R-Us''
      with a Greek or Cyrillic letter, are Minimally Restrictive.")
    (xdoc::li
     "Latin with Hiragana, and Latin with Hangul, is Highly Restrictive.
      Latin with Devanagari (``HTTP'' followed by a Hindi word)
      is Moderately Restrictive,
      and so is a Latin letter followed by
      U+064B ARABIC FATHATAN,
      whose @('Script_Extensions') is Arabic and Syriac.")
    (xdoc::li
     "Latin with Han is Highly Restrictive in Unicode 16.0.0 and 17.0.0,
      and Single Script in Unicode 18.0.0,
      because of the writing system @('Hntl').")
    (xdoc::li
     "Latin with Bopomofo is Highly Restrictive in Unicode 16.0.0.
      In Unicode 17.0.0 and 18.0.0 it is Unrestricted,
      because no Bopomofo character is in the profile;
      with no profile, it is Highly Restrictive.")
    (xdoc::li
     "Unicode Source Code Handling [UTS #55, Section 5.1.2.2]
      gives six identifier chunks,
      and says that all have a restriction level
      greater than Highly Restrictive.
      They do: four are Minimally Restrictive,
      the one of Latin and Devanagari is Moderately Restrictive,
      and @('micro') followed by
      U+15AF CANADIAN SYLLABICS AIVILIK B is Unrestricted."))
   (xdoc::p
    "A list whose one range is from U+0000 to U+10FFFF
     stands for no profile:
     every list qualifies as Minimally Restrictive with it."))

  (defrulel code-point-fix-upper-bound
    (<= (code-point-fix x) #x10FFFF)
    :rule-classes :linear
    :enable (code-point-fix
             code-point-p))

  (defrule restriction-level-qualifies-p-minimally-restrictive-of-all
    (restriction-level-qualifies-p (restriction-level-minimally-restrictive)
                                   cps
                                   (list (range 0 #x10FFFF))
                                   ver)
    :rule-classes nil
    :induct (len cps)
    :enable (restriction-level-qualifies-p
             code-points-in-ranges-p
             code-point-in-range-p
             len))

  (defrulel restriction-level-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (gsp (identifier-allowed-ranges ver))
         (all (list (range 0 #x10FFFF))))
      (and (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-script (script-cyrillic)))
                            '(#x0421 #x0069 #x0072 #x0441 #x006C #x0435)
                            ver)
           (not (scripts-cover-p
                 (list (writing-system-script (script-hiragana)))
                 '(#x3006 #x5207)
                 ver))
           (scripts-cover-p (list (writing-system-script (script-han)))
                            '(#x3006 #x5207)
                            ver)
           (equal (detect-restriction-level
                   '(#x0043 #x0069 #x0072 #x0063 #x006C #x0065) gsp ver)
                  (restriction-level-ascii-only))
           (equal (detect-restriction-level
                   '(#x0043 #x0069 #x0072 #x0063 #x0031 #x0065) gsp ver)
                  (restriction-level-ascii-only))
           (equal (detect-restriction-level
                   '(#x0421 #x0456 #x0433 #x0441 #x04C0 #x0435) gsp ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level '(#x3006 #x5207) gsp ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level '(#x306D #x30AC) gsp ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level
                   '(#x0421 #x0069 #x0072 #x0441 #x006C #x0435) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x0043 #x1D5C2 #x1D5CB #x1D5BC #x1D5C5 #x1D5BE) gsp ver)
                  (restriction-level-unrestricted))
           (equal (detect-restriction-level
                   '(#x0043 #x1D5C2 #x1D5CB #x1D5BC #x1D5C5 #x1D5BE) all ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level
                   '(#x03A9 #x006D #x0065 #x0067 #x0061) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level '(#x0054 #x0065 #x03C7) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x0048 #x03BB #x004C #x0046 #x002D #x004C
                     #x0049 #x0046 #x0045) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x0054 #x006F #x0079 #x0073 #x002D #x042F
                     #x002D #x0055 #x0073) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level '(#x0061 #x3042) gsp ver)
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level '(#x0061 #xD55C) gsp ver)
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level
                   '(#x0048 #x0054 #x0054 #x0050 #x0938 #x0930
                     #x094D #x0935 #x0930) gsp ver)
                  (restriction-level-moderately-restrictive))
           (equal (detect-restriction-level '(#x0061 #x064B) gsp ver)
                  (restriction-level-moderately-restrictive))
           (equal (detect-restriction-level
                   '(#x0421 #x0442 #x0440 #x043E #x043A #x0061) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level '(#x0394 #x0074) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x03BC #x044D #x006F #x0077) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x039C #x0399 #x039A #x03A1 #x0041) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF) gsp ver)
                  (restriction-level-unrestricted))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule restriction-level-examples
    (b* ((gsp (identifier-allowed-ranges ver))
         (all (list (range 0 #x10FFFF))))
      (and (scripts-cover-p (list (writing-system-script (script-latin))
                                  (writing-system-script (script-cyrillic)))
                            '(#x0421 #x0069 #x0072 #x0441 #x006C #x0435)
                            ver)
           (not (scripts-cover-p
                 (list (writing-system-script (script-hiragana)))
                 '(#x3006 #x5207)
                 ver))
           (scripts-cover-p (list (writing-system-script (script-han)))
                            '(#x3006 #x5207)
                            ver)
           (equal (detect-restriction-level
                   '(#x0043 #x0069 #x0072 #x0063 #x006C #x0065) gsp ver)
                  (restriction-level-ascii-only))
           (equal (detect-restriction-level
                   '(#x0043 #x0069 #x0072 #x0063 #x0031 #x0065) gsp ver)
                  (restriction-level-ascii-only))
           (equal (detect-restriction-level
                   '(#x0421 #x0456 #x0433 #x0441 #x04C0 #x0435) gsp ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level '(#x3006 #x5207) gsp ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level '(#x306D #x30AC) gsp ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level
                   '(#x0421 #x0069 #x0072 #x0441 #x006C #x0435) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x0043 #x1D5C2 #x1D5CB #x1D5BC #x1D5C5 #x1D5BE) gsp ver)
                  (restriction-level-unrestricted))
           (equal (detect-restriction-level
                   '(#x0043 #x1D5C2 #x1D5CB #x1D5BC #x1D5C5 #x1D5BE) all ver)
                  (restriction-level-single-script))
           (equal (detect-restriction-level
                   '(#x03A9 #x006D #x0065 #x0067 #x0061) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level '(#x0054 #x0065 #x03C7) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x0048 #x03BB #x004C #x0046 #x002D #x004C
                     #x0049 #x0046 #x0045) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x0054 #x006F #x0079 #x0073 #x002D #x042F
                     #x002D #x0055 #x0073) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level '(#x0061 #x3042) gsp ver)
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level '(#x0061 #xD55C) gsp ver)
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level
                   '(#x0048 #x0054 #x0054 #x0050 #x0938 #x0930
                     #x094D #x0935 #x0930) gsp ver)
                  (restriction-level-moderately-restrictive))
           (equal (detect-restriction-level '(#x0061 #x064B) gsp ver)
                  (restriction-level-moderately-restrictive))
           (equal (detect-restriction-level
                   '(#x0421 #x0442 #x0440 #x043E #x043A #x0061) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level '(#x0394 #x0074) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x03BC #x044D #x006F #x0077) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x039C #x0399 #x039A #x03A1 #x0041) gsp ver)
                  (restriction-level-minimally-restrictive))
           (equal (detect-restriction-level
                   '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF) gsp ver)
                  (restriction-level-unrestricted))))
    :rule-classes nil
    :use restriction-level-examples-at-version-fix)

  (defrule restriction-level-version-examples
    (b* ((gsp16 (identifier-allowed-ranges (version-v16.0.0)))
         (gsp17 (identifier-allowed-ranges (version-v17.0.0)))
         (gsp18 (identifier-allowed-ranges (version-v18.0.0)))
         (all (list (range 0 #x10FFFF))))
      (and (equal (detect-restriction-level '(#x0061 #x6F22) gsp16
                                            (version-v16.0.0))
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level '(#x0061 #x6F22) gsp17
                                            (version-v17.0.0))
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level '(#x0061 #x6F22) gsp18
                                            (version-v18.0.0))
                  (restriction-level-single-script))
           (equal (detect-restriction-level '(#x0061 #x3105) gsp16
                                            (version-v16.0.0))
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level '(#x0061 #x3105) gsp17
                                            (version-v17.0.0))
                  (restriction-level-unrestricted))
           (equal (detect-restriction-level '(#x0061 #x3105) gsp18
                                            (version-v18.0.0))
                  (restriction-level-unrestricted))
           (equal (detect-restriction-level '(#x0061 #x3105) all
                                            (version-v17.0.0))
                  (restriction-level-highly-restrictive))
           (equal (detect-restriction-level '(#x0061 #x3105) all
                                            (version-v18.0.0))
                  (restriction-level-highly-restrictive))))
    :rule-classes nil))
