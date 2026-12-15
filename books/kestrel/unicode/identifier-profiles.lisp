; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "identifier-syntax")
(include-book "xid")
(include-book "id")
(include-book "id-compat-math")
(include-book "default-ignorable")
(include-book "range-operations")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ identifier-profiles
  :parents (unicode)
  :short "The lexical classes of the default identifiers of [UAX #31],
          and its profiles for them."
  :long
  (xdoc::topstring
   (xdoc::p
    "The identifier syntax of [UAX #31, UAX31-D1]
     has three lexical classes of code points,
     @('Start'), @('Continue') and @('Medial')
     (see @(see identifier-syntax)).
     To meet requirement UAX31-R1, a language either
     takes the properties @('XID_Start') and @('XID_Continue')
     as @('Start') and @('Continue') and leaves @('Medial') empty
     [UAX #31, UAX31-R1-1],
     or it uses a profile, which says exactly
     which code points it adds to the three classes or removes from them
     [UAX #31, UAX31-R1-2].")
   (xdoc::p
    "Here are the classes of the first choice
     (@(tsee default-identifier-classes)),
     the two operations that make a profile
     (@(tsee identifier-classes-add)
     and @(tsee identifier-classes-remove)),
     and the profiles that [UAX #31] gives by name or by table:")
   (xdoc::ul
    (xdoc::li
     "The properties @('ID_Start') and @('ID_Continue')
      in place of the default ones [UAX #31, UAX31-R1-2]:
      see @(tsee id-identifier-classes).")
    (xdoc::li
     "The optional characters of [UAX #31, Section 2.4, Tables 3, 3a and 3b],
      for identifiers that are closer to the words of natural languages:
      see @(tsee optional-characters-profile).")
    (xdoc::li
     "The Mathematical Compatibility Notation Profile
      [UAX #31, Section 7.1]:
      see @(tsee mathematical-compatibility-notation-profile).")
    (xdoc::li
     "The Default Ignorable Exclusion Profile [UAX #31, Section 7.3]:
      see @(tsee default-ignorable-exclusion-profile)."))
   (xdoc::p
    "A profile is a function from classes to classes,
     so profiles can be applied one after the other.
     The Emoji Profile [UAX #31, Section 7.2] is not here:
     it adds sequences of code points to the classes,
     and the classes here are sets of code points.")
   (xdoc::p
    "An identifier of a version of Unicode
     is one of every later version
     [UAX #31, UAX31-R1b], among the supported versions,
     for the default classes and for each profile here
     applied to them:
     see @(see identifier-profiles-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define default-identifier-classes ((ver versionp))
  :returns (classes identifier-classes-p)
  :short "The lexical classes of the default identifiers
          [UAX #31, UAX31-R1-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Start') is the property @('XID_Start'),
     @('Continue') is the property @('XID_Continue'),
     and @('Medial') is empty.
     The identifiers of these classes are those of
     @(tsee xid-identifier-p)."))
  (make-identifier-classes :start (xid-start-ranges ver)
                           :continue (xid-continue-ranges ver)
                           :medial nil)
  :hooks (:fix)

  ///

  (defruled code-points-in-ranges-p-of-xid-continue-ranges
    (equal (code-points-in-ranges-p cps (xid-continue-ranges ver))
           (xid-continue-listp cps ver))
    :induct t
    :enable (xid-continue-listp
             xid-continue-p))

  (defrule identifier-syntax-p-of-default-identifier-classes
    (equal (identifier-syntax-p cps (default-identifier-classes ver))
           (xid-identifier-p cps ver))
    :enable (identifier-syntax-p-when-no-medial
             code-points-in-ranges-p-of-xid-continue-ranges
             xid-identifier-p
             xid-start-p)))

;;;;;;;;;;;;;;;;;;;;

(define id-identifier-classes ((ver versionp))
  :returns (classes identifier-classes-p)
  :short "The lexical classes of the identifiers
          of the properties @('ID_Start') and @('ID_Continue'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, UAX31-R1-2] gives this as a profile
     of the default identifiers, for backward compatibility:
     the two properties take the place of
     @('XID_Start') and @('XID_Continue').
     @('Medial') is empty.
     The identifiers of these classes are those of
     @(tsee id-identifier-p)."))
  (make-identifier-classes :start (id-start-ranges ver)
                           :continue (id-continue-ranges ver)
                           :medial nil)
  :hooks (:fix)

  ///

  (defruled code-points-in-ranges-p-of-id-continue-ranges
    (equal (code-points-in-ranges-p cps (id-continue-ranges ver))
           (id-continue-listp cps ver))
    :induct t
    :enable (id-continue-listp
             id-continue-p))

  (defrule identifier-syntax-p-of-id-identifier-classes
    (equal (identifier-syntax-p cps (id-identifier-classes ver))
           (id-identifier-p cps ver))
    :enable (identifier-syntax-p-when-no-medial
             code-points-in-ranges-p-of-id-continue-ranges
             id-identifier-p
             id-start-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define identifier-classes-add ((classes identifier-classes-p)
                                (start range-listp)
                                (continue range-listp)
                                (medial range-listp))
  :returns (new-classes identifier-classes-p)
  :short "Add code points to lexical classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "A profile is specified by the code points
     that it adds to @('Start'), @('Continue') and @('Medial')
     and by those that it removes from them
     [UAX #31, UAX31-R1-2].
     This function adds a set of code points to each class;
     any of the three sets can be empty.
     It does not add to @('Continue') what it adds to @('Start'):
     a profile in which a code point can start an identifier
     and can also continue one passes the code point in both sets.")
   (xdoc::p
    "Adding code points takes no identifier away:
     see the theorem @('identifier-syntax-p-of-identifier-classes-add')."))
  (b* (((identifier-classes classes) classes))
    (make-identifier-classes
     :start (ranges-union classes.start start)
     :continue (ranges-union classes.continue continue)
     :medial (ranges-union classes.medial medial)))
  :hooks (:fix)

  ///

  (defrulel identifier-continuation-p-of-ranges-union
    (implies (identifier-continuation-p cps continue medial)
             (identifier-continuation-p cps
                                        (ranges-union continue continue+)
                                        (ranges-union medial medial+)))
    :induct (identifier-continuation-p cps continue medial)
    :enable identifier-continuation-p)

  (defrule identifier-syntax-p-of-identifier-classes-add
    (implies (identifier-syntax-p cps classes)
             (identifier-syntax-p
              cps (identifier-classes-add classes start continue medial)))
    :enable identifier-syntax-p))

;;;;;;;;;;;;;;;;;;;;

(define identifier-classes-remove ((classes identifier-classes-p)
                                   (start range-listp)
                                   (continue range-listp)
                                   (medial range-listp))
  :returns (new-classes identifier-classes-p)
  :short "Remove code points from lexical classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the other operation that specifies a profile
     [UAX #31, UAX31-R1-2]: see @(tsee identifier-classes-add).
     It removes a set of code points from each class;
     any of the three sets can be empty.")
   (xdoc::p
    "Removing code points adds no identifier:
     see the theorem
     @('identifier-syntax-p-when-of-identifier-classes-remove')."))
  (b* (((identifier-classes classes) classes))
    (make-identifier-classes
     :start (ranges-difference classes.start start)
     :continue (ranges-difference classes.continue continue)
     :medial (ranges-difference classes.medial medial)))
  :hooks (:fix)

  ///

  (defrulel identifier-continuation-p-when-of-ranges-difference
    (implies (identifier-continuation-p cps
                                        (ranges-difference continue continue-)
                                        (ranges-difference medial medial-))
             (identifier-continuation-p cps continue medial))
    :induct (identifier-continuation-p cps continue medial)
    :enable identifier-continuation-p)

  (defruled identifier-syntax-p-when-of-identifier-classes-remove
    (implies (identifier-syntax-p
              cps (identifier-classes-remove classes start continue medial))
             (identifier-syntax-p cps classes))
    :enable identifier-syntax-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define optional-start-ranges ()
  :returns (ranges range-listp)
  :short "The optional characters for @('Start')
          [UAX #31, Section 2.4, Table 3], as a list of ranges."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are U+0024 DOLLAR SIGN and U+005F LOW LINE:
     see @(tsee optional-start-p)."))
  (list (range #x0024 #x0024)
        (range #x005F #x005F))

  ///

  (defrule code-point-in-ranges-p-of-optional-start-ranges
    (equal (code-point-in-ranges-p cp (optional-start-ranges))
           (optional-start-p cp))
    :enable (optional-start-p
             code-point-in-range-p
             code-point-fix))

  (in-theory (disable (:e optional-start-ranges))))

;;;;;;;;;;;;;;;;;;;;

(define optional-medial-ranges ()
  :returns (ranges range-listp)
  :short "The optional characters for @('Medial')
          [UAX #31, Section 2.4, Table 3a], as a list of ranges."
  (list (range #x0027 #x0027)   ; APOSTROPHE
        (range #x002D #x002E)   ; HYPHEN-MINUS and FULL STOP
        (range #x003A #x003A)   ; COLON
        (range #x058A #x058A)   ; ARMENIAN HYPHEN
        (range #x05F4 #x05F4)   ; HEBREW PUNCTUATION GERSHAYIM
        (range #x0F0B #x0F0B)   ; TIBETAN MARK INTERSYLLABIC TSHEG
        (range #x2010 #x2010)   ; HYPHEN
        (range #x2019 #x2019)   ; RIGHT SINGLE QUOTATION MARK
        (range #x2027 #x2027)   ; HYPHENATION POINT
        (range #x30A0 #x30A0))  ; KATAKANA-HIRAGANA DOUBLE HYPHEN

  ///

  (in-theory (disable (:e optional-medial-ranges))))

;;;;;;;;;;;;;;;;;;;;

(define optional-medial-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is one of the optional characters
          for the middle of an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 2.4, Table 3a] lists eleven code points
     as the optional characters for @('Medial'),
     which is the class of the code points
     that can stand between two parts of an identifier:
     U+0027 APOSTROPHE, U+002D HYPHEN-MINUS, U+002E FULL STOP,
     U+003A COLON, U+058A ARMENIAN HYPHEN,
     U+05F4 HEBREW PUNCTUATION GERSHAYIM,
     U+0F0B TIBETAN MARK INTERSYLLABIC TSHEG, U+2010 HYPHEN,
     U+2019 RIGHT SINGLE QUOTATION MARK, U+2027 HYPHENATION POINT
     and U+30A0 KATAKANA-HIRAGANA DOUBLE HYPHEN.
     A profile for identifiers that are closer to
     the words of natural languages allows them.")
   (xdoc::p
    "[UAX #31, UAX31-R1] notes that the code points of @('Medial')
     must not be in @('Start') or in @('Continue').
     None of the eleven has @('XID_Continue') or @('ID_Continue'),
     in any supported version, and none is in the two other tables:
     see @(see optional-characters-theorems).")
   (xdoc::p
    "Under the three tables, [UAX #31, Section 2.4]
     gives their characters again in the notation for sets.
     For this table that notation has a twelfth character,
     U+30FB KATAKANA MIDDLE DOT, which the table does not have,
     in the revisions of the annex for the supported versions.
     We follow the table.
     U+30FB has @('XID_Continue') in the supported versions,
     so it could not be in @('Medial') with the default classes:
     see the theorem @('optional-medial-p-of-u+30fb-example')."))
  (code-point-in-ranges-p cp (optional-medial-ranges))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define optional-continue-ranges ()
  :returns (ranges range-listp)
  :short "The optional characters for @('Continue')
          [UAX #31, Section 2.4, Table 3b], as a list of ranges."
  (list (range #x05F3 #x05F3)) ; HEBREW PUNCTUATION GERESH

  ///

  (in-theory (disable (:e optional-continue-ranges))))

;;;;;;;;;;;;;;;;;;;;

(define optional-continue-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is the optional character
          for the continuation of an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 2.4, Table 3b] lists one code point,
     U+05F3 HEBREW PUNCTUATION GERESH,
     as the optional character for @('Continue'):
     it can also be the last character of an identifier.
     It does not have @('XID_Continue'), in any supported version."))
  (code-point-in-ranges-p cp (optional-continue-ranges))
  :hooks (:fix)

  ///

  (defruled optional-continue-p-alt-def
    (equal (optional-continue-p cp)
           (equal (code-point-fix cp) #x05F3))
    :enable (optional-continue-ranges
             code-point-in-range-p)))

;;;;;;;;;;;;;;;;;;;;

(define optional-characters-profile ((classes identifier-classes-p))
  :returns (new-classes identifier-classes-p)
  :short "The profile that allows the optional characters
          of [UAX #31, Section 2.4, Tables 3, 3a and 3b]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 2.4] says that a profile
     for identifiers that are closer to the words of natural languages
     should allow the characters of the three tables.
     [UAX #31, UAX31-R1-2] gives the form of such a profile:
     the characters of Table 3 are added to @('Start'),
     @('Continue') has @('Start') and the characters of Table 3b,
     and the characters of Table 3a are added to @('Medial').
     So this function adds the characters of Table 3
     to @('Continue') as well.")
   (xdoc::p
    "[UAX #31] lets a profile take some of the characters of each table.
     This function takes all of them;
     a profile that takes fewer is made with
     @(tsee identifier-classes-add)."))
  (identifier-classes-add classes
                          (optional-start-ranges)
                          (ranges-union (optional-start-ranges)
                                        (optional-continue-ranges))
                          (optional-medial-ranges))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection optional-characters-theorems
  :short "The optional characters for the middle of an identifier
          are not in the classes that start or continue one."
  :long
  (xdoc::topstring
   (xdoc::p
    "No code point of [UAX #31, Section 2.4, Table 3a]
     has @('ID_Continue') or @('XID_Continue'),
     in any supported version,
     and none is in Table 3 or in Table 3b.
     So in the profile that allows the optional characters,
     applied to the default classes,
     @('Medial') has no code point of @('Start') or of @('Continue'),
     as [UAX #31, UAX31-R1] asks.
     The character of Table 3b does not have
     @('ID_Continue') or @('XID_Continue') either.
     These are proved by evaluation on the tables, for each version."))

  (defrulel optional-ranges-disjoint-from-id-continue-ranges
    (and (ranges-disjoint-from-ranges-p (optional-medial-ranges)
                                        (id-continue-ranges ver))
         (ranges-disjoint-from-ranges-p (optional-continue-ranges)
                                        (id-continue-ranges ver)))
    :enable (id-continue-ranges
             (:e optional-medial-ranges)
             (:e optional-continue-ranges)))

  (defrule not-id-continue-p-when-optional-medial-p
    (implies (optional-medial-p cp)
             (not (id-continue-p cp ver)))
    :enable (optional-medial-p
             id-continue-p
             not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p))

  (defrule not-xid-continue-p-when-optional-medial-p
    (implies (optional-medial-p cp)
             (not (xid-continue-p cp ver)))
    :disable id-continue-p-when-xid-continue-p
    :use id-continue-p-when-xid-continue-p)

  (defrule not-id-continue-p-when-optional-continue-p
    (implies (optional-continue-p cp)
             (not (id-continue-p cp ver)))
    :enable (optional-continue-p
             id-continue-p
             not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p))

  (defrule not-xid-continue-p-when-optional-continue-p
    (implies (optional-continue-p cp)
             (not (xid-continue-p cp ver)))
    :disable id-continue-p-when-xid-continue-p
    :use id-continue-p-when-xid-continue-p)

  (defrulel optional-medial-ranges-disjoint-from-other-optional-ranges
    (and (ranges-disjoint-from-ranges-p (optional-medial-ranges)
                                        (optional-start-ranges))
         (ranges-disjoint-from-ranges-p (optional-medial-ranges)
                                        (optional-continue-ranges)))
    :enable ((:e optional-start-ranges)
             (:e optional-medial-ranges)
             (:e optional-continue-ranges)))

  (defrule optional-medial-p-disjoint-from-other-optional-characters
    (implies (optional-medial-p cp)
             (and (not (optional-start-p cp))
                  (not (optional-continue-p cp))))
    :enable (optional-medial-p
             optional-continue-p
             not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p)
    :disable code-point-in-ranges-p-of-optional-start-ranges
    :use code-point-in-ranges-p-of-optional-start-ranges)

  (defrule medial-of-optional-characters-profile-of-default-identifier-classes
    (b* (((identifier-classes classes)
          (optional-characters-profile (default-identifier-classes ver))))
      (and (ranges-disjoint-from-ranges-p classes.medial classes.start)
           (ranges-disjoint-from-ranges-p classes.medial classes.continue)
           (ranges-within-ranges-p classes.start classes.continue)))
    :rule-classes nil
    :enable (optional-characters-profile
             identifier-classes-add
             default-identifier-classes
             xid-start-ranges
             xid-continue-ranges
             (:e optional-start-ranges)
             (:e optional-medial-ranges)
             (:e optional-continue-ranges)))

  (defrule optional-medial-p-of-u+30fb-example
    (and (not (optional-medial-p #x30FB))
         (xid-continue-p #x30FB ver)
         (not (xid-start-p #x30FB ver)))
    :rule-classes nil
    :enable (xid-continue-p
             xid-continue-ranges
             xid-start-p
             xid-start-ranges)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define mathematical-compatibility-notation-profile
  ((classes identifier-classes-p) (ver versionp))
  :returns (new-classes identifier-classes-p)
  :short "The Mathematical Compatibility Notation Profile
          [UAX #31, Section 7.1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The profile adds the code points of
     the @('ID_Compat_Math_Start') property to @('Start')
     and those of the @('ID_Compat_Math_Continue') property
     to @('Continue') (see @(see id-compat-math)).
     The second property includes the first.
     With it, an identifier can have characters such as
     U+2207 NABLA and U+00B2 SUPERSCRIPT TWO:
     see @(see identifier-profile-examples).")
   (xdoc::p
    "[UAX #31, Section 7.1] goes with a profile for the characters of syntax:
     see @(see whitespace-and-syntax)."))
  (identifier-classes-add classes
                          (id-compat-math-start-ranges ver)
                          (id-compat-math-continue-ranges ver)
                          nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define default-ignorable-exclusion-profile
  ((classes identifier-classes-p) (ver versionp))
  :returns (new-classes identifier-classes-p)
  :short "The Default Ignorable Exclusion Profile
          [UAX #31, Section 7.3], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The profile removes the code points that have
     the @('Default_Ignorable_Code_Point') property
     from @('Start') and from @('Continue')
     (see @(see default-ignorable)).
     These code points usually have no visible effect,
     which makes them a way to write
     two identifiers that look the same
     [UAX #31, Section 2.3].")
   (xdoc::p
    "Of the default classes it removes
     four code points of @('XID_Start'), which are fillers of Hangul,
     and 269 of @('XID_Continue'),
     among them U+200D ZERO WIDTH JOINER and the variation selectors:
     see the theorem
     @('default-ignorable-exclusion-profile-of-default-identifier-classes')."))
  (identifier-classes-remove classes
                             (default-ignorable-ranges ver)
                             (default-ignorable-ranges ver)
                             nil)
  :hooks (:fix)

  ///

  (defrule default-ignorable-exclusion-profile-of-default-identifier-classes
    (b* (((identifier-classes default) (default-identifier-classes ver))
         ((identifier-classes excluded)
          (default-ignorable-exclusion-profile default ver)))
      (and (equal (ranges-difference default.start excluded.start)
                  (list (range #x115F #x1160)   ; HANGUL CHOSEONG FILLER
                                                ; and HANGUL JUNGSEONG FILLER
                        (range #x3164 #x3164)   ; HANGUL FILLER
                        (range #xFFA0 #xFFA0))) ; HALFWIDTH HANGUL FILLER
           (equal (range-list-size
                   (ranges-difference default.continue excluded.continue))
                  269)))
    :rule-classes nil
    :enable (identifier-classes-remove
             default-identifier-classes
             xid-start-ranges
             xid-continue-ranges
             default-ignorable-ranges)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-profiles-across-versions
  :short "An identifier of a version of Unicode is an identifier
          of every later version, for the default classes
          and for each profile here applied to them."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is requirement UAX31-R1b of [UAX #31], Stable Identifiers,
     for the supported versions, in the order of @(tsee version<=).
     For the default classes, and for the classes of
     @('ID_Start') and @('ID_Continue'),
     the Unicode Standard promises it
     [Stability, Property Value Stability]:
     see @('xid-identifier-p-of-later-version')
     and @('id-identifier-p-of-later-version').")
   (xdoc::p
    "With a profile, [UAX #31, UAX31-R1b] leaves it to the language
     to keep its identifiers stable.
     The theorems here say that, in the supported versions,
     the three profiles need no such care.
     The optional characters are the same in every version.
     The properties of the mathematical profile
     are the same in the supported versions.
     So is @('Default_Ignorable_Code_Point'),
     which the Unicode Standard does not promise to keep stable
     [UAX #31, Section 2.3]:
     the theorem for the profile that excludes its code points
     is checked again when a version is added.")
   (xdoc::p
    "Each theorem is proved by evaluation on the tables,
     for each pair of versions,
     with the theorem
     @('identifier-syntax-p-when-identifier-classes-within-p').
     The theorems are disabled by default:
     they have a version in their hypotheses
     that is not in their conclusions."))

  (defrulel optional-characters-profile-within-that-of-later-version
    (implies (version<= ver1 ver2)
             (identifier-classes-within-p
              (optional-characters-profile (default-identifier-classes ver1))
              (optional-characters-profile
               (default-identifier-classes ver2))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             optional-characters-profile
             identifier-classes-add
             identifier-classes-within-p
             default-identifier-classes
             xid-start-ranges
             xid-continue-ranges
             (:e optional-start-ranges)
             (:e optional-medial-ranges)
             (:e optional-continue-ranges)))

  (defruled identifier-syntax-p-of-optional-characters-profile-of-later-version
    (implies (and (version<= ver1 ver2)
                  (identifier-syntax-p
                   cps
                   (optional-characters-profile
                    (default-identifier-classes ver1))))
             (identifier-syntax-p
              cps
              (optional-characters-profile
               (default-identifier-classes ver2))))
    :enable identifier-syntax-p-when-identifier-classes-within-p)

  (defrulel mathematical-profile-within-that-of-later-version
    (implies (version<= ver1 ver2)
             (identifier-classes-within-p
              (mathematical-compatibility-notation-profile
               (default-identifier-classes ver1) ver1)
              (mathematical-compatibility-notation-profile
               (default-identifier-classes ver2) ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             mathematical-compatibility-notation-profile
             identifier-classes-add
             identifier-classes-within-p
             default-identifier-classes
             xid-start-ranges
             xid-continue-ranges
             id-compat-math-start-ranges
             id-compat-math-continue-ranges))

  (defruled identifier-syntax-p-of-mathematical-profile-of-later-version
    (implies (and (version<= ver1 ver2)
                  (identifier-syntax-p
                   cps
                   (mathematical-compatibility-notation-profile
                    (default-identifier-classes ver1) ver1)))
             (identifier-syntax-p
              cps
              (mathematical-compatibility-notation-profile
               (default-identifier-classes ver2) ver2)))
    :enable identifier-syntax-p-when-identifier-classes-within-p)

  (defrulel default-ignorable-exclusion-profile-within-that-of-later-version
    (implies (version<= ver1 ver2)
             (identifier-classes-within-p
              (default-ignorable-exclusion-profile
                (default-identifier-classes ver1) ver1)
              (default-ignorable-exclusion-profile
                (default-identifier-classes ver2) ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             default-ignorable-exclusion-profile
             identifier-classes-remove
             identifier-classes-within-p
             default-identifier-classes
             xid-start-ranges
             xid-continue-ranges
             default-ignorable-ranges))

  (defruled
    identifier-syntax-p-of-default-ignorable-exclusion-profile-of-later-version
    (implies (and (version<= ver1 ver2)
                  (identifier-syntax-p
                   cps
                   (default-ignorable-exclusion-profile
                     (default-identifier-classes ver1) ver1)))
             (identifier-syntax-p
              cps
              (default-ignorable-exclusion-profile
                (default-identifier-classes ver2) ver2)))
    :enable identifier-syntax-p-when-identifier-classes-within-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-profile-examples
  :short "Examples of identifiers with the default classes
          and with the profiles."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     In each, the profile is applied to the default classes
     (see @(tsee default-identifier-classes)).")
   (xdoc::ul
    (xdoc::li
     "@('can't'), with U+0027 APOSTROPHE, and @('x-y'),
      with U+002D HYPHEN-MINUS, are identifiers
      with the profile of the optional characters,
      and not with the default classes.
      With that profile, @('x--y'), @('x-') and @('-x') are not identifiers:
      a medial character is followed by a character of @('Continue'),
      and it does not start an identifier.
      @('_x') and @('$x') are identifiers with that profile.
      With the default classes neither is one:
      U+005F LOW LINE has @('XID_Continue') and not @('XID_Start'),
      and U+0024 DOLLAR SIGN has neither.")
    (xdoc::li
     "U+2207 NABLA followed by @('f'),
      and @('x') followed by U+00B2 SUPERSCRIPT TWO,
      are identifiers with the mathematical profile,
      and not with the default classes.")
    (xdoc::li
     "@('a'), U+200D ZERO WIDTH JOINER, @('b')
      is an identifier with the default classes,
      and not with the profile that excludes
      the default ignorable code points.
      It is the same for the list that consists of U+3164 HANGUL FILLER.")))

  (defrulel identifier-profile-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (default (default-identifier-classes ver))
         (optional (optional-characters-profile default))
         (math (mathematical-compatibility-notation-profile default ver))
         (excluded (default-ignorable-exclusion-profile default ver))
         (cant '(#x0063 #x0061 #x006E #x0027 #x0074))
         (x-y '(#x0078 #x002D #x0079))
         (x--y '(#x0078 #x002D #x002D #x0079))
         (x- '(#x0078 #x002D))
         (-x '(#x002D #x0078))
         (_x '(#x005F #x0078))
         ($x '(#x0024 #x0078))
         (nabla-f '(#x2207 #x0066))
         (x-squared '(#x0078 #x00B2))
         (a-zwj-b '(#x0061 #x200D #x0062))
         (filler '(#x3164)))
      (and (identifier-syntax-p cant optional)
           (not (identifier-syntax-p cant default))
           (identifier-syntax-p x-y optional)
           (not (identifier-syntax-p x-y default))
           (not (identifier-syntax-p x--y optional))
           (not (identifier-syntax-p x- optional))
           (not (identifier-syntax-p -x optional))
           (identifier-syntax-p _x optional)
           (not (identifier-syntax-p _x default))
           (identifier-syntax-p $x optional)
           (not (identifier-syntax-p $x default))
           (identifier-syntax-p nabla-f math)
           (not (identifier-syntax-p nabla-f default))
           (identifier-syntax-p x-squared math)
           (not (identifier-syntax-p x-squared default))
           (identifier-syntax-p a-zwj-b default)
           (not (identifier-syntax-p a-zwj-b excluded))
           (identifier-syntax-p filler default)
           (not (identifier-syntax-p filler excluded))))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             (:e optional-start-ranges)
             (:e optional-medial-ranges)
             (:e optional-continue-ranges)))

  (defrule identifier-profile-examples
    (b* ((default (default-identifier-classes ver))
         (optional (optional-characters-profile default))
         (math (mathematical-compatibility-notation-profile default ver))
         (excluded (default-ignorable-exclusion-profile default ver))
         (cant '(#x0063 #x0061 #x006E #x0027 #x0074))
         (x-y '(#x0078 #x002D #x0079))
         (x--y '(#x0078 #x002D #x002D #x0079))
         (x- '(#x0078 #x002D))
         (-x '(#x002D #x0078))
         (_x '(#x005F #x0078))
         ($x '(#x0024 #x0078))
         (nabla-f '(#x2207 #x0066))
         (x-squared '(#x0078 #x00B2))
         (a-zwj-b '(#x0061 #x200D #x0062))
         (filler '(#x3164)))
      (and (identifier-syntax-p cant optional)
           (not (identifier-syntax-p cant default))
           (identifier-syntax-p x-y optional)
           (not (identifier-syntax-p x-y default))
           (not (identifier-syntax-p x--y optional))
           (not (identifier-syntax-p x- optional))
           (not (identifier-syntax-p -x optional))
           (identifier-syntax-p _x optional)
           (not (identifier-syntax-p _x default))
           (identifier-syntax-p $x optional)
           (not (identifier-syntax-p $x default))
           (identifier-syntax-p nabla-f math)
           (not (identifier-syntax-p nabla-f default))
           (identifier-syntax-p x-squared math)
           (not (identifier-syntax-p x-squared default))
           (identifier-syntax-p a-zwj-b default)
           (not (identifier-syntax-p a-zwj-b excluded))
           (identifier-syntax-p filler default)
           (not (identifier-syntax-p filler excluded))))
    :rule-classes nil
    :disable identifier-syntax-p-of-default-identifier-classes
    :use identifier-profile-examples-at-version-fix))
