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
(include-book "pattern-white-space")
(include-book "pattern-syntax")
(include-book "noncharacters")
(include-book "general-category")
(include-book "range-operations")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ immutable-identifiers
  :parents (unicode)
  :short "The immutable identifiers of [UAX #31, Section 3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The default identifiers of [UAX #31] grow
     with each version of Unicode,
     as characters are added (see @(see identifier-profiles)).
     A parser that was written for a version
     does not recognize the identifiers
     that use the characters of a later one.
     The immutable identifiers are for a language
     that cannot change its definition of identifiers
     from a version to the next.
     They turn the definition around:
     a small set of code points is kept out,
     and every other code point is allowed,
     also the code points that are not assigned yet.")
   (xdoc::p
    "[UAX #31, UAX31-R2-1] defines an immutable identifier
     as a string that is not empty and that has no character
     with @('Pattern_White_Space'), with @('Pattern_Syntax'),
     with the @('General_Category') @('Co') (@('Private_Use')),
     @('Cs') (@('Surrogate')) or @('Cc') (@('Control')),
     or with @('Noncharacter_Code_Point').
     These are the same code points in all the supported versions,
     so the immutable identifiers are the same
     (see @(see immutable-identifiers-across-versions)):
     971,700 code points are allowed and 142,412 are not.")
   (xdoc::p
    "Every default identifier is an immutable identifier,
     and so is every identifier of
     @('ID_Start') and @('ID_Continue'):
     see @(see immutable-and-default-identifiers).
     The other way round, 809,619 code points are allowed
     in immutable identifiers and do not have @('XID_Continue')
     in Unicode 18.0.0.")
   (xdoc::p
    "A language can also use a profile [UAX #31, UAX31-R2-2],
     which adds code points to the allowed ones or removes some;
     the allowed code points are given as lexical classes
     so that the operations on classes apply
     (see @(tsee immutable-identifier-classes)).")
   (xdoc::p
    "[UAX #31, Section 3] compares the immutable identifiers
     and the default identifiers with the names of XML:
     see @(see xml-name-characters)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define immutable-identifier-code-point-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is allowed in an immutable identifier
          [UAX #31, UAX31-R2-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code point is allowed if it has none of these:
     the @('Pattern_White_Space') property;
     the @('Pattern_Syntax') property;
     the @('General_Category')
     @('Co') (@('Private_Use')), @('Cs') (@('Surrogate'))
     or @('Cc') (@('Control'));
     the @('Noncharacter_Code_Point') property.
     A code point that is not assigned is allowed,
     unless it has @('Pattern_Syntax') or is a noncharacter."))
  (b* ((gc (code-point-general-category cp ver)))
    (and (not (pattern-white-space-p cp ver))
         (not (pattern-syntax-p cp ver))
         (not (general-category-case gc :private-use))
         (not (general-category-case gc :surrogate))
         (not (general-category-case gc :control))
         (not (noncharacter-p cp ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist immutable-identifier-code-point-listp (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if all the code points of a list
          are allowed in an immutable identifier,
          in a version of Unicode."
  (immutable-identifier-code-point-p x ver)

  ///

  (fty::deffixequiv immutable-identifier-code-point-listp
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (immutable-identifier-code-point-listp x ver)
             :in-theory (enable immutable-identifier-code-point-listp)))))

;;;;;;;;;;;;;;;;;;;;

(define immutable-identifier-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an immutable identifier
          [UAX #31, UAX31-R2-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list is not empty,
     and each of its code points is allowed
     (see @(tsee immutable-identifier-code-point-p)).
     The first code point is under the same condition as the others:
     a list of digits is an immutable identifier."))
  (and (consp cps)
       (immutable-identifier-code-point-listp cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define immutable-identifier-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that are allowed in an immutable identifier,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are all the code points,
     without those of the properties and categories
     that [UAX #31, UAX31-R2-1] lists
     (see @(tsee immutable-identifier-code-point-p))."))
  (ranges-complement
   (ranges-union
    (pattern-white-space-ranges ver)
    (ranges-union
     (pattern-syntax-ranges ver)
     (ranges-union
      (general-category-ranges (general-category-private-use) ver)
      (ranges-union
       (general-category-ranges (general-category-surrogate) ver)
       (ranges-union
        (general-category-ranges (general-category-control) ver)
        (noncharacter-ranges ver)))))))
  :hooks (:fix)

  ///

  (defrule code-point-in-ranges-p-of-immutable-identifier-ranges
    (equal (code-point-in-ranges-p cp (immutable-identifier-ranges ver))
           (immutable-identifier-code-point-p cp ver))
    :enable (immutable-identifier-code-point-p
             pattern-white-space-p
             pattern-syntax-p
             noncharacter-p
             code-point-in-general-category-ranges
             equal-of-general-category-private-use
             equal-of-general-category-surrogate
             equal-of-general-category-control)
    :disable ((:e general-category-private-use)
              (:e general-category-surrogate)
              (:e general-category-control)))

  (defrule code-points-in-ranges-p-of-immutable-identifier-ranges
    (equal (code-points-in-ranges-p cps (immutable-identifier-ranges ver))
           (immutable-identifier-code-point-listp cps ver))
    :induct t
    :enable immutable-identifier-code-point-listp
    :disable immutable-identifier-ranges))

;;;;;;;;;;;;;;;;;;;;

(define immutable-identifier-classes ((ver versionp))
  :returns (classes identifier-classes-p)
  :short "The lexical classes of the immutable identifiers
          [UAX #31, UAX31-R2-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Start') and @('Continue') are both the set of the code points
     that are allowed in an immutable identifier,
     and @('Medial') is empty.
     With these classes the identifier syntax of [UAX #31, UAX31-D1]
     (see @(tsee identifier-syntax-p))
     gives the immutable identifiers:
     see the theorem
     @('identifier-syntax-p-of-immutable-identifier-classes').
     A profile of the immutable identifiers [UAX #31, UAX31-R2-2]
     adds code points to these classes or removes some,
     with @(tsee identifier-classes-add)
     and @(tsee identifier-classes-remove)."))
  (make-identifier-classes :start (immutable-identifier-ranges ver)
                           :continue (immutable-identifier-ranges ver)
                           :medial nil)
  :hooks (:fix)

  ///

  (defrule identifier-syntax-p-of-immutable-identifier-classes
    (equal (identifier-syntax-p cps (immutable-identifier-classes ver))
           (immutable-identifier-p cps ver))
    :enable (identifier-syntax-p-when-no-medial
             immutable-identifier-p
             immutable-identifier-code-point-listp)
    :disable immutable-identifier-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection immutable-identifiers-across-versions
  :short "The immutable identifiers are the same
          in all the supported versions."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is what they are for: [UAX #31, Section 3] says that
     the classification of the code points is fixed.
     The Unicode Standard promises that
     none of the sets that are kept out changes
     [Stability, Property Value Stability]:
     the code points of @('Pattern_White_Space'),
     of @('Pattern_Syntax') and of @('Noncharacter_Code_Point'),
     and those whose @('General_Category') is
     @('Control'), @('Private_Use') or @('Surrogate')
     (see @(see general-category-stability)).
     Here it is a theorem about the supported versions,
     proved by evaluation on the tables,
     and checked again when a version is added.")
   (xdoc::p
    "The code points that are allowed are 971,700,
     and those that are not are 142,412."))

  (defrule immutable-identifier-ranges-same-in-all-versions
    (equal (immutable-identifier-ranges ver1)
           (immutable-identifier-ranges ver2))
    :rule-classes nil
    :enable (immutable-identifier-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges
             noncharacter-ranges
             general-category-ranges
             general-category-runs))

  (defrule immutable-identifier-code-point-p-same-in-all-versions
    (equal (immutable-identifier-code-point-p cp ver1)
           (immutable-identifier-code-point-p cp ver2))
    :rule-classes nil
    :disable code-point-in-ranges-p-of-immutable-identifier-ranges
    :use (immutable-identifier-ranges-same-in-all-versions
          (:instance code-point-in-ranges-p-of-immutable-identifier-ranges
                     (ver ver1))
          (:instance code-point-in-ranges-p-of-immutable-identifier-ranges
                     (ver ver2))))

  (defrule immutable-identifier-p-same-in-all-versions
    (equal (immutable-identifier-p cps ver1)
           (immutable-identifier-p cps ver2))
    :rule-classes nil
    :enable immutable-identifier-p
    :disable code-points-in-ranges-p-of-immutable-identifier-ranges
    :use (immutable-identifier-ranges-same-in-all-versions
          (:instance code-points-in-ranges-p-of-immutable-identifier-ranges
                     (ver ver1))
          (:instance code-points-in-ranges-p-of-immutable-identifier-ranges
                     (ver ver2))))

  (defrule immutable-identifier-ranges-size
    (and (equal (range-list-size (immutable-identifier-ranges ver))
                971700)
         (equal (range-list-size
                 (ranges-complement (immutable-identifier-ranges ver)))
                142412))
    :rule-classes nil
    :enable (immutable-identifier-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges
             noncharacter-ranges
             general-category-ranges
             general-category-runs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection immutable-and-default-identifiers
  :short "Every default identifier is an immutable identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that has @('ID_Continue'),
     and so one that has @('XID_Continue'),
     is allowed in an immutable identifier.
     So an identifier of those properties is an immutable identifier.
     [UAX #31, Section 3] has a table with the number of characters
     that are allowed in one kind of identifier and not in another;
     this is the entry 0 of that table,
     for the default identifiers and the immutable ones.")
   (xdoc::p
    "The entry the other way round
     is the number of code points that are allowed
     in immutable identifiers and that do not have @('XID_Continue').
     The table gives 809,619, which is the number for Unicode 18.0.0;
     it is 827,178 for Unicode 16.0.0 and 822,479 for Unicode 17.0.0.
     The number goes down as code points are assigned
     to characters that have @('XID_Continue')."))

  (defrulel id-continue-ranges-within-immutable-identifier-ranges
    (ranges-within-ranges-p (id-continue-ranges ver)
                            (immutable-identifier-ranges ver))
    :enable (id-continue-ranges
             immutable-identifier-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges
             noncharacter-ranges
             general-category-ranges
             general-category-runs))

  (defrule immutable-identifier-code-point-p-when-id-continue-p
    (implies (id-continue-p cp ver)
             (immutable-identifier-code-point-p cp ver))
    :enable (id-continue-p
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable code-point-in-ranges-p-of-immutable-identifier-ranges
    :use code-point-in-ranges-p-of-immutable-identifier-ranges)

  (defrule immutable-identifier-code-point-p-when-xid-continue-p
    (implies (xid-continue-p cp ver)
             (immutable-identifier-code-point-p cp ver)))

  (defrule immutable-identifier-code-point-listp-when-id-continue-listp
    (implies (id-continue-listp cps ver)
             (immutable-identifier-code-point-listp cps ver))
    :induct t
    :enable (id-continue-listp
             immutable-identifier-code-point-listp))

  (defrule immutable-identifier-p-when-id-identifier-p
    (implies (id-identifier-p cps ver)
             (immutable-identifier-p cps ver))
    :enable (immutable-identifier-p
             id-identifier-p))

  (defrule immutable-identifier-p-when-xid-identifier-p
    (implies (xid-identifier-p cps ver)
             (immutable-identifier-p cps ver)))

  (defrule immutable-identifier-ranges-without-xid-continue-sizes
    (and (equal (range-list-size
                 (ranges-difference
                  (immutable-identifier-ranges (version-v16.0.0))
                  (xid-continue-ranges (version-v16.0.0))))
                827178)
         (equal (range-list-size
                 (ranges-difference
                  (immutable-identifier-ranges (version-v17.0.0))
                  (xid-continue-ranges (version-v17.0.0))))
                822479)
         (equal (range-list-size
                 (ranges-difference
                  (immutable-identifier-ranges (version-v18.0.0))
                  (xid-continue-ranges (version-v18.0.0))))
                809619))
    :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection immutable-identifier-examples
  :short "Examples of immutable identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     @('x1') and @('1x') are immutable identifiers;
     the second is not a default identifier.
     The list that consists of U+0378, which is not assigned
     in the supported versions, is one,
     and so is the list that consists of U+1F600 GRINNING FACE.
     @('x+y') and @('x y') are not:
     U+002B PLUS SIGN has @('Pattern_Syntax')
     and U+0020 SPACE has @('Pattern_White_Space').
     Nor are the lists that consist of
     the private-use code point U+E000, the surrogate U+D800,
     the control U+0007 or the noncharacter U+FFFF.
     The empty list is not one."))

  (defrulel immutable-identifier-p-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (immutable-identifier-p '(#x0078 #x0031) ver)
           (immutable-identifier-p '(#x0031 #x0078) ver)
           (not (xid-identifier-p '(#x0031 #x0078) ver))
           (immutable-identifier-p '(#x0378) ver)
           (not (assigned-p #x0378 ver))
           (immutable-identifier-p '(#x1F600) ver)
           (not (immutable-identifier-p '(#x0078 #x002B #x0079) ver))
           (not (immutable-identifier-p '(#x0078 #x0020 #x0079) ver))
           (not (immutable-identifier-p '(#xE000) ver))
           (not (immutable-identifier-p '(#xD800) ver))
           (not (immutable-identifier-p '(#x0007) ver))
           (not (immutable-identifier-p '(#xFFFF) ver))
           (not (immutable-identifier-p nil ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule immutable-identifier-p-examples
    (and (immutable-identifier-p '(#x0078 #x0031) ver)
         (immutable-identifier-p '(#x0031 #x0078) ver)
         (not (xid-identifier-p '(#x0031 #x0078) ver))
         (immutable-identifier-p '(#x0378) ver)
         (not (assigned-p #x0378 ver))
         (immutable-identifier-p '(#x1F600) ver)
         (not (immutable-identifier-p '(#x0078 #x002B #x0079) ver))
         (not (immutable-identifier-p '(#x0078 #x0020 #x0079) ver))
         (not (immutable-identifier-p '(#xE000) ver))
         (not (immutable-identifier-p '(#xD800) ver))
         (not (immutable-identifier-p '(#x0007) ver))
         (not (immutable-identifier-p '(#xFFFF) ver))
         (not (immutable-identifier-p nil ver)))
    :rule-classes nil
    :use immutable-identifier-p-examples-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection xml-name-characters
  :short "The characters of the names of XML,
          compared with the default identifiers
          and the immutable identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 3] says that the characters
     that XML allows in a name, which that specification calls
     @('NameChar') [XML, Section 2.3, productions 4 and 4a],
     are close to those of the immutable identifiers,
     and it gives a table with the number of characters
     that are allowed in one of the three kinds of identifier
     and not in another.
     @(tsee xml-name-char-ranges) is the set of [XML],
     which is 22 ranges and does not depend on the version of Unicode,
     and the theorems here are the entries of the table:")
   (xdoc::ul
    (xdoc::li
     "Four code points have @('XID_Continue') and are not in @('NameChar'):
      U+00AA FEMININE ORDINAL INDICATOR, U+00B5 MICRO SIGN,
      U+00BA MASCULINE ORDINAL INDICATOR and U+2054 INVERTED UNDERTIE.
      [UAX #31] lists these four.
      It is the same in the three supported versions.")
    (xdoc::li
     "259 code points are allowed in immutable identifiers
      and are not in @('NameChar').")
    (xdoc::li
     "192 code points of @('NameChar')
      are not allowed in immutable identifiers:
      28 are noncharacters and 164 have @('Pattern_Syntax'),
      as [UAX #31] says.")
    (xdoc::li
     "809,556 code points of @('NameChar') do not have @('XID_Continue')
      in Unicode 18.0.0, which is the number of the table;
      827,115 in Unicode 16.0.0 and 822,416 in Unicode 17.0.0."))
   (xdoc::p
    "[UAX #31] says that the stability policies keep
     the first three numbers and the 0 of
     @(see immutable-and-default-identifiers) from changing.
     Here they are proved for the supported versions."))

  (define xml-name-char-ranges ()
    :returns (ranges range-listp)
    :parents (xml-name-characters)
    :short "The characters that XML allows in a name
            [XML, Section 2.3, productions 4 and 4a],
            as a list of ranges."
    :long
    (xdoc::topstring
     (xdoc::p
      "Production 4, @('NameStartChar'), has the first sixteen ranges,
       and production 4a, @('NameChar'),
       adds the six others to them."))
    (list (range #x003A #x003A)       ; ":"
          (range #x0041 #x005A)       ; [A-Z]
          (range #x005F #x005F)       ; "_"
          (range #x0061 #x007A)       ; [a-z]
          (range #x00C0 #x00D6)
          (range #x00D8 #x00F6)
          (range #x00F8 #x02FF)
          (range #x0370 #x037D)
          (range #x037F #x1FFF)
          (range #x200C #x200D)
          (range #x2070 #x218F)
          (range #x2C00 #x2FEF)
          (range #x3001 #xD7FF)
          (range #xF900 #xFDCF)
          (range #xFDF0 #xFFFD)
          (range #x10000 #xEFFFF)
          (range #x002D #x002D)       ; "-"
          (range #x002E #x002E)       ; "."
          (range #x0030 #x0039)       ; [0-9]
          (range #x00B7 #x00B7)
          (range #x0300 #x036F)
          (range #x203F #x2040))

    ///

    (in-theory (disable (:e xml-name-char-ranges))))

  (defrule xid-continue-ranges-without-xml-name-char-ranges
    (equal (ranges-difference (xid-continue-ranges ver)
                              (xml-name-char-ranges))
           (list (range #x00AA #x00AA)    ; FEMININE ORDINAL INDICATOR
                 (range #x00B5 #x00B5)    ; MICRO SIGN
                 (range #x00BA #x00BA)    ; MASCULINE ORDINAL INDICATOR
                 (range #x2054 #x2054)))  ; INVERTED UNDERTIE
    :rule-classes nil
    :enable (xid-continue-ranges
             (:e xml-name-char-ranges)))

  (defrule immutable-identifier-ranges-and-xml-name-char-ranges-sizes
    (and (equal (range-list-size
                 (ranges-difference (immutable-identifier-ranges ver)
                                    (xml-name-char-ranges)))
                259)
         (equal (range-list-size
                 (ranges-difference (xml-name-char-ranges)
                                    (immutable-identifier-ranges ver)))
                192)
         (equal (range-list-size
                 (ranges-intersection (xml-name-char-ranges)
                                      (noncharacter-ranges ver)))
                28)
         (equal (range-list-size
                 (ranges-intersection (xml-name-char-ranges)
                                      (pattern-syntax-ranges ver)))
                164))
    :rule-classes nil
    :enable (immutable-identifier-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges
             noncharacter-ranges
             general-category-ranges
             general-category-runs
             (:e xml-name-char-ranges)))

  (defrule xml-name-char-ranges-without-xid-continue-sizes
    (and (equal (range-list-size
                 (ranges-difference
                  (xml-name-char-ranges)
                  (xid-continue-ranges (version-v16.0.0))))
                827115)
         (equal (range-list-size
                 (ranges-difference
                  (xml-name-char-ranges)
                  (xid-continue-ranges (version-v17.0.0))))
                822416)
         (equal (range-list-size
                 (ranges-difference
                  (xml-name-char-ranges)
                  (xid-continue-ranges (version-v18.0.0))))
                809556))
    :rule-classes nil
    :enable ((:e xml-name-char-ranges))))
