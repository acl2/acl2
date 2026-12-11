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
(include-book "immutable-identifiers")
(include-book "pattern-white-space")
(include-book "pattern-syntax")
(include-book "general-category")
(include-book "range-operations")
(include-book "line-boundaries")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ whitespace-and-syntax
  :parents (unicode)
  :short "The whitespace, the characters of syntax and the operators
          of [UAX #31, Section 4]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Besides its identifiers, a programming language has
     white space and characters with a use in its syntax,
     such as the arithmetic operators and the brackets.
     [UAX #31, Section 4] gives two properties for them,
     @('Pattern_White_Space') and @('Pattern_Syntax'),
     which do not change from a version of Unicode to the next
     (see @(see pattern-white-space) and @(see pattern-syntax)),
     and three requirements that a language can meet:")
   (xdoc::ul
    (xdoc::li
     "UAX31-R3a says how the characters of @('Pattern_White_Space')
      are interpreted: as ends of lines, as horizontal space,
      or as format controls that can be ignored.
      See @(tsee pattern-white-space-class).")
    (xdoc::li
     "UAX31-R3b takes the characters of @('Pattern_Syntax')
      as the characters with syntactic use,
      and asks that no character be in two of three sets:
      the characters that are allowed in identifiers,
      the whitespace, and the characters with syntactic use.
      See @(tsee lexical-sets-disjoint-p)
      and @(see lexical-sets-theorems).")
    (xdoc::li
     "UAX31-R3c defines the operators that a user can define,
      with the identifier syntax.
      See @(tsee operator-identifier-p)."))
   (xdoc::p
    "Each of the three also allows a profile,
     which adds characters to its sets or removes some.
     The profile for UAX31-R3b that goes with
     the Mathematical Compatibility Notation Profile
     [UAX #31, Section 7.1] is here:
     see @(tsee mathematical-compatibility-notation-syntax-ranges).
     The profiles that go with the Emoji Profile
     [UAX #31, Section 7.2] are not:
     they put sequences of code points in the sets.")
   (xdoc::p
    "[UAX #31, Section 4.1.3] names the contexts
     in which a language should allow the format controls that can be ignored,
     and [UAX #31, Section 4.3] describes how a language of patterns
     can ask that its characters of syntax be quoted.
     Both are about the grammar of a particular language,
     and they are not modeled here."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum white-space-class
  :short "Fixtype of the three ways in which a character
          of @('Pattern_White_Space') is interpreted
          [UAX #31, UAX31-R3a-1]."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li "An end of line.")
    (xdoc::li "An ignorable format control:
               a character that is allowed between the lexical elements
               of a program and that does not change its meaning.
               It is there to keep the elements in order on display
               when some are written from right to left
               [UAX #31, Section 4.1.1].")
    (xdoc::li "Horizontal space."))
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     such as @('(white-space-class-end-of-line)').
     The recognizer of the type is @('white-space-class-p'),
     its fixer is @('white-space-class-fix'),
     and its equivalence is @('white-space-class-equiv').
     The function @('white-space-class-kind')
     returns the keyword of a value, such as @(':end-of-line'),
     and the macro @('white-space-class-case')
     distinguishes the values by their keywords."))
  (:end-of-line ())
  (:ignorable-format-control ())
  (:horizontal-space ())
  :pred white-space-class-p)

;;;;;;;;;;;;;;;;;;;;

(fty::defoption white-space-class-option
  white-space-class
  :short "Fixtype of optional classes of whitespace."
  :pred white-space-class-option-p)

;;;;;;;;;;;;;;;;;;;;

(define end-of-line-character-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is one of the seven characters
          that are interpreted as an end of line
          [UAX #31, UAX31-R3a-1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are U+000A (line feed), U+000B (vertical tabulation),
     U+000C (form feed), U+000D (carriage return), U+0085 (next line),
     U+2028 LINE SEPARATOR and U+2029 PARAGRAPH SEPARATOR.
     [UAX #31, UAX31-R3a-1] says that one or more of them in a row
     are interpreted as one or more ends of lines;
     it leaves it to the language whether, for example,
     a carriage return followed by a line feed is one end of line.")
   (xdoc::p
    "The seven have @('Pattern_White_Space'), in every supported version:
     see @(see pattern-white-space-class-theorems).")
   (xdoc::p
    "They are the seven code points
     that are a newline sequence by themselves in [UTS #18, Section 1.6],
     where a carriage return followed by a line feed is one newline sequence:
     see @(tsee newline-character-p)
     and the theorem
     @('end-of-line-character-p-in-terms-of-newline-character-p')."))
  (b* ((cp (code-point-fix cp)))
    (or (and (<= #x000A cp)
             (<= cp #x000D))
        (equal cp #x0085)
        (equal cp #x2028)
        (equal cp #x2029)))
  :hooks (:fix)

  ///

  (defruled end-of-line-character-p-in-terms-of-newline-character-p
    (equal (end-of-line-character-p cp)
           (newline-character-p cp))
    :enable newline-character-p))

;;;;;;;;;;;;;;;;;;;;

(define pattern-white-space-class ((cp code-point-p) (ver versionp))
  :returns (class? white-space-class-option-p)
  :short "How a code point is interpreted as whitespace
          [UAX #31, UAX31-R3a-1], if it is, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, UAX31-R3a-1] takes the characters
     of @('Pattern_White_Space') as the whitespace, in three steps.
     The seven characters of @(tsee end-of-line-character-p)
     are ends of lines.
     Those that have @('Default_Ignorable_Code_Point')
     are ignorable format controls.
     The others are horizontal space.
     For a code point that does not have @('Pattern_White_Space')
     we return @('nil').")
   (xdoc::p
    "A note there says which characters the last two steps give:
     U+200E LEFT-TO-RIGHT MARK and U+200F RIGHT-TO-LEFT MARK
     for the second, and U+0020 SPACE and U+0009 (horizontal tabulation)
     for the third.
     The theorem @('pattern-white-space-class-alt-def') proves the note."))
  (cond ((not (pattern-white-space-p cp ver)) nil)
        ((end-of-line-character-p cp) (white-space-class-end-of-line))
        ((default-ignorable-p cp ver)
         (white-space-class-ignorable-format-control))
        (t (white-space-class-horizontal-space)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection pattern-white-space-class-theorems
  :short "Theorems about the interpretation of whitespace."
  :long
  (xdoc::topstring
   (xdoc::p
    "The seven characters that are ends of lines
     have @('Pattern_White_Space').
     So the three classes divide that property,
     which has eleven code points:
     seven ends of lines, two ignorable format controls
     and two characters of horizontal space,
     the same in every supported version."))

  (defrule pattern-white-space-p-when-end-of-line-character-p
    (implies (end-of-line-character-p cp)
             (pattern-white-space-p cp ver))
    :enable (end-of-line-character-p
             pattern-white-space-p-alt-def))

  (defrule pattern-white-space-class-under-iff
    (iff (pattern-white-space-class cp ver)
         (pattern-white-space-p cp ver))
    :enable pattern-white-space-class)

  (defrulel default-ignorable-p-when-pattern-white-space-p
    (implies (pattern-white-space-p cp ver)
             (equal (default-ignorable-p cp ver)
                    (or (equal (code-point-fix cp) #x200E)
                        (equal (code-point-fix cp) #x200F))))
    :enable (pattern-white-space-p-alt-def
             default-ignorable-p
             default-ignorable-ranges
             code-point-in-ranges-p
             code-point-in-range-p))

  (defruled pattern-white-space-class-alt-def
    (equal (pattern-white-space-class cp ver)
           (b* ((cp (code-point-fix cp)))
             (cond ((or (and (<= #x000A cp)
                             (<= cp #x000D))
                        (equal cp #x0085)
                        (equal cp #x2028)
                        (equal cp #x2029))
                    (white-space-class-end-of-line))
                   ((or (equal cp #x200E)
                        (equal cp #x200F))
                    (white-space-class-ignorable-format-control))
                   ((or (equal cp #x0009)
                        (equal cp #x0020))
                    (white-space-class-horizontal-space))
                   (t nil))))
    :enable (pattern-white-space-class
             end-of-line-character-p
             pattern-white-space-p-alt-def)
    :disable ((:e white-space-class-end-of-line)
              (:e white-space-class-ignorable-format-control)
              (:e white-space-class-horizontal-space)))

  (defrule pattern-white-space-class-same-in-all-versions
    (equal (pattern-white-space-class cp ver1)
           (pattern-white-space-class cp ver2))
    :rule-classes nil
    :enable pattern-white-space-class-alt-def))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lexical-sets-disjoint-p ((classes identifier-classes-p)
                                 (whitespace range-listp)
                                 (syntax range-listp))
  :returns (yes/no booleanp)
  :short "Check that no code point is in two of three sets:
          the code points that are allowed in identifiers,
          the whitespace, and the code points with syntactic use
          [UAX #31, UAX31-R3b-1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points that are allowed in identifiers
     are those of the three lexical classes
     (see @(tsee identifier-classes)).
     The check is on the ranges
     (see @(tsee ranges-disjoint-from-ranges-p)):
     no range of one set has a code point in common
     with a range of another."))
  (b* (((identifier-classes classes) classes))
    (and (ranges-disjoint-from-ranges-p classes.start whitespace)
         (ranges-disjoint-from-ranges-p classes.continue whitespace)
         (ranges-disjoint-from-ranges-p classes.medial whitespace)
         (ranges-disjoint-from-ranges-p classes.start syntax)
         (ranges-disjoint-from-ranges-p classes.continue syntax)
         (ranges-disjoint-from-ranges-p classes.medial syntax)
         (ranges-disjoint-from-ranges-p whitespace syntax)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define mathematical-compatibility-notation-syntax-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The code points with syntactic use
          in the profile for UAX31-R3b that goes with
          the Mathematical Compatibility Notation Profile
          [UAX #31, Section 7.1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The profile removes from @('Pattern_Syntax')
     the code points that have @('ID_Compat_Math_Continue'),
     which the mathematical profile adds to the identifiers.
     [UAX #31, Section 7.1] says that these are three characters,
     U+2202 PARTIAL DIFFERENTIAL, U+2207 NABLA and U+221E INFINITY;
     the theorem here proves it, for every supported version."))
  (ranges-difference (pattern-syntax-ranges ver)
                     (id-compat-math-continue-ranges ver))
  :hooks (:fix)

  ///

  (defrule pattern-syntax-and-id-compat-math-continue
    (equal (ranges-intersection (pattern-syntax-ranges ver)
                                (id-compat-math-continue-ranges ver))
           (list (range #x2202 #x2202)    ; PARTIAL DIFFERENTIAL
                 (range #x2207 #x2207)    ; NABLA
                 (range #x221E #x221E)))  ; INFINITY
    :rule-classes nil
    :enable (pattern-syntax-ranges
             id-compat-math-continue-ranges)))

;;;;;;;;;;;;;;;;;;;;

(defsection lexical-sets-theorems
  :short "Which lexical classes keep the identifiers,
          the whitespace and the syntax apart."
  :long
  (xdoc::topstring
   (xdoc::p
    "With @('Pattern_White_Space') as the whitespace
     and @('Pattern_Syntax') as the characters with syntactic use,
     the three sets of [UAX #31, UAX31-R3b-1] have nothing in common
     for the default identifiers,
     for the identifiers of @('ID_Start') and @('ID_Continue'),
     and for the immutable identifiers.
     [UAX #31, Section 1.1] gives this for the identifier characters
     as something that developers can depend on.")
   (xdoc::p
    "A profile can break it.
     The mathematical profile adds three characters
     of @('Pattern_Syntax') to the identifiers;
     with the profile for the syntax that goes with it,
     which removes the three, the sets are apart again.
     The profile of the optional characters adds eight:
     U+0024 DOLLAR SIGN, and seven of the eleven medial characters.
     [UAX #31, Section 2] says that identifiers with such characters
     do not conform to an unmodified UAX31-R3.")
   (xdoc::p
    "These are proved by evaluation on the tables, for each version."))

  (defrule lexical-sets-disjoint-p-of-default-identifier-classes
    (lexical-sets-disjoint-p (default-identifier-classes ver)
                             (pattern-white-space-ranges ver)
                             (pattern-syntax-ranges ver))
    :enable (lexical-sets-disjoint-p
             default-identifier-classes
             xid-start-ranges
             xid-continue-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges))

  (defrule lexical-sets-disjoint-p-of-id-identifier-classes
    (lexical-sets-disjoint-p (id-identifier-classes ver)
                             (pattern-white-space-ranges ver)
                             (pattern-syntax-ranges ver))
    :enable (lexical-sets-disjoint-p
             id-identifier-classes
             id-start-ranges
             id-continue-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges))

  (defrule lexical-sets-disjoint-p-of-immutable-identifier-classes
    (lexical-sets-disjoint-p (immutable-identifier-classes ver)
                             (pattern-white-space-ranges ver)
                             (pattern-syntax-ranges ver))
    :enable (lexical-sets-disjoint-p
             immutable-identifier-classes
             immutable-identifier-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges
             noncharacter-ranges
             general-category-ranges
             general-category-runs))

  (defrule lexical-sets-disjoint-p-of-mathematical-profile
    (b* ((classes (mathematical-compatibility-notation-profile
                   (default-identifier-classes ver) ver)))
      (and (not (lexical-sets-disjoint-p classes
                                         (pattern-white-space-ranges ver)
                                         (pattern-syntax-ranges ver)))
           (lexical-sets-disjoint-p
            classes
            (pattern-white-space-ranges ver)
            (mathematical-compatibility-notation-syntax-ranges ver))))
    :rule-classes nil
    :enable (lexical-sets-disjoint-p
             mathematical-compatibility-notation-profile
             mathematical-compatibility-notation-syntax-ranges
             identifier-classes-add
             default-identifier-classes
             xid-start-ranges
             xid-continue-ranges
             id-compat-math-start-ranges
             id-compat-math-continue-ranges
             pattern-white-space-ranges
             pattern-syntax-ranges))

  (defrule optional-characters-and-pattern-syntax
    (and (equal (ranges-intersection (optional-start-ranges)
                                     (pattern-syntax-ranges ver))
                (list (range #x0024 #x0024)))   ; DOLLAR SIGN
         (equal (ranges-intersection (optional-medial-ranges)
                                     (pattern-syntax-ranges ver))
                (list (range #x0027 #x0027)     ; APOSTROPHE
                      (range #x002D #x002E)     ; HYPHEN-MINUS, FULL STOP
                      (range #x003A #x003A)     ; COLON
                      (range #x2010 #x2010)     ; HYPHEN
                      (range #x2019 #x2019)     ; RIGHT SINGLE QUOTATION MARK
                      (range #x2027 #x2027)))   ; HYPHENATION POINT
         (equal (ranges-intersection (optional-continue-ranges)
                                     (pattern-syntax-ranges ver))
                nil))
    :rule-classes nil
    :enable (pattern-syntax-ranges
             (:e optional-start-ranges)
             (:e optional-medial-ranges)
             (:e optional-continue-ranges))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define operator-identifier-classes ((ver versionp))
  :returns (classes identifier-classes-p)
  :short "The lexical classes of the operators
          [UAX #31, UAX31-R3c-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, UAX31-R3c-1] defines the operators
     with the identifier syntax of [UAX #31, UAX31-D1]:
     @('Start') is the set of the characters with syntactic use,
     @('Continue') is that set and the characters
     whose @('General_Category') is @('Mn') (@('Nonspacing_Mark')),
     and @('Medial') is empty.
     The characters with syntactic use are those of @('Pattern_Syntax')
     [UAX #31, UAX31-R3b-1].")
   (xdoc::p
    "A note there says that code points that are not assigned
     are not characters, and that the definition leaves them out.
     @('Pattern_Syntax') has such code points,
     which are kept for symbols to come:
     80 in Unicode 16.0.0, 79 in Unicode 17.0.0 and 75 in Unicode 18.0.0.
     So @('Start') here is the code points of @('Pattern_Syntax')
     that are assigned.
     The property does not change from a version to the next,
     and these classes do."))
  (b* ((start (ranges-difference
               (pattern-syntax-ranges ver)
               (general-category-ranges (general-category-unassigned) ver))))
    (make-identifier-classes
     :start start
     :continue (ranges-union
                start
                (general-category-ranges (general-category-nonspacing-mark)
                                         ver))
     :medial nil))
  :hooks (:fix)

  ///

  (defrule operator-identifier-classes-start-sizes
    (and (equal (range-list-size
                 (identifier-classes->start
                  (operator-identifier-classes (version-v16.0.0))))
                2680)
         (equal (range-list-size
                 (identifier-classes->start
                  (operator-identifier-classes (version-v17.0.0))))
                2681)
         (equal (range-list-size
                 (identifier-classes->start
                  (operator-identifier-classes (version-v18.0.0))))
                2685)
         (equal (range-list-size (pattern-syntax-ranges ver))
                2760))
    :rule-classes nil
    :enable pattern-syntax-ranges))

;;;;;;;;;;;;;;;;;;;;

(define operator-identifier-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an operator
          [UAX #31, UAX31-R3c-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is one if it has the identifier syntax
     for the classes of @(tsee operator-identifier-classes):
     an assigned code point of @('Pattern_Syntax'),
     followed by any number of such code points and of nonspacing marks.
     The nonspacing marks are there for operators such as
     an equals sign followed by U+0338 COMBINING LONG SOLIDUS OVERLAY.
     A profile [UAX #31, UAX31-R3c-2] adds code points
     to the classes or removes some;
     [UAX #31, Section 4.2.1] gives the example of a language
     that removes the character that starts its string literals."))
  (identifier-syntax-p cps (operator-identifier-classes ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection operator-identifier-theorems
  :short "Theorems about the operators."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 4.2.1] says that operators
     should not have characters that can start an identifier or a literal,
     so that, for instance, a plus sign followed by a digit
     is not an operator,
     and that its definition avoids such interactions
     with the default identifiers and with numbers.")
   (xdoc::p
    "No code point that can start an operator
     has @('XID_Continue'),
     so none can be in a default identifier:
     see the theorem @('operator-start-and-xid-continue').
     No code point that can be in an operator
     has the @('General_Category') @('Nd'), of the decimal digits:
     see the theorem @('operator-continue-and-decimal-digits').
     Of the code points that can continue an operator,
     two have @('XID_Start'):
     U+1885 MONGOLIAN LETTER ALI GALI BALUDA
     and U+1886 MONGOLIAN LETTER ALI GALI THREE BALUDA.
     Their @('General_Category') is @('Mn'),
     which puts them in @('Continue') of the operators,
     and they have @('Other_ID_Start').
     So a plus sign followed by U+1885 is an operator,
     and U+1885 alone is a default identifier:
     see the theorem @('operator-identifier-p-of-u+1885-example').
     The two are the only ones,
     in the supported versions:
     see the theorem @('operator-continue-and-xid-start').
     A language that wants no such overlap
     removes the two from @('Continue') of its operators,
     with a profile.")
   (xdoc::p
    "An operator of a version of Unicode
     is an operator of every later version,
     among the supported versions:
     the classes grow.
     The Unicode Standard does not promise this,
     since the @('General_Category') of a character can change.
     The theorem is disabled by default:
     it has a version in its hypotheses
     that is not in its conclusion.")
   (xdoc::p
    "These are proved by evaluation on the tables, for each version."))

  (defrule operator-start-and-xid-continue
    (equal (ranges-intersection
            (identifier-classes->start (operator-identifier-classes ver))
            (xid-continue-ranges ver))
           nil)
    :rule-classes nil
    :enable (operator-identifier-classes
             pattern-syntax-ranges
             xid-continue-ranges
             general-category-ranges
             general-category-runs))

  (defrule operator-continue-and-xid-start
    (equal (ranges-intersection
            (identifier-classes->continue (operator-identifier-classes ver))
            (xid-start-ranges ver))
           (list (range #x1885 #x1886)))
    :rule-classes nil
    :enable (operator-identifier-classes
             pattern-syntax-ranges
             xid-start-ranges
             general-category-ranges
             general-category-runs))

  (defrule operator-continue-and-decimal-digits
    (equal (ranges-intersection
            (identifier-classes->continue (operator-identifier-classes ver))
            (general-category-ranges (general-category-decimal-number) ver))
           nil)
    :rule-classes nil
    :enable (operator-identifier-classes
             pattern-syntax-ranges
             general-category-ranges
             general-category-runs))

  (defrulel operator-identifier-classes-within-those-of-later-version
    (implies (version<= ver1 ver2)
             (identifier-classes-within-p (operator-identifier-classes ver1)
                                          (operator-identifier-classes ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             identifier-classes-within-p
             operator-identifier-classes
             pattern-syntax-ranges
             general-category-ranges
             general-category-runs))

  (defruled operator-identifier-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (operator-identifier-p cps ver1))
             (operator-identifier-p cps ver2))
    :enable (operator-identifier-p
             identifier-syntax-p-when-identifier-classes-within-p))

  (defrulel operator-identifier-p-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (operator-identifier-p '(#x002B) ver)
           (operator-identifier-p '(#x003C #x003D) ver)
           (operator-identifier-p '(#x003D #x0338) ver)
           (not (operator-identifier-p '(#x002B #x0031) ver))
           (not (operator-identifier-p '(#x2212 #x0078) ver))
           (not (operator-identifier-p '(#x0338) ver))
           (pattern-syntax-p #x242A ver)
           (not (assigned-p #x242A ver))
           (not (operator-identifier-p '(#x242A) ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule operator-identifier-p-examples
    (and (operator-identifier-p '(#x002B) ver)
         (operator-identifier-p '(#x003C #x003D) ver)
         (operator-identifier-p '(#x003D #x0338) ver)
         (not (operator-identifier-p '(#x002B #x0031) ver))
         (not (operator-identifier-p '(#x2212 #x0078) ver))
         (not (operator-identifier-p '(#x0338) ver))
         (pattern-syntax-p #x242A ver)
         (not (assigned-p #x242A ver))
         (not (operator-identifier-p '(#x242A) ver)))
    :rule-classes nil
    :use operator-identifier-p-examples-at-version-fix)

  (defrulel operator-identifier-p-of-u+1885-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (operator-identifier-p '(#x002B #x1885) ver)
           (xid-identifier-p '(#x1885) ver)
           (equal (code-point-general-category #x1885 ver)
                  (general-category-nonspacing-mark))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule operator-identifier-p-of-u+1885-example
    (and (operator-identifier-p '(#x002B #x1885) ver)
         (xid-identifier-p '(#x1885) ver)
         (equal (code-point-general-category #x1885 ver)
                (general-category-nonspacing-mark)))
    :rule-classes nil
    :use operator-identifier-p-of-u+1885-example-at-version-fix))
