; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "maps")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ special-casing-tables
  :parents (tables)
  :short "The lines of @('SpecialCasing.txt') for a language:
          the languages, the casing contexts and the conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "A line of the file @('SpecialCasing.txt')
     of the Unicode Character Database
     can end with a list of conditions.
     A condition is a language,
     written as a language ID of BCP 47, such as @('lt'),
     or a casing context
     [Unicode, Section 3.13.1, D138 and Table 3-17],
     such as @('More_Above'),
     which can be preceded by @('Not_').
     The mappings of the line apply
     when all its conditions are true.
     Here are the fixtypes of the lines whose conditions include a language.
     The maps of the lines without a language
     are @(tsee special-casing-map)s
     (see @(see case-mappings) and @(see case-conversions)).
     The table of the lines with a language
     and the conversions that use it
     are in @(see tailored-case-conversions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum casing-language
  :short "Fixtype of the languages for which
          @('SpecialCasing.txt') has case mappings."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the supported versions they are three,
     which the file writes as the language IDs
     @('lt'), @('tr') and @('az'):")
   (xdoc::ul
    (xdoc::li "Lithuanian, which keeps the dot of a lowercase i
               when accents follow.")
    (xdoc::li "Turkish, in which the uppercase of i has a dot
               and the lowercase of I has none.")
    (xdoc::li "Azerbaijani, which the file calls Azeri,
               whose lines are those of Turkish."))
   (xdoc::p
    "The tool that generates the tables
     stops if the file has another language.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     such as @('(casing-language-turkish)').
     The recognizer of the type is @('casing-language-p'),
     its fixer is @('casing-language-fix'),
     and its equivalence is @('casing-language-equiv').
     The function @('casing-language-kind')
     returns the keyword of a value, such as @(':turkish'),
     and the macro @('casing-language-case')
     distinguishes the values by their keywords."))
  (:lithuanian ())
  (:turkish ())
  (:azerbaijani ())
  :pred casing-language-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum casing-context
  :short "Fixtype of the casing contexts."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the five contexts of
     [Unicode, Section 3.13.1, Table 3-17],
     each a condition on the characters
     before or after a character C in a string:")
   (xdoc::ul
    (xdoc::li "@('Final_Sigma'):
               C is preceded by a cased letter
               and not followed by one,
               case-ignorable characters aside
               (see @(tsee final-sigma-p)).")
    (xdoc::li "@('After_Soft_Dotted'):
               a character that has the @('Soft_Dotted') property
               is before C
               (see @(tsee after-soft-dotted-p)).")
    (xdoc::li "@('More_Above'):
               a combining mark above is after C
               (see @(tsee more-above-p)).")
    (xdoc::li "@('Before_Dot'):
               U+0307 COMBINING DOT ABOVE is after C
               (see @(tsee before-dot-p)).")
    (xdoc::li "@('After_I'):
               U+0049 LATIN CAPITAL LETTER I is before C
               (see @(tsee after-i-p))."))
   (xdoc::p
    "In the last four, combining marks that are not above
     can be between C and the other character.
     The constructors have no arguments
     and are named @('casing-context-') followed by the name
     in lower case, with hyphens:
     for example, @('(casing-context-more-above)')."))
  (:final-sigma ())
  (:after-soft-dotted ())
  (:more-above ())
  (:before-dot ())
  (:after-i ())
  :pred casing-context-p)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod casing-condition
  :short "Fixtype of the conditions on the context of a character
          in a line of @('SpecialCasing.txt')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A condition is a casing context,
     or one preceded by @('Not_'),
     which the file says is the negation of the condition.
     For example, @('Not_Before_Dot') is the context @('Before_Dot'),
     negated."))
  ((context casing-context)
   (negated bool))
  :pred casing-condition-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist casing-condition-list
  :short "Fixtype of lists of conditions on the context of a character."
  :elt-type casing-condition
  :true-listp t
  :elementp-of-nil nil
  :pred casing-condition-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod language-special-casing
  :short "Fixtype of the lines of @('SpecialCasing.txt')
          whose conditions include a language."
  :long
  (xdoc::topstring
   (xdoc::p
    "A value has the code point of the line,
     its language,
     its other conditions, which are on the context of the character,
     and its three mappings.
     For example, the line")
   (xdoc::codeblock
    "0049; 0131; 0049; 0049; tr Not_Before_Dot; # LATIN CAPITAL LETTER I")
   (xdoc::p
    "says that in Turkish the lowercase mapping of U+0049
     is U+0131 LATIN SMALL LETTER DOTLESS I,
     unless a U+0307 COMBINING DOT ABOVE follows it.
     In the supported versions
     no line has more than one language."))
  ((code-point code-point)
   (language casing-language)
   (conditions casing-condition-list)
   (casing special-casing))
  :pred language-special-casing-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist language-special-casing-list
  :short "Fixtype of lists of lines of @('SpecialCasing.txt')
          whose conditions include a language."
  :elt-type language-special-casing
  :true-listp t
  :elementp-of-nil nil
  :pred language-special-casing-listp)
