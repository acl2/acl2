; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "kestrel/unicode/code-points" :dir :system)

(include-book "centaur/fty/top" :dir :system)
(include-book "std/basic/controlled-configuration" :dir :system)
(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-abstract-syntax
  :parents (regex-crate)
  :short "An abstract syntax of the patterns of the crate @('regex')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern is the string that the crate compiles
     into a regular expression.
     The fixtypes here follow the forms of the section ``Syntax''
     of the documentation of the crate, at its version 1.13.2
     ["
    (xdoc::ahref "https://docs.rs/regex/1.13.2/regex/#syntax"
                 "regex 1.13.2, Syntax")
    "],
     so that each constructor can be read against the form
     that it stands for.
     They say what a pattern is made of, and not what it matches:
     see @(see regex-translation) for that.")
   (xdoc::p
    "The syntax is abstract in three ways.
     A character is the same however it is written:
     the letter @('a'), @('\\x61') and @('\\u{61}')
     are one literal.
     The flags are kept as the pattern has them,
     since a flag changes what the forms after it mean;
     the white space and the comments that the flag @('x') allows
     are not kept.
     And the forms that differ only in how they are written
     are one constructor:
     @('\\pL') and @('\\p{L}'); @('(?P<name>exp)') and @('(?<name>exp)');
     @('\\b{start}') and @('\\<').")
   (xdoc::p
    "These fixtypes do not mirror the types of the crate's own parser,
     the crate @('regex-syntax'), whose documentation says
     that it is an implementation detail of @('regex').
     Fixtypes that mirror its types @('Ast') and @('Hir'),
     for a comparison with the trees that the crate makes,
     are future work, as is the concrete syntax
     (see @(see regex-crate)).
     Not every value of these fixtypes can be written as a pattern:
     for example, a repetition of a concatenation
     needs a group around the concatenation.
     The predicates that say which values can be written
     come with the concrete syntax."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum regex-flag
  :short "Fixtype of the flags of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation has seven flags, each a letter.
     Two pairs of them differ only in the case of the letter,
     so the constructors have the names of the methods
     of @('RegexBuilder') that set the same options:
     @('i') is @(':case-insensitive'),
     @('m') is @(':multi-line'),
     @('s') is @(':dot-matches-new-line'),
     @('R') is @(':crlf'),
     @('U') is @(':swap-greed'),
     @('u') is @(':unicode'),
     and @('x') is @(':ignore-whitespace').
     All are off when a pattern starts, but @('u')."))
  (:case-insensitive ())
  (:multi-line ())
  (:dot-matches-new-line ())
  (:crlf ())
  (:swap-greed ())
  (:unicode ())
  (:ignore-whitespace ())
  :pred regex-flagp)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist regex-flag-list
  :short "Fixtype of lists of flags of patterns."
  :elt-type regex-flag
  :true-listp t
  :elementp-of-nil nil
  :pred regex-flag-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod regex-flag-change
  :short "Fixtype of the changes of flags that a pattern can have."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what is written between @('(?') and @(')') or @(':'),
     as in @('(?im-s)'): the flags that are set,
     and the flags that are cleared, after the hyphen.
     Both lists are empty for the group @('(?:exp)')."))
  ((set regex-flag-list)
   (clear regex-flag-list))
  :pred regex-flag-changep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum regex-assertion
  :short "Fixtype of the assertions of patterns,
          which the documentation lists under ``Empty matches''."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(':start') is @('^') and @(':end') is @('$'),
     whose meaning depends on the flags @('m') and @('R').
     @(':start-of-haystack') is @('\\A')
     and @(':end-of-haystack') is @('\\z').
     @(':word-boundary') is @('\\b')
     and @(':not-word-boundary') is @('\\B').
     @(':word-start') is @('\\b{start}'), also written @('\\<');
     @(':word-end') is @('\\b{end}'), also written @('\\>');
     @(':word-start-half') is @('\\b{start-half}');
     and @(':word-end-half') is @('\\b{end-half}')."))
  (:start ())
  (:end ())
  (:start-of-haystack ())
  (:end-of-haystack ())
  (:word-boundary ())
  (:not-word-boundary ())
  (:word-start ())
  (:word-end ())
  (:word-start-half ())
  (:word-end-half ())
  :pred regex-assertionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum regex-perl-class
  :short "Fixtype of the Perl character classes of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(':digit') is @('\\d'), @(':space') is @('\\s')
     and @(':word') is @('\\w').
     The negated ones, @('\\D'), @('\\S') and @('\\W'),
     are these with a boolean, where a class is used."))
  (:digit ())
  (:space ())
  (:word ())
  :pred regex-perl-classp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum regex-ascii-class
  :short "Fixtype of the ASCII character classes of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the fourteen names that can be written
     between @('[:') and @(':]') in a bracketed class,
     as in @('[[:alpha:]]')."))
  (:alnum ())
  (:alpha ())
  (:ascii ())
  (:blank ())
  (:cntrl ())
  (:digit ())
  (:graph ())
  (:lower ())
  (:print ())
  (:punct ())
  (:space ())
  (:upper ())
  (:word ())
  (:xdigit ())
  :pred regex-ascii-classp)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum regex-unicode-class
  :short "Fixtype of the Unicode character classes of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(':property') is a class given by one name,
     as in @('\\p{Greek}') or @('\\pL').
     @(':property-value') is a class given by the name of a property
     and the name of a value, as in @('\\p{Script=Greek}');
     its boolean says whether the two are joined by @('!='),
     which negates the class.
     The negation by @('\\P') is a boolean where a class is used."))
  (:property ((name string)))
  (:property-value ((name string)
                    (value string)
                    (not-equal bool)))
  :pred regex-unicode-classp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the types need induction.
  (local (set-induction-depth-limit 1))

  (fty::deftypes regex-class-sets
    :short "Fixtypes of what a bracketed class of a pattern has
            between its brackets."

    (fty::deftagsum regex-class-set
      :short "Fixtype of the sets of characters of bracketed classes."
      :long
      (xdoc::topstring
       (xdoc::p
        "@(':literal') is one character, and @(':range') is @('a-z').
         @(':ascii') is an ASCII class, as in @('[:alpha:]'),
         negated in @('[:^alpha:]').
         @(':perl') and @(':unicode') are the classes
         that can also be written outside the brackets.
         @(':bracketed') is a nested class, as in @('[x[^xyz]]'),
         with a boolean for the @('^').
         @(':union') is the items written one after the other.
         @(':intersection') is @('&&'), @(':difference') is @('--')
         and @(':symmetric-difference') is @('~~')."))
      (:literal ((char unicode::scalar-value)))
      (:range ((low unicode::scalar-value)
               (high unicode::scalar-value)))
      (:ascii ((kind regex-ascii-class)
               (negated bool)))
      (:perl ((kind regex-perl-class)
              (negated bool)))
      (:unicode ((class regex-unicode-class)
                 (negated bool)))
      (:bracketed ((negated bool)
                   (set regex-class-set)))
      (:union ((items regex-class-set-list)))
      (:intersection ((left regex-class-set)
                      (right regex-class-set)))
      (:difference ((left regex-class-set)
                    (right regex-class-set)))
      (:symmetric-difference ((left regex-class-set)
                              (right regex-class-set)))
      :pred regex-class-setp)

    (fty::deflist regex-class-set-list
      :short "Fixtype of lists of sets of characters of bracketed classes."
      :elt-type regex-class-set
      :true-listp t
      :elementp-of-nil nil
      :pred regex-class-set-listp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp))) ; for the type with naturals

(fty::deftagsum regex-repetition-operator
  :short "Fixtype of the repetition operators of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(':zero-or-more') is @('*'), @(':one-or-more') is @('+')
     and @(':zero-or-one') is @('?').
     @(':exactly') is @('{n}'), @(':at-least') is @('{n,}')
     and @(':between') is @('{n,m}').
     Whether a repetition is lazy, with a @('?') after the operator,
     is a boolean of the repetition."))
  (:zero-or-more ())
  (:one-or-more ())
  (:zero-or-one ())
  (:exactly ((count nat)))
  (:at-least ((min nat)))
  (:between ((min nat)
             (max nat)))
  :pred regex-repetition-operatorp)

(local (in-theory (disable nfix natp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the types need induction.
  (local (set-induction-depth-limit 1))

  (fty::deftypes regex-patterns
    :short "Fixtypes of patterns."

    (fty::deftagsum regex-pattern
      :short "Fixtype of patterns."
      :long
      (xdoc::topstring
       (xdoc::p
        "@(':empty') is the pattern with no character.
         @(':literal') is one character, however it is written.
         @(':dot') is @('.').
         @(':perl-class') is @('\\d'), @('\\s') or @('\\w'),
         or one of the three negated.
         @(':unicode-class') is @('\\p{...}'), or @('\\P{...}') negated.
         @(':bracketed-class') is @('[...]'),
         with a boolean for a @('^') after the opening bracket.
         @(':assertion') is one of the forms that match an empty stretch.")
       (xdoc::p
        "@(':concatenation') is @('xy') and @(':alternation') is @('x|y'),
         each with a list of patterns.
         @(':repetition') is a pattern with a repetition operator,
         lazy if a @('?') follows the operator.")
       (xdoc::p
        "@(':capture') is the numbered group @('(exp)'),
         and @(':named-capture') the group with a name,
         which also has a number.
         @(':group') is the group without a capture
         that changes flags for the pattern inside it,
         @('(?flags:exp)'); with no flag it is @('(?:exp)').
         @(':set-flags') is @('(?flags)'),
         which changes flags up to the end of the group that it is in."))
      (:empty ())
      (:literal ((char unicode::scalar-value)))
      (:dot ())
      (:perl-class ((kind regex-perl-class)
                    (negated bool)))
      (:unicode-class ((class regex-unicode-class)
                       (negated bool)))
      (:bracketed-class ((negated bool)
                         (set regex-class-set)))
      (:assertion ((kind regex-assertion)))
      (:concatenation ((items regex-pattern-list)))
      (:alternation ((items regex-pattern-list)))
      (:repetition ((sub regex-pattern)
                    (operator regex-repetition-operator)
                    (lazy bool)))
      (:capture ((sub regex-pattern)))
      (:named-capture ((name string)
                       (sub regex-pattern)))
      (:group ((flags regex-flag-change)
               (sub regex-pattern)))
      (:set-flags ((flags regex-flag-change)))
      :pred regex-patternp)

    (fty::deflist regex-pattern-list
      :short "Fixtype of lists of patterns."
      :elt-type regex-pattern
      :true-listp t
      :elementp-of-nil nil
      :pred regex-pattern-listp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-pattern-capture-count
  :short "The number of capture groups of a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the groups with a number, with or without a name.
     The method @('captures_len') of the crate returns one more,
     since it also counts the whole match, whose number is 0."))

  (define regex-pattern-capture-count ((pattern regex-patternp))
    :returns (count natp :rule-classes (:rewrite :type-prescription))
    (regex-pattern-case
     pattern
     :concatenation (regex-pattern-list-capture-count pattern.items)
     :alternation (regex-pattern-list-capture-count pattern.items)
     :repetition (regex-pattern-capture-count pattern.sub)
     :capture (+ 1 (regex-pattern-capture-count pattern.sub))
     :named-capture (+ 1 (regex-pattern-capture-count pattern.sub))
     :group (regex-pattern-capture-count pattern.sub)
     :otherwise 0)
    :measure (regex-pattern-count pattern))

  (define regex-pattern-list-capture-count ((patterns regex-pattern-listp))
    :returns (count natp :rule-classes (:rewrite :type-prescription))
    :parents (regex-pattern-capture-count)
    :short "The number of capture groups of a list of patterns."
    (if (endp patterns)
        0
      (+ (regex-pattern-capture-count (car patterns))
         (regex-pattern-list-capture-count (cdr patterns))))
    :measure (regex-pattern-list-count patterns))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-pattern-capture-count)

  (fty::deffixequiv-mutual regex-pattern-capture-count))
