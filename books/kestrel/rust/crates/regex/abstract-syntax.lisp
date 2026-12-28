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
(include-book "kestrel/unicode/utf-8" :dir :system)
(include-book "kestrel/utilities/strings/strings-codes" :dir :system)

(include-book "centaur/fty/top" :dir :system)
(include-book "std/basic/controlled-configuration" :dir :system)
(include-book "xdoc/alter" :dir :system) ; for XDOC::WITHOUT-XDOC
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
     the letter @('a'), @('\\x{61}') and @('\\u0061') are one literal.
     There is one exception, because the crate makes one:
     where the Unicode mode is off,
     @('\\x') with two hexadecimal digits is a byte and not a character,
     so a literal keeps whether it is written in that way
     (see @(tsee regex-pattern)).
     The flags are kept as the pattern has them,
     since a flag changes what the forms after it mean;
     the white space and the comments that the flag @('x') allows
     are not kept.
     And the forms that differ only in how they are written
     are one constructor:
     @('\\pL') and @('\\p{L}'); @('(?P<name>exp)') and @('(?<name>exp)');
     @('\\b{start}') and @('\\<').")
   (xdoc::p
    "The name of a group, of a property or of a value
     is an ACL2 string, whose characters have codes below 256.
     A character of a name that is not ASCII
     is in the string as the characters
     whose codes are the bytes of its UTF-8 encoding.")
   (xdoc::p
    "These fixtypes do not mirror the types of the crate's own parser,
     the crate @('regex-syntax'), whose documentation says
     that it is an implementation detail of @('regex').
     Fixtypes that mirror its type @('Ast'),
     the trees that the crate makes of patterns,
     are in @(see regex-syntax-trees),
     and @(see regex-syntax-tree-patterns) gives the value
     of the fixtypes here that such a tree stands for.
     The concrete syntax is a grammar of the texts
     (see @(see regex-grammar)),
     and @(see regex-abstraction) gives the value of the fixtypes here
     that a tree of the grammar, and so a text, stands for.
     Not every value of these fixtypes is the pattern of a text:
     for example, a repetition of a concatenation
     needs a group around the concatenation.
     A value that is the pattern of a text is not always a pattern
     that the crate accepts:
     the translation says which ones it rejects
     (see @(see regex-translation)).")
   (xdoc::h3 "The functions of each fixtype")
   (xdoc::p
    "The types are introduced with @(tsee fty::deftagsum),
     @(tsee fty::defprod) and @(tsee fty::deflist).
     The topic of each type lists its constructors with their fields.
     A value of a type with several constructors is made by the function
     whose name is the name of the type, a hyphen
     and the keyword of the constructor,
     with the fields as arguments in the order of the list:
     @('(regex-pattern-repetition sub operator lazy)').
     The function whose name is that name, @('->') and the name of a field
     returns the field:
     @('(regex-pattern-repetition->sub pattern)').
     The name of the type followed by @('-kind')
     is the function that returns the keyword of a value,
     and followed by @('-case') it is the macro
     that distinguishes the values by their keywords.
     Each type has a recognizer, whose name ends with @('p');
     a fixer, whose name ends with @('-fix');
     and an equivalence, whose name ends with @('-equiv').
     Each constructor also has the macros that start with @('make-')
     and with @('change-'), which take the fields by keyword.")
   (xdoc::p
    "Apart from the recognizers, which have a topic of one line
     so that the signatures of functions link to the types,
     these functions and macros have no documentation topics of their own.
     The three events generate 321 topics for the types of this book,
     and all but those of the types themselves
     either repeat what the topics of the types say
     or say the same of every type.
     So we turn them off, with @('xdoc::without-xdoc')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel unsigned-byte-listp-8-of-uchar=>utf8-when-scalar-value-p
  (implies (unicode::scalar-value-p sv)
           (acl2::unsigned-byte-listp 8 (acl2::uchar=>utf8 sv)))
  :enable unicode::uchar?-is-scalar-value-p)

(defrulel unsigned-byte-listp-8-of-ustring=>utf8-when-scalar-value-listp
  (implies (unicode::scalar-value-listp svs)
           (acl2::unsigned-byte-listp 8 (acl2::ustring=>utf8 svs)))
  :induct (len svs)
  :enable len)

(define regex-name-from-scalar-values ((scalars unicode::scalar-value-listp))
  :returns (name stringp)
  :short "The name of the abstract syntax for a list of scalar values."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name of the abstract syntax is an ACL2 string
     whose characters have the codes of the bytes
     of the UTF-8 encoding of the name (see @(see regex-abstract-syntax)).
     The encoder is that of @('[books]/unicode')
     (@('acl2::ustring=>utf8'))."))
  (acl2::nats=>string
   (acl2::ustring=>utf8 (unicode::scalar-value-list-fix scalars)))
  :guard-hints
  (("Goal" :in-theory (enable unicode::ustring?-is-scalar-value-listp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-flag
   (:case-insensitive ())
   (:multi-line ())
   (:dot-matches-new-line ())
   (:crlf ())
   (:swap-greed ())
   (:unicode ())
   (:ignore-whitespace ())
   :pred regex-flagp))

(defxdoc regex-flag
  :short "Fixtype of the flags of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation has seven flags, each a letter.
     Two pairs of them differ only in the case of the letter,
     so the constructors, which have no fields,
     have the names of the methods of @('RegexBuilder')
     that set the same options:")
   (xdoc::ul
    (xdoc::li "@(':case-insensitive') is the flag @('i').")
    (xdoc::li "@(':multi-line') is the flag @('m').")
    (xdoc::li "@(':dot-matches-new-line') is the flag @('s').")
    (xdoc::li "@(':crlf') is the flag @('R').")
    (xdoc::li "@(':swap-greed') is the flag @('U').")
    (xdoc::li "@(':unicode') is the flag @('u').")
    (xdoc::li "@(':ignore-whitespace') is the flag @('x')."))
   (xdoc::p
    "All are off when a pattern starts, but @('u').")))

(defxdoc regex-flagp
  :parents (regex-flag)
  :short "Recognizer of the values of the type @(tsee regex-flag).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deflist regex-flag-list
   :elt-type regex-flag
   :true-listp t
   :elementp-of-nil nil
   :pred regex-flag-listp))

(defxdoc regex-flag-list
  :short "Fixtype of lists of flags of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The elements are values of the type @(tsee regex-flag).")))

(defxdoc regex-flag-listp
  :parents (regex-flag-list)
  :short "Recognizer of the values of the type @(tsee regex-flag-list).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-flag-change
   ((set regex-flag-list)
    (clear regex-flag-list))
   :pred regex-flag-changep))

(defxdoc regex-flag-change
  :short "Fixtype of the changes of flags that a pattern can have."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what is written between @('(?') and @(')') or @(':'),
     as in @('(?im-s)').
     The constructor is @('regex-flag-change'), with two fields,
     each a @(tsee regex-flag-list):")
   (xdoc::ul
    (xdoc::li "@('set'): the flags that are set.")
    (xdoc::li "@('clear'): the flags that are cleared, after the hyphen."))
   (xdoc::p
    "Both lists are empty for the group @('(?:exp)').")))

(defxdoc regex-flag-changep
  :parents (regex-flag-change)
  :short "Recognizer of the values of the type @(tsee regex-flag-change).")

;;;;;;;;;;;;;;;;;;;;

(define regex-flag-change-distinct-p ((change regex-flag-changep))
  :returns (yes/no booleanp)
  :short "Check that no flag is twice in a change of flags."
  :long
  (xdoc::topstring
   (xdoc::p
    "The crate rejects a change of flags that has a flag twice,
     whether the flag is set twice, cleared twice,
     or set and cleared: @('(?ii)'), @('(?-ii)'), @('(?i-i)').
     The flag @('x') counts as the others do."))
  (b* (((regex-flag-change change) change))
    (no-duplicatesp-equal (append change.set change.clear)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-assertion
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
   :pred regex-assertionp))

(defxdoc regex-assertion
  :short "Fixtype of the assertions of patterns,
          which the documentation lists under ``Empty matches''."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':start') is @('^') and @(':end') is @('$'),
      whose meaning depends on the flags @('m') and @('R').")
    (xdoc::li
     "@(':start-of-haystack') is @('\\A')
      and @(':end-of-haystack') is @('\\z').")
    (xdoc::li
     "@(':word-boundary') is @('\\b')
      and @(':not-word-boundary') is @('\\B').")
    (xdoc::li
     "@(':word-start') is @('\\b{start}'), also written @('\\<'),
      and @(':word-end') is @('\\b{end}'), also written @('\\>').")
    (xdoc::li
     "@(':word-start-half') is @('\\b{start-half}')
      and @(':word-end-half') is @('\\b{end-half}')."))))

(defxdoc regex-assertionp
  :parents (regex-assertion)
  :short "Recognizer of the values of the type @(tsee regex-assertion).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-perl-class
   (:digit ())
   (:space ())
   (:word ())
   :pred regex-perl-classp))

(defxdoc regex-perl-class
  :short "Fixtype of the Perl character classes of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:
     @(':digit') is @('\\d'), @(':space') is @('\\s')
     and @(':word') is @('\\w').
     The negated ones, @('\\D'), @('\\S') and @('\\W'),
     are these with a boolean, where a class is used.")))

(defxdoc regex-perl-classp
  :parents (regex-perl-class)
  :short "Recognizer of the values of the type @(tsee regex-perl-class).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ascii-class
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
   :pred regex-ascii-classp))

(defxdoc regex-ascii-class
  :short "Fixtype of the ASCII character classes of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the fourteen names that can be written
     between @('[:') and @(':]') in a bracketed class,
     as in @('[[:alpha:]]').
     The constructors have no fields, and their keywords are the names:
     @(':alnum'), @(':alpha'), @(':ascii'), @(':blank'), @(':cntrl'),
     @(':digit'), @(':graph'), @(':lower'), @(':print'), @(':punct'),
     @(':space'), @(':upper'), @(':word') and @(':xdigit').")))

(defxdoc regex-ascii-classp
  :parents (regex-ascii-class)
  :short "Recognizer of the values of the type @(tsee regex-ascii-class).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-unicode-class
   (:property ((name string)))
   (:property-value ((name string)
                     (value string)
                     (not-equal bool)))
   :pred regex-unicode-classp))

(defxdoc regex-unicode-class
  :short "Fixtype of the Unicode character classes of patterns."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':property'), with the field @('name'), a string:
      a class given by one name,
      as in @('\\p{Greek}') or @('\\pL').")
    (xdoc::li
     "@(':property-value'), with the fields @('name') and @('value'),
      which are strings, and @('not-equal'), a boolean:
      a class given by the name of a property and the name of a value,
      as in @('\\p{Script=Greek}').
      The boolean says whether the two are joined by @('!='),
      which negates the class."))
   (xdoc::p
    "The negation by @('\\P') is a boolean where a class is used.
     A name is as it is written, with its letter cases, its spaces,
     its underscores and its hyphens,
     which the crate disregards when it looks for the name
     (see @(tsee regex-property-key)).
     It does not have the white space and the comments
     that the flag @('x') lets a pattern have inside the braces.")))

(defxdoc regex-unicode-classp
  :parents (regex-unicode-class)
  :short "Recognizer of the values of the type @(tsee regex-unicode-class).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the types need induction.
  (local (set-induction-depth-limit 1))

  (xdoc::without-xdoc
   (fty::deftypes regex-class-sets

     (fty::deftagsum regex-class-set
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
       :elt-type regex-class-set
       :true-listp t
       :elementp-of-nil nil
       :pred regex-class-set-listp))))

(defxdoc regex-class-set
  :short "Fixtype of what a bracketed class of a pattern has
          between its brackets: a set of characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type is recursive, together with @(tsee regex-class-set-list).
     A scalar value is a @(tsee unicode::scalar-value).")
   (xdoc::ul
    (xdoc::li
     "@(':literal'), with the field @('char'), a scalar value:
      one character.")
    (xdoc::li
     "@(':range'), with the fields @('low') and @('high'),
      which are scalar values: @('a-z').")
    (xdoc::li
     "@(':ascii'), with the fields @('kind'),
      a @(tsee regex-ascii-class), and @('negated'), a boolean:
      an ASCII class, as in @('[:alpha:]'),
      negated in @('[:^alpha:]').")
    (xdoc::li
     "@(':perl'), with the fields @('kind'),
      a @(tsee regex-perl-class), and @('negated'), a boolean:
      a Perl class, as it can also be written outside the brackets.")
    (xdoc::li
     "@(':unicode'), with the fields @('class'),
      a @(tsee regex-unicode-class), and @('negated'), a boolean:
      a Unicode class, as it can also be written outside the brackets.")
    (xdoc::li
     "@(':bracketed'), with the fields @('negated'), a boolean,
      and @('set'), a set of characters:
      a nested class, as in @('[x[^xyz]]');
      the boolean is for the @('^').")
    (xdoc::li
     "@(':union'), with the field @('items'),
      a @(tsee regex-class-set-list):
      the items written one after the other.")
    (xdoc::li
     "@(':intersection'), @(':difference')
      and @(':symmetric-difference'),
      each with the fields @('left') and @('right'),
      which are sets of characters:
      @('&&'), @('--') and @('~~')."))))

(defxdoc regex-class-setp
  :parents (regex-class-set)
  :short "Recognizer of the values of the type @(tsee regex-class-set).")

(defxdoc regex-class-set-list
  :short "Fixtype of lists of sets of characters of bracketed classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The elements are values of the type @(tsee regex-class-set).")))

(defxdoc regex-class-set-listp
  :parents (regex-class-set-list)
  :short "Recognizer of the values
          of the type @(tsee regex-class-set-list).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp))) ; for the type with naturals

(xdoc::without-xdoc
 (fty::deftagsum regex-repetition-operator
   (:zero-or-more ())
   (:one-or-more ())
   (:zero-or-one ())
   (:exactly ((count nat)))
   (:at-least ((min nat)))
   (:between ((min nat)
              (max nat)))
   :pred regex-repetition-operatorp))

(local (in-theory (disable nfix natp)))

(defxdoc regex-repetition-operator
  :short "Fixtype of the repetition operators of patterns."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':zero-or-more'), @(':one-or-more') and @(':zero-or-one'),
      without fields: @('*'), @('+') and @('?').")
    (xdoc::li
     "@(':exactly'), with the field @('count'), a natural number:
      @('{n}').")
    (xdoc::li
     "@(':at-least'), with the field @('min'), a natural number:
      @('{n,}').")
    (xdoc::li
     "@(':between'), with the fields @('min') and @('max'),
      which are natural numbers: @('{n,m}')."))
   (xdoc::p
    "Whether a repetition is lazy, with a @('?') after the operator,
     is a boolean of the repetition.")))

(defxdoc regex-repetition-operatorp
  :parents (regex-repetition-operator)
  :short "Recognizer of the values
          of the type @(tsee regex-repetition-operator).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the types need induction.
  (local (set-induction-depth-limit 1))

  (xdoc::without-xdoc
   (fty::deftypes regex-patterns

     (fty::deftagsum regex-pattern
       (:empty ())
       (:literal ((char unicode::scalar-value)
                  (fixed-hex bool)))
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
       :elt-type regex-pattern
       :true-listp t
       :elementp-of-nil nil
       :pred regex-pattern-listp))))

(defxdoc regex-pattern
  :short "Fixtype of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type is recursive, together with @(tsee regex-pattern-list).")
   (xdoc::ul
    (xdoc::li
     "@(':empty'), without fields: the pattern with no character.")
    (xdoc::li
     "@(':literal'), with the fields @('char'),
      a @(tsee unicode::scalar-value), and @('fixed-hex'), a boolean:
      one character.
      The boolean says whether it is written as @('\\x')
      with two hexadecimal digits, as in @('\\x7F').
      Where the Unicode mode is on, that is the character
      like every other way of writing it;
      where it is off, it is the byte,
      and the crate rejects a pattern for a @('&str')
      in which such a byte is 0x80 or more.")
    (xdoc::li
     "@(':dot'), without fields: @('.').")
    (xdoc::li
     "@(':perl-class'), with the fields @('kind'),
      a @(tsee regex-perl-class), and @('negated'), a boolean:
      @('\\d'), @('\\s') or @('\\w'), or one of the three negated.")
    (xdoc::li
     "@(':unicode-class'), with the fields @('class'),
      a @(tsee regex-unicode-class), and @('negated'), a boolean:
      @('\\p{...}'), or @('\\P{...}') negated.")
    (xdoc::li
     "@(':bracketed-class'), with the fields @('negated'), a boolean,
      and @('set'), a @(tsee regex-class-set):
      @('[...]'); the boolean is for a @('^')
      after the opening bracket.")
    (xdoc::li
     "@(':assertion'), with the field @('kind'),
      a @(tsee regex-assertion):
      one of the forms that match an empty stretch.")
    (xdoc::li
     "@(':concatenation') and @(':alternation'),
      each with the field @('items'), a @(tsee regex-pattern-list):
      @('xy') and @('x|y').")
    (xdoc::li
     "@(':repetition'), with the fields @('sub'), a pattern,
      @('operator'), a @(tsee regex-repetition-operator),
      and @('lazy'), a boolean:
      a pattern with a repetition operator,
      lazy if a @('?') follows the operator.")
    (xdoc::li
     "@(':capture'), with the field @('sub'), a pattern:
      the numbered group @('(exp)').")
    (xdoc::li
     "@(':named-capture'), with the fields @('name'), a string,
      and @('sub'), a pattern:
      the group with a name, which also has a number.")
    (xdoc::li
     "@(':group'), with the fields @('flags'),
      a @(tsee regex-flag-change), and @('sub'), a pattern:
      the group without a capture
      that changes flags for the pattern inside it, @('(?flags:exp)');
      with no flag it is @('(?:exp)').")
    (xdoc::li
     "@(':set-flags'), with the field @('flags'),
      a @(tsee regex-flag-change):
      @('(?flags)'), which changes flags
      up to the end of the group that it is in."))))

(defxdoc regex-patternp
  :parents (regex-pattern)
  :short "Recognizer of the values of the type @(tsee regex-pattern).")

(defxdoc regex-pattern-list
  :short "Fixtype of lists of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The elements are values of the type @(tsee regex-pattern).")))

(defxdoc regex-pattern-listp
  :parents (regex-pattern-list)
  :short "Recognizer of the values of the type @(tsee regex-pattern-list).")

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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local
 (defthm string-listp-of-append-when-string-listp
   (implies (and (string-listp x)
                 (string-listp y))
            (string-listp (append x y)))
   :hints (("Goal"
            :induct (len x)
            :in-theory (enable binary-append string-listp len)))))

(defines regex-pattern-capture-names
  :short "The names of the named capture groups of a pattern,
          in the order of their opening parentheses."
  :long
  (xdoc::topstring
   (xdoc::p
    "The crate rejects a pattern in which two groups have the same name:
     its parser keeps the names that it has read
     (the function @('add_capture_name') of the file
     @('src/ast/parse.rs') of @('regex-syntax') 0.8.12)."))

  (define regex-pattern-capture-names ((pattern regex-patternp))
    :returns (names string-listp)
    (regex-pattern-case
     pattern
     :concatenation (regex-pattern-list-capture-names pattern.items)
     :alternation (regex-pattern-list-capture-names pattern.items)
     :repetition (regex-pattern-capture-names pattern.sub)
     :capture (regex-pattern-capture-names pattern.sub)
     :named-capture (cons pattern.name
                          (regex-pattern-capture-names pattern.sub))
     :group (regex-pattern-capture-names pattern.sub)
     :otherwise nil)
    :measure (regex-pattern-count pattern))

  (define regex-pattern-list-capture-names ((patterns regex-pattern-listp))
    :returns (names string-listp)
    :parents (regex-pattern-capture-names)
    :short "The names of the named capture groups of a list of patterns."
    (if (endp patterns)
        nil
      (append (regex-pattern-capture-names (car patterns))
              (regex-pattern-list-capture-names (cdr patterns))))
    :measure (regex-pattern-list-count patterns))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :returns-hints (("Goal" :in-theory (enable string-listp)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-pattern-capture-names)

  (fty::deffixequiv-mutual regex-pattern-capture-names))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-class-set-nesting
  :short "How deep the parts of a set of a bracketed class are nested,
          as the parser of the crate counts it."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regex-pattern-nesting).
     A bracketed class inside the set counts for one,
     and so do a set operation
     and a union of two or more items.
     A union of one item is that item for the parser,
     and a union of no item is nothing."))

  (define regex-class-set-nesting ((set regex-class-setp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    (regex-class-set-case
     set
     :bracketed (+ 1 (regex-class-set-nesting set.set))
     :union (b* ((depth (regex-class-set-list-nesting set.items)))
              (if (and (consp set.items)
                       (consp (cdr set.items)))
                  (+ 1 depth)
                depth))
     :intersection (+ 1 (max (regex-class-set-nesting set.left)
                             (regex-class-set-nesting set.right)))
     :difference (+ 1 (max (regex-class-set-nesting set.left)
                           (regex-class-set-nesting set.right)))
     :symmetric-difference (+ 1 (max (regex-class-set-nesting set.left)
                                     (regex-class-set-nesting set.right)))
     :otherwise 0)
    :measure (regex-class-set-count set))

  (define regex-class-set-list-nesting ((sets regex-class-set-listp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    :parents (regex-class-set-nesting)
    :short "The largest nesting of the sets of a list."
    (if (endp sets)
        0
      (max (regex-class-set-nesting (car sets))
           (regex-class-set-list-nesting (cdr sets))))
    :measure (regex-class-set-list-count sets))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-class-set-nesting)

  (fty::deffixequiv-mutual regex-class-set-nesting))

;;;;;;;;;;;;;;;;;;;;

(defines regex-pattern-nesting
  :short "How deep the parts of a pattern are nested,
          as the parser of the crate counts it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The crate rejects a pattern that is nested deeper than a limit,
     which is an option of @('RegexBuilder') (@('nest_limit'))
     and is 250 for @('Regex::new').
     Its documentation says that the limit is on the syntax tree
     of the parser and that @('a') has the depth 0 and @('ab') the depth 1.
     The count here is that of the parser
     (the type @('NestLimiter') of the file @('src/ast/parse.rs')
     of @('regex-syntax') 0.8.12):")
   (xdoc::ul
    (xdoc::li
     "A group of any kind, a repetition and a bracketed class
      count for one each, around what is inside them.")
    (xdoc::li
     "A concatenation or an alternation of two or more patterns
      counts for one.
      One of fewer patterns does not count:
      the parser makes no concatenation of one pattern.")
    (xdoc::li
     "Inside a bracketed class the count goes on
      (see @(tsee regex-class-set-nesting))."))
   (xdoc::p
    "So the depth is that of the pattern as it is written:
     a concatenation directly inside a concatenation,
     which cannot be written, would count for two here."))

  (define regex-pattern-nesting ((pattern regex-patternp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    (regex-pattern-case
     pattern
     :bracketed-class (+ 1 (regex-class-set-nesting pattern.set))
     :concatenation (b* ((depth (regex-pattern-list-nesting pattern.items)))
                      (if (and (consp pattern.items)
                               (consp (cdr pattern.items)))
                          (+ 1 depth)
                        depth))
     :alternation (b* ((depth (regex-pattern-list-nesting pattern.items)))
                    (if (and (consp pattern.items)
                             (consp (cdr pattern.items)))
                        (+ 1 depth)
                      depth))
     :repetition (+ 1 (regex-pattern-nesting pattern.sub))
     :capture (+ 1 (regex-pattern-nesting pattern.sub))
     :named-capture (+ 1 (regex-pattern-nesting pattern.sub))
     :group (+ 1 (regex-pattern-nesting pattern.sub))
     :otherwise 0)
    :measure (regex-pattern-count pattern))

  (define regex-pattern-list-nesting ((patterns regex-pattern-listp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    :parents (regex-pattern-nesting)
    :short "The largest nesting of the patterns of a list."
    (if (endp patterns)
        0
      (max (regex-pattern-nesting (car patterns))
           (regex-pattern-list-nesting (cdr patterns))))
    :measure (regex-pattern-list-count patterns))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-pattern-nesting)

  (fty::deffixequiv-mutual regex-pattern-nesting))

;;;;;;;;;;;;;;;;;;;;

(define regex-nest-limit ()
  :returns (limit natp :rule-classes (:rewrite :type-prescription))
  :short "The deepest nesting of a pattern that @('Regex::new') accepts."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the value that @('Regex::new') gives
     the option @('nest_limit') of @('RegexBuilder')
     (see @(tsee regex-pattern-nesting))."))
  250)
