; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "unicode-classes")

(include-book "kestrel/unicode/regular-expression-line-variants" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-translation
  :parents (regex-crate)
  :short "The regular expression that a pattern
          of the crate @('regex') stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode library has an abstract syntax of regular expressions
     and says which stretches of a text each one matches
     (see @(see unicode::regular-expressions)).
     Its regular expressions have no flags:
     where a specification leaves a choice,
     or an implementation does not follow one,
     that library has a definition for each behavior.
     A pattern of the crate has flags (see @(see regex-abstract-syntax)),
     and the translation here says which definition
     each form of a pattern is, under the flags that hold where it is.
     So the choices of the crate are stated in one place,
     and the matches of a pattern are those
     of the regular expression that it translates to.")
   (xdoc::p
    "The flags that hold change along a pattern:
     @('(?flags)') changes them up to the end of the group that it is in,
     also in the alternatives after it,
     and @('(?flags:exp)') changes them for @('exp') only.
     So the translation takes the flags that hold before a pattern
     and returns the flags that hold after it;
     a group returns the flags that it was given.")
   (xdoc::p
    "The patterns are those that @('Regex::new') compiles,
     which are searched in a @('&str').
     The flag @('x') changes how a pattern is written
     and not what it stands for.
     The translation takes a version of Unicode,
     that of the tables of the crate,
     because the names that a Unicode class can have
     are those of a version.
     What the translation says of the crate
     has been compared with the crate itself
     (see @(see regex-differential-testing)).")
   (xdoc::h3 "The patterns with no translation")
   (xdoc::p
    "The translation returns an error for a pattern
     that the crate rejects for one of the following reasons.
     The first five are errors of the parser of the crate,
     and the others of its translator
     (the files @('src/ast/parse.rs') and @('src/hir/translate.rs')
     of @('regex-syntax') 0.8.12).")
   (xdoc::ul
    (xdoc::li
     "A range of a bracketed class whose first character
      is after its last one, or @('{n,m}') with @('n') above @('m').")
    (xdoc::li
     "A number of a repetition that is 4,294,967,296 or more:
      the parser reads the number as 32 bits.")
    (xdoc::li
     "A repetition of an item that changes flags, such as @('(?i)*'),
      or of nothing.")
    (xdoc::li
     "A change of flags with a flag twice,
      among the flags that it sets and those that it clears
      (@('(?ii)'), @('(?i-i:a)')),
      and an item that changes no flag (@('(?)')).")
    (xdoc::li
     "For a whole pattern (see @(tsee regex-pattern-regular-expression)):
      two capture groups with the same name,
      and a pattern that is nested deeper than the limit
      (see @(tsee regex-pattern-nesting)).")
    (xdoc::li
     "A Unicode class with a name that the crate does not accept
      (see @(see regex-unicode-classes)).")
    (xdoc::li
     "Where the Unicode mode is off (the flag @('u') is cleared),
      a form that could match a byte that is not ASCII,
      and so a stretch that is not UTF-8:
      the dot; a negated class of any kind,
      which is @('\\D'), @('\\S'), @('\\W'), @('[^...]')
      or @('[:^name:]'), also inside a bracketed class
      and whatever the class is combined with;
      and a literal of 0x80 or more
      written as @('\\x') with two hexadecimal digits.")
    (xdoc::li
     "Where the Unicode mode is off, a character of a bracketed class,
      alone or at an end of a range, that is not ASCII;
      and a Unicode class."))
   (xdoc::h3 "What the translation does not look at")
   (xdoc::ul
    (xdoc::li
     "The size of the compiled pattern.
      @('Regex::new') returns the error @('CompiledTooBig'),
      and not a syntax error, when the automaton that it builds
      for a pattern is larger than a limit
      (the option @('size_limit') of @('RegexBuilder'),
      10 MiB for @('Regex::new')):
      it does so for @('a{1000000}'), which has a translation.
      The size is that of a data structure of the crate
      @('regex-automata'), which is not modelled here.
      So a pattern that the crate accepts has a translation,
      and a pattern with a translation is accepted
      unless it is too big.")
    (xdoc::li
     "The characters of the name of a capture group.
      The parser accepts a name that is not empty,
      that starts with a low line or an alphabetic character,
      and that goes on with low lines, full stops,
      square brackets and alphanumeric characters,
      where alphabetic and alphanumeric are the methods
      @('is_alphabetic') and @('is_alphanumeric')
      of the type @('char') of the Rust standard library:
      so they follow the version of Unicode of that library,
      which need not be that of the tables of the crate.
      This belongs with the concrete syntax.")
    (xdoc::li
     "The options of @('RegexBuilder') other than the flags:
      the translation is for the values that @('Regex::new') gives them
      (among them, the line terminator U+000A
      and no octal escapes).")
    (xdoc::li
     "The features of the crate:
      the translation is for the crate built with its default features,
      which include all its Unicode tables.")))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-flags
   ((case-insensitive bool)
    (multi-line bool)
    (dot-matches-new-line bool)
    (crlf bool)
    (swap-greed bool)
    (unicode bool)
    (ignore-whitespace bool))
   :pred regex-flagsp))

(defxdoc regex-flags
  :short "Fixtype of the flags that hold at a place of a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-flags'), with seven fields,
     each a boolean, one for each flag (see @(tsee regex-flag)):
     @('case-insensitive'), @('multi-line'), @('dot-matches-new-line'),
     @('crlf'), @('swap-greed'), @('unicode') and @('ignore-whitespace').
     As for the types of @(see regex-abstract-syntax),
     the functions and macros that come with the type
     have no topics of their own.")))

(defxdoc regex-flagsp
  :parents (regex-flags)
  :short "Recognizer of the values of the type @(tsee regex-flags).")

;;;;;;;;;;;;;;;;;;;;

(define regex-flags-at-start ()
  :returns (flags regex-flagsp)
  :short "The flags that hold where a pattern starts."
  :long
  (xdoc::topstring
   (xdoc::p
    "Only the flag @('u') is on.
     These are the flags of a pattern that @('Regex::new') compiles;
     a @('RegexBuilder') can start with others."))
  (make-regex-flags :case-insensitive nil
                    :multi-line nil
                    :dot-matches-new-line nil
                    :crlf nil
                    :swap-greed nil
                    :unicode t
                    :ignore-whitespace nil))

;;;;;;;;;;;;;;;;;;;;

(define regex-flags-with ((flag regex-flagp)
                          (value booleanp)
                          (flags regex-flagsp))
  :returns (new-flags regex-flagsp)
  :short "The flags with one of them set or cleared."
  (b* ((value (and value t)))
    (regex-flag-case
     flag
     :case-insensitive (change-regex-flags flags :case-insensitive value)
     :multi-line (change-regex-flags flags :multi-line value)
     :dot-matches-new-line (change-regex-flags flags
                                               :dot-matches-new-line value)
     :crlf (change-regex-flags flags :crlf value)
     :swap-greed (change-regex-flags flags :swap-greed value)
     :unicode (change-regex-flags flags :unicode value)
     :ignore-whitespace (change-regex-flags flags
                                            :ignore-whitespace value)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-flags-with-list ((list regex-flag-listp)
                               (value booleanp)
                               (flags regex-flagsp))
  :returns (new-flags regex-flagsp)
  :short "The flags with those of a list set, or cleared."
  (if (endp list)
      (regex-flags-fix flags)
    (regex-flags-with-list (cdr list)
                           value
                           (regex-flags-with (car list) value flags)))
  :hooks (:fix))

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

;;;;;;;;;;;;;;;;;;;;

(define regex-flags-after-change ((change regex-flag-changep)
                                  (flags regex-flagsp))
  :returns (new-flags regex-flagsp)
  :short "The flags after a change of flags of a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flags of the first list are set
     and then those of the second list are cleared.
     The translation uses this for the changes
     in which no flag is twice
     (see @(tsee regex-flag-change-distinct-p))."))
  (b* (((regex-flag-change change) change))
    (regex-flags-with-list change.clear
                           nil
                           (regex-flags-with-list change.set t flags)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ascii-class-ranges ((kind regex-ascii-classp))
  :returns (ranges unicode::range-listp)
  :short "The ranges of an ASCII class of a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the ranges that the documentation of the crate
     gives for each name."))
  (regex-ascii-class-case
   kind
   :alnum (list (unicode::range #x30 #x39)
                (unicode::range #x41 #x5A)
                (unicode::range #x61 #x7A))
   :alpha (list (unicode::range #x41 #x5A)
                (unicode::range #x61 #x7A))
   :ascii (list (unicode::range #x00 #x7F))
   :blank (list (unicode::range #x09 #x09)
                (unicode::range #x20 #x20))
   :cntrl (list (unicode::range #x00 #x1F)
                (unicode::range #x7F #x7F))
   :digit (list (unicode::range #x30 #x39))
   :graph (list (unicode::range #x21 #x7E))
   :lower (list (unicode::range #x61 #x7A))
   :print (list (unicode::range #x20 #x7E))
   :punct (list (unicode::range #x21 #x2F)
                (unicode::range #x3A #x40)
                (unicode::range #x5B #x60)
                (unicode::range #x7B #x7E))
   :space (list (unicode::range #x09 #x0D)
                (unicode::range #x20 #x20))
   :upper (list (unicode::range #x41 #x5A))
   :word (list (unicode::range #x30 #x39)
               (unicode::range #x41 #x5A)
               (unicode::range #x5F #x5F)
               (unicode::range #x61 #x7A))
   :xdigit (list (unicode::range #x30 #x39)
                 (unicode::range #x41 #x46)
                 (unicode::range #x61 #x66)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-empty-class ()
  :returns (class unicode::character-class-p)
  :short "The class of the Unicode library that has no code point."
  (unicode::character-class-range-list nil))

;;;;;;;;;;;;;;;;;;;;

(define regex-range-other-case ((range unicode::range-p))
  :returns (ranges unicode::range-listp)
  :short "The ASCII letters of the other case
          than the ASCII letters of a range."
  :long
  (xdoc::topstring
   (xdoc::p
    "The capital letters are 0x20 below the small ones.
     The result has at most two ranges:
     the capital letters of the small letters of the range,
     and the small letters of its capital letters."))
  (b* (((unicode::range range) range)
       (small-min (max range.min #x61))
       (small-max (min range.max #x7A))
       (capital-min (max range.min #x41))
       (capital-max (min range.max #x5A)))
    (append (and (<= small-min small-max)
                 (list (unicode::range (- small-min #x20)
                                       (- small-max #x20))))
            (and (<= capital-min capital-max)
                 (list (unicode::range (+ capital-min #x20)
                                       (+ capital-max #x20))))))
  :guard-hints (("Goal" :in-theory (enable unicode::code-point-p max min)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel range-listp-of-append
  (implies (and (unicode::range-listp x)
                (unicode::range-listp y))
           (unicode::range-listp (append x y)))
  :induct (len x)
  :enable (append len))

(define regex-ascii-case-closure ((ranges unicode::range-listp))
  :returns (new-ranges unicode::range-listp)
  :short "A list of ranges with the ASCII letters of the other case
          than its ASCII letters."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is how the crate disregards case
     where the Unicode mode is off:
     @('k') matches @('K') and not U+212A KELVIN SIGN,
     which matches it where the Unicode mode is on."))
  (if (endp ranges)
      nil
    (cons (unicode::range-fix (car ranges))
          (append (regex-range-other-case (car ranges))
                  (regex-ascii-case-closure (cdr ranges)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ranges-ascii-p ((ranges unicode::range-listp))
  :returns (yes/no booleanp)
  :short "Check that no range of a list goes beyond the ASCII characters."
  (if (endp ranges)
      t
    (and (<= (unicode::range->max (car ranges)) #x7F)
         (regex-ranges-ascii-p (cdr ranges))))
  :hooks nil

  ///

  (fty::deffixequiv regex-ranges-ascii-p
    :hints (("Goal"
             :induct (regex-ranges-ascii-p ranges)
             :expand ((regex-ranges-ascii-p
                       (unicode::range-list-fix ranges)))))))

;;;;;;;;;;;;;;;;;;;;

(define regex-range-class ((ranges unicode::range-listp)
                           (flags regex-flagsp))
  :returns (mv (erp booleanp)
               (class unicode::character-class-p))
  :short "The class of the Unicode library that characters
          and ranges of characters of a pattern stand for."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the Unicode mode is on, it is the class of the ranges;
     with the flag @('i'), it is the closure of that class
     under the simple case foldings of Unicode
     (see @(see unicode::case-insensitive-matching)).
     Where the Unicode mode is off, there is no translation
     if a range goes beyond the ASCII characters;
     otherwise it is the class of the ranges, and with the flag @('i')
     that of @(tsee regex-ascii-case-closure).")
   (xdoc::p
    "So the flag @('i') is applied to the characters and the ranges
     that are written, before any negation and any set operation:
     @('(?i)[^k]') matches neither @('K') nor U+212A KELVIN SIGN,
     and @('(?i)[k&&[^K]]') matches nothing."))
  (b* (((regex-flags flags) flags)
       (ranges (unicode::range-list-fix ranges))
       ((when flags.unicode)
        (b* ((class (unicode::character-class-range-list ranges)))
          (mv nil
              (if flags.case-insensitive
                  (unicode::character-class-case-closure class)
                class))))
       ((unless (regex-ranges-ascii-p ranges)) (mv t (regex-empty-class))))
    (mv nil
        (unicode::character-class-range-list
         (if flags.case-insensitive
             (regex-ascii-case-closure ranges)
           ranges))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-class-negation ((negated booleanp)
                              (class unicode::character-class-p)
                              (flags regex-flagsp))
  :returns (mv (erp booleanp)
               (new-class unicode::character-class-p))
  :short "A class of the Unicode library, or its complement
          if the pattern negates it."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the Unicode mode is off, there is no translation
     for a negated class: the crate rejects it.")
   (xdoc::p
    "The complement of the Unicode library is in the set
     of all the code points, which has the surrogates.
     A text that the crate searches is a @('&str'),
     which has none, so they make no difference."))
  (cond ((not negated) (mv nil (unicode::character-class-fix class)))
        ((regex-flags->unicode flags)
         (mv nil (unicode::character-class-complement class)))
        (t (mv t (regex-empty-class))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-word-class ((flags regex-flagsp))
  :returns (class unicode::character-class-p)
  :short "The class of the word characters of the crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the Unicode mode is on, this is the compatibility property
     @('word') of [UTS #18, Annex C] in its Standard variant
     (see @(see unicode::compatibility-properties)).
     Where it is off, it is the ASCII class @('word'):
     the ASCII letters and digits and the low line.
     The class @('\\w') and the word boundaries use it."))
  (if (regex-flags->unicode flags)
      (unicode::character-class-compatibility
       (unicode::compatibility-property-word)
       (unicode::compatibility-variant-standard))
    (unicode::character-class-range-list
     (regex-ascii-class-ranges (regex-ascii-class-word))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-perl-class-translation ((kind regex-perl-classp)
                                      (negated booleanp)
                                      (flags regex-flagsp))
  :returns (mv (erp booleanp)
               (class unicode::character-class-p))
  :short "The class of the Unicode library
          that a Perl class of a pattern stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the Unicode mode is on, the three are
     the compatibility properties @('digit'), @('space') and @('word')
     of [UTS #18, Annex C], in the Standard variant.
     The flag @('i') does not change them:
     each is closed under the simple case foldings
     in the supported versions of Unicode, which a test checks.")
   (xdoc::p
    "Where the Unicode mode is off, they are the ASCII classes
     of the same names, and a negated one has no translation."))
  (b* (((unless (regex-flags->unicode flags))
        (b* (((when negated) (mv t (regex-empty-class))))
          (regex-range-class
           (regex-ascii-class-ranges
            (regex-perl-class-case kind
                                   :digit (regex-ascii-class-digit)
                                   :space (regex-ascii-class-space)
                                   :word (regex-ascii-class-word)))
           flags)))
       (class (regex-perl-class-case
               kind
               :digit (unicode::character-class-compatibility
                       (unicode::compatibility-property-digit)
                       (unicode::compatibility-variant-standard))
               :space (unicode::character-class-compatibility
                       (unicode::compatibility-property-space)
                       (unicode::compatibility-variant-standard))
               :word (regex-word-class flags))))
    (regex-class-negation negated class flags))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-unicode-class-translation ((class regex-unicode-classp)
                                         (negated booleanp)
                                         (flags regex-flagsp)
                                         (ver unicode::versionp))
  :returns (mv (erp booleanp)
               (new-class unicode::character-class-p))
  :short "The class of the Unicode library
          that a Unicode class of a pattern stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is no translation where the Unicode mode is off,
     and for names that the crate does not accept
     (see @(tsee regex-unicode-class-names-class)).
     With the flag @('i'), the class of the names
     is closed under the simple case foldings of Unicode.
     Then it is negated if the pattern negates it once:
     with @('\\P') or with @('!='), and not with both.
     So @('(?i)\\P{Lu}') matches no letter that has an uppercase form."))
  (b* (((regex-flags flags) flags)
       (none (regex-empty-class))
       ((unless flags.unicode) (mv t none))
       ((mv erp names-class) (regex-unicode-class-names-class class ver))
       ((when erp) (mv t none))
       (not-equal (regex-unicode-class-case class
                                            :property nil
                                            :property-value class.not-equal))
       (class (if flags.case-insensitive
                  (unicode::character-class-case-closure names-class)
                names-class)))
    (mv nil
        (if (if negated (not not-equal) not-equal)
            (unicode::character-class-complement class)
          class)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defines regex-class-set-translation
  :short "The class of the Unicode library that a set of characters
          of a bracketed class stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says that there is no translation:
     see @(see regex-translation) for the cases.")
   (xdoc::p
    "The items written one after the other are a union.
     With no item it is the class with no character:
     the crate accepts @('[a&&]'), which matches nothing."))

  (define regex-class-set-translation ((set regex-class-setp)
                                       (flags regex-flagsp)
                                       (ver unicode::versionp))
    :returns (mv (erp booleanp)
                 (class unicode::character-class-p))
    (regex-class-set-case
     set
     :literal (regex-range-class (list (unicode::range set.char set.char))
                                 flags)
     :range (if (<= set.low set.high)
                (regex-range-class (list (unicode::range set.low set.high))
                                   flags)
              (mv t (regex-empty-class)))
     :ascii (b* (((mv erp class)
                  (regex-range-class (regex-ascii-class-ranges set.kind)
                                     flags))
                 ((when erp) (mv t (regex-empty-class))))
              (regex-class-negation set.negated class flags))
     :perl (regex-perl-class-translation set.kind set.negated flags)
     :unicode (regex-unicode-class-translation set.class
                                               set.negated
                                               flags
                                               ver)
     :bracketed (b* (((mv erp class)
                      (regex-class-set-translation set.set flags ver))
                     ((when erp) (mv t (regex-empty-class))))
                  (regex-class-negation set.negated class flags))
     :union (regex-class-set-list-translation set.items flags ver)
     :intersection
     (b* (((mv erp left) (regex-class-set-translation set.left flags ver))
          ((when erp) (mv t (regex-empty-class)))
          ((mv erp right)
           (regex-class-set-translation set.right flags ver))
          ((when erp) (mv t (regex-empty-class))))
       (mv nil (unicode::character-class-intersection left right)))
     :difference
     (b* (((mv erp left) (regex-class-set-translation set.left flags ver))
          ((when erp) (mv t (regex-empty-class)))
          ((mv erp right)
           (regex-class-set-translation set.right flags ver))
          ((when erp) (mv t (regex-empty-class))))
       (mv nil (unicode::character-class-difference left right)))
     :symmetric-difference
     (b* (((mv erp left) (regex-class-set-translation set.left flags ver))
          ((when erp) (mv t (regex-empty-class)))
          ((mv erp right)
           (regex-class-set-translation set.right flags ver))
          ((when erp) (mv t (regex-empty-class))))
       (mv nil
           (unicode::character-class-symmetric-difference left right))))
    :measure (regex-class-set-count set))

  (define regex-class-set-list-translation ((sets regex-class-set-listp)
                                            (flags regex-flagsp)
                                            (ver unicode::versionp))
    :returns (mv (erp booleanp)
                 (class unicode::character-class-p))
    :parents (regex-class-set-translation)
    :short "The class of the Unicode library that the union
            of a list of sets of characters stands for."
    (b* (((when (endp sets)) (mv nil (regex-empty-class)))
         ((mv erp first)
          (regex-class-set-translation (car sets) flags ver))
         ((when erp) (mv t (regex-empty-class)))
         ((when (endp (cdr sets))) (mv nil first))
         ((mv erp rest)
          (regex-class-set-list-translation (cdr sets) flags ver))
         ((when erp) (mv t (regex-empty-class))))
      (mv nil (unicode::character-class-union first rest)))
    :measure (regex-class-set-list-count sets))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-class-set-translation)

  (fty::deffixequiv-mutual regex-class-set-translation))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-literal-translation ((char unicode::scalar-value-p)
                                   (fixed-hex booleanp)
                                   (flags regex-flagsp))
  :returns (mv (erp booleanp)
               (regex unicode::regular-expression-p))
  :short "The regular expression of the Unicode library
          that a literal of a pattern stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the Unicode mode is on, and for an ASCII character
     where it is off, it is the class of @(tsee regex-range-class)
     for the character alone, which has the flag @('i').
     Where the Unicode mode is off, a character that is not ASCII
     stands for itself, with or without the flag @('i'),
     unless it is written as @('\\x') with two hexadecimal digits:
     then it is a byte, and there is no translation."))
  (b* ((char (unicode::scalar-value-fix char))
       (ranges (list (unicode::range char char)))
       ((when (or (regex-flags->unicode flags)
                  (<= char #x7F)))
        (b* (((mv erp class) (regex-range-class ranges flags)))
          (mv erp (unicode::regular-expression-class class))))
       ((when fixed-hex) (mv t (unicode::regular-expression-empty))))
    (mv nil
        (unicode::regular-expression-class
         (unicode::character-class-range-list ranges))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-dot-translation ((flags regex-flagsp))
  :returns (mv (erp booleanp)
               (regex unicode::regular-expression-p))
  :short "The regular expression of the Unicode library
          that the dot of a pattern stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "With the flag @('s') it is any character.
     Without it, it is any character but U+000A,
     and with the flag @('R') any character but U+000A and U+000D.
     Where the Unicode mode is off there is no translation."))
  (b* (((regex-flags flags) flags)
       ((unless flags.unicode) (mv t (unicode::regular-expression-empty)))
       (excluded (cond (flags.dot-matches-new-line nil)
                       (flags.crlf (list (unicode::range #x0A #x0A)
                                         (unicode::range #x0D #x0D)))
                       (t (list (unicode::range #x0A #x0A))))))
    (mv nil
        (unicode::regular-expression-class
         (unicode::character-class-complement
          (unicode::character-class-range-list excluded)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-assertion-translation ((kind regex-assertionp)
                                     (flags regex-flagsp))
  :returns (regex unicode::regular-expression-p)
  :short "The regular expression of the Unicode library
          that an assertion of a pattern stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without the flag @('m'), @('^') and @('$') are the start
     and the end of the text, with or without the flag @('R').
     With the flag @('m') they are the start and the end of a line,
     where a line ends with U+000A alone;
     and with the flags @('m') and @('R'), where a line ends
     with U+000D U+000A, U+000D or U+000A
     (see @(see unicode::regular-expression-line-variants)).")
   (xdoc::p
    "The six word boundaries are those of the class
     of the word characters, which the flag @('u') chooses
     (see @(tsee regex-word-class)):
     see @(see unicode::regular-expression-boundaries)."))
  (b* (((regex-flags flags) flags)
       (word (regex-word-class flags)))
    (regex-assertion-case
     kind
     :start (cond ((not flags.multi-line)
                   (unicode::regular-expression-start-of-text))
                  (flags.crlf
                   (unicode::regular-expression-start-of-crlf-line))
                  (t (unicode::regular-expression-start-of-lf-line)))
     :end (cond ((not flags.multi-line)
                 (unicode::regular-expression-end-of-text))
                (flags.crlf
                 (unicode::regular-expression-end-of-crlf-line))
                (t (unicode::regular-expression-end-of-lf-line)))
     :start-of-haystack (unicode::regular-expression-start-of-text)
     :end-of-haystack (unicode::regular-expression-end-of-text)
     :word-boundary (unicode::regular-expression-class-boundary word)
     :not-word-boundary (unicode::regular-expression-not-class-boundary
                         word)
     :word-start (unicode::regular-expression-class-start word)
     :word-end (unicode::regular-expression-class-end word)
     :word-start-half (unicode::regular-expression-not-preceded-by word)
     :word-end-half (unicode::regular-expression-not-followed-by word)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-repetition-translation ((sub unicode::regular-expression-p)
                                      (operator regex-repetition-operatorp)
                                      (lazy booleanp)
                                      (flags regex-flagsp))
  :returns (mv (erp booleanp)
               (regex unicode::regular-expression-p))
  :short "The regular expression of the Unicode library
          that a repetition of a pattern stands for,
          from that of the pattern that is repeated."
  :long
  (xdoc::topstring
   (xdoc::p
    "The repetition is greedy if it is not written as lazy;
     the flag @('U') swaps the two.
     The first result says that there is no translation:
     that is so for @('{n,m}') with @('n') above @('m'),
     and for a number that does not fit in 32 bits,
     both of which the crate rejects."))
  (b* (((regex-flags flags) flags)
       (greedy (if flags.swap-greed
                   (and lazy t)
                 (not lazy)))
       (none (unicode::regular-expression-empty)))
    (regex-repetition-operator-case
     operator
     :zero-or-more (mv nil
                       (if greedy
                           (unicode::regular-expression-star sub)
                         (unicode::regular-expression-lazy-star sub)))
     :one-or-more (mv nil (unicode::regular-expression-plus sub greedy))
     :zero-or-one (mv nil
                      (if greedy
                          (unicode::regular-expression-optional sub)
                        (unicode::regular-expression-lazy-optional sub)))
     :exactly (if (< operator.count #x100000000)
                  (mv nil
                      (unicode::regular-expression-repeat
                       sub operator.count operator.count greedy))
                (mv t none))
     :at-least (if (< operator.min #x100000000)
                   (mv nil
                       (unicode::regular-expression-repeat
                        sub operator.min nil greedy))
                 (mv t none))
     :between (if (and (<= operator.min operator.max)
                       (< operator.max #x100000000))
                  (mv nil
                      (unicode::regular-expression-repeat
                       sub operator.min operator.max greedy))
                (mv t none))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-pattern-translation
  :short "The regular expression of the Unicode library
          that a pattern stands for, under the flags that hold before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are the pattern, the flags that hold before it,
     the number of the next capture group,
     and the version of Unicode of the tables of the crate.
     The groups are numbered from 1
     in the order of their opening parentheses.
     The results are a boolean that says that there is no translation
     (see @(see regex-translation) for the cases),
     the regular expression, the flags that hold after the pattern,
     and the number of the next capture group after it.")
   (xdoc::p
    "A capture group is a group of the Unicode library with its number.
     A group returns the flags that it was given,
     and @('(?flags)') stands for the empty regular expression
     and returns the changed flags.
     The patterns of a concatenation or of an alternation
     are translated from left to right,
     each with the flags that the one before it returns:
     so a change of flags in an alternative holds
     in the alternatives after it,
     as it does in the crate.
     An alternation with no alternative, which cannot be written,
     matches nothing.")
   (xdoc::p
    "There is no translation for a repetition of an item
     that changes flags, or of the empty pattern:
     the parser of the crate takes what is before a repetition operator,
     and gives an error if that is nothing or such an item.
     There is none either for a group or an item
     whose change of flags has a flag twice,
     and for an item that changes no flag."))

  (define regex-pattern-translation ((pattern regex-patternp)
                                     (flags regex-flagsp)
                                     (index natp)
                                     (ver unicode::versionp))
    :returns (mv (erp booleanp)
                 (regex unicode::regular-expression-p)
                 (new-flags regex-flagsp)
                 (new-index natp :rule-classes (:rewrite :type-prescription)))
    (b* ((flags (regex-flags-fix flags))
         (index (lnfix index))
         (none (unicode::regular-expression-empty)))
      (regex-pattern-case
       pattern
       :empty (mv nil (unicode::regular-expression-empty) flags index)
       :literal (b* (((mv erp regex)
                      (regex-literal-translation pattern.char
                                                 pattern.fixed-hex
                                                 flags)))
                  (mv erp regex flags index))
       :dot (b* (((mv erp regex) (regex-dot-translation flags)))
              (mv erp regex flags index))
       :perl-class
       (b* (((mv erp class)
             (regex-perl-class-translation pattern.kind
                                           pattern.negated
                                           flags))
            ((when erp) (mv t none flags index)))
         (mv nil (unicode::regular-expression-class class) flags index))
       :unicode-class
       (b* (((mv erp class)
             (regex-unicode-class-translation pattern.class
                                              pattern.negated
                                              flags
                                              ver))
            ((when erp) (mv t none flags index)))
         (mv nil (unicode::regular-expression-class class) flags index))
       :bracketed-class
       (b* (((mv erp class)
             (regex-class-set-translation pattern.set flags ver))
            ((when erp) (mv t none flags index))
            ((mv erp class)
             (regex-class-negation pattern.negated class flags))
            ((when erp) (mv t none flags index)))
         (mv nil (unicode::regular-expression-class class) flags index))
       :assertion (mv nil
                      (regex-assertion-translation pattern.kind flags)
                      flags
                      index)
       :concatenation
       (regex-pattern-list-translation pattern.items nil flags index ver)
       :alternation
       (regex-pattern-list-translation pattern.items t flags index ver)
       :repetition
       (b* (((when (member-eq (regex-pattern-kind pattern.sub)
                              '(:empty :set-flags)))
             (mv t none flags index))
            ((mv erp sub new-flags new-index)
             (regex-pattern-translation pattern.sub flags index ver))
            ((when erp) (mv t none flags index))
            ((mv erp regex)
             (regex-repetition-translation sub
                                           pattern.operator
                                           pattern.lazy
                                           flags))
            ((when erp) (mv t none flags index)))
         (mv nil regex new-flags new-index))
       :capture
       (b* (((mv erp sub & new-index)
             (regex-pattern-translation pattern.sub flags (+ 1 index) ver))
            ((when erp) (mv t none flags index)))
         (mv nil
             (unicode::regular-expression-group index sub)
             flags
             new-index))
       :named-capture
       (b* (((mv erp sub & new-index)
             (regex-pattern-translation pattern.sub flags (+ 1 index) ver))
            ((when erp) (mv t none flags index)))
         (mv nil
             (unicode::regular-expression-group index sub)
             flags
             new-index))
       :group
       (b* (((unless (regex-flag-change-distinct-p pattern.flags))
             (mv t none flags index))
            ((mv erp sub & new-index)
             (regex-pattern-translation
              pattern.sub
              (regex-flags-after-change pattern.flags flags)
              index
              ver))
            ((when erp) (mv t none flags index)))
         (mv nil sub flags new-index))
       :set-flags
       (b* (((unless (and (regex-flag-change-distinct-p pattern.flags)
                          (or (consp (regex-flag-change->set pattern.flags))
                              (consp (regex-flag-change->clear
                                      pattern.flags)))))
             (mv t none flags index)))
         (mv nil
             (unicode::regular-expression-empty)
             (regex-flags-after-change pattern.flags flags)
             index))))
    :measure (regex-pattern-count pattern))

  (define regex-pattern-list-translation ((patterns regex-pattern-listp)
                                          (alternation booleanp)
                                          (flags regex-flagsp)
                                          (index natp)
                                          (ver unicode::versionp))
    :returns (mv (erp booleanp)
                 (regex unicode::regular-expression-p)
                 (new-flags regex-flagsp)
                 (new-index natp :rule-classes (:rewrite :type-prescription)))
    :parents (regex-pattern-translation)
    :short "The regular expression of the Unicode library
            that a list of patterns stands for,
            as an alternation or as a concatenation."
    (b* ((flags (regex-flags-fix flags))
         (index (lnfix index))
         (none (unicode::regular-expression-empty))
         ((when (endp patterns))
          (mv nil
              (if alternation
                  (unicode::regular-expression-class (regex-empty-class))
                (unicode::regular-expression-empty))
              flags
              index))
         ((mv erp first flags-after-first index-after-first)
          (regex-pattern-translation (car patterns) flags index ver))
         ((when erp) (mv t none flags index))
         ((when (endp (cdr patterns)))
          (mv nil first flags-after-first index-after-first))
         ((mv erp rest new-flags new-index)
          (regex-pattern-list-translation (cdr patterns)
                                          alternation
                                          flags-after-first
                                          index-after-first
                                          ver))
         ((when erp) (mv t none flags index)))
      (mv nil
          (if alternation
              (unicode::regular-expression-alt first rest)
            (unicode::regular-expression-concat first rest))
          new-flags
          new-index))
    :measure (regex-pattern-list-count patterns))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-pattern-translation)

  (fty::deffixequiv-mutual regex-pattern-translation))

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

;;;;;;;;;;;;;;;;;;;;

(define regex-pattern-regular-expression ((pattern regex-patternp)
                                          (flags regex-flagsp)
                                          (ver unicode::versionp))
  :returns (mv (erp booleanp)
               (regex unicode::regular-expression-p))
  :short "The regular expression of the Unicode library
          that a whole pattern stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flags are those that hold where the pattern starts:
     @(tsee regex-flags-at-start) for @('Regex::new').
     The version of Unicode is that of the tables of the crate.
     The first capture group has the number 1.")
   (xdoc::p
    "There is no translation, besides the cases
     of @(tsee regex-pattern-translation),
     for a pattern that is nested deeper than @(tsee regex-nest-limit),
     and for a pattern in which two capture groups have the same name:
     the crate rejects both."))
  (b* ((none (unicode::regular-expression-empty))
       ((when (> (regex-pattern-nesting pattern) (regex-nest-limit)))
        (mv t none))
       ((unless (no-duplicatesp-equal (regex-pattern-capture-names pattern)))
        (mv t none))
       ((mv erp regex & &) (regex-pattern-translation pattern flags 1 ver)))
    (mv erp regex))
  :hooks (:fix))
