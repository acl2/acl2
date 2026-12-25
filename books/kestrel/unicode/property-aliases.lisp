; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "versions")
(include-book "property-alias-tables")

(include-book "data/v16.0.0/property-aliases")
(include-book "data/v17.0.0/property-aliases")
(include-book "data/v18.0.0/property-aliases")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "std/typed-lists/character-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ property-aliases
  :parents (unicode)
  :short "The aliases of the properties and of their values,
          and their loose matching."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each property has a short name and a long name,
     and so has each value of an enumerated, catalog or binary property;
     some have more aliases.
     They are in the files @('PropertyAliases.txt')
     and @('PropertyValueAliases.txt')
     of the Unicode Character Database
     [UAX #44, Section 5.8],
     which we take for each supported version:
     see @(tsee property-alias-lines) and @(tsee property-value-alias-lines).")
   (xdoc::p
    "Aliases are symbolic values, and are to be compared loosely:
     without regard to case, white space, underscores, hyphens,
     and an initial @('is')
     [UAX #44, Section 5.9.3, rule UAX44-LM3].
     Two strings match loosely when they have the same key:
     see @(tsee symbolic-value-loose-key).")
   (xdoc::p
    "A property is found from one of its aliases,
     exactly or loosely, by @(tsee property-with-alias)
     and @(tsee property-with-loose-alias);
     a value of a property is found from one of its aliases
     by @(tsee property-value-with-alias)
     and @(tsee property-value-with-loose-alias).
     What is found is a line of the file, with all the aliases:
     the short name and the long name are taken from it.")
   (xdoc::p
    "[UAX #44] says that the aliases are unique in their namespaces
     under the loose matching.
     In the supported versions they are:
     every alias of a property finds that property,
     and every alias of a value of a property finds that value
     (see @(see property-alias-theorems))."))
  :order-subtopics (property-alias-tables t)
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define symbolic-value-key-chars ((chars character-listp))
  :returns (key-chars character-listp)
  :short "The characters of the key of a symbolic value,
          from the characters of the value."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee symbolic-value-key)."))
  (b* (((when (endp chars)) nil)
       (char (acl2::char-fix (car chars)))
       (code (char-code char))
       (rest (symbolic-value-key-chars (cdr chars)))
       ((when (or (and (<= 9 code) (<= code 13))
                  (equal code 32)
                  (equal code 133)
                  (equal code 160)
                  (equal char #\_)
                  (equal char #\-)))
        rest))
    (cons (if (and (<= 65 code) (<= code 90))
              (code-char (+ 32 code))
            char)
          rest))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define symbolic-value-key ((name stringp))
  :returns (key stringp)
  :short "The key of a symbolic value for the loose matching
          without the rule for an initial @('is')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the string without its white space,
     underscores and hyphens, with its capital letters @('A') to @('Z')
     turned into small letters:
     the first four things that the loose matching
     of symbolic values ignores
     [UAX #44, Section 5.9.3, rule UAX44-LM3].
     For the key of the whole rule,
     see @(tsee symbolic-value-loose-key).")
   (xdoc::p
    "An ACL2 string has characters with codes below 256.
     We take a character to be white space
     when the code point with its code has the property @('White_Space'),
     which is the same in the supported versions:
     the codes are 9 to 13, 32, 133 and 160.
     The aliases of the Unicode Character Database
     have letters, digits, underscores, hyphens and full stops."))
  (coerce (symbolic-value-key-chars (coerce (acl2::str-fix name) 'list))
          'string)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define symbolic-value-loose-key ((name stringp))
  :returns (key stringp)
  :short "The key of a symbolic value for loose matching."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two symbolic values, such as the aliases of the properties
     and of their values, match loosely when they are the same
     without regard to case, white space, underscores, hyphens,
     and an initial @('is')
     [UAX #44, Section 5.9.3, rule UAX44-LM3].
     The key is the string without its white space,
     underscores and hyphens, in small letters
     (see @(tsee symbolic-value-key)),
     and then without an @('is') at its start, if more follows.
     So @('Line_Break'), @('Line-break') and @('linebreak')
     have the same key, and so have
     @('Greek'), @('isGreek') and @('Is_Greek').")
   (xdoc::p
    "[UAX #44] notes that in the alias @('IS')
     of a value of @('Line_Break')
     the two letters are the whole alias and not a prefix,
     and that it must not be taken for an empty value.
     So the two letters are removed only when more follows:
     the key of @('IS') is @('is'), and it is not the key
     of the empty string.
     The initial @('is') is removed once."))
  (b* ((chars (symbolic-value-key-chars (coerce (acl2::str-fix name) 'list))))
    (coerce (if (and (consp chars)
                     (equal (car chars) #\i)
                     (consp (cdr chars))
                     (equal (cadr chars) #\s)
                     (consp (cddr chars)))
                (cddr chars)
              chars)
            'string))
  :hooks (:fix)

  ///

  (defrule symbolic-value-loose-key-when-same-symbolic-value-key
    (implies (equal (symbolic-value-key x)
                    (symbolic-value-key y))
             (equal (symbolic-value-loose-key x)
                    (symbolic-value-loose-key y)))
    :rule-classes nil
    :enable (symbolic-value-key
             acl2::coerce-inverse-1)))

;;;;;;;;;;;;;;;;;;;;

(define symbolic-values-match-loosely-p ((x stringp) (y stringp))
  :returns (yes/no booleanp)
  :short "Check if two symbolic values match loosely
          [UAX #44, Section 5.9.3, rule UAX44-LM3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "They do when they have the same key
     (see @(tsee symbolic-value-loose-key)).
     This is an equivalence relation."))
  (equal (symbolic-value-loose-key x)
         (symbolic-value-loose-key y))
  :hooks (:fix)

  ///

  (defrule symbolic-values-match-loosely-p-reflexive
    (symbolic-values-match-loosely-p x x))

  (defrule symbolic-values-match-loosely-p-symmetric
    (equal (symbolic-values-match-loosely-p x y)
           (symbolic-values-match-loosely-p y x)))

  (defruled symbolic-values-match-loosely-p-transitive
    (implies (and (symbolic-values-match-loosely-p x y)
                  (symbolic-values-match-loosely-p y z))
             (symbolic-values-match-loosely-p x z))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc numeric-value-matching
  :parents (property-aliases unspecified-behavior)
  :short "The matching of the values of the numeric properties
          [UAX #44, Section 5.9.1, rule UAX44-LM1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The values of a numeric property,
     such as @('Canonical_Combining_Class') and @('Numeric_Value'),
     are to be compared as numbers.
     The rule is to apply numeric equivalences,
     and the rest of it is two examples:
     @('01.00') is equivalent to @('1');
     and @('1.666667'), as a repeating fraction
     of the Unicode Character Database,
     is equivalent to @('10/6') and to @('5/3').")
   (xdoc::p
    "The rule does not say which strings are numerals.
     These definitions are so of a behavior
     that the Unicode specifications do not address
     (see @(see unspecified-behavior)):
     nothing says whether a plus sign, white space,
     an underscore between digits or an exponent
     may be in a numeral.
     An implementation has to choose,
     and two that follow [UAX #44] can accept different strings.
     This library has the forms in which
     the files of the Unicode Character Database
     and the examples of the rule write numbers, and no other:
     see @(tsee numeral-value).
     Two numerals match when they stand for the same number:
     see @(tsee numerals-match-p).")
   (xdoc::p
    "The second example is about a decimal
     that stands for a fraction that does not end.
     It is not an equivalence of numbers,
     and the rule does not say with how many digits
     a decimal stands for a fraction.
     This library has no definition for it:
     here @('1.666667') is the number that it writes,
     which is not 5/3.
     No code point has the numeric value 5/3
     in the supported versions.")))

;;;;;;;;;;;;;;;;;;;;

(define numeral-digits ((chars character-listp) (value natp) (count natp))
  :returns (mv (new-value natp :rule-classes :type-prescription)
               (new-count natp :rule-classes :type-prescription)
               (rest character-listp :hyp (character-listp chars)))
  :parents (numeric-value-matching)
  :short "Read the decimal digits at the start of a list of characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The results are the number that the digits write,
     after the digits that were read before,
     whose number and count are the second and the third argument;
     the count of the digits; and the characters after them.
     See @(tsee numeral-value)."))
  (b* (((when (endp chars)) (mv (lnfix value) (lnfix count) nil))
       (code (char-code (acl2::char-fix (car chars))))
       ((unless (and (<= 48 code) (<= code 57)))
        (mv (lnfix value) (lnfix count) chars)))
    (numeral-digits (cdr chars)
                    (+ (* 10 (lnfix value)) (- code 48))
                    (+ 1 (lnfix count))))
  :guard-hints (("Goal" :in-theory (enable natp nfix)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define numeral-value ((numeral stringp))
  :returns (value? (or (rationalp value?)
                       (null value?))
                   :rule-classes :type-prescription)
  :parents (numeric-value-matching)
  :short "The number that a numeral stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The values of a numeric property are to be compared as numbers:
     @('01.00') is equivalent to @('1')
     [UAX #44, Section 5.9.1, rule UAX44-LM1].
     The rule gives examples and no syntax for the numerals
     (see @(see numeric-value-matching)).
     Here a numeral is in one of the forms
     in which the Unicode Character Database
     and the examples of the rule write numbers:
     decimal digits; decimal digits, a full stop and decimal digits;
     or decimal digits, a slash and decimal digits that are not all zeros,
     for a fraction;
     each with or without a hyphen-minus before it, for a negative number.
     The result is @('nil') for any other string.
     No white space, underscore or hyphen is ignored in a numeral:
     that is for symbolic values
     (see @(tsee symbolic-value-loose-key)).")
   (xdoc::p
    "The rule also says that @('1.666667'), which is how a file writes
     a repeating fraction, is equivalent to @('5/3').
     That is about the property @('Numeric_Value')
     and is not part of this function,
     for which @('1.666667') is the number that it writes."))
  (b* ((chars (coerce (acl2::str-fix numeral) 'list))
       (negative (and (consp chars)
                      (equal (car chars) #\-)))
       (chars (if negative (cdr chars) chars))
       ((mv whole count rest) (numeral-digits chars 0 0))
       ((when (equal count 0)) nil)
       (magnitude
        (cond ((not (consp rest)) whole)
              ((equal (car rest) #\.)
               (b* (((mv fraction count rest)
                     (numeral-digits (cdr rest) 0 0)))
                 (and (not (equal count 0))
                      (not (consp rest))
                      (+ whole (/ fraction (expt 10 count))))))
              ((equal (car rest) #\/)
               (b* (((mv denominator count rest)
                     (numeral-digits (cdr rest) 0 0)))
                 (and (not (equal count 0))
                      (not (consp rest))
                      (not (equal denominator 0))
                      (/ whole denominator))))
              (t nil)))
       ((unless magnitude) nil))
    (if negative (- magnitude) magnitude))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define numerals-match-p ((x stringp) (y stringp))
  :returns (yes/no booleanp)
  :parents (numeric-value-matching)
  :short "Check if two numerals stand for the same number
          [UAX #44, Section 5.9.1, rule UAX44-LM1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee numeral-value).
     A string that is not a numeral matches nothing."))
  (b* ((x-value (numeral-value x))
       (y-value (numeral-value y)))
    (and x-value
         (equal x-value y-value)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define property-alias-lines ((ver versionp))
  :returns (lines alias-line-listp)
  :short "The lines of @('PropertyAliases.txt'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each line is the list of the aliases of a property:
     its short name, its long name, and its other aliases if it has any
     [UAX #44, Section 5.8.1].
     For some properties the short name and the long name are the same."))
  (version-case ver
                :v16.0.0 *property-aliases-v16.0.0*
                :v17.0.0 *property-aliases-v17.0.0*
                :v18.0.0 *property-aliases-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-alias-lines ((ver versionp))
  :returns (lines alias-line-listp)
  :short "The lines of @('PropertyValueAliases.txt'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each line starts with the short name of a property,
     as @('PropertyAliases.txt') has it.
     After it come the aliases of one value of the property:
     its short name, its long name, and its other aliases if it has any
     [UAX #44, Section 5.8.2].
     For @('Canonical_Combining_Class'), whose short name is @('ccc'),
     the number of the value comes before its aliases.
     The file has lines for the enumerated, catalog and binary properties."))
  (version-case ver
                :v16.0.0 *property-value-aliases-v16.0.0*
                :v17.0.0 *property-value-aliases-v17.0.0*
                :v18.0.0 *property-value-aliases-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define alias-line-with-name ((name stringp) (lines alias-line-listp))
  :returns (line alias-line-p)
  :short "The first line of a list that has a given alias,
          or the empty list if there is none."
  :long
  (xdoc::topstring
   (xdoc::p
    "The alias is compared exactly.
     This function is this library's own."))
  (b* (((when (endp lines)) nil)
       (line (alias-line-fix (car lines))))
    (if (member-equal (acl2::str-fix name) line)
        line
      (alias-line-with-name name (cdr lines))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define alias-line-has-key-p ((key stringp)
                              (line alias-line-p)
                              (loose booleanp))
  :returns (yes/no booleanp)
  :short "Check if an alias of a line has a given key."
  :long
  (xdoc::topstring
   (xdoc::p
    "The key is that of @(tsee symbolic-value-loose-key)
     if the last argument is true,
     and that of @(tsee symbolic-value-key) otherwise.
     This function is this library's own."))
  (b* (((when (endp line)) nil)
       (alias (acl2::str-fix (car line))))
    (or (equal (if loose
                   (symbolic-value-loose-key alias)
                 (symbolic-value-key alias))
               (acl2::str-fix key))
        (alias-line-has-key-p key (cdr line) loose)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define alias-line-with-key ((key stringp)
                             (lines alias-line-listp)
                             (loose booleanp))
  :returns (line alias-line-p)
  :short "The first line of a list that has an alias with a given key,
          or the empty list if there is none."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee alias-line-has-key-p).
     This function is this library's own."))
  (b* (((when (endp lines)) nil)
       (line (alias-line-fix (car lines))))
    (if (alias-line-has-key-p key line loose)
        line
      (alias-line-with-key key (cdr lines) loose)))
  :hooks nil

  ///

  (fty::deffixequiv alias-line-with-key
    :hints (("Goal"
             :induct (alias-line-with-key key lines loose)
             :expand ((alias-line-with-key key lines loose)
                      (alias-line-with-key (acl2::str-fix key) lines loose)
                      (alias-line-with-key
                       key (alias-line-list-fix lines) loose)
                      (alias-line-with-key
                       key lines (acl2::bool-fix loose)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define property-with-alias ((name stringp) (ver versionp))
  :returns (line alias-line-p)
  :short "The aliases of the property that has a given alias,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the line of @('PropertyAliases.txt')
     [UAX #44, Section 5.8.1] that has the alias, compared exactly:
     the short name of the property is its first string,
     and the long name its second.
     It is the empty list if no property has the alias."))
  (alias-line-with-name name (property-alias-lines ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-with-loose-alias ((name stringp) (ver versionp))
  :returns (line alias-line-p)
  :short "The aliases of the property that has an alias
          that matches a given name loosely, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the line of @('PropertyAliases.txt')
     with an alias that has the key of the name
     [UAX #44, Section 5.9.3, rule UAX44-LM3]
     (see @(tsee symbolic-value-loose-key)).
     It is the empty list if no property has such an alias."))
  (alias-line-with-key (symbolic-value-loose-key name)
                       (property-alias-lines ver)
                       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define value-lines-of-property ((property stringp) (lines alias-line-listp))
  :returns (value-lines alias-line-listp)
  :short "The aliases of the values of a property,
          from the lines of @('PropertyValueAliases.txt')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the lines that start with the short name of the property,
     without that name [UAX #44, Section 5.8.2]."))
  (b* (((when (endp lines)) nil)
       (line (alias-line-fix (car lines)))
       (rest (value-lines-of-property property (cdr lines))))
    (if (and (consp line)
             (equal (car line) (acl2::str-fix property)))
        (cons (cdr line) rest)
      rest))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-values ((property stringp) (ver versionp))
  :returns (value-lines alias-line-listp)
  :short "The aliases of the values of a property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The property is given by its short name,
     as @('PropertyValueAliases.txt') writes it
     [UAX #44, Section 5.8.2]:
     the first string of its line of @('PropertyAliases.txt')
     (see @(tsee property-with-alias)).
     There is a list of aliases for each value:
     the short name of the value, its long name,
     and its other aliases if it has any.
     For @('ccc') the number of the value comes first.
     The result is the empty list for a property
     without lines in the file, such as a string property."))
  (value-lines-of-property property (property-value-alias-lines ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-with-alias ((property stringp)
                                   (name stringp)
                                   (ver versionp))
  :returns (line alias-line-p)
  :short "The aliases of the value of a property that has a given alias,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The property is given by its short name
     (see @(tsee property-values)).
     The alias is compared exactly
     with those of @('PropertyValueAliases.txt')
     [UAX #44, Section 5.8.2].
     The result is the empty list if no value has the alias."))
  (alias-line-with-name name (property-values property ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-with-loose-alias ((property stringp)
                                         (name stringp)
                                         (ver versionp))
  :returns (line alias-line-p)
  :short "The aliases of the value of a property that has an alias
          that matches a given name loosely, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The property is given by its short name
     (see @(tsee property-values)).
     The result is the list of the aliases of the value
     with an alias that has the key of the name
     [UAX #44, Section 5.9.3, rule UAX44-LM3]
     (see @(tsee symbolic-value-loose-key)).
     It is the empty list if no value has such an alias."))
  (alias-line-with-key (symbolic-value-loose-key name)
                       (property-values property ver)
                       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-with-alias-key ((property stringp)
                                       (name stringp)
                                       (ver versionp))
  :returns (line alias-line-p)
  :short "The aliases of the value of a property that has an alias
          that matches a given name without regard to case,
          white space, underscores and hyphens, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee property-value-with-loose-alias)
     without the rule for an initial @('is')
     of [UAX #44, Section 5.9.3, rule UAX44-LM3]:
     the name and the alias have the same key
     of @(tsee symbolic-value-key)."))
  (alias-line-with-key (symbolic-value-key name)
                       (property-values property ver)
                       nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-short-name ((property stringp) (line alias-line-p))
  :returns (name stringp)
  :short "The short name of a value of a property,
          from the list of its aliases."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the first alias [UAX #44, Section 5.8.2];
     for @('ccc') it is the second, after the number.
     The result is the empty string if the list is too short."))
  (b* ((line (alias-line-fix line))
       (line (if (equal (acl2::str-fix property) "ccc") (cdr line) line)))
    (if (consp line) (car line) ""))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-long-name ((property stringp) (line alias-line-p))
  :returns (name stringp)
  :short "The long name of a value of a property,
          from the list of its aliases."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the second alias [UAX #44, Section 5.8.2];
     for @('ccc') it is the third, after the number and the short name.
     The result is the empty string if the list is too short."))
  (b* ((line (alias-line-fix line))
       (line (if (equal (acl2::str-fix property) "ccc") (cdr line) line)))
    (if (and (consp line) (consp (cdr line))) (cadr line) ""))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define aliases-with-initial-is ((first stringp) (aliases alias-line-p))
  :returns (pairs alias-line-listp)
  :short "The aliases of a list whose key starts with @('is'),
          each after a given string."
  :long
  (xdoc::topstring
   (xdoc::p
    "The key is that of @(tsee symbolic-value-key).
     These are the aliases that the rule for an initial @('is')
     of [UAX #44, Section 5.9.3, rule UAX44-LM3] concerns.
     Each is paired with the given string,
     which is the short name of a property."))
  (b* (((when (endp aliases)) nil)
       (alias (acl2::str-fix (car aliases)))
       (chars (coerce (symbolic-value-key alias) 'list))
       (rest (aliases-with-initial-is first (cdr aliases))))
    (if (and (consp chars)
             (equal (car chars) #\i)
             (consp (cdr chars))
             (equal (cadr chars) #\s))
        (cons (list (acl2::str-fix first) alias) rest)
      rest))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define value-aliases-with-initial-is ((lines alias-line-listp))
  :returns (pairs alias-line-listp)
  :short "The aliases of values whose key starts with @('is'),
          each after the short name of its property,
          from the lines of @('PropertyValueAliases.txt')."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee aliases-with-initial-is)."))
  (b* (((when (endp lines)) nil)
       (line (alias-line-fix (car lines)))
       (rest (value-aliases-with-initial-is (cdr lines))))
    (if (consp line)
        (append (aliases-with-initial-is (car line) (cdr line)) rest)
      rest))
  :hooks nil

  ///

  (fty::deffixequiv value-aliases-with-initial-is
    :hints (("Goal"
             :induct (value-aliases-with-initial-is lines)
             :expand ((value-aliases-with-initial-is lines)
                      (value-aliases-with-initial-is
                       (alias-line-list-fix lines)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection property-alias-theorems
  :short "Theorems about the aliases of the properties and of their values."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #44, Section 5.9.3] says that the aliases of the properties,
     and the aliases of the values of each property,
     are unique within their namespaces under the loose matching.
     In the supported versions,
     an alias of a property finds the line of that property
     by loose matching,
     and an alias of a value of a property
     finds the aliases of that value among those of the property.")
   (xdoc::p
    "[UAX #44, Section 5.9.3] gives two aliases of values
     that start with @('is'): @('Iso'), for a value of
     @('Decomposition_Type'), and @('IS'), for a value of @('Line_Break').
     In the supported versions the file has five:
     @('Iso') with its two other spellings, @('Isolated') and @('iso'),
     the @('IS') of @('Line_Break'),
     and another @('IS'), for the value 240, @('Iota_Subscript'),
     of @('Canonical_Combining_Class')."))

  (local
   (define alias-finds-line-p ((alias stringp)
                               (line alias-line-p)
                               (lines alias-line-listp))
     :returns (yes/no booleanp)
     (equal (alias-line-with-key (symbolic-value-loose-key alias) lines t)
            (alias-line-fix line))
     :hooks nil))

  (local
   (std::deflist aliases-find-line-p (x line lines)
     :guard (and (alias-line-p x)
                 (alias-line-p line)
                 (alias-line-listp lines))
     (alias-finds-line-p x line lines)))

  (local
   (define line-found-p ((line alias-line-p) (lines alias-line-listp))
     :returns (yes/no booleanp)
     (aliases-find-line-p line line lines)
     :hooks nil))

  (local
   (std::deflist lines-found-p (x lines)
     :guard (and (alias-line-listp x)
                 (alias-line-listp lines))
     (line-found-p x lines)))

  (local
   (define value-line-found-p ((line alias-line-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (endp line)
         (line-found-p (cdr line)
                       (property-values (acl2::str-fix (car line)) ver)))
     :guard-hints (("Goal" :in-theory (enable alias-line-p)))
     :hooks nil))

  (local
   (std::deflist value-lines-found-p (x ver)
     :guard (and (alias-line-listp x)
                 (versionp ver))
     (value-line-found-p x ver)))

  (local (comp t)) ; Compile the checks before running them on the tables.

  (defrulel lines-found-p-of-property-alias-lines
    (b* ((ver (version-fix ver)))
      (lines-found-p (property-alias-lines ver) (property-alias-lines ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel value-lines-found-p-of-property-value-alias-lines
    (b* ((ver (version-fix ver)))
      (value-lines-found-p (property-value-alias-lines ver) ver))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule property-with-loose-alias-of-alias
    (implies (and (member-equal line (property-alias-lines ver))
                  (member-equal alias line))
             (equal (property-with-loose-alias alias ver)
                    line))
    :enable (property-with-loose-alias
             line-found-p
             alias-finds-line-p)
    :disable (alias-finds-line-p-when-member-equal-of-aliases-find-line-p
              line-found-p-when-member-equal-of-lines-found-p)
    :use (lines-found-p-of-property-alias-lines
          (:instance line-found-p-when-member-equal-of-lines-found-p
                     (acl2::a line)
                     (x (property-alias-lines ver))
                     (lines (property-alias-lines ver)))
          (:instance
           alias-finds-line-p-when-member-equal-of-aliases-find-line-p
           (acl2::a alias)
           (x line)
           (lines (property-alias-lines ver)))))

  (defrulel member-equal-of-cons-when-member-equal-of-value-lines-of-property
    (implies (and (member-equal line (value-lines-of-property property lines))
                  (alias-line-listp lines))
             (member-equal (cons (acl2::str-fix property) line) lines))
    :induct t
    :enable (value-lines-of-property
             acl2::cons-car-cdr))

  (defrule property-value-with-loose-alias-of-alias
    (implies (and (member-equal line (property-values property ver))
                  (member-equal alias line))
             (equal (property-value-with-loose-alias property alias ver)
                    line))
    :enable (property-value-with-loose-alias
             property-values
             value-line-found-p
             line-found-p
             alias-finds-line-p)
    :disable (alias-finds-line-p-when-member-equal-of-aliases-find-line-p
              value-line-found-p-when-member-equal-of-value-lines-found-p
              member-equal-of-cons-when-member-equal-of-value-lines-of-property)
    :use (value-lines-found-p-of-property-value-alias-lines
          (:instance
           member-equal-of-cons-when-member-equal-of-value-lines-of-property
           (lines (property-value-alias-lines ver)))
          (:instance
           value-line-found-p-when-member-equal-of-value-lines-found-p
           (acl2::a (cons (acl2::str-fix property) line))
           (x (property-value-alias-lines ver))
           (ver (version-fix ver)))
          (:instance
           alias-finds-line-p-when-member-equal-of-aliases-find-line-p
           (acl2::a alias)
           (x line)
           (lines (property-values property ver)))))

  (defrulel value-aliases-with-initial-is-at-version-fix
    (b* ((ver (version-fix ver)))
      (equal (value-aliases-with-initial-is (property-value-alias-lines ver))
             '(("ccc" "IS")
               ("dt" "Iso")
               ("dt" "Isolated")
               ("dt" "iso")
               ("lb" "IS"))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule value-aliases-with-initial-is-of-property-value-alias-lines
    (equal (value-aliases-with-initial-is (property-value-alias-lines ver))
           '(("ccc" "IS")
             ("dt" "Iso")
             ("dt" "Isolated")
             ("dt" "iso")
             ("lb" "IS")))
    :use value-aliases-with-initial-is-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection property-alias-examples
  :short "Examples of the aliases of the properties and of their values,
          and of their loose matching."
  :long
  (xdoc::topstring
   (xdoc::p
    "The keys of the examples of
     [UAX #44, Section 5.9.3, rule UAX44-LM3]:
     @('Line_Break'), @('Line-break') and @('linebreak') have the same key,
     and so have @('Greek'), @('isGreek') and @('Is_Greek').
     The key of @('IS') is @('is'), and that of the empty string is empty.
     The key of @('Iso') is @('o'), and that of @('isc') is @('c').")
   (xdoc::p
    "The other examples hold in every supported version.
     The property @('Line_Break') is found from @('lb') exactly,
     and loosely from @('line break') and from @('Is_Line-Break');
     no property has the alias @('linebreak') exactly.
     The alias @('isc') of the property @('ISO_Comment') finds it.")
   (xdoc::p
    "The value @('Greek') of @('Script') is found loosely
     from @('isGreek'); without the rule for an initial @('is') it is not,
     and it is from @('GREEK'), which is not an alias of it exactly.
     For @('Line_Break'), the name @('is') finds the value @('IS'),
     and the empty name finds nothing.
     For @('Canonical_Combining_Class'), the name @('I S')
     finds the value 240, and @('230') the value @('Above').
     For @('Decomposition_Type'), @('isolated') finds @('Iso').
     For @('General_Category'), the name @('isc') finds the value @('C'):
     [UAX #44] advises caution about this name,
     which is also the alias of a property.
     A value of a binary property has four aliases,
     and the value @('Coptic') of @('Script') has three.
     @('Numeric_Value') has no lines for its values."))

  (defrule symbolic-value-loose-key-examples
    (and (equal (symbolic-value-loose-key "Line_Break") "linebreak")
         (equal (symbolic-value-loose-key "Line-break") "linebreak")
         (equal (symbolic-value-loose-key "linebreak") "linebreak")
         (equal (symbolic-value-loose-key "Greek") "greek")
         (equal (symbolic-value-loose-key "isGreek") "greek")
         (equal (symbolic-value-loose-key "Is_Greek") "greek")
         (equal (symbolic-value-key "Is_Greek") "isgreek")
         (equal (symbolic-value-loose-key "IS") "is")
         (equal (symbolic-value-loose-key "") "")
         (equal (symbolic-value-loose-key "Iso") "o")
         (equal (symbolic-value-loose-key "isc") "c")
         (symbolic-values-match-loosely-p "Script" "is script")
         (not (symbolic-values-match-loosely-p "IS" "")))
    :rule-classes nil)

  (defrulel property-alias-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (property-with-alias "lb" ver) '("lb" "Line_Break"))
           (equal (property-with-loose-alias "line break" ver)
                  '("lb" "Line_Break"))
           (equal (property-with-loose-alias "Is_Line-Break" ver)
                  '("lb" "Line_Break"))
           (equal (property-with-alias "linebreak" ver) nil)
           (equal (property-with-loose-alias "isc" ver)
                  '("isc" "ISO_Comment"))
           (equal (property-value-with-loose-alias "sc" "isGreek" ver)
                  '("Grek" "Greek"))
           (equal (property-value-with-alias-key "sc" "isGreek" ver) nil)
           (equal (property-value-with-alias-key "sc" "GREEK" ver)
                  '("Grek" "Greek"))
           (equal (property-value-with-alias "sc" "GREEK" ver) nil)
           (equal (property-value-with-loose-alias "gc" "dash-punctuation" ver)
                  '("Pd" "Dash_Punctuation"))
           (equal (property-value-with-loose-alias "lb" "is" ver)
                  '("IS" "Infix_Numeric"))
           (equal (property-value-with-loose-alias "lb" "" ver) nil)
           (equal (property-value-with-loose-alias "ccc" "I S" ver)
                  '("240" "IS" "Iota_Subscript"))
           (equal (property-value-with-loose-alias "dt" "isolated" ver)
                  '("Iso" "Isolated" "iso"))
           (equal (property-value-with-loose-alias "gc" "isc" ver)
                  '("C" "Other"))
           (equal (property-value-with-alias "ccc" "230" ver)
                  '("230" "A" "Above"))
           (equal (property-value-with-alias "Alpha" "T" ver)
                  '("Y" "Yes" "T" "True"))
           (equal (property-value-with-alias "sc" "Qaac" ver)
                  '("Copt" "Coptic" "Qaac"))
           (equal (property-values "nv" ver) nil)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule property-alias-examples
    (and (equal (property-with-alias "lb" ver) '("lb" "Line_Break"))
         (equal (property-with-loose-alias "line break" ver)
                '("lb" "Line_Break"))
         (equal (property-with-loose-alias "Is_Line-Break" ver)
                '("lb" "Line_Break"))
         (equal (property-with-alias "linebreak" ver) nil)
         (equal (property-with-loose-alias "isc" ver) '("isc" "ISO_Comment"))
         (equal (property-value-with-loose-alias "sc" "isGreek" ver)
                '("Grek" "Greek"))
         (equal (property-value-with-alias-key "sc" "isGreek" ver) nil)
         (equal (property-value-with-alias-key "sc" "GREEK" ver)
                '("Grek" "Greek"))
         (equal (property-value-with-alias "sc" "GREEK" ver) nil)
         (equal (property-value-with-loose-alias "gc" "dash-punctuation" ver)
                '("Pd" "Dash_Punctuation"))
         (equal (property-value-with-loose-alias "lb" "is" ver)
                '("IS" "Infix_Numeric"))
         (equal (property-value-with-loose-alias "lb" "" ver) nil)
         (equal (property-value-with-loose-alias "ccc" "I S" ver)
                '("240" "IS" "Iota_Subscript"))
         (equal (property-value-with-loose-alias "dt" "isolated" ver)
                '("Iso" "Isolated" "iso"))
         (equal (property-value-with-loose-alias "gc" "isc" ver)
                '("C" "Other"))
         (equal (property-value-with-alias "ccc" "230" ver)
                '("230" "A" "Above"))
         (equal (property-value-with-alias "Alpha" "T" ver)
                '("Y" "Yes" "T" "True"))
         (equal (property-value-with-alias "sc" "Qaac" ver)
                '("Copt" "Coptic" "Qaac"))
         (equal (property-values "nv" ver) nil))
    :rule-classes nil
    :use property-alias-examples-at-version-fix))
