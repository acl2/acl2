; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "abstract-syntax")

(include-book "kestrel/unicode/character-classes" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "std/typed-lists/character-listp" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-unicode-classes
  :parents (regex-translation)
  :short "The names of properties and of their values
          that the crate @('regex') accepts in a Unicode class,
          and the classes of the Unicode library that they stand for."
  :long
  (xdoc::topstring
   (xdoc::p
    "A Unicode class of a pattern has one name, as in @('\\p{Greek}'),
     or the name of a property and the name of a value,
     as in @('\\p{Script=Greek}')
     (see @(tsee regex-unicode-class)).
     The Unicode library says which code points such names stand for
     (see @(see unicode::property-classes)),
     for more properties than the crate has
     and with a matching of names that is not that of the crate.
     The functions here say which names the crate accepts,
     and translate those to classes of the Unicode library.")
   (xdoc::p
    "The file @('UNICODE.md') of the crate says
     that the crate has the properties @('General_Category'),
     @('Script'), @('Script_Extensions') and @('Age'),
     and it lists them with @('Grapheme_Cluster_Break'),
     @('Word_Break'), @('Sentence_Break') and 48 binary properties.
     It says that the names are those of the files
     @('PropertyAliases.txt') and @('PropertyValueAliases.txt'),
     and that they are matched without regard for case,
     white space or underscores.
     What is here beyond that, and where it differs from that,
     is from a comparison with the crate at its version 1.13.2,
     whose tables are those of Unicode 16.0.0
     (see @(see regex-differential-testing)),
     and it agrees with the source of the crate:
     the file @('src/unicode.rs') of @('regex-syntax') 0.8.12,
     whose functions the topics below name,
     and the tables of names in its directory @('src/unicode_tables').")
   (xdoc::h3 "The key of a name")
   (xdoc::p
    "The crate does not match with regard to more than the file says,
     and to less: see @(tsee regex-property-key).
     It ignores the hyphens, and an @('is') at the start of a name,
     of a property or of a value;
     it ignores every character that is not ASCII;
     and of the white space it ignores only the space,
     so that a name with a tab is not accepted.")
   (xdoc::h3 "The properties and the values")
   (xdoc::p
    "The crate accepts more binary properties than the file lists:
     every binary property that the Unicode library has
     (see @(see unicode::binary-property-coverage)),
     except @('Composition_Exclusion'),
     @('Full_Composition_Exclusion')
     and @('Changes_When_NFKC_Casefolded').
     These are 64 properties, the 48 of the file and 16 more:
     @('Bidi_Mirrored'), @('Grapheme_Link'), @('Hyphen'),
     @('ID_Compat_Math_Continue'), @('ID_Compat_Math_Start'),
     @('Ideographic'), @('IDS_Unary_Operator'),
     @('Modifier_Combining_Mark'), and the eight
     whose names start with @('Other_').
     The crate accepts no binary property with a value,
     as in @('\\p{Alphabetic=Yes}').
     Its table of the binary properties has one more entry,
     with the name @('InCB'), that no pattern reaches:
     @('InCB') is an alias of the property @('Indic_Conjunct_Break'),
     which is not binary, and the crate looks for a property
     under its long name, which that table does not have.")
   (xdoc::p
    "Of the values of the seven other properties,
     the crate does not accept those that no scalar value has:
     @('Surrogate') of @('General_Category'),
     @('Katakana_Or_Hiragana') of @('Script'),
     and four values of @('Grapheme_Cluster_Break')
     and of @('Word_Break') in Unicode 16.0.0.
     Nor does it accept the value that a property has
     for the code points that its data file does not list:
     @('Unknown') of @('Script') and of @('Script_Extensions'),
     @('Other') of the three break properties,
     and @('Unassigned') of @('Age').
     It does accept @('Unassigned') of @('General_Category').
     The names @('Any'), @('ASCII') and @('Assigned')
     are accepted alone and as values of @('General_Category').")
   (xdoc::p
    "In the crate, the properties and the values that are accepted
     are those for which it has a table of scalar values,
     and the tables are made from the files of Unicode
     by another program (@('ucd-generate')):
     its tables of names have every alias,
     and its tables of scalar values are fewer.
     The rules above say which those are for Unicode 16.0.0.
     They were checked on every key of the tables of names of the crate,
     alone and with every key of a value
     (see @(see regex-differential-testing));
     for another version of Unicode they say
     what the same rules give, which is not checked.")
   (xdoc::p
    "The version of Unicode is an argument of these functions,
     because the names of a version, and the values
     that have a scalar value in it, are those of its files:
     it is the version of the tables of the crate."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-property-key-chars ((chars character-listp))
  :returns (key-chars character-listp)
  :short "The characters of the key of a name, from the characters
          of the name after an @('is') at its start."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regex-property-key)."))
  (b* (((when (endp chars)) nil)
       (char (acl2::char-fix (car chars)))
       (code (char-code char))
       (rest (regex-property-key-chars (cdr chars)))
       ((when (or (eql char #\Space)
                  (eql char #\_)
                  (eql char #\-)
                  (> code 127)))
        rest))
    (cons (if (and (<= 65 code) (<= code 90))
              (code-char (+ 32 code))
            char)
          rest))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define regex-property-key ((name stringp))
  :returns (key stringp)
  :short "The key under which the crate looks for a name
          of a property or of a value."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the first two characters of the name are @('i') and @('s'),
     each a small or a capital letter, they are dropped.
     Of the characters that follow,
     the spaces, the underscores and the hyphens are dropped,
     and so is every character that is not ASCII;
     the capital letters @('A') to @('Z') become small letters.
     One key is an exception:
     if the two letters were dropped and what is left is @('c'),
     the key is @('isc'), which is an alias
     of the property @('ISO_Comment') in @('PropertyAliases.txt').
     So the crate accepts @('C'),
     and it does not accept @('isC') or @('is_c'):
     it does not have the property @('ISO_Comment').
     This is the function @('symbolic_name_normalize_bytes')
     of the file @('src/unicode.rs') of @('regex-syntax') 0.8.12,
     which works on the bytes of the name;
     its comments say that it follows rule UAX44-LM3,
     that the bytes that are not ASCII are dropped
     so that what is left is UTF-8,
     and that @('isc') is a special case.")
   (xdoc::p
    "So @('Greek'), @('g_r-e e k'), @('IsGreek') and @('is_greek')
     have the key @('greek'),
     and @('isC') and @('is_c') do not have the key @('c').
     The two letters are dropped only at the very start:
     a name that starts with a space and @('is') keeps them,
     and of @('isisL') only the first two are dropped.
     Where the name has characters that are not ASCII,
     as @('Gre') followed by U+00E9 and @('ek'), they are dropped:
     here a name is an ACL2 string, and such a character
     is the characters whose codes are the bytes of its UTF-8 encoding,
     all of which are above 127.")
   (xdoc::p
    "This differs from the matching of the Unicode library
     (see @(tsee unicode::symbolic-value-loose-key)),
     which follows [UAX #44, Section 5.9.3]:
     that one ignores all white space, keeps the other characters,
     drops an initial @('is') after it has dropped the separators,
     and does not drop it from the name of a property."))
  (b* ((chars (coerce (acl2::str-fix name) 'list))
       (is (and (consp chars)
                (consp (cdr chars))
                (member (car chars) '(#\i #\I))
                (member (cadr chars) '(#\s #\S))
                t))
       (key (regex-property-key-chars (if is (cddr chars) chars)))
       ((when (and is (equal key '(#\c)))) "isc"))
    (coerce key 'string))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-property-key-exact-p ((key stringp))
  :returns (yes/no booleanp)
  :short "Check that the Unicode library looks for a key as it is."
  :long
  (xdoc::topstring
   (xdoc::p
    "The functions of the Unicode library take a name
     and match it in their own way,
     which leaves a key of @(tsee regex-property-key) as it is
     unless the key has a white space character other than the space,
     such as a tab, or starts with @('is') and has more after it.
     The crate looks for the key as it is.
     No name of a property or of a value that the crate has
     has such a character or such a start,
     so a key that fails this check has no translation;
     and for a key that passes it,
     the functions of the Unicode library look for that key."))
  (equal (unicode::symbolic-value-loose-key key)
         (acl2::str-fix key))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ranges-with-scalar-value-p ((ranges unicode::range-listp))
  :returns (yes/no booleanp)
  :short "Check that some code point of a list of ranges
          is a scalar value."
  :long
  (xdoc::topstring
   (xdoc::p
    "A range has one if it is not empty and not within the surrogates,
     which are U+D800 to U+DFFF."))
  (if (endp ranges)
      nil
    (b* (((unicode::range range) (car ranges)))
      (or (and (<= range.min range.max)
               (or (< range.min #xD800)
                   (> range.max #xDFFF)))
          (regex-ranges-with-scalar-value-p (cdr ranges)))))
  :hooks nil

  ///

  (fty::deffixequiv regex-ranges-with-scalar-value-p
    :hints (("Goal"
             :induct (regex-ranges-with-scalar-value-p ranges)
             :expand ((regex-ranges-with-scalar-value-p
                       (unicode::range-list-fix ranges)))))))

;;;;;;;;;;;;;;;;;;;;

(define regex-property-value-accepted-p ((property stringp)
                                         (key stringp)
                                         (ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check that the crate accepts a value of one of the properties
          that it has with values."
  :long
  (xdoc::topstring
   (xdoc::p
    "The property is given by its short name,
     which is @('gc'), @('sc'), @('scx'), @('age'),
     @('GCB'), @('WB') or @('SB'),
     and the value by its key,
     which passes the check of @(tsee regex-property-key-exact-p).
     The Unicode library must know the value for the version of Unicode
     (see @(tsee unicode::property-value-ranges));
     some scalar value must have it;
     and it must not be the value of the code points
     that the data file of the property does not list,
     whose short name is @('Zzzz') for the scripts,
     @('XX') for the three break properties and @('NA') for the age.
     The value @('Cn') of @('General_Category') is of that kind too,
     and the crate accepts it."))
  (b* (((mv ok ranges) (unicode::property-value-ranges property key ver))
       ((unless ok) nil)
       ((unless (regex-ranges-with-scalar-value-p ranges)) nil)
       (line (unicode::property-value-with-loose-alias
              (if (equal (acl2::str-fix property) "scx") "sc" property)
              key
              ver)))
    (not (and (consp line)
              (member-equal (car line) '("Zzzz" "XX" "NA"))
              t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-property-name-class ((key stringp) (ver unicode::versionp))
  :returns (mv (erp booleanp)
               (class unicode::character-class-p))
  :short "The class of the Unicode library that a name alone stands for
          in a Unicode class of a pattern, from the key of the name."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says that the crate does not accept the name.
     The name is read in the first of these ways that applies,
     which is the order of the function @('canonical_binary')
     of the file @('src/unicode.rs') of @('regex-syntax') 0.8.12:")
   (xdoc::ol
    (xdoc::li
     "As the name of a property, if a property has an alias with the key
      and the key is not @('cf'), @('sc') or @('lc').
      The name is accepted only if the property is a binary property
      that the crate has (see @(see regex-unicode-classes)).
      It is not read in another way if it is not accepted.")
    (xdoc::li
     "As @('Any'), @('ASCII') or @('Assigned'),
      or as a value or a group of @('General_Category').")
    (xdoc::li
     "As a value of @('Script')."))
   (xdoc::p
    "The three keys of the first way are those of the properties
     @('Case_Folding'), @('Script') and @('Lowercase_Mapping'),
     and also of the values @('Format'), @('Currency_Symbol')
     and @('Cased_Letter') of @('General_Category').
     The crate reads them as the values, and a comment of that function
     says that this is meant.")
   (xdoc::p
    "The order is from the source and not from a comparison:
     in the supported versions of Unicode, a test checks
     that no key other than those three is an alias both of a property
     and of a value of @('General_Category') or of @('Script'),
     that no key is an alias of a value of each of the two,
     and that the keys of @('Any'), @('ASCII') and @('Assigned')
     are aliases of none of them.
     So no name shows in which order the crate tries the readings,
     or whether it tries another one
     after a property that it does not have."))
  (b* ((key (acl2::str-fix key))
       (none (unicode::character-class-range-list nil))
       ((unless (regex-property-key-exact-p key)) (mv t none))
       (short (unicode::property-short-name key ver))
       ((when (and (not (equal short ""))
                   (not (member-equal key '("cf" "sc" "lc")))))
        (b* (((mv ok &) (unicode::binary-property-ranges short ver))
             ((unless (and ok
                           (not (member-equal short
                                              '("CE" "Comp_Ex" "CWKCF")))))
              (mv t none)))
          (mv nil (unicode::character-class-property key))))
       ((when (member-equal key '("any" "ascii" "assigned")))
        (mv nil (unicode::character-class-property key)))
       ((when (regex-property-value-accepted-p "gc" key ver))
        (mv nil (unicode::character-class-property-value "gc" key)))
       ((when (regex-property-value-accepted-p "sc" key ver))
        (mv nil (unicode::character-class-property-value "sc" key))))
    (mv t none))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-property-value-class ((name-key stringp)
                                    (value-key stringp)
                                    (ver unicode::versionp))
  :returns (mv (erp booleanp)
               (class unicode::character-class-p))
  :short "The class of the Unicode library that the name of a property
          with the name of a value stands for
          in a Unicode class of a pattern, from the keys of the two names."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says that the crate does not accept the names.
     The property must be one of the seven
     that the crate has with values,
     and the value one that the crate accepts
     (see @(tsee regex-property-value-accepted-p)),
     or @('Any'), @('ASCII') or @('Assigned')
     for @('General_Category').
     In the crate these are the functions @('canonicalize')
     and @('class') of the file @('src/unicode.rs')
     of @('regex-syntax') 0.8.12."))
  (b* ((name-key (acl2::str-fix name-key))
       (value-key (acl2::str-fix value-key))
       (none (unicode::character-class-range-list nil))
       ((unless (and (regex-property-key-exact-p name-key)
                     (regex-property-key-exact-p value-key)))
        (mv t none))
       (short (unicode::property-short-name name-key ver))
       ((unless (member-equal short
                              '("gc" "sc" "scx" "age" "GCB" "WB" "SB")))
        (mv t none))
       ((when (and (equal short "gc")
                   (member-equal value-key '("any" "ascii" "assigned"))))
        (mv nil (unicode::character-class-property value-key)))
       ((unless (regex-property-value-accepted-p short value-key ver))
        (mv t none)))
    (mv nil (unicode::character-class-property-value short value-key)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-unicode-class-names-class ((class regex-unicode-classp)
                                         (ver unicode::versionp))
  :returns (mv (erp booleanp)
               (class unicode::character-class-p))
  :short "The class of the Unicode library that the names
          of a Unicode class of a pattern stand for."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the class of the names alone:
     the flags and the negations of the pattern
     are in @(tsee regex-unicode-class-translation)."))
  (regex-unicode-class-case
   class
   :property (regex-property-name-class (regex-property-key class.name)
                                        ver)
   :property-value (regex-property-value-class
                    (regex-property-key class.name)
                    (regex-property-key class.value)
                    ver))
  :hooks (:fix))
