; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "property-aliases")
(include-book "scripts")
(include-book "age")
(include-book "blocks")
(include-book "bidi-class")
(include-book "decomposition-type")
(include-book "east-asian-width")
(include-book "grapheme-cluster-break")
(include-book "hangul-syllable-type")
(include-book "indic-positional-category")
(include-book "indic-syllabic-category")
(include-book "joining-type")
(include-book "line-break")
(include-book "numeric")
(include-book "sentence-break")
(include-book "vertical-orientation")
(include-book "word-break")
(include-book "alphabetic")
(include-book "white-space")
(include-book "noncharacters")
(include-book "default-ignorable")
(include-book "hex-digits")
(include-book "bidi-controls")
(include-book "bidi-mirroring")
(include-book "case-ignorable")
(include-book "cased")
(include-book "case-detection")
(include-book "nfkc-case-folding")
(include-book "composition-exclusions")
(include-book "compositions")
(include-book "punctuation-properties")
(include-book "deprecated")
(include-book "diacritics-and-extenders")
(include-book "emoji")
(include-book "grapheme-base")
(include-book "grapheme-extend")
(include-book "grapheme-link")
(include-book "ideographic")
(include-book "ideographic-description")
(include-book "id")
(include-book "xid")
(include-book "id-compat-math")
(include-book "join-controls")
(include-book "logical-order-exception")
(include-book "math")
(include-book "modifier-combining-marks")
(include-book "pattern-syntax")
(include-book "pattern-white-space")
(include-book "prepended-concatenation-marks")
(include-book "soft-dotted")
(include-book "variation-selectors")
(include-book "range-operations")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ property-classes
  :parents (regular-expressions)
  :short "The sets of code points that the names of properties
          and of their values stand for in regular expressions
          [UTS #18, Section 1.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A regular expression can have @('\\p{Script=Greek}')
     for the code points whose @('Script') is @('Greek'),
     and @('\\p{Alphabetic}') for those that have
     the binary property @('Alphabetic')
     [UTS #18, Section 1.2.4].
     The name of the property may be left out
     for a value of @('General_Category') or of @('Script'):
     @('\\p{Unassigned}') and @('\\p{Greek}').
     The names are those of the files
     @('PropertyAliases.txt') and @('PropertyValueAliases.txt'),
     short or long, and they are matched loosely:
     case, spaces, hyphens and underscores do not count
     [UAX #44, Section 5.9.3]
     (see @(see property-aliases)).
     Unlike that matching rule, an initial @('is') is not ignored here
     in the name of a property,
     because @('isc') would then be both
     the property @('ISO_Comment') and the value @('C'),
     and [UTS #18, RL1.2] does not ask for it;
     it is ignored in the name of a value.")
   (xdoc::p
    "The properties here are, first, the ones that [UTS #18, RL1.2]
     asks for at least:
     @('General_Category'), whose value can also be
     one of the groups @('L'), @('LC'), @('M'), @('N'), @('P'), @('S'),
     @('Z') and @('C') [UTS #18, Section 1.2.5];
     @('Script') and @('Script_Extensions'),
     where @('\\p{Script_Extensions=Hira}') is the code points
     whose set of scripts has @('Hira') [UTS #18, Section 1.2.6];
     the binary properties @('Alphabetic'), @('Uppercase'),
     @('Lowercase'), @('White_Space'), @('Noncharacter_Code_Point')
     and @('Default_Ignorable_Code_Point');
     and @('Any'), @('ASCII') and @('Assigned'),
     which [UTS #18, Section 1.2.5] defines.")
   (xdoc::p
    "They are also these properties,
     which are among those of [UTS #18, Section 2.7]
     or are other properties of the Unicode Character Database,
     which [UTS #18, Section 2.8] allows:")
   (xdoc::ul
    (xdoc::li
     "@('Age'), where @('\\p{Age=3.2}') is the code points
      that were assigned in Unicode 3.2 or before it
      [UTS #18, Section 1.2.7]:
      see @(tsee age-value-ranges).")
    (xdoc::li
     "Every binary property of @('PropertyAliases.txt')
      but six that the library does not have:
      see @(see binary-property-table)
      and @(see binary-property-coverage).")
    (xdoc::li
     "@('Block'), where @('\\p{Block=Greek}') is the code points
      of the block [UTS #18, Section 1.2.8]:
      see @(tsee block-value-ranges).")
    (xdoc::li
     "Thirteen enumerated properties,
      with the values of @('PropertyValueAliases.txt'):
      @('Bidi_Class'), @('Decomposition_Type'), @('East_Asian_Width'),
      @('Grapheme_Cluster_Break'), @('Hangul_Syllable_Type'),
      @('Indic_Positional_Category'), @('Indic_Syllabic_Category'),
      @('Joining_Type'), @('Line_Break'), @('Numeric_Type'),
      @('Sentence_Break'), @('Vertical_Orientation')
      and @('Word_Break').
      One macro defines the functions and the theorems of each:
      see @(see property-value-name-macro)."))
   (xdoc::p
    "The other properties do not have names here yet.
     Of the properties with values in @('PropertyValueAliases.txt'),
     they are @('Canonical_Combining_Class'),
     the four properties of the quick checks of normalization,
     @('Bidi_Paired_Bracket_Type'), @('Indic_Conjunct_Break'),
     @('Joining_Group') and @('Jamo_Short_Name').
     The others are the properties whose values are numbers,
     strings or code points, and the properties of strings.")
   (xdoc::p
    "@(tsee property-name-ranges) is for a name alone,
     and @(tsee property-value-ranges)
     for the name of a property with the name of a value.
     Each gives a list of ranges in normal form,
     and says whether the names are known."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define general-category-list-ranges ((gcs general-category-listp)
                                      (ver versionp))
  :returns (ranges range-listp
                   :hints (("Goal"
                            :induct (len gcs)
                            :in-theory (enable
                                        len
                                        general-category-list-ranges))))
  :short "The ranges of the code points
          whose @('General_Category') is one of a list of values,
          in a version of Unicode."
  (if (endp gcs)
      nil
    (ranges-union (general-category-ranges (car gcs) ver)
                  (general-category-list-ranges (cdr gcs) ver)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule ranges-normalized-p-of-general-category-list-ranges
    (ranges-normalized-p (general-category-list-ranges gcs ver))
    :induct (len gcs)
    :enable (len (:e ranges-normalized-p)))

  (defrule code-point-in-general-category-list-ranges
    (equal (code-point-in-ranges-p cp (general-category-list-ranges gcs ver))
           (and (member-equal (code-point-general-category cp ver)
                              (general-category-list-fix gcs))
                t))
    :induct (len gcs)
    :enable (len
             member-equal
             general-category-list-fix
             code-point-in-ranges-p
             code-point-in-general-category-ranges)))

;;;;;;;;;;;;;;;;;;;;

(define general-categories-with-name ((name stringp)
                                      (gcs general-category-listp))
  :returns (members general-category-listp
                    :hints (("Goal"
                             :induct (len gcs)
                             :in-theory (enable
                                         len
                                         general-categories-with-name))))
  :short "The values of @('General_Category'), among those of a list,
          that a short name stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The short name is the abbreviation of one value, such as @('Lu'),
     or the name of a group of values [UAX #44, Table 12]:
     @('L'), @('LC'), @('M'), @('N'), @('P'), @('S'), @('Z') or @('C')."))
  (b* (((when (endp gcs)) nil)
       (gc (general-category-fix (car gcs)))
       (rest (general-categories-with-name name (cdr gcs)))
       (key (acl2::str-fix name))
       (yes (cond ((equal key "L") (general-category-letter-p gc))
                  ((equal key "LC") (general-category-cased-letter-p gc))
                  ((equal key "M") (general-category-mark-p gc))
                  ((equal key "N") (general-category-number-p gc))
                  ((equal key "P") (general-category-punctuation-p gc))
                  ((equal key "S") (general-category-symbol-p gc))
                  ((equal key "Z") (general-category-separator-p gc))
                  ((equal key "C") (general-category-other-p gc))
                  (t (equal key (general-category-abbreviation gc))))))
    (if yes
        (cons gc rest)
      rest))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define general-category-value-ranges ((value stringp) (ver versionp))
  :returns (mv (ok booleanp) (ranges range-listp))
  :short "The ranges of the code points whose @('General_Category')
          has a value or is in a group that is given by name,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is matched loosely with the aliases
     of the values of the property.
     The first result is @('nil') if no value has the name."))
  (b* ((line (property-value-with-loose-alias "gc" value ver))
       ((unless (consp line)) (mv nil nil))
       (gcs (general-categories-with-name (car line)
                                          (general-category-values)))
       ((unless (consp gcs)) (mv nil nil)))
    (mv t (general-category-list-ranges gcs ver)))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-general-category-value-ranges
    (ranges-normalized-p ranges)))

;;;;;;;;;;;;;;;;;;;;

(define script-with-code ((code stringp) (scripts script-listp))
  :returns (mv (found booleanp) (script script-p))
  :short "The script, among those of a list, that has a four-letter code."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result is @('nil') if no script of the list has the code."))
  (cond ((endp scripts) (mv nil (script-unknown)))
        ((equal (script-code (car scripts)) (acl2::str-fix code))
         (mv t (script-fix (car scripts))))
        (t (script-with-code code (cdr scripts))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define script-value-ranges ((value stringp)
                             (extensions booleanp)
                             (ver versionp))
  :returns (mv (ok booleanp) (ranges range-listp))
  :short "The ranges of the code points whose @('Script') is a value
          that is given by name, or whose @('Script_Extensions')
          has that value, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is matched loosely with the aliases
     of the values of @('Script') in the version.
     The second argument says which of the two properties is meant.
     The first result is @('nil') if no value has the name."))
  (b* ((line (property-value-with-loose-alias "sc" value ver))
       ((unless (consp line)) (mv nil nil))
       ((mv found script) (script-with-code (car line) (script-values)))
       ((unless found) (mv nil nil)))
    (mv t (ranges-normalize (if extensions
                                (script-extensions-ranges script ver)
                              (script-ranges script ver)))))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-script-value-ranges
    (ranges-normalized-p ranges)
    :hints (("Goal" :in-theory (enable (:e ranges-normalized-p))))))

;;;;;;;;;;;;;;;;;;;;

(defsection binary-property-table
  :short "The binary properties that have names in regular expressions,
          with the functions that give their code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each entry of the table has the short name of a binary property
     in @('PropertyAliases.txt')
     and the function of this library
     that gives the ranges of the code points that have the property.
     The macro @('def-binary-property-ranges') makes
     the cases of @(tsee binary-property-ranges) from the table,
     and @(tsee binary-property-short-names) is the names of the table.")
   (xdoc::p
    "The table has every binary property of the file but six:
     see @(see binary-property-coverage)."))

  (defconst *binary-property-table*
    '(("AHex" ascii-hex-digit-ranges)
      ("Alpha" alphabetic-ranges)
      ("Bidi_C" bidi-control-ranges)
      ("Bidi_M" bidi-mirrored-ranges)
      ("Cased" cased-ranges)
      ("CE" composition-exclusion-ranges)
      ("CI" case-ignorable-ranges)
      ("Comp_Ex" full-composition-exclusion-ranges)
      ("CWCF" changes-when-casefolded-ranges)
      ("CWCM" changes-when-casemapped-ranges)
      ("CWKCF" changes-when-nfkc-casefolded-ranges)
      ("CWL" changes-when-lowercased-ranges)
      ("CWT" changes-when-titlecased-ranges)
      ("CWU" changes-when-uppercased-ranges)
      ("Dash" dash-ranges)
      ("Dep" deprecated-ranges)
      ("DI" default-ignorable-ranges)
      ("Dia" diacritic-ranges)
      ("EBase" emoji-modifier-base-ranges)
      ("EComp" emoji-component-ranges)
      ("EMod" emoji-modifier-ranges)
      ("Emoji" emoji-ranges)
      ("EPres" emoji-presentation-ranges)
      ("Ext" extender-ranges)
      ("ExtPict" extended-pictographic-ranges)
      ("Gr_Base" grapheme-base-ranges)
      ("Gr_Ext" grapheme-extend-ranges)
      ("Gr_Link" grapheme-link-ranges)
      ("Hex" hex-digit-ranges)
      ("Hyphen" hyphen-ranges)
      ("ID_Compat_Math_Continue" id-compat-math-continue-ranges)
      ("ID_Compat_Math_Start" id-compat-math-start-ranges)
      ("IDC" id-continue-ranges)
      ("Ideo" ideographic-ranges)
      ("IDS" id-start-ranges)
      ("IDSB" ids-binary-operator-ranges)
      ("IDST" ids-trinary-operator-ranges)
      ("IDSU" ids-unary-operator-ranges)
      ("Join_C" join-control-ranges)
      ("LOE" logical-order-exception-ranges)
      ("Lower" lowercase-ranges)
      ("Math" math-ranges)
      ("MCM" modifier-combining-mark-ranges)
      ("NChar" noncharacter-ranges)
      ("OAlpha" other-alphabetic-ranges)
      ("ODI" other-default-ignorable-ranges)
      ("OGr_Ext" other-grapheme-extend-ranges)
      ("OIDC" other-id-continue-ranges)
      ("OIDS" other-id-start-ranges)
      ("OLower" other-lowercase-ranges)
      ("OMath" other-math-ranges)
      ("OUpper" other-uppercase-ranges)
      ("Pat_Syn" pattern-syntax-ranges)
      ("Pat_WS" pattern-white-space-ranges)
      ("PCM" prepended-concatenation-mark-ranges)
      ("QMark" quotation-mark-ranges)
      ("Radical" radical-ranges)
      ("RI" regional-indicator-ranges)
      ("SD" soft-dotted-ranges)
      ("STerm" sentence-terminal-ranges)
      ("Term" terminal-punctuation-ranges)
      ("UIdeo" unified-ideograph-ranges)
      ("Upper" uppercase-ranges)
      ("VS" variation-selector-ranges)
      ("WSpace" white-space-ranges)
      ("XIDC" xid-continue-ranges)
      ("XIDS" xid-start-ranges)))

  (defun binary-property-table-clauses (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons `((equal name ,(first (car table)))
              (mv t (ranges-normalize (,(second (car table)) ver))))
            (binary-property-table-clauses (cdr table))))))

;;;;;;;;;;;;;;;;;;;;

(define binary-property-short-names ()
  :returns (names string-listp)
  :short "The short names of the binary properties
          of @(see binary-property-table)."
  (strip-cars *binary-property-table*))

;;;;;;;;;;;;;;;;;;;;

(defmacro def-binary-property-ranges ()
  `(define binary-property-ranges ((name stringp) (ver versionp))
     :returns (mv (ok booleanp) (ranges range-listp))
     :short "The ranges of the code points that have a binary property
             that is given by name, in a version of Unicode."
     :long
     (xdoc::topstring
      (xdoc::p
       "The name is the short name of the property
        in @('PropertyAliases.txt'),
        or the lowercase name of one of the three
        that [UTS #18, Section 1.2.5] defines:
        @('any') is every code point,
        @('ascii') is U+0000 to U+007F,
        and @('assigned') is the code points
        whose @('General_Category') is not @('Cn').
        The first result is @('nil') if the name is not
        one of @(tsee binary-property-short-names) or of these three."))
     (b* ((name (acl2::str-fix name)))
       (cond ,@(binary-property-table-clauses *binary-property-table*)
             ((equal name "any")
              (mv t (list (range #x0000 #x10FFFF))))
             ((equal name "ascii")
              (mv t (list (range #x0000 #x007F))))
             ((equal name "assigned")
              (mv t (ranges-complement
                     (general-category-ranges (general-category-unassigned)
                                              ver))))
             (t (mv nil nil))))
     :hooks (:fix)

     ///

     (defret ranges-normalized-p-of-binary-property-ranges
       (ranges-normalized-p ranges)
       :hints (("Goal" :in-theory (enable (:e ranges-normalized-p)))))

     (defruled binary-property-ranges-ok
       (equal (mv-nth 0 (binary-property-ranges name ver))
              (and (member-equal (acl2::str-fix name)
                                 (append (binary-property-short-names)
                                         '("any" "ascii" "assigned")))
                   t))
       :enable (member-equal
                (:e binary-property-short-names)))))

(def-binary-property-ranges)

;;;;;;;;;;;;;;;;;;;;

(define binary-property-names-of-lines ((lines alias-line-listp)
                                        (ver versionp))
  :returns (names string-listp
                  :hints (("Goal"
                           :induct (len lines)
                           :in-theory
                           (enable len
                                   string-listp
                                   binary-property-names-of-lines))))
  :short "The short names of the binary properties
          among lines of @('PropertyAliases.txt'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A line of that file has the aliases of a property,
     the short name first.
     The property is binary if its values
     in @('PropertyValueAliases.txt') are @('N') and @('Y')
     with the aliases @('No'), @('F'), @('False')
     and @('Yes'), @('T'), @('True')
     [UAX #44, Section 5.8.2].
     The properties @('NFD_Quick_Check') and @('NFKD_Quick_Check')
     have the values @('N') and @('Y') without the other aliases:
     they are enumerated properties [UAX #44, Section 5.3, Table 9].")
   (xdoc::p
    "See @(see binary-property-coverage) for the properties
     of the file that have ranges in @(tsee binary-property-ranges)."))
  (b* (((when (endp lines)) nil)
       (line (alias-line-fix (car lines)))
       (rest (binary-property-names-of-lines (cdr lines) ver))
       ((unless (consp line)) rest)
       (name (acl2::str-fix (car line))))
    (if (equal (property-values name ver)
               '(("N" "No" "F" "False") ("Y" "Yes" "T" "True")))
        (cons name rest)
      rest))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection binary-property-coverage
  :short "The binary properties of @('PropertyAliases.txt')
          that have ranges in @(tsee binary-property-ranges)."
  :long
  (xdoc::topstring
   (xdoc::p
    "In each version, they are
     every binary property of the file but
     @('kEH_NoMirror') and @('kEH_NoRotate'),
     whose values are in the file @('Unikemet.txt')
     [UAX #44, Section 5.3, Table 9],
     which the library does not read,
     and @('Expands_On_NFC'), @('Expands_On_NFD'),
     @('Expands_On_NFKC') and @('Expands_On_NFKD'),
     which are deprecated [UAX #44, Section 2.3.3, Table 1]
     and which the library does not have.
     The theorem also says that every name
     of @(tsee binary-property-short-names)
     is a binary property of the file.")
   (xdoc::p
    "The theorem is proved by evaluation, for each version."))

  (defrulel binary-properties-of-the-file-at-version-fix
    (b* ((ver (version-fix ver))
         (file (binary-property-names-of-lines (property-alias-lines ver)
                                               ver))
         (here (binary-property-short-names)))
      (and (subsetp-equal here file)
           (equal (set-difference-equal file here)
                  '("kEH_NoMirror" "kEH_NoRotate"
                    "XO_NFC" "XO_NFD" "XO_NFKC" "XO_NFKD"))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule binary-properties-of-the-file
    (b* ((file (binary-property-names-of-lines (property-alias-lines ver)
                                               ver))
         (here (binary-property-short-names)))
      (and (subsetp-equal here file)
           (equal (set-difference-equal file here)
                  '("kEH_NoMirror" "kEH_NoRotate"
                    "XO_NFC" "XO_NFD" "XO_NFKC" "XO_NFKD"))))
    :rule-classes nil
    :disable ((:e binary-property-short-names))
    :use binary-properties-of-the-file-at-version-fix))

;;;;;;;;;;;;;;;;;;;;

(define age-with-name ((name stringp) (values age-listp))
  :returns (mv (found booleanp) (value age-p))
  :short "The value of the @('Age') property, among those of a list,
          that has a short name."
  :long
  (xdoc::topstring
   (xdoc::p
    "The short name is that of @(tsee age-name), such as @('3.2').
     The first result is @('nil') if no value of the list has the name."))
  (cond ((endp values) (mv nil (age-unassigned)))
        ((equal (age-name (car values)) (acl2::str-fix name))
         (mv t (age-fix (car values))))
        (t (age-with-name name (cdr values))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define age-value-ranges ((value stringp) (ver versionp))
  :returns (mv (ok booleanp) (ranges range-listp))
  :short "The ranges of @('\\p{Age=value}'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The value is the name of a version of Unicode,
     matched loosely with the aliases of the values of @('Age')
     in the version, such as @('3.2') and @('V3_2').
     The ranges are those of the code points
     that were assigned in that version or before it
     [UTS #18, Section 1.2.7]: see @(tsee age-at-most-ranges)
     and @(see age-value-ranges-of-names).")
   (xdoc::p
    "The first result is @('nil') if no value has the name,
     and for the value @('Unassigned'), which is not a version:
     [UTS #18, Section 1.2.7] does not say
     what it stands for in a regular expression.
     The names are those of the version of the third argument,
     so that a version that is newer than it is not known."))
  (b* ((line (property-value-with-loose-alias "age" value ver))
       ((unless (consp line)) (mv nil nil))
       ((mv found age) (age-with-name (car line) (age-versions)))
       ((unless found) (mv nil nil)))
    (mv t (ranges-normalize (age-at-most-ranges age ver))))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-age-value-ranges
    (ranges-normalized-p ranges)
    :hints (("Goal" :in-theory (enable (:e ranges-normalized-p))))))

;;;;;;;;;;;;;;;;;;;;

(defsection age-value-ranges-of-names
  :short "The ranges of @('\\p{Age=value}')
          when the value is the name of a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a value of @('Age') that is the version of the tables
     or an older one, the short name of the value
     gives the ranges of @(tsee age-at-most-ranges),
     whose code points are those of @(tsee age-at-most-p).
     The first theorem is proved by evaluation
     of the search for the name,
     for each value and each version."))

  (defrulel age-value-ranges-of-age-name-at-fixes
    (b* ((ver (version-fix ver))
         (value (age-fix value)))
      (implies (age<= value (version-age ver))
               (equal (age-value-ranges (age-name value) ver)
                      (mv t (ranges-normalize
                             (age-at-most-ranges value ver))))))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             age-fix-in-terms-of-age-case
             age-value-ranges)
    :disable ((:e age-value-ranges)
              (:e age-at-most-ranges)
              (:e ranges-normalize)))

  (defrule age-value-ranges-of-age-name
    (implies (age<= value (version-age ver))
             (equal (age-value-ranges (age-name value) ver)
                    (mv t (ranges-normalize
                           (age-at-most-ranges value ver)))))
    :use age-value-ranges-of-age-name-at-fixes)

  (defrule code-point-in-age-value-ranges-of-age-name
    (implies (age<= value (version-age ver))
             (equal (code-point-in-ranges-p
                     cp
                     (mv-nth 1 (age-value-ranges (age-name value) ver)))
                    (age-at-most-p cp value ver)))
    :enable code-point-in-age-at-most-ranges))

;;;;;;;;;;;;;;;;;;;;

(define property-value-short-names ((property stringp)
                                    (lines alias-line-listp))
  :returns (names string-listp
                  :hints (("Goal"
                           :induct (len lines)
                           :in-theory
                           (enable len
                                   string-listp
                                   property-value-short-names))))
  :short "The short names of values of a property,
          from the lists of their aliases."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee property-value-short-name)."))
  (if (endp lines)
      nil
    (cons (property-value-short-name property (car lines))
          (property-value-short-names property (cdr lines))))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-long-names ((property stringp)
                                   (lines alias-line-listp))
  :returns (names string-listp
                  :hints (("Goal"
                           :induct (len lines)
                           :in-theory
                           (enable len
                                   string-listp
                                   property-value-long-names))))
  :short "The long names of values of a property,
          from the lists of their aliases."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee property-value-long-name)."))
  (if (endp lines)
      nil
    (cons (property-value-long-name property (car lines))
          (property-value-long-names property (cdr lines))))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection property-value-name-macro
  :short "A macro that defines, for an enumerated property,
          the value that a name stands for
          and the ranges of the value that an alias stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The macro @('def-property-value-names') is for a property
     whose values are a fixtype with a constructor for each value,
     a function that gives the name of a value,
     and a function that gives the ranges of the code points of a value.
     Its first argument is the name of the type, a symbol,
     which the names of those functions start with.
     The other arguments are the short and the long name of the property
     in @('PropertyAliases.txt');
     the name of the function that gives the name of a value,
     when it is not the name of the type followed by @('-name');
     whether that name is the short or the long name of the value
     in @('PropertyValueAliases.txt');
     the names of the values of that file,
     short or long in the same way, that the type does not have;
     and a hypothesis for the last two theorems below,
     for a type with a value that is not in the file in every version.")
   (xdoc::p
    "The macro takes the constructors of the type
     from the table of the fixtypes,
     and the name of each value from the function that gives it,
     so that it has no table of its own.
     For the type @('grapheme-cluster-break') it defines:")
   (xdoc::ul
    (xdoc::li
     "@(tsee grapheme-cluster-break-with-name),
      which is the value that has a name.
      It is the inverse
      of @(tsee grapheme-cluster-break-name) (two theorems).")
    (xdoc::li
     "@(tsee grapheme-cluster-break-value-ranges),
      which is the ranges of
      @('\\p{Grapheme_Cluster_Break=value}'):
      the value is matched loosely
      with the aliases of the values of the property in the file.
      A value of the file that the type does not have
      stands for no code point, because every code point has
      a value of the type.
      A theorem says which values those are in each version;
      a second one says that the name of a value of the type
      stands for the ranges of that value,
      and a third one that a code point is in those ranges
      exactly when it has the value."))
   (xdoc::p
    "The macro is used for thirteen properties:
     see @(see property-classes)."))

  (defun property-value-name-symbol (strings type)
    (declare (xargs :mode :program))
    (intern-in-package-of-symbol (string-append-lst strings) type))

  (defun property-value-name-constructor (type kind)
    (declare (xargs :mode :program))
    (property-value-name-symbol
     (list (symbol-name type) "-" (symbol-name kind))
     type))

  (defun property-value-name-kinds (type world)
    (declare (xargs :mode :program))
    (b* (((mv & sum)
          (fty::search-deftypes-table type (fty::get-flextypes world))))
      (fty::flexprods->kinds (fty::flexsum->prods sum))))

  ;; The form that evaluates to the list of the names and the kinds:
  ;; the name of a value is that of the function, applied to the value.

  (defun property-value-name-table-form (type name-function kinds)
    (declare (xargs :mode :program))
    (if (endp kinds)
        nil
      (cons `(list (,name-function
                    (,(property-value-name-constructor type (car kinds))))
                   ,(car kinds))
            (property-value-name-table-form type name-function
                                            (cdr kinds)))))

  (defun property-value-name-clauses (type table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons `((equal name ,(first (car table)))
              (mv t (,(property-value-name-constructor
                       type (second (car table))))))
            (property-value-name-clauses type (cdr table)))))

  (defun property-value-name-fix-rules (type table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons (property-value-name-symbol
             (list (symbol-name type)
                   "-FIX-WHEN-"
                   (symbol-name (second (car table))))
             type)
            (property-value-name-fix-rules type (cdr table)))))

  ;; The events, from the list of the names and the kinds.

  (defun property-value-name-implies (hypothesis conclusion)
    (declare (xargs :mode :program))
    (if (eq hypothesis t)
        conclusion
      `(implies ,hypothesis ,conclusion)))

  (defun property-value-name-events (type short-name long-name
                                          name-function alias unused
                                          hypothesis values)
    (declare (xargs :mode :program))
    (b* ((type-name (symbol-name type))
         (function-lower
          (common-lisp::string-downcase (symbol-name name-function)))
         (alias-word (if (eq alias :short) "short" "long"))
         (alias-name (if (eq alias :short)
                         'property-value-short-name
                       'property-value-long-name))
         (alias-names (if (eq alias :short)
                          'property-value-short-names
                        'property-value-long-names))
         (type-p (property-value-name-symbol (list type-name "-P") type))
         (type-fix (property-value-name-symbol (list type-name "-FIX") type))
         (type-ranges
          (property-value-name-symbol (list type-name "-RANGES") type))
         (with-name
          (property-value-name-symbol (list type-name "-WITH-NAME") type))
         (value-ranges
          (property-value-name-symbol (list type-name "-VALUE-RANGES") type))
         (code-point-value
          (property-value-name-symbol (list "CODE-POINT-" type-name) type))
         (in-ranges
          (property-value-name-symbol
           (list "CODE-POINT-IN-" type-name "-RANGES") type))
         (default-call
           (list (property-value-name-constructor
                  type (second (car values)))))
         (names (strip-cars values))
         (fix-rules (property-value-name-fix-rules type values))
         (names-at-fix
          (property-value-name-symbol
           (list type-name "-NAMES-OF-THE-FILE-AT-VERSION-FIX") type))
         (line-at-fix
          (property-value-name-symbol
           (list type-name "-LINE-OF-NAME-AT-VERSION-FIX") type))
         (line-of-name
          (property-value-name-symbol
           (list type-name "-LINE-OF-NAME") type))
         (with-name-of-name
          (property-value-name-symbol
           (list type-name "-WITH-NAME-OF-NAME") type))
         (name-when-with-name
          (property-value-name-symbol
           (list type-name "-NAME-WHEN-WITH-NAME") type))
         (normalized
          (property-value-name-symbol
           (list "RANGES-NORMALIZED-P-OF-" type-name "-VALUE-RANGES") type))
         (names-of-the-file
          (property-value-name-symbol
           (list type-name "-NAMES-OF-THE-FILE") type))
         (value-ranges-of-name
          (property-value-name-symbol
           (list type-name "-VALUE-RANGES-OF-NAME") type))
         (in-value-ranges-of-name
          (property-value-name-symbol
           (list "CODE-POINT-IN-" type-name "-VALUE-RANGES-OF-NAME")
           type)))
      `(progn

         (define ,with-name ((name stringp))
           :returns (mv (found booleanp) (value ,type-p))
           :short ,(string-append-lst
                    (list "The value of the @('" long-name
                          "') property that has a name."))
           :long
           (xdoc::topstring
            (xdoc::p
             ,(string-append-lst
               (list "The name is that of @(tsee " function-lower "),
                which is the " alias-word " name of the value
                in @('PropertyValueAliases.txt').
                The first result is @('nil') if no value has the name.")))
            (xdoc::p
             "This function is defined
              with the macro of @(see property-value-name-macro)."))
           (b* ((name (acl2::str-fix name)))
             (cond ,@(property-value-name-clauses type values)
                   (t (mv nil ,default-call))))
           :hooks (:fix)

           ///

           (defrule ,with-name-of-name
             (equal (,with-name (,name-function value))
                    (mv t (,type-fix value)))
             :enable (,name-function ,@fix-rules))

           (defruled ,name-when-with-name
             (b* (((mv found value) (,with-name name)))
               (implies found
                        (equal (,name-function value)
                               (acl2::str-fix name))))
             :enable ,with-name))

         (define ,value-ranges ((value stringp) (ver versionp))
           :returns (mv (ok booleanp) (ranges range-listp))
           :short ,(string-append-lst
                    (list "The ranges of @('\\p{" long-name
                          "=value}'), in a version of Unicode."))
           :long
           (xdoc::topstring
            (xdoc::p
             "The value is matched loosely
              with the aliases of the values of the property
              in @('PropertyValueAliases.txt').
              The first result is @('nil') if no value has the name.
              A value of the file that no code point has
              gives the empty list of ranges.")
            (xdoc::p
             "This function and its theorems are defined
              with the macro of @(see property-value-name-macro)."))
           (b* ((line (property-value-with-loose-alias ,short-name value ver))
                ((unless (consp line)) (mv nil nil))
                ((mv found v) (,with-name (,alias-name ,short-name line)))
                ((unless found) (mv t nil)))
             (mv t (ranges-normalize (,type-ranges v ver))))
           :hooks (:fix)

           ///

           (defret ,normalized
             (ranges-normalized-p ranges)
             :hints (("Goal" :in-theory (enable (:e ranges-normalized-p)))))

           (defrulel ,names-at-fix
             (b* ((ver (version-fix ver)))
               (equal (set-difference-equal
                       (,alias-names ,short-name
                                     (property-values ,short-name ver))
                       ',names)
                      ',unused))
             :rule-classes nil
             :enable version-fix-in-terms-of-version-case)

           (defrule ,names-of-the-file
             (equal (set-difference-equal
                     (,alias-names ,short-name
                                   (property-values ,short-name ver))
                     ',names)
                    ',unused)
             :rule-classes nil
             :use ,names-at-fix)

           (defrulel ,line-at-fix
             (b* ((ver (version-fix ver))
                  (line (property-value-with-loose-alias
                         ,short-name (,name-function value) ver)))
               ,(property-value-name-implies
                 hypothesis
                 `(and (consp line)
                       (equal (,alias-name ,short-name line)
                              (,name-function value)))))
             :rule-classes nil
             :enable (version-fix-in-terms-of-version-case
                      ,name-function))

           (defrulel ,line-of-name
             ,(property-value-name-implies
               hypothesis
               `(and (consp (property-value-with-loose-alias
                             ,short-name (,name-function value) ver))
                     (equal (,alias-name
                             ,short-name
                             (property-value-with-loose-alias
                              ,short-name (,name-function value) ver))
                            (,name-function value))))
             :use ,line-at-fix)

           (defrule ,value-ranges-of-name
             ,(property-value-name-implies
               hypothesis
               `(equal (,value-ranges (,name-function value) ver)
                       (mv t (ranges-normalize
                              (,type-ranges value ver)))))
             :enable ,value-ranges)

           (defrule ,in-value-ranges-of-name
             ,(property-value-name-implies
               hypothesis
               `(equal (code-point-in-ranges-p
                        cp
                        (mv-nth 1 (,value-ranges (,name-function value)
                                                 ver)))
                       (equal (,code-point-value cp ver)
                              (,type-fix value))))
             :enable ,in-ranges)))))

  ;; The macro: a first step takes the kinds from the table of the
  ;; fixtypes, and a second step evaluates the names of the values.

  (defun def-property-value-names-fn (type short-name long-name
                                           name-function alias unused
                                           hypothesis world)
    (declare (xargs :mode :program))
    (b* ((name-function
          (or name-function
              (property-value-name-symbol
               (list (symbol-name type) "-NAME") type)))
         (kinds (property-value-name-kinds type world)))
      `(make-event
        (property-value-name-events
         ',type ',short-name ',long-name ',name-function ',alias ',unused
         ',hypothesis
         (list ,@(property-value-name-table-form
                  type name-function kinds))))))

  (defmacro def-property-value-names (type &key
                                           short-name
                                           long-name
                                           name-function
                                           (alias ':long)
                                           unused
                                           (hypothesis 't))
    `(make-event
      (def-property-value-names-fn
        ',type ',short-name ',long-name ',name-function ',alias ',unused
        ',hypothesis (w state)))))

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names bidi-class
  :short-name "bc"
  :long-name "Bidi_Class"
  :name-function bidi-class-abbreviation
  :alias :short)

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names decomposition-type
  :short-name "dt"
  :long-name "Decomposition_Type")

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names east-asian-width
  :short-name "ea"
  :long-name "East_Asian_Width"
  :alias :short)

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names grapheme-cluster-break
  :short-name "GCB"
  :long-name "Grapheme_Cluster_Break"
  :unused ("E_Base" "E_Base_GAZ" "E_Modifier" "Glue_After_Zwj"))

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names hangul-syllable-type
  :short-name "hst"
  :long-name "Hangul_Syllable_Type"
  :alias :short)

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names indic-positional-category
  :short-name "InPC"
  :long-name "Indic_Positional_Category"
  :alias :short)

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names indic-syllabic-category
  :short-name "InSC"
  :long-name "Indic_Syllabic_Category")

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names joining-type
  :short-name "jt"
  :long-name "Joining_Type"
  :alias :short)

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names line-break
  :short-name "lb"
  :long-name "Line_Break"
  :alias :short
  :hypothesis (not (and (equal (line-break-kind value) :hh)
                        (equal (version-kind ver) :v16.0.0))))

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names numeric-type
  :short-name "nt"
  :long-name "Numeric_Type")

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names sentence-break
  :short-name "SB"
  :long-name "Sentence_Break")

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names vertical-orientation
  :short-name "vo"
  :long-name "Vertical_Orientation"
  :alias :short)

;;;;;;;;;;;;;;;;;;;;

(def-property-value-names word-break
  :short-name "WB"
  :long-name "Word_Break"
  :unused ("E_Base" "E_Base_GAZ" "E_Modifier" "Glue_After_Zwj"))

;;;;;;;;;;;;;;;;;;;;

(define block-with-key ((key stringp) (names string-listp))
  :returns (mv (found booleanp) (name stringp))
  :short "The name of a block, among those of a list,
          whose key is a given key."
  :long
  (xdoc::topstring
   (xdoc::p
    "The key is that of @(tsee symbolic-value-key).
     The first result is @('nil') if no name of the list has the key."))
  (cond ((endp names) (mv nil ""))
        ((equal (symbolic-value-key (car names)) (acl2::str-fix key))
         (mv t (acl2::str-fix (car names))))
        (t (block-with-key key (cdr names))))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define block-value-ranges ((value stringp) (ver versionp))
  :returns (mv (ok booleanp) (ranges range-listp))
  :short "The ranges of @('\\p{Block=value}'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The value is matched loosely
     with the aliases of the values of @('Block')
     in @('PropertyValueAliases.txt'), such as @('Greek')
     and @('Greek_And_Coptic') [UTS #18, Section 1.2.8].
     The names of the blocks, which are those of @('Blocks.txt'),
     have spaces and hyphens where the long names of that file
     have underscores, as in @('Greek and Coptic'):
     the block is the one whose name has the key of the long name.
     The value @('No_Block') stands for the code points
     that are in no block.
     The first result is @('nil') if no value has the name.")
   (xdoc::p
    "See @(see block-names-and-aliases):
     every value of the file is a block of the version or @('No_Block'),
     and every block has a value in the file."))
  (b* ((line (property-value-with-loose-alias "blk" value ver))
       ((unless (consp line)) (mv nil nil))
       (key (symbolic-value-key (property-value-long-name "blk" line)))
       ((mv found name)
        (block-with-key key (cons "No_Block" (block-names ver))))
       ((unless found) (mv nil nil)))
    (mv t (ranges-normalize (block-ranges name ver))))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-block-value-ranges
    (ranges-normalized-p ranges)
    :hints (("Goal" :in-theory (enable (:e ranges-normalized-p))))))

;;;;;;;;;;;;;;;;;;;;

(define block-values-without-block ((lines alias-line-listp)
                                    (names string-listp))
  :returns (long-names string-listp
                       :hints (("Goal"
                                :induct (len lines)
                                :in-theory
                                (enable len
                                        string-listp
                                        block-values-without-block))))
  :short "The long names of values of @('Block'),
          from the lists of their aliases,
          that are not names of blocks of a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "A long name is the name of a block
     if the two have the same key: see @(tsee block-with-key)."))
  (b* (((when (endp lines)) nil)
       (long (property-value-long-name "blk" (car lines)))
       (rest (block-values-without-block (cdr lines) names))
       ((mv found &) (block-with-key (symbolic-value-key long) names)))
    (if found
        rest
      (cons long rest)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define blocks-without-value ((names string-listp) (ver versionp))
  :returns (found string-listp
                  :hints (("Goal"
                           :induct (len names)
                           :in-theory
                           (enable len
                                   string-listp
                                   blocks-without-value))))
  :short "The names of blocks, among those of a list,
          that have no value of @('Block')
          in @('PropertyValueAliases.txt'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A block has a value in the file
     if an alias of the value has the key of the name of the block:
     see @(tsee property-value-with-alias-key)."))
  (b* (((when (endp names)) nil)
       (name (acl2::str-fix (car names)))
       (rest (blocks-without-value (cdr names) ver)))
    (if (consp (property-value-with-alias-key "blk" name ver))
        rest
      (cons name rest)))
  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection block-names-and-aliases
  :short "The blocks and the values of @('Block')
          in @('PropertyValueAliases.txt') are the same."
  :long
  (xdoc::topstring
   (xdoc::p
    "In each version, every value of the file
     is a block of @(tsee block-names) or @('No_Block'),
     and every block and @('No_Block') have a value in the file,
     when a name of @('Blocks.txt') and a long name of the file
     are compared by their keys.
     So @(tsee block-value-ranges) gives ranges
     for every alias of the file,
     and every block has a name in a class.")
   (xdoc::p
    "The theorem is proved by evaluation, for each version."))

  (local (comp t)) ; GCL needs compiled recursion for the lists of blocks.

  (defrulel blocks-and-values-at-version-fix
    (b* ((ver (version-fix ver))
         (names (cons "No_Block" (block-names ver))))
      (and (equal (block-values-without-block (property-values "blk" ver)
                                              names)
                  nil)
           (equal (blocks-without-value names ver)
                  nil)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule blocks-and-values
    (b* ((names (cons "No_Block" (block-names ver))))
      (and (equal (block-values-without-block (property-values "blk" ver)
                                              names)
                  nil)
           (equal (blocks-without-value names ver)
                  nil)))
    :rule-classes nil
    :use blocks-and-values-at-version-fix))

;;;;;;;;;;;;;;;;;;;;

(define property-short-name ((name stringp) (ver versionp))
  :returns (short stringp)
  :short "The short name of the property that a name stands for
          in a regular expression, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is matched with the aliases of the properties
     without regard to case, spaces, hyphens and underscores
     (see @(tsee symbolic-value-key)).
     The result is the short name of the property
     in @('PropertyAliases.txt');
     or @('any'), @('ascii') or @('assigned')
     for the three properties of [UTS #18, Section 1.2.5];
     or the empty string if there is no such property."))
  (b* ((key (symbolic-value-key name))
       (line (alias-line-with-key key (property-alias-lines ver) nil))
       ((when (consp line)) (acl2::str-fix (car line)))
       ((when (member-equal key '("any" "ascii" "assigned"))) key))
    "")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define property-value-ranges ((name stringp)
                               (value stringp)
                               (ver versionp))
  :returns (mv (ok booleanp) (ranges range-listp))
  :short "The ranges of @('\\p{name=value}'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the name of a property
     (see @(tsee property-short-name)),
     and the second is the name of one of its values.
     For a binary property the value is true or false,
     under one of the four names that each has
     in @('PropertyValueAliases.txt'), such as @('Y') and @('False');
     false gives the complement of the set.
     The first result is @('nil') if the names are not known:
     see @(see property-classes) for the properties."))
  (b* ((short (property-short-name name ver))
       ((when (equal short "gc")) (general-category-value-ranges value ver))
       ((when (equal short "sc")) (script-value-ranges value nil ver))
       ((when (equal short "scx")) (script-value-ranges value t ver))
       ((when (equal short "age")) (age-value-ranges value ver))
       ((when (equal short "blk")) (block-value-ranges value ver))
       ((when (equal short "bc")) (bidi-class-value-ranges value ver))
       ((when (equal short "dt"))
        (decomposition-type-value-ranges value ver))
       ((when (equal short "ea")) (east-asian-width-value-ranges value ver))
       ((when (equal short "GCB"))
        (grapheme-cluster-break-value-ranges value ver))
       ((when (equal short "hst"))
        (hangul-syllable-type-value-ranges value ver))
       ((when (equal short "InPC"))
        (indic-positional-category-value-ranges value ver))
       ((when (equal short "InSC"))
        (indic-syllabic-category-value-ranges value ver))
       ((when (equal short "jt")) (joining-type-value-ranges value ver))
       ((when (equal short "lb")) (line-break-value-ranges value ver))
       ((when (equal short "nt")) (numeric-type-value-ranges value ver))
       ((when (equal short "SB")) (sentence-break-value-ranges value ver))
       ((when (equal short "vo"))
        (vertical-orientation-value-ranges value ver))
       ((when (equal short "WB")) (word-break-value-ranges value ver))
       ((mv ok ranges) (binary-property-ranges short ver))
       ((unless ok) (mv nil nil))
       ;; the values of every binary property have the same aliases
       (line (property-value-with-loose-alias "Alpha" value ver))
       ((unless (consp line)) (mv nil nil))
       ((when (equal (car line) "Y")) (mv t ranges))
       ((when (equal (car line) "N")) (mv t (ranges-complement ranges))))
    (mv nil nil))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-property-value-ranges
    (ranges-normalized-p ranges)
    :hints (("Goal" :in-theory (enable (:e ranges-normalized-p))))))

;;;;;;;;;;;;;;;;;;;;

(define property-name-ranges ((name stringp) (ver versionp))
  :returns (mv (ok booleanp) (ranges range-listp))
  :short "The ranges of @('\\p{name}'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is that of a binary property,
     which stands for the code points that have the property;
     or else that of a value or of a group of @('General_Category');
     or else that of a value of @('Script')
     [UTS #18, Section 1.2.4].
     The first result is @('nil') if the name is none of these:
     see @(see property-classes) for the properties.
     No name of the files of aliases can be read in two of these ways:
     see @(see property-names-with-one-reading)."))
  (b* (((mv ok ranges)
        (binary-property-ranges (property-short-name name ver) ver))
       ((when ok) (mv t ranges))
       ((mv ok ranges) (general-category-value-ranges name ver))
       ((when ok) (mv t ranges)))
    (script-value-ranges name nil ver))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-property-name-ranges
    (ranges-normalized-p ranges)))

;;;;;;;;;;;;;;;;;;;;

(define property-name-ambiguous-p ((name stringp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a name alone can be read in more than one way
          in a regular expression, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The three ways are those of @(tsee property-name-ranges):
     as a binary property,
     as a value or a group of @('General_Category'),
     and as a value of @('Script')."))
  (b* (((mv binary &)
        (binary-property-ranges (property-short-name name ver) ver))
       ((mv gc &) (general-category-value-ranges name ver))
       ((mv sc &) (script-value-ranges name nil ver)))
    (if binary
        (or gc sc)
      (and gc sc)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ambiguous-property-names ((names alias-line-p) (ver versionp))
  :returns (ambiguous alias-line-p
                      :hints (("Goal"
                               :induct (len names)
                               :in-theory (enable
                                           len
                                           ambiguous-property-names))))
  :short "The names of a list that can be read in more than one way
          in a regular expression, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee property-name-ambiguous-p)."))
  (b* (((when (endp names)) nil)
       (name (acl2::str-fix (car names)))
       (rest (ambiguous-property-names (cdr names) ver)))
    (if (property-name-ambiguous-p name ver)
        (cons name rest)
      rest))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ambiguous-property-names-of-lines ((lines alias-line-listp)
                                           (ver versionp))
  :returns (ambiguous alias-line-p
                      :hints (("Goal"
                               :induct (len lines)
                               :in-theory
                               (enable
                                len
                                ambiguous-property-names-of-lines))))
  :short "The names of lines of a file of aliases
          that can be read in more than one way
          in a regular expression, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each line is a list of aliases:
     see @(tsee ambiguous-property-names)."))
  (if (endp lines)
      nil
    (append (ambiguous-property-names (alias-line-fix (car lines)) ver)
            (ambiguous-property-names-of-lines (cdr lines) ver)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection property-names-with-one-reading
  :short "No name of the files of aliases can be read in two ways
          when it is alone in a regular expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, Section 1.2.4] lets the name of a binary property,
     of a value of @('General_Category') and of a value of @('Script')
     stand alone, without the name of a property or of a value.
     @(tsee property-name-ranges) tries the three in that order.
     The theorem says that the order does not matter
     for the names as the files of aliases have them:
     the aliases of the properties,
     the aliases of the values of @('General_Category'),
     and the aliases of the values of @('Script'), in each version.
     For example, @('sc') is an alias of the @('Script') property,
     which is not binary, and of a value of @('General_Category'):
     alone, it is that value.")
   (xdoc::p
    "The theorem is proved by evaluation, for each version."))

  (defrulel no-ambiguous-property-names-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (ambiguous-property-names-of-lines
                   (property-alias-lines ver) ver)
                  nil)
           (equal (ambiguous-property-names-of-lines
                   (property-values "gc" ver) ver)
                  nil)
           (equal (ambiguous-property-names-of-lines
                   (property-values "sc" ver) ver)
                  nil)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule no-ambiguous-property-names
    (and (equal (ambiguous-property-names-of-lines
                 (property-alias-lines ver) ver)
                nil)
         (equal (ambiguous-property-names-of-lines
                 (property-values "gc" ver) ver)
                nil)
         (equal (ambiguous-property-names-of-lines
                 (property-values "sc" ver) ver)
                nil))
    :rule-classes nil
    :use no-ambiguous-property-names-at-version-fix))
