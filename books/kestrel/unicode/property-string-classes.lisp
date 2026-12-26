; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "property-classes")
(include-book "case-mappings")
(include-book "case-folding")

(local (include-book "kestrel/data/tset/in" :dir :system))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ property-string-classes
  :parents (regular-expressions)
  :short "The sets of code points that have a given string
          as the value of a property, for regular expressions
          [UTS #18, Sections 1.2.2 and 2.7]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The value of some properties of code points is a string,
     that is, a sequence of code points,
     or a single code point, which [UTS #18, Section 1.2.2]
     takes as a string of one code point.
     A regular expression can have @('\\p{name=value}')
     for the code points whose value of such a property is a given string:
     for example, the code points whose
     @('Simple_Lowercase_Mapping') is U+0061 LATIN SMALL LETTER A
     are that letter and U+0041 LATIN CAPITAL LETTER A.
     The value is written with the literals of the regular expression
     [UTS #18, Section 1.2.4];
     here it is a list of code points.
     See @(see property-classes) for the properties
     whose values have names or are numbers.")
   (xdoc::p
    "The properties here are twelve of the string properties
     of @('PropertyAliases.txt'):")
   (xdoc::ul
    (xdoc::li
     "@('Simple_Lowercase_Mapping'), @('Simple_Titlecase_Mapping'),
      @('Simple_Uppercase_Mapping') and @('Simple_Case_Folding'),
      whose values are code points.")
    (xdoc::li
     "@('Lowercase_Mapping'), @('Titlecase_Mapping'),
      @('Uppercase_Mapping') and @('Case_Folding'),
      whose values are strings.
      They are not among the properties of [UTS #18, Section 2.7],
      and [UTS #18, Section 2.8] allows them.")
    (xdoc::li
     "@('NFKC_Casefold') and @('NFKC_Simple_Casefold'),
      whose values are strings.")
    (xdoc::li
     "@('Bidi_Mirroring_Glyph') and @('Bidi_Paired_Bracket'),
      whose values are code points."))
   (xdoc::p
    "A code point for which the files of a property have no line
     has the default value of the property.
     For the first ten properties the default is the code point itself,
     and for the last two it is no value
     [UAX #44, Section 4.2.10].
     Here no value is the empty string:
     the class of the empty string for @('Bidi_Mirroring_Glyph')
     is the code points that have no mirroring glyph.
     None of the twelve properties has the empty string
     as a value of its own, but @('NFKC_Casefold')
     and @('NFKC_Simple_Casefold'), which map to it the code points
     that are to be removed.")
   (xdoc::p
    "Every string is taken as a value:
     where no code point has it, the set is empty.
     [UTS #18, Section 1.2.4] asks that a value be valid for its property
     and does not say which strings are valid.")
   (xdoc::p
    "The other string properties of @('PropertyAliases.txt')
     are not here:
     @('Decomposition_Mapping'), @('FC_NFKC_Closure'), which is deprecated,
     @('Equivalent_Unified_Ideograph') and @('cjkCompatibilityVariant'),
     which this library does not have.
     The comparison of the values of two properties
     [UTS #18, Section 2.6] is not here either.")
   (xdoc::p
    "The ranges of each property are computed at each call
     from the maps of the property:
     the code points of the maps are tried one by one,
     and so is the code point of a value that is a single code point.
     A theorem for each property says that the ranges
     are those of the code points that have the value."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection property-string-ranges-macro
  :short "A macro that defines, for a property whose values are strings,
          the ranges of the code points that have a given value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The macro @('def-property-string-ranges') takes a symbol
     that names the property, and these keyword arguments:")
   (xdoc::ul
    (xdoc::li
     "@(':value'), a term with the variables @('cp') and @('ver')
      for the value of the property, a list of code points,
      of the code point @('cp') in the version @('ver').")
    (xdoc::li
     "@(':candidates'), a term with the variable @('ver')
      for a list that has every code point
      whose value is not the default.")
    (xdoc::li
     "@(':default'), which is @(':code-point')
      if the default value of a code point is that code point
      and @(':none') if it is the empty list.")
    (xdoc::li
     "@(':enable'), the rules with which the macro proves
      that a code point that is not in the list
      has the default value.")
    (xdoc::li
     "@(':property-name'), the name of the property
      for the documentation."))
   (xdoc::p
    "For the symbol @('p'), the macro defines
     @('p-code-points-with-value'),
     which keeps the code points of a list that have a value,
     and @('p-ranges'), the ranges of the code points that have a value,
     in normal form,
     with the theorem @('code-point-in-p-ranges').
     The macro is this library's own."))

  (defun property-string-ranges-events (property value candidates default
                                                 enable property-name)
    (declare (xargs :mode :program))
    (b* ((name (symbol-name property))
         (filter (property-value-name-symbol
                  (list name "-CODE-POINTS-WITH-VALUE") property))
         (ranges (property-value-name-symbol (list name "-RANGES") property))
         (member-of-filter (property-value-name-symbol
                            (list "MEMBER-EQUAL-OF-" (symbol-name filter))
                            property))
         (default-lemma (property-value-name-symbol
                         (list name "-WHEN-NOT-CANDIDATE") property))
         (normalized (property-value-name-symbol
                      (list "RANGES-NORMALIZED-P-OF-" (symbol-name ranges))
                      property))
         (in-ranges (property-value-name-symbol
                     (list "CODE-POINT-IN-" (symbol-name ranges)) property))
         (default-value (if (eq default :none) nil '(list cp)))
         (xdoc-name (concatenate 'string "@('" property-name "')")))
      `(progn
         (define ,filter ((cps true-listp)
                          (value code-point-listp)
                          (ver versionp))
           :returns (kept true-listp :rule-classes :type-prescription)
           :parents (,ranges)
           :short ,(concatenate
                    'string
                    "Keep the code points of a list
          that have a given value of " xdoc-name ".")
           (b* (((unless (consp cps)) nil)
                (cp (car cps))
                (rest (,filter (cdr cps) value ver)))
             (if (and (code-point-p cp)
                      (equal ,value (code-point-list-fix value)))
                 (cons cp rest)
               rest))
           :hooks ((:fix :omit (cps)))
           ///
           (defrule ,member-of-filter
             (iff (member-equal cp (,filter cps value ver))
                  (and (member-equal cp cps)
                       (code-point-p cp)
                       (equal ,value (code-point-list-fix value))))
             :induct (len cps)
             :enable (len member-equal)))
         (defruledl ,default-lemma
           (implies (and (code-point-p cp)
                         (not (member-equal cp ,candidates)))
                    (equal ,value ,default-value))
           :enable ,enable)
         (define ,ranges ((value code-point-listp) (ver versionp))
           :returns (ranges range-listp)
           :short ,(concatenate
                    'string
                    "The ranges of the code points
          whose " xdoc-name " is a given string,
          in a version of Unicode.")
           :long
           (xdoc::topstring
            (xdoc::p
             "The ranges are in normal form.
              See @(see property-string-classes)."))
           (b* ((value (code-point-list-fix value))
                (candidates ,candidates)
                (tried ,(if (eq default :none)
                            'candidates
                          '(if (and (consp value) (not (consp (cdr value))))
                               (cons (car value) candidates)
                             candidates)))
                (found (code-points-to-ranges (,filter tried value ver))))
             ,(if (eq default :none)
                  '(if (consp value)
                       (ranges-normalize found)
                     (ranges-union found
                                   (ranges-complement
                                    (code-points-to-ranges candidates))))
                '(ranges-normalize found)))
           :hooks (:fix)
           ///
           (defret ,normalized
             (ranges-normalized-p ranges))
           (defruled ,in-ranges
             (equal (code-point-in-ranges-p cp (,ranges value ver))
                    (equal ,value (code-point-list-fix value)))
             :expand ((code-point-list-fix value)
                      (code-point-list-fix (cdr value)))
             :use (:instance ,default-lemma (cp (code-point-fix cp))))))))

  (defmacro def-property-string-ranges (property &key
                                                 value
                                                 candidates
                                                 (default ':code-point)
                                                 enable
                                                 property-name)
    (property-string-ranges-events property
                                   value
                                   candidates
                                   default
                                   enable
                                   property-name)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The simple case mappings and the simple case folding.

(def-property-string-ranges simple-lowercase-mapping
  :value (list (simple-lowercase-mapping cp ver))
  :candidates (map-key-list (simple-lowercase-mappings ver))
  :enable (simple-lowercase-mapping simple-case-mapping-map-lookup)
  :property-name "Simple_Lowercase_Mapping")

(def-property-string-ranges simple-uppercase-mapping
  :value (list (simple-uppercase-mapping cp ver))
  :candidates (map-key-list (simple-uppercase-mappings ver))
  :enable (simple-uppercase-mapping simple-case-mapping-map-lookup)
  :property-name "Simple_Uppercase_Mapping")

(def-property-string-ranges simple-titlecase-mapping
  :value (list (simple-titlecase-mapping cp ver))
  :candidates (append (map-key-list (simple-titlecase-mappings ver))
                      (map-key-list (simple-uppercase-mappings ver)))
  :enable (simple-titlecase-mapping
           simple-uppercase-mapping
           simple-case-mapping-map-lookup)
  :property-name "Simple_Titlecase_Mapping")

(def-property-string-ranges simple-case-folding
  :value (list (simple-case-folding cp ver))
  :candidates (map-key-list (simple-case-foldings ver))
  :enable (simple-case-folding simple-case-mapping-map-lookup)
  :property-name "Simple_Case_Folding")

;;;;;;;;;;;;;;;;;;;;

; The case mappings and the case folding.

(def-property-string-ranges lowercase-mapping
  :value (lowercase-mapping cp ver)
  :candidates (append (map-key-list (special-casings ver))
                      (map-key-list (simple-lowercase-mappings ver)))
  :enable (lowercase-mapping
           special-casing-map-lookup
           simple-lowercase-mapping
           simple-case-mapping-map-lookup)
  :property-name "Lowercase_Mapping")

(def-property-string-ranges uppercase-mapping
  :value (uppercase-mapping cp ver)
  :candidates (append (map-key-list (special-casings ver))
                      (map-key-list (simple-uppercase-mappings ver)))
  :enable (uppercase-mapping
           special-casing-map-lookup
           simple-uppercase-mapping
           simple-case-mapping-map-lookup)
  :property-name "Uppercase_Mapping")

(def-property-string-ranges titlecase-mapping
  :value (titlecase-mapping cp ver)
  :candidates (append (map-key-list (special-casings ver))
                      (map-key-list (simple-titlecase-mappings ver))
                      (map-key-list (simple-uppercase-mappings ver)))
  :enable (titlecase-mapping
           special-casing-map-lookup
           simple-titlecase-mapping
           simple-uppercase-mapping
           simple-case-mapping-map-lookup)
  :property-name "Titlecase_Mapping")

(def-property-string-ranges full-case-folding
  :value (full-case-folding cp ver)
  :candidates (append (map-key-list (full-case-foldings ver))
                      (map-key-list (simple-case-foldings ver)))
  :enable (full-case-folding
           case-folding-map-lookup
           simple-case-folding
           simple-case-mapping-map-lookup)
  :property-name "Case_Folding")

;;;;;;;;;;;;;;;;;;;;

; NFKC_Casefold and NFKC_Simple_Casefold.

(def-property-string-ranges nfkc-casefold
  :value (nfkc-casefold cp ver)
  :candidates (map-key-list (nfkc-casefolds ver))
  :enable (nfkc-casefold nfkc-casefold-map-lookup)
  :property-name "NFKC_Casefold")

(def-property-string-ranges nfkc-simple-casefold
  :value (nfkc-simple-casefold cp ver)
  :candidates (map-key-list (nfkc-simple-casefolds ver))
  :enable (nfkc-simple-casefold nfkc-casefold-map-lookup)
  :property-name "NFKC_Simple_Casefold")

;;;;;;;;;;;;;;;;;;;;

; Bidi_Mirroring_Glyph and Bidi_Paired_Bracket.

(def-property-string-ranges bidi-mirroring-glyph
  :value (b* ((mirror? (code-point-bidi-mirroring-glyph cp ver)))
           (and mirror? (list mirror?)))
  :candidates (map-key-list (bidi-mirroring-glyphs ver))
  :default :none
  :enable (code-point-bidi-mirroring-glyph mirroring-map-lookup)
  :property-name "Bidi_Mirroring_Glyph")

(def-property-string-ranges bidi-paired-bracket
  :value (b* ((partner? (code-point-bidi-paired-bracket cp ver)))
           (and partner? (list partner?)))
  :candidates (map-key-list (bidi-brackets ver))
  :default :none
  :enable code-point-bidi-paired-bracket-when-not-in-map
  :property-name "Bidi_Paired_Bracket")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define property-string-ranges ((name stringp)
                                (value code-point-listp)
                                (ver versionp))
  :returns (mv (ok booleanp) (ranges range-listp))
  :short "The ranges of @('\\p{name=value}') for a property
          whose values are strings, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the name of a property,
     short or long, matched loosely
     (see @(tsee property-short-name)),
     and the second is the value, a list of code points.
     The first result is @('nil') if the name is not
     that of one of the twelve properties
     of @(see property-string-classes).
     Otherwise the second result is the ranges, in normal form,
     of the code points that have the value;
     it is empty if no code point has it."))
  (b* ((short (property-short-name name ver))
       ((when (equal short "slc"))
        (mv t (simple-lowercase-mapping-ranges value ver)))
       ((when (equal short "stc"))
        (mv t (simple-titlecase-mapping-ranges value ver)))
       ((when (equal short "suc"))
        (mv t (simple-uppercase-mapping-ranges value ver)))
       ((when (equal short "scf"))
        (mv t (simple-case-folding-ranges value ver)))
       ((when (equal short "lc")) (mv t (lowercase-mapping-ranges value ver)))
       ((when (equal short "tc")) (mv t (titlecase-mapping-ranges value ver)))
       ((when (equal short "uc")) (mv t (uppercase-mapping-ranges value ver)))
       ((when (equal short "cf")) (mv t (full-case-folding-ranges value ver)))
       ((when (equal short "NFKC_CF")) (mv t (nfkc-casefold-ranges value ver)))
       ((when (equal short "NFKC_SCF"))
        (mv t (nfkc-simple-casefold-ranges value ver)))
       ((when (equal short "bmg"))
        (mv t (bidi-mirroring-glyph-ranges value ver)))
       ((when (equal short "bpb"))
        (mv t (bidi-paired-bracket-ranges value ver))))
    (mv nil nil))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-property-string-ranges
    (ranges-normalized-p ranges)
    :hints (("Goal" :in-theory (enable (:e ranges-normalized-p))))))

;;;;;;;;;;;;;;;;;;;;

(define property-string-short-names ()
  :returns (names string-listp)
  :short "The short names of the properties
          whose values are strings and that have classes here."
  (list "bmg" "bpb" "cf" "lc" "NFKC_CF" "NFKC_SCF"
        "scf" "slc" "stc" "suc" "tc" "uc"))

(define property-string-names-known-p ((names string-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that each name of a list is the short name of a property
          in @('PropertyAliases.txt') and that
          @(tsee property-string-ranges) knows it,
          in a version of Unicode."
  (or (not (consp names))
      (and (equal (property-short-name (car names) ver)
                  (acl2::str-fix (car names)))
           (b* (((mv ok &) (property-string-ranges (car names) nil ver)))
             ok)
           (property-string-names-known-p (cdr names) ver)))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  :hooks ((:fix :omit (names))))

(defsection property-string-names-of-the-file
  :short "The twelve properties are in @('PropertyAliases.txt')
          under the short names by which the classes are chosen."
  :long
  (xdoc::topstring
   (xdoc::p
    "In each supported version, each name of
     @(tsee property-string-short-names) is the short name
     of a property of @('PropertyAliases.txt'),
     and @(tsee property-string-ranges) has ranges for it.
     So a property of that list has its class
     under each of its aliases of the file,
     such as @('sfc') for @('Simple_Case_Folding')."))

  (local (comp t)) ; GCL needs compiled recursion for the maps.

  (defrulel property-string-names-known-p-at-version-fix
    (b* ((ver (version-fix ver)))
      (property-string-names-known-p (property-string-short-names) ver))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule property-string-names-known
    (property-string-names-known-p (property-string-short-names) ver)
    :use property-string-names-known-p-at-version-fix))
