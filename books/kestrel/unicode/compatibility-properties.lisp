; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "alphabetic")
(include-book "lowercase")
(include-book "uppercase")
(include-book "white-space")
(include-book "hex-digits")
(include-book "join-controls")
(include-book "general-category")
(include-book "range-operations")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ compatibility-properties
  :parents (unicode)
  :short "The compatibility properties of regular expressions
          [UTS #18, Annex C]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Regular expressions have names for classes of characters,
     such as @('alpha'), @('digit') and @('space'),
     which come from POSIX (the Portable Operating System Interface),
     and they have the escapes @('\\d'), @('\\s') and @('\\w').
     [UTS #18, Annex C] says which code points
     each of thirteen names stands for,
     in terms of the properties of the Unicode Character Database:
     see @(tsee compatibility-property) for the names.
     It calls them compatibility properties.
     [UTS #18, RL1.2a] asks an implementation to provide them.")
   (xdoc::p
    "The table of [UTS #18, Annex C] has two definitions for some names.
     The column Standard has the definition that is recommended.
     The column POSIX Compatible has another one where
     the first does not meet what POSIX asks of the classes
     or the use of POSIX in practice;
     an implementation says which of the two it has.
     See @(tsee compatibility-variant).")
   (xdoc::p
    "The properties are defined here twice:
     as a predicate on code points,
     @(tsee has-compatibility-property-p),
     which looks up the properties of the one code point,
     and as a list of ranges, @(tsee compatibility-property-ranges),
     which is computed with the operations on sets of code points.
     A theorem says that the two agree.
     The theorems about the relations among the properties,
     such as that no code point has both @('alpha') and @('digit'),
     are proved by evaluation on the ranges, for each version:
     see @(see compatibility-property-relations).")
   (xdoc::p
    "The table has two more rows, which are not properties of code points.
     @('\\X') stands for an extended grapheme cluster
     (see @(tsee grapheme-clusters)),
     and @('\\b') for a default word boundary
     (see @(tsee word-boundary-p)).
     [UTS #18, RL1.4] has a simpler kind of word boundary,
     which goes by a class of word characters:
     see @(tsee simple-word-character-p)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum compatibility-property
  :short "Fixtype of the thirteen compatibility properties
          [UTS #18, Annex C]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each value is the name of a property:")
   (xdoc::ul
    (xdoc::li "@('alpha'): the alphabetic characters.")
    (xdoc::li "@('lower'): the lowercase characters.")
    (xdoc::li "@('upper'): the uppercase characters.")
    (xdoc::li "@('punct'): the punctuation.")
    (xdoc::li "@('digit'): the decimal digits.
               The escape @('\\d') stands for this property.")
    (xdoc::li "@('xdigit'): the digits of numbers in base sixteen,
               which are called hexadecimal.")
    (xdoc::li "@('alnum'): the alphabetic characters and the digits;
               the name is short for `alphanumeric'.")
    (xdoc::li "@('space'): the white space.
               The escape @('\\s') stands for this property.")
    (xdoc::li "@('blank'): the white space within a line.")
    (xdoc::li "@('cntrl'): the control characters.")
    (xdoc::li "@('graph'): the graphic characters,
               that is, those that are visible.")
    (xdoc::li "@('print'): the graphic characters and the spaces.")
    (xdoc::li "@('word'): the characters of words.
               The escape @('\\w') stands for this property."))
   (xdoc::p
    "See @(tsee has-compatibility-property-p)
     for the definition of each.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     such as @('(compatibility-property-alpha)').
     The recognizer of the type is @('compatibility-property-p'),
     its fixer is @('compatibility-property-fix'),
     and its equivalence is @('compatibility-property-equiv').
     The function @('compatibility-property-kind')
     returns the keyword of a value, such as @(':alpha'),
     and the macro @('compatibility-property-case')
     distinguishes the values by their keywords."))
  (:alpha ())
  (:lower ())
  (:upper ())
  (:punct ())
  (:digit ())
  (:xdigit ())
  (:alnum ())
  (:space ())
  (:blank ())
  (:cntrl ())
  (:graph ())
  (:print ())
  (:word ())
  :pred compatibility-property-p

  ///

  (defruled compatibility-property-fix-in-terms-of-case
    (equal (compatibility-property-fix property)
           (compatibility-property-case
            property
            :alpha (compatibility-property-alpha)
            :lower (compatibility-property-lower)
            :upper (compatibility-property-upper)
            :punct (compatibility-property-punct)
            :digit (compatibility-property-digit)
            :xdigit (compatibility-property-xdigit)
            :alnum (compatibility-property-alnum)
            :space (compatibility-property-space)
            :blank (compatibility-property-blank)
            :cntrl (compatibility-property-cntrl)
            :graph (compatibility-property-graph)
            :print (compatibility-property-print)
            :word (compatibility-property-word)))
    :enable (compatibility-property-fix-when-alpha
             compatibility-property-fix-when-lower
             compatibility-property-fix-when-upper
             compatibility-property-fix-when-punct
             compatibility-property-fix-when-digit
             compatibility-property-fix-when-xdigit
             compatibility-property-fix-when-alnum
             compatibility-property-fix-when-space
             compatibility-property-fix-when-blank
             compatibility-property-fix-when-cntrl
             compatibility-property-fix-when-graph
             compatibility-property-fix-when-print
             compatibility-property-fix-when-word
             compatibility-property-kind-possibilities)))

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum compatibility-variant
  :short "Fixtype of the two definitions of the compatibility properties
          [UTS #18, Annex C]."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are the two columns of the table:
     the standard recommendation,
     and the definitions that are compatible with POSIX.
     The second column has a definition
     for @('punct'), @('digit') and @('xdigit') only;
     for the other properties the definition is the one
     of the first column,
     in which the name of another property
     stands for that property in the same column.
     So @('alnum'), which is @('alpha') with @('digit'),
     has only ten digits in the second column.
     This is how we read the table;
     it says that the second column
     shows modifications to the first.")
   (xdoc::p
    "For @('word') the second column says that it does not apply.
     We give @('word') the definition of the first column in both.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Its two values have the constructors
     @('(compatibility-variant-standard)')
     and @('(compatibility-variant-posix)').
     The recognizer of the type is @('compatibility-variant-p'),
     its fixer is @('compatibility-variant-fix'),
     and its equivalence is @('compatibility-variant-equiv').
     The function @('compatibility-variant-kind')
     returns the keyword of a value, @(':standard') or @(':posix'),
     and the macro @('compatibility-variant-case')
     distinguishes the values by their keywords."))
  (:standard ())
  (:posix ())
  :pred compatibility-variant-p

  ///

  (defruled compatibility-variant-fix-in-terms-of-case
    (equal (compatibility-variant-fix variant)
           (compatibility-variant-case
            variant
            :standard (compatibility-variant-standard)
            :posix (compatibility-variant-posix)))
    :enable (compatibility-variant-fix-when-standard
             compatibility-variant-fix-when-posix
             compatibility-variant-kind-possibilities)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define has-compatibility-property-p ((cp code-point-p)
                                      (property compatibility-property-p)
                                      (variant compatibility-variant-p)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has a compatibility property
          [UTS #18, Annex C], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The definitions are those of the table,
     for the variant
     (see @(tsee compatibility-variant) for how we read its two columns):")
   (xdoc::ul
    (xdoc::li
     "@('alpha'): the code point has @('Alphabetic').")
    (xdoc::li
     "@('lower'): it has @('Lowercase').")
    (xdoc::li
     "@('upper'): it has @('Uppercase').")
    (xdoc::li
     "@('punct'): its @('General_Category') is one of the seven
      of @('Punctuation').
      In the variant for POSIX: it is one of those
      or one of the four of @('Symbol'),
      and the code point does not have @('alpha').")
    (xdoc::li
     "@('digit'): its @('General_Category') is @('Decimal_Number').
      In the variant for POSIX: it is one of the ten digits 0 to 9.")
    (xdoc::li
     "@('xdigit'): its @('General_Category') is @('Decimal_Number'),
      or it has @('Hex_Digit').
      In the variant for POSIX: it is one of the digits 0 to 9,
      the letters A to F and the letters a to f.")
    (xdoc::li
     "@('alnum'): it has @('alpha') or @('digit').")
    (xdoc::li
     "@('space'): it has @('White_Space').")
    (xdoc::li
     "@('blank'): its @('General_Category') is @('Space_Separator'),
      or it is U+0009 CHARACTER TABULATION.")
    (xdoc::li
     "@('cntrl'): its @('General_Category') is @('Control').")
    (xdoc::li
     "@('graph'): it does not have @('space'),
      and its @('General_Category') is not
      @('Control'), @('Surrogate') or @('Unassigned').")
    (xdoc::li
     "@('print'): it has @('graph') or @('blank'),
      and does not have @('cntrl').")
    (xdoc::li
     "@('word'): it has @('alpha'),
      or its @('General_Category') is one of the three of @('Mark'),
      or @('Decimal_Number'), or @('Connector_Punctuation'),
      or it has @('Join_Control')."))
   (xdoc::p
    "See @(see alphabetic), @(see lowercase), @(see uppercase),
     @(see white-space), @(see hex-digits), @(see join-controls)
     and @(see general-category-property) for the properties."))
  (b* ((cp (code-point-fix cp))
       (gc (code-point-general-category cp ver))
       (posix (compatibility-variant-case variant :posix))
       (digit (if posix
                  (and (<= #x0030 cp)
                       (<= cp #x0039))
                (general-category-case gc :decimal-number)))
       (blank (or (general-category-case gc :space-separator)
                  (equal cp #x0009)))
       (cntrl (general-category-case gc :control))
       (graph (not (or (white-space-p cp ver)
                       cntrl
                       (general-category-case gc :surrogate)
                       (general-category-case gc :unassigned)))))
    (compatibility-property-case
     property
     :alpha (alphabetic-p cp ver)
     :lower (lowercase-p cp ver)
     :upper (uppercase-p cp ver)
     :punct (if posix
                (and (or (general-category-punctuation-p gc)
                         (general-category-symbol-p gc))
                     (not (alphabetic-p cp ver)))
              (general-category-punctuation-p gc))
     :digit digit
     :xdigit (if posix
                 (or (and (<= #x0030 cp)
                          (<= cp #x0039))
                     (and (<= #x0041 cp)
                          (<= cp #x0046))
                     (and (<= #x0061 cp)
                          (<= cp #x0066)))
               (or (general-category-case gc :decimal-number)
                   (hex-digit-p cp ver)))
     :alnum (or (alphabetic-p cp ver)
                digit)
     :space (white-space-p cp ver)
     :blank blank
     :cntrl cntrl
     :graph graph
     :print (and (or graph blank)
                 (not cntrl))
     :word (or (alphabetic-p cp ver)
               (general-category-mark-p gc)
               (general-category-case gc :decimal-number)
               (general-category-case gc :connector-punctuation)
               (join-control-p cp ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define general-category-punctuation-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('General_Category')
          is one of the seven values for punctuation,
          in a version of Unicode."
  (ranges-union
   (general-category-ranges (general-category-connector-punctuation) ver)
   (ranges-union
    (general-category-ranges (general-category-dash-punctuation) ver)
    (ranges-union
     (general-category-ranges (general-category-open-punctuation) ver)
     (ranges-union
      (general-category-ranges (general-category-close-punctuation) ver)
      (ranges-union
       (general-category-ranges (general-category-initial-punctuation) ver)
       (ranges-union
        (general-category-ranges (general-category-final-punctuation) ver)
        (general-category-ranges (general-category-other-punctuation)
                                 ver)))))))
  :hooks (:fix)

  ///

  (defrule code-point-in-ranges-p-of-general-category-punctuation-ranges
    (equal (code-point-in-ranges-p cp
                                   (general-category-punctuation-ranges ver))
           (general-category-punctuation-p
            (code-point-general-category cp ver)))
    :enable (general-category-punctuation-p
             code-point-in-general-category-ranges
             equal-of-general-category-connector-punctuation
             equal-of-general-category-dash-punctuation
             equal-of-general-category-open-punctuation
             equal-of-general-category-close-punctuation
             equal-of-general-category-initial-punctuation
             equal-of-general-category-final-punctuation
             equal-of-general-category-other-punctuation)
    :disable ((:e general-category-connector-punctuation)
              (:e general-category-dash-punctuation)
              (:e general-category-open-punctuation)
              (:e general-category-close-punctuation)
              (:e general-category-initial-punctuation)
              (:e general-category-final-punctuation)
              (:e general-category-other-punctuation)))

  (defrule ranges-normalized-p-of-general-category-punctuation-ranges
    (ranges-normalized-p (general-category-punctuation-ranges ver))))

;;;;;;;;;;;;;;;;;;;;

(define general-category-symbol-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('General_Category')
          is one of the four values for symbols,
          in a version of Unicode."
  (ranges-union
   (general-category-ranges (general-category-math-symbol) ver)
   (ranges-union
    (general-category-ranges (general-category-currency-symbol) ver)
    (ranges-union
     (general-category-ranges (general-category-modifier-symbol) ver)
     (general-category-ranges (general-category-other-symbol) ver))))
  :hooks (:fix)

  ///

  (defrule code-point-in-ranges-p-of-general-category-symbol-ranges
    (equal (code-point-in-ranges-p cp (general-category-symbol-ranges ver))
           (general-category-symbol-p (code-point-general-category cp ver)))
    :enable (general-category-symbol-p
             code-point-in-general-category-ranges
             equal-of-general-category-math-symbol
             equal-of-general-category-currency-symbol
             equal-of-general-category-modifier-symbol
             equal-of-general-category-other-symbol)
    :disable ((:e general-category-math-symbol)
              (:e general-category-currency-symbol)
              (:e general-category-modifier-symbol)
              (:e general-category-other-symbol)))

  (defrule ranges-normalized-p-of-general-category-symbol-ranges
    (ranges-normalized-p (general-category-symbol-ranges ver))))

;;;;;;;;;;;;;;;;;;;;

(define general-category-mark-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('General_Category')
          is one of the three values for combining marks,
          in a version of Unicode."
  (ranges-union
   (general-category-ranges (general-category-nonspacing-mark) ver)
   (ranges-union
    (general-category-ranges (general-category-spacing-mark) ver)
    (general-category-ranges (general-category-enclosing-mark) ver)))
  :hooks (:fix)

  ///

  (defrule code-point-in-ranges-p-of-general-category-mark-ranges
    (equal (code-point-in-ranges-p cp (general-category-mark-ranges ver))
           (general-category-mark-p (code-point-general-category cp ver)))
    :enable (general-category-mark-p
             code-point-in-general-category-ranges
             equal-of-general-category-nonspacing-mark
             equal-of-general-category-spacing-mark
             equal-of-general-category-enclosing-mark)
    :disable ((:e general-category-nonspacing-mark)
              (:e general-category-spacing-mark)
              (:e general-category-enclosing-mark)))

  (defrule ranges-normalized-p-of-general-category-mark-ranges
    (ranges-normalized-p (general-category-mark-ranges ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define compatibility-property-ranges ((property compatibility-property-p)
                                       (variant compatibility-variant-p)
                                       (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points that have a compatibility property
          [UTS #18, Annex C], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the set of code points of
     @(tsee has-compatibility-property-p),
     written with the operations on lists of ranges
     as the table writes it with operations on sets:
     see the theorem
     @('code-point-in-ranges-p-of-compatibility-property-ranges').
     The ranges are computed at each call."))
  (b* ((posix (compatibility-variant-case variant :posix))
       (decimal (general-category-ranges (general-category-decimal-number)
                                         ver)))
    (compatibility-property-case
     property
     :alpha (alphabetic-ranges ver)
     :lower (lowercase-ranges ver)
     :upper (uppercase-ranges ver)
     :punct (if posix
                (ranges-difference
                 (ranges-union (general-category-punctuation-ranges ver)
                               (general-category-symbol-ranges ver))
                 (alphabetic-ranges ver))
              (general-category-punctuation-ranges ver))
     :digit (if posix
                (list (range #x0030 #x0039))
              decimal)
     :xdigit (if posix
                 (list (range #x0030 #x0039)
                       (range #x0041 #x0046)
                       (range #x0061 #x0066))
               (ranges-union decimal
                             (hex-digit-ranges ver)))
     :alnum (ranges-union (alphabetic-ranges ver)
                          (if posix
                              (list (range #x0030 #x0039))
                            decimal))
     :space (white-space-ranges ver)
     :blank (ranges-union
             (general-category-ranges (general-category-space-separator)
                                      ver)
             (list (range #x0009 #x0009)))
     :cntrl (general-category-ranges (general-category-control) ver)
     :graph (ranges-complement
             (ranges-union
              (white-space-ranges ver)
              (ranges-union
               (general-category-ranges (general-category-control) ver)
               (ranges-union
                (general-category-ranges (general-category-surrogate) ver)
                (general-category-ranges (general-category-unassigned)
                                         ver)))))
     :print (ranges-difference
             (ranges-union
              (ranges-complement
               (ranges-union
                (white-space-ranges ver)
                (ranges-union
                 (general-category-ranges (general-category-control) ver)
                 (ranges-union
                  (general-category-ranges (general-category-surrogate) ver)
                  (general-category-ranges (general-category-unassigned)
                                           ver)))))
              (ranges-union
               (general-category-ranges (general-category-space-separator)
                                        ver)
               (list (range #x0009 #x0009))))
             (general-category-ranges (general-category-control) ver))
     :word (ranges-union
            (alphabetic-ranges ver)
            (ranges-union
             (general-category-mark-ranges ver)
             (ranges-union
              decimal
              (ranges-union
               (general-category-ranges
                (general-category-connector-punctuation) ver)
               (join-control-ranges ver)))))))
  :hooks (:fix)

  ///

  (defrule code-point-in-ranges-p-of-compatibility-property-ranges
    (equal (code-point-in-ranges-p
            cp (compatibility-property-ranges property variant ver))
           (has-compatibility-property-p cp property variant ver))
    :enable (has-compatibility-property-p
             alphabetic-p
             lowercase-p
             uppercase-p
             white-space-p
             hex-digit-p
             join-control-p
             code-point-in-range-p
             code-point-in-general-category-ranges
             equal-of-general-category-decimal-number
             equal-of-general-category-space-separator
             equal-of-general-category-control
             equal-of-general-category-surrogate
             equal-of-general-category-unassigned
             equal-of-general-category-connector-punctuation)
    :disable ((:e general-category-decimal-number)
              (:e general-category-space-separator)
              (:e general-category-control)
              (:e general-category-surrogate)
              (:e general-category-unassigned)
              (:e general-category-connector-punctuation))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define compatibility-properties-exclusive-p
  ((property1 compatibility-property-p)
   (property2 compatibility-property-p))
  :returns (yes/no booleanp)
  :short "Check if two compatibility properties are classes
          that POSIX keeps apart."
  :long
  (xdoc::topstring
   (xdoc::p
    "[POSIX, Section 7.3.1] says, for some of its classes of characters,
     that no character of certain other classes can be given the class:")
   (xdoc::ul
    (xdoc::li
     "@('upper'), @('lower') and @('alpha'):
      no character of @('cntrl'), @('digit'), @('punct') or @('space').")
    (xdoc::li
     "@('space'): no character of @('upper'), @('lower'), @('alpha'),
      @('digit'), @('graph') or @('xdigit').")
    (xdoc::li
     "@('cntrl'): no character of @('upper'), @('lower'), @('alpha'),
      @('digit'), @('punct'), @('graph'), @('print') or @('xdigit').")
    (xdoc::li
     "@('punct'): no character of @('upper'), @('lower'), @('alpha'),
      @('digit'), @('cntrl') or @('xdigit').")
    (xdoc::li
     "@('graph') and @('print'): no character of @('cntrl')."))
   (xdoc::p
    "This function says if two properties are such a pair,
     in either order.
     There are 22 pairs.
     The compatibility properties, in both variants,
     keep each pair apart:
     see @(see compatibility-property-relations)."))
  (b* ((pairs '((:upper . :cntrl) (:upper . :digit)
                (:upper . :punct) (:upper . :space)
                (:lower . :cntrl) (:lower . :digit)
                (:lower . :punct) (:lower . :space)
                (:alpha . :cntrl) (:alpha . :digit)
                (:alpha . :punct) (:alpha . :space)
                (:space . :digit) (:space . :graph) (:space . :xdigit)
                (:cntrl . :digit) (:cntrl . :punct) (:cntrl . :graph)
                (:cntrl . :print) (:cntrl . :xdigit)
                (:punct . :digit) (:punct . :xdigit)))
       (kind1 (compatibility-property-kind property1))
       (kind2 (compatibility-property-kind property2)))
    (and (or (member-equal (cons kind1 kind2) pairs)
             (member-equal (cons kind2 kind1) pairs))
         t))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define compatibility-property-included-p
  ((property1 compatibility-property-p)
   (property2 compatibility-property-p))
  :returns (yes/no booleanp)
  :short "Check if a compatibility property is a class
          that POSIX includes in another."
  :long
  (xdoc::topstring
   (xdoc::p
    "[POSIX, Section 7.3.1] says, for some of its classes of characters,
     that the characters of certain other classes are in the class:")
   (xdoc::ul
    (xdoc::li
     "@('alpha') has the characters of @('upper') and @('lower').")
    (xdoc::li
     "@('alnum') has those of @('alpha') and @('digit').")
    (xdoc::li
     "@('space') has those of @('blank').")
    (xdoc::li
     "@('graph') has those of @('upper'), @('lower'), @('alpha'),
      @('digit'), @('xdigit') and @('punct').")
    (xdoc::li
     "@('print') has those of the same six classes and of @('graph').")
    (xdoc::li
     "@('xdigit') has those of @('digit')."))
   (xdoc::p
    "This function says if the first property
     is included in the second one in this way.
     There are 19 such pairs.
     The compatibility properties, in both variants,
     have each inclusion:
     see @(see compatibility-property-relations)."))
  (b* ((pairs '((:upper . :alpha) (:lower . :alpha)
                (:alpha . :alnum) (:digit . :alnum)
                (:blank . :space)
                (:upper . :graph) (:lower . :graph) (:alpha . :graph)
                (:digit . :graph) (:xdigit . :graph) (:punct . :graph)
                (:upper . :print) (:lower . :print) (:alpha . :print)
                (:digit . :print) (:xdigit . :print) (:punct . :print)
                (:graph . :print)
                (:digit . :xdigit)))
       (kind1 (compatibility-property-kind property1))
       (kind2 (compatibility-property-kind property2)))
    (and (member-equal (cons kind1 kind2) pairs)
         t))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define compatibility-property-ascii-ranges
  ((property compatibility-property-p)
   (variant compatibility-variant-p))
  :returns (ranges range-listp)
  :short "The ASCII characters of a compatibility property."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points from U+0000 to U+007F
     that have the property, in every supported version of Unicode:
     see the theorems @('compatibility-property-ranges-of-ascii')
     and @('has-compatibility-property-p-when-ascii').
     They do not depend on the version,
     and they depend on the variant for @('punct') only.")
   (xdoc::p
    "In the variant for POSIX, they are the classes
     that [POSIX, Section 7.3.1] gives for the POSIX locale,
     when the characters that it names are taken
     at their code points in ASCII:
     the 26 capital letters, the 26 small letters,
     the ten digits, the 22 hexadecimal digits,
     six white space characters, of which the space and the tab
     are @('blank'), the 33 control characters,
     and the 32 other characters, which are @('punct').
     The table of [UTS #18, Annex C] marks @('word')
     as not applicable to POSIX."))
  (b* ((digits (range #x0030 #x0039))
       (capital-letters (range #x0041 #x005A))
       (small-letters (range #x0061 #x007A)))
    (compatibility-property-case
     property
     :alpha (list capital-letters small-letters)
     :lower (list small-letters)
     :upper (list capital-letters)
     :punct (compatibility-variant-case
             variant
             :standard (list (range #x0021 #x0023)   ; ! " #
                             (range #x0025 #x002A)   ; % & ' ( ) *
                             (range #x002C #x002F)   ; , - . /
                             (range #x003A #x003B)   ; : ;
                             (range #x003F #x0040)   ; ? @
                             (range #x005B #x005D)   ; [ \ ]
                             (range #x005F #x005F)   ; _
                             (range #x007B #x007B)   ; {
                             (range #x007D #x007D))  ; }
             :posix (list (range #x0021 #x002F)
                          (range #x003A #x0040)
                          (range #x005B #x0060)
                          (range #x007B #x007E)))
     :digit (list digits)
     :xdigit (list digits
                   (range #x0041 #x0046)
                   (range #x0061 #x0066))
     :alnum (list digits capital-letters small-letters)
     :space (list (range #x0009 #x000D)
                  (range #x0020 #x0020))
     :blank (list (range #x0009 #x0009)
                  (range #x0020 #x0020))
     :cntrl (list (range #x0000 #x001F)
                  (range #x007F #x007F))
     :graph (list (range #x0021 #x007E))
     :print (list (range #x0020 #x007E))
     :word (list digits
                 capital-letters
                 (range #x005F #x005F)
                 small-letters)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection compatibility-property-relations
  :short "Relations among the compatibility properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, Annex C] says that its second column
     meets the formal requirements of POSIX.
     [POSIX, Section 7.3.1] keeps some classes apart
     and includes some classes in others
     (see @(tsee compatibility-properties-exclusive-p)
     and @(tsee compatibility-property-included-p)).
     The compatibility properties do the same, in both variants
     and in every supported version of Unicode:
     see the theorems
     @('not-has-compatibility-property-p-when-exclusive')
     and @('has-compatibility-property-p-when-included').
     The two theorems are disabled by default:
     they have a property in their hypotheses
     that is not in their conclusions.")
   (xdoc::p
    "POSIX also asks that @('digit') have only the digits 0 to 9,
     and @('xdigit') only those and letters for the values ten to fifteen.
     The variant for POSIX has that by definition,
     and the standard one does not.")
   (xdoc::p
    "Where the two variants differ, one has more than the other:
     @('digit'), @('xdigit') and @('alnum') have fewer code points
     in the variant for POSIX, and @('punct') has more.
     See the theorem @('compatibility-variants-compared').
     The other nine properties are the same in both,
     by their definitions:
     see the theorem
     @('has-compatibility-property-p-same-in-both-variants').")
   (xdoc::p
    "For @('blank'), [UTS #18, Annex C] gives a second, longer formulation
     for older versions of Unicode:
     the code points of @('White_Space') other than
     U+000A to U+000D, U+0085 and those whose @('General_Category')
     is @('Line_Separator') or @('Paragraph_Separator').
     It gives the same code points in the supported versions:
     see the theorem @('compatibility-blank-longer-formulation').
     And @('print') is @('graph') with the space separators:
     see the theorem @('compatibility-print-alt-def').")
   (xdoc::p
    "No code point has both @('punct') and @('space'), in either variant.
     POSIX asks that of the space character only.")
   (xdoc::p
    "Among the ASCII characters, the properties are those
     of @(tsee compatibility-property-ascii-ranges),
     which in the variant for POSIX are the classes of the POSIX locale:
     see the theorem @('compatibility-property-ranges-of-ascii').
     There @('punct') of the variant for POSIX
     has the 32 that are visible and are not letters or digits.
     The standard @('punct') has 23 of them:
     the nine others are symbols and not punctuation,
     which are @('$'), @('+'), @('<'), @('='), @('>'),
     @('^'), the grave accent, @('|') and @('~').")
   (xdoc::p
    "@('space'), @('blank') and @('cntrl') have the same code points
     in all the supported versions:
     see the theorem
     @('compatibility-property-ranges-same-in-all-versions').
     The Unicode Standard does not promise that of the first two.")
   (xdoc::p
    "These are proved by evaluation on the ranges, for each version."))

  ;; The two tables, checked on every pair of properties.

  (local
   (defund all-properties ()
     (list (compatibility-property-alpha)
           (compatibility-property-lower)
           (compatibility-property-upper)
           (compatibility-property-punct)
           (compatibility-property-digit)
           (compatibility-property-xdigit)
           (compatibility-property-alnum)
           (compatibility-property-space)
           (compatibility-property-blank)
           (compatibility-property-cntrl)
           (compatibility-property-graph)
           (compatibility-property-print)
           (compatibility-property-word))))

  (defrulel member-equal-of-compatibility-property-fix-and-all-properties
    (member-equal (compatibility-property-fix property)
                  (all-properties))
    :enable compatibility-property-fix-in-terms-of-case)

  (local
   (defund pair-ok (property1 property2 variant ver)
     (and (or (not (compatibility-properties-exclusive-p property1
                                                         property2))
              (ranges-disjoint-from-ranges-p
               (compatibility-property-ranges property1 variant ver)
               (compatibility-property-ranges property2 variant ver)))
          (or (not (compatibility-property-included-p property1
                                                      property2))
              (ranges-within-ranges-p
               (compatibility-property-ranges property1 variant ver)
               (compatibility-property-ranges property2 variant ver))))))

  (local
   (defund row-ok (property1 properties2 variant ver)
     (or (atom properties2)
         (and (pair-ok property1 (car properties2) variant ver)
              (row-ok property1 (cdr properties2) variant ver)))))

  (local
   (defund rows-ok (properties1 properties2 variant ver)
     (or (atom properties1)
         (and (row-ok (car properties1) properties2 variant ver)
              (rows-ok (cdr properties1) properties2 variant ver)))))

  (defrulel pair-ok-when-row-ok
    (implies (and (row-ok property1 properties2 variant ver)
                  (member-equal property2 properties2))
             (pair-ok property1 property2 variant ver))
    :induct (row-ok property1 properties2 variant ver)
    :enable (row-ok member-equal))

  (defrulel pair-ok-when-rows-ok
    (implies (and (rows-ok properties1 properties2 variant ver)
                  (member-equal property1 properties1)
                  (member-equal property2 properties2))
             (pair-ok property1 property2 variant ver))
    :induct (rows-ok properties1 properties2 variant ver)
    :enable (rows-ok member-equal))

  (defrulel rows-ok-of-all-properties
    (rows-ok (all-properties)
             (all-properties)
             (compatibility-variant-fix variant)
             (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             compatibility-variant-fix-in-terms-of-case))

  (defrulel pair-ok-holds
    (pair-ok (compatibility-property-fix property1)
             (compatibility-property-fix property2)
             (compatibility-variant-fix variant)
             (version-fix ver))
    :rule-classes nil
    :disable ((:e all-properties))
    :use (:instance pair-ok-when-rows-ok
                    (property1 (compatibility-property-fix property1))
                    (property2 (compatibility-property-fix property2))
                    (properties1 (all-properties))
                    (properties2 (all-properties))
                    (variant (compatibility-variant-fix variant))
                    (ver (version-fix ver))))

  (defruled not-has-compatibility-property-p-when-exclusive
    (implies (and (compatibility-properties-exclusive-p property1 property2)
                  (has-compatibility-property-p cp property1 variant ver))
             (not (has-compatibility-property-p cp property2 variant ver)))
    :enable pair-ok
    :use (pair-ok-holds
          (:instance
           not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p
           (ranges1 (compatibility-property-ranges property1 variant ver))
           (ranges2 (compatibility-property-ranges property2 variant ver)))))

  (defruled has-compatibility-property-p-when-included
    (implies (and (compatibility-property-included-p property1 property2)
                  (has-compatibility-property-p cp property1 variant ver))
             (has-compatibility-property-p cp property2 variant ver))
    :enable pair-ok
    :use (pair-ok-holds
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (compatibility-property-ranges property1 variant ver))
           (sups (compatibility-property-ranges property2 variant ver)))))

  ;; The two variants.

  (defrule has-compatibility-property-p-same-in-both-variants
    (implies (not (member-equal (compatibility-property-kind property)
                                '(:punct :digit :xdigit :alnum)))
             (equal (has-compatibility-property-p cp property variant1 ver)
                    (has-compatibility-property-p cp property variant2 ver)))
    :rule-classes nil
    :enable has-compatibility-property-p)

  (defrulel variants-compared-on-ranges
    (b* ((ver (version-fix ver))
         (standard (compatibility-variant-standard))
         (posix (compatibility-variant-posix))
         (digit (compatibility-property-digit))
         (xdigit (compatibility-property-xdigit))
         (alnum (compatibility-property-alnum))
         (punct (compatibility-property-punct)))
      (and (ranges-within-ranges-p
            (compatibility-property-ranges digit posix ver)
            (compatibility-property-ranges digit standard ver))
           (ranges-within-ranges-p
            (compatibility-property-ranges xdigit posix ver)
            (compatibility-property-ranges xdigit standard ver))
           (ranges-within-ranges-p
            (compatibility-property-ranges alnum posix ver)
            (compatibility-property-ranges alnum standard ver))
           (ranges-within-ranges-p
            (compatibility-property-ranges punct standard ver)
            (compatibility-property-ranges punct posix ver))
           (ranges-disjoint-from-ranges-p
            (compatibility-property-ranges punct posix ver)
            (compatibility-property-ranges (compatibility-property-space)
                                           posix ver))
           (ranges-disjoint-from-ranges-p
            (compatibility-property-ranges punct standard ver)
            (compatibility-property-ranges (compatibility-property-space)
                                           standard ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule compatibility-variants-compared
    (b* ((standard (compatibility-variant-standard))
         (posix (compatibility-variant-posix))
         (digit (compatibility-property-digit))
         (xdigit (compatibility-property-xdigit))
         (alnum (compatibility-property-alnum))
         (punct (compatibility-property-punct)))
      (and (implies (has-compatibility-property-p cp digit posix ver)
                    (has-compatibility-property-p cp digit standard ver))
           (implies (has-compatibility-property-p cp xdigit posix ver)
                    (has-compatibility-property-p cp xdigit standard ver))
           (implies (has-compatibility-property-p cp alnum posix ver)
                    (has-compatibility-property-p cp alnum standard ver))
           (implies (has-compatibility-property-p cp punct standard ver)
                    (has-compatibility-property-p cp punct posix ver))))
    :rule-classes nil
    :use (variants-compared-on-ranges
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (compatibility-property-ranges
                  (compatibility-property-digit)
                  (compatibility-variant-posix)
                  ver))
           (sups (compatibility-property-ranges
                  (compatibility-property-digit)
                  (compatibility-variant-standard)
                  ver)))
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (compatibility-property-ranges
                  (compatibility-property-xdigit)
                  (compatibility-variant-posix)
                  ver))
           (sups (compatibility-property-ranges
                  (compatibility-property-xdigit)
                  (compatibility-variant-standard)
                  ver)))
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (compatibility-property-ranges
                  (compatibility-property-alnum)
                  (compatibility-variant-posix)
                  ver))
           (sups (compatibility-property-ranges
                  (compatibility-property-alnum)
                  (compatibility-variant-standard)
                  ver)))
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (compatibility-property-ranges
                  (compatibility-property-punct)
                  (compatibility-variant-standard)
                  ver))
           (sups (compatibility-property-ranges
                  (compatibility-property-punct)
                  (compatibility-variant-posix)
                  ver)))))

  (defrulel not-compatibility-punct-and-space-at-fix
    (b* ((variant (compatibility-variant-fix variant)))
      (implies (has-compatibility-property-p
                cp (compatibility-property-punct) variant ver)
               (not (has-compatibility-property-p
                     cp (compatibility-property-space) variant ver))))
    :rule-classes nil
    :enable compatibility-variant-fix-in-terms-of-case
    :use (variants-compared-on-ranges
          (:instance
           not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p
           (ranges1 (compatibility-property-ranges
                     (compatibility-property-punct)
                     (compatibility-variant-posix)
                     ver))
           (ranges2 (compatibility-property-ranges
                     (compatibility-property-space)
                     (compatibility-variant-posix)
                     ver)))
          (:instance
           not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p
           (ranges1 (compatibility-property-ranges
                     (compatibility-property-punct)
                     (compatibility-variant-standard)
                     ver))
           (ranges2 (compatibility-property-ranges
                     (compatibility-property-space)
                     (compatibility-variant-standard)
                     ver)))))

  (defrule not-compatibility-punct-and-space
    (implies (has-compatibility-property-p
              cp (compatibility-property-punct) variant ver)
             (not (has-compatibility-property-p
                   cp (compatibility-property-space) variant ver)))
    :use not-compatibility-punct-and-space-at-fix)

  ;; blank and print.

  (defrulel blank-longer-formulation-on-ranges
    (b* ((ver (version-fix ver))
         (blank (compatibility-property-ranges
                 (compatibility-property-blank)
                 (compatibility-variant-standard)
                 ver))
         (longer (ranges-difference
                  (white-space-ranges ver)
                  (ranges-union
                   (list (range #x000A #x000D)
                         (range #x0085 #x0085))
                   (ranges-union
                    (general-category-ranges
                     (general-category-line-separator) ver)
                    (general-category-ranges
                     (general-category-paragraph-separator) ver))))))
      (and (ranges-within-ranges-p blank longer)
           (ranges-within-ranges-p longer blank)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel compatibility-blank-longer-formulation-when-code-point-p
    (implies (code-point-p cp)
             (equal (has-compatibility-property-p
                     cp (compatibility-property-blank) variant ver)
                    (b* ((gc (code-point-general-category cp ver)))
                      (and (white-space-p cp ver)
                           (not (and (<= #x000A cp)
                                     (<= cp #x000D)))
                           (not (equal cp #x0085))
                           (not (general-category-case gc :line-separator))
                           (not (general-category-case
                                 gc :paragraph-separator))))))
    :rule-classes nil
    :enable (has-compatibility-property-p
             white-space-p
             code-point-in-range-p
             code-point-in-general-category-ranges
             equal-of-general-category-line-separator
             equal-of-general-category-paragraph-separator
             equal-of-general-category-space-separator)
    :disable ((:e general-category-line-separator)
              (:e general-category-paragraph-separator)
              (:e general-category-space-separator))
    :use (blank-longer-formulation-on-ranges
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (compatibility-property-ranges
                  (compatibility-property-blank)
                  (compatibility-variant-standard)
                  ver))
           (sups (ranges-difference
                  (white-space-ranges ver)
                  (ranges-union
                   (list (range #x000A #x000D)
                         (range #x0085 #x0085))
                   (ranges-union
                    (general-category-ranges
                     (general-category-line-separator) ver)
                    (general-category-ranges
                     (general-category-paragraph-separator) ver))))))
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (ranges-difference
                  (white-space-ranges ver)
                  (ranges-union
                   (list (range #x000A #x000D)
                         (range #x0085 #x0085))
                   (ranges-union
                    (general-category-ranges
                     (general-category-line-separator) ver)
                    (general-category-ranges
                     (general-category-paragraph-separator) ver)))))
           (sups (compatibility-property-ranges
                  (compatibility-property-blank)
                  (compatibility-variant-standard)
                  ver)))))

  (defruled compatibility-blank-longer-formulation
    (equal (has-compatibility-property-p
            cp (compatibility-property-blank) variant ver)
           (b* ((cp (code-point-fix cp))
                (gc (code-point-general-category cp ver)))
             (and (white-space-p cp ver)
                  (not (and (<= #x000A cp)
                            (<= cp #x000D)))
                  (not (equal cp #x0085))
                  (not (general-category-case gc :line-separator))
                  (not (general-category-case gc :paragraph-separator)))))
    :use (:instance compatibility-blank-longer-formulation-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrulel code-point-general-category-of-character-tabulation-at-version-fix
    (b* ((ver (version-fix ver)))
      (equal (code-point-general-category #x0009 ver)
             (general-category-control)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel code-point-general-category-of-character-tabulation
    (equal (code-point-general-category #x0009 ver)
           (general-category-control))
    :use code-point-general-category-of-character-tabulation-at-version-fix)

  (defrulel compatibility-print-alt-def-when-code-point-p
    (implies (code-point-p cp)
             (equal (has-compatibility-property-p
                     cp (compatibility-property-print) variant ver)
                    (or (has-compatibility-property-p
                         cp (compatibility-property-graph) variant ver)
                        (general-category-case
                         (code-point-general-category cp ver)
                         :space-separator))))
    :rule-classes nil
    :enable has-compatibility-property-p
    :cases ((equal cp #x0009)))

  (defruled compatibility-print-alt-def
    (equal (has-compatibility-property-p
            cp (compatibility-property-print) variant ver)
           (or (has-compatibility-property-p
                cp (compatibility-property-graph) variant ver)
               (general-category-case (code-point-general-category cp ver)
                                      :space-separator)))
    :use (:instance compatibility-print-alt-def-when-code-point-p
                    (cp (code-point-fix cp))))

  ;; ASCII.

  (defrulel compatibility-property-ranges-of-ascii-at-fixes
    (b* ((property (compatibility-property-fix property))
         (variant (compatibility-variant-fix variant))
         (ver (version-fix ver)))
      (equal (ranges-intersection
              (compatibility-property-ranges property variant ver)
              (list (range #x0000 #x007F)))
             (compatibility-property-ascii-ranges property variant)))
    :rule-classes nil
    :enable (compatibility-property-fix-in-terms-of-case
             compatibility-variant-fix-in-terms-of-case
             version-fix-in-terms-of-version-case))

  (defrule compatibility-property-ranges-of-ascii
    (equal (ranges-intersection
            (compatibility-property-ranges property variant ver)
            (list (range #x0000 #x007F)))
           (compatibility-property-ascii-ranges property variant))
    :use compatibility-property-ranges-of-ascii-at-fixes)

  (defrulel code-point-in-ranges-p-when-equal-ranges
    (implies (equal ranges1 ranges2)
             (equal (code-point-in-ranges-p cp ranges1)
                    (code-point-in-ranges-p cp ranges2)))
    :rule-classes nil)

  (defruled has-compatibility-property-p-when-ascii
    (implies (<= (code-point-fix cp) #x007F)
             (equal (has-compatibility-property-p cp property variant ver)
                    (code-point-in-ranges-p
                     cp
                     (compatibility-property-ascii-ranges property
                                                          variant))))
    :enable (code-point-in-ranges-p
             code-point-in-range-p)
    :disable compatibility-property-ranges-of-ascii
    :use (compatibility-property-ranges-of-ascii
          (:instance
           code-point-in-ranges-p-when-equal-ranges
           (ranges1 (ranges-intersection
                     (compatibility-property-ranges property variant ver)
                     (list (range #x0000 #x007F))))
           (ranges2 (compatibility-property-ascii-ranges property
                                                         variant)))))

  (defrule compatibility-property-ascii-ranges-sizes
    (and (equal (range-list-size
                 (compatibility-property-ascii-ranges
                  (compatibility-property-punct)
                  (compatibility-variant-posix)))
                32)
         (equal (range-list-size
                 (compatibility-property-ascii-ranges
                  (compatibility-property-punct)
                  (compatibility-variant-standard)))
                23)
         (equal (range-list-size
                 (compatibility-property-ascii-ranges
                  (compatibility-property-cntrl)
                  (compatibility-variant-posix)))
                33))
    :rule-classes nil)

  ;; The versions.

  (defrulel ranges-same-in-all-versions-at-fixes
    (b* ((ver1 (version-fix ver1))
         (ver2 (version-fix ver2))
         (variant (compatibility-variant-standard)))
      (and (equal (compatibility-property-ranges
                   (compatibility-property-space) variant ver1)
                  (compatibility-property-ranges
                   (compatibility-property-space) variant ver2))
           (equal (compatibility-property-ranges
                   (compatibility-property-blank) variant ver1)
                  (compatibility-property-ranges
                   (compatibility-property-blank) variant ver2))
           (equal (compatibility-property-ranges
                   (compatibility-property-cntrl) variant ver1)
                  (compatibility-property-ranges
                   (compatibility-property-cntrl) variant ver2))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule compatibility-property-ranges-same-in-all-versions
    (implies (member-equal (compatibility-property-kind property)
                           '(:space :blank :cntrl))
             (equal (compatibility-property-ranges property variant ver1)
                    (compatibility-property-ranges property variant ver2)))
    :rule-classes nil
    :enable (compatibility-property-ranges
             member-equal)
    :use ranges-same-in-all-versions-at-fixes)

  (defrule has-compatibility-property-p-same-in-all-versions
    (implies (member-equal (compatibility-property-kind property)
                           '(:space :blank :cntrl))
             (equal (has-compatibility-property-p cp property variant ver1)
                    (has-compatibility-property-p cp property variant ver2)))
    :rule-classes nil
    :disable code-point-in-ranges-p-of-compatibility-property-ranges
    :use (compatibility-property-ranges-same-in-all-versions
          (:instance code-point-in-ranges-p-of-compatibility-property-ranges
                     (ver ver1))
          (:instance code-point-in-ranges-p-of-compatibility-property-ranges
                     (ver ver2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-word-character-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is a word character
          of the simple word boundaries [UTS #18, RL1.4],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, RL1.4] is about the word boundaries
     of the regular expression engines that put a boundary
     between a word character and another character.
     It asks that the class of word characters have
     the code points of @('Alphabetic'),
     those whose @('General_Category') is @('Decimal_Number'),
     and U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER,
     which are the code points of @('Join_Control').
     This function is that class.
     Each of its code points has the compatibility property @('word'),
     which has more:
     the combining marks that are not alphabetic,
     and the connector punctuation.")
   (xdoc::p
    "[UTS #18, RL1.4] also asks that a nonspacing mark
     not be divided from its base character.
     It gives no algorithm for the boundaries.
     @(tsee regular-expression-class-boundary) is the boundary
     between a code point of a class and one that is not in it,
     without that requirement.
     The default word boundaries of [UAX #29],
     which [UTS #18, RL2.3] asks for,
     are in @(see word-boundaries)."))
  (or (alphabetic-p cp ver)
      (general-category-case (code-point-general-category cp ver)
                             :decimal-number)
      (join-control-p cp ver))
  :hooks (:fix)

  ///

  (defrule has-compatibility-property-p-of-word-when-simple-word-character-p
    (implies (simple-word-character-p cp ver)
             (has-compatibility-property-p
              cp (compatibility-property-word) variant ver))
    :enable has-compatibility-property-p)

  (defruled simple-word-character-p-in-terms-of-compatibility-properties
    (equal (simple-word-character-p cp ver)
           (or (has-compatibility-property-p
                cp
                (compatibility-property-alnum)
                (compatibility-variant-standard)
                ver)
               (join-control-p cp ver)))
    :enable has-compatibility-property-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection compatibility-property-examples
  :short "Examples of the compatibility properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "U+0660 ARABIC-INDIC DIGIT ZERO has the standard
      @('digit'), @('xdigit') and @('alnum'),
      and none of them in the variant for POSIX.
      It does not have @('Hex_Digit'):
      the standard @('xdigit') has every decimal digit.")
    (xdoc::li
     "U+FF21 FULLWIDTH LATIN CAPITAL LETTER A, which has @('Hex_Digit'),
      has the standard @('xdigit') and not the one of the variant for POSIX.")
    (xdoc::li
     "U+002B PLUS SIGN has @('punct') in the variant for POSIX only.
      U+24B6 CIRCLED LATIN CAPITAL LETTER A, a symbol that is alphabetic,
      has @('punct') in neither variant.")
    (xdoc::li
     "U+0009 CHARACTER TABULATION has
      @('space'), @('blank') and @('cntrl'), and not @('print').
      U+0020 SPACE has @('space'), @('blank') and @('print'),
      and not @('graph').
      U+2028 LINE SEPARATOR has @('space') and not @('blank').")
    (xdoc::li
     "U+0301 COMBINING ACUTE ACCENT has @('word'), @('graph') and @('print'),
      and not @('alpha').
      U+005F LOW LINE and U+200D ZERO WIDTH JOINER have @('word').")
    (xdoc::li
     "U+0378, which is not assigned in these versions,
      has none of the thirteen properties, in either variant.")))

  (defrulel compatibility-property-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (standard (compatibility-variant-standard))
         (posix (compatibility-variant-posix))
         (alpha (compatibility-property-alpha))
         (punct (compatibility-property-punct))
         (digit (compatibility-property-digit))
         (xdigit (compatibility-property-xdigit))
         (alnum (compatibility-property-alnum))
         (space (compatibility-property-space))
         (blank (compatibility-property-blank))
         (cntrl (compatibility-property-cntrl))
         (graph (compatibility-property-graph))
         (print (compatibility-property-print))
         (word (compatibility-property-word)))
      (and (has-compatibility-property-p #x0660 digit standard ver)
           (has-compatibility-property-p #x0660 xdigit standard ver)
           (has-compatibility-property-p #x0660 alnum standard ver)
           (not (has-compatibility-property-p #x0660 digit posix ver))
           (not (has-compatibility-property-p #x0660 xdigit posix ver))
           (not (has-compatibility-property-p #x0660 alnum posix ver))
           (not (hex-digit-p #x0660 ver))
           (hex-digit-p #xFF21 ver)
           (has-compatibility-property-p #xFF21 xdigit standard ver)
           (not (has-compatibility-property-p #xFF21 xdigit posix ver))
           (has-compatibility-property-p #x002B punct posix ver)
           (not (has-compatibility-property-p #x002B punct standard ver))
           (has-compatibility-property-p #x24B6 alpha standard ver)
           (not (has-compatibility-property-p #x24B6 punct posix ver))
           (not (has-compatibility-property-p #x24B6 punct standard ver))
           (has-compatibility-property-p #x0009 space standard ver)
           (has-compatibility-property-p #x0009 blank standard ver)
           (has-compatibility-property-p #x0009 cntrl standard ver)
           (not (has-compatibility-property-p #x0009 print standard ver))
           (has-compatibility-property-p #x0020 space standard ver)
           (has-compatibility-property-p #x0020 blank standard ver)
           (has-compatibility-property-p #x0020 print standard ver)
           (not (has-compatibility-property-p #x0020 graph standard ver))
           (has-compatibility-property-p #x2028 space standard ver)
           (not (has-compatibility-property-p #x2028 blank standard ver))
           (has-compatibility-property-p #x0301 word standard ver)
           (has-compatibility-property-p #x0301 graph standard ver)
           (has-compatibility-property-p #x0301 print standard ver)
           (not (has-compatibility-property-p #x0301 alpha standard ver))
           (has-compatibility-property-p #x005F word standard ver)
           (has-compatibility-property-p #x200D word standard ver)
           (not (has-compatibility-property-p #x0378 graph standard ver))
           (not (has-compatibility-property-p #x0378 print standard ver))
           (not (has-compatibility-property-p #x0378 word standard ver))
           (not (has-compatibility-property-p #x0378 alnum standard ver))
           (not (has-compatibility-property-p #x0378 punct posix ver))
           (not (has-compatibility-property-p #x0378 space standard ver))
           (not (has-compatibility-property-p #x0378 cntrl standard ver))
           (not (has-compatibility-property-p #x0378 xdigit standard ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule compatibility-property-examples
    (b* ((standard (compatibility-variant-standard))
         (posix (compatibility-variant-posix))
         (alpha (compatibility-property-alpha))
         (punct (compatibility-property-punct))
         (digit (compatibility-property-digit))
         (xdigit (compatibility-property-xdigit))
         (alnum (compatibility-property-alnum))
         (space (compatibility-property-space))
         (blank (compatibility-property-blank))
         (cntrl (compatibility-property-cntrl))
         (graph (compatibility-property-graph))
         (print (compatibility-property-print))
         (word (compatibility-property-word)))
      (and (has-compatibility-property-p #x0660 digit standard ver)
           (has-compatibility-property-p #x0660 xdigit standard ver)
           (has-compatibility-property-p #x0660 alnum standard ver)
           (not (has-compatibility-property-p #x0660 digit posix ver))
           (not (has-compatibility-property-p #x0660 xdigit posix ver))
           (not (has-compatibility-property-p #x0660 alnum posix ver))
           (not (hex-digit-p #x0660 ver))
           (hex-digit-p #xFF21 ver)
           (has-compatibility-property-p #xFF21 xdigit standard ver)
           (not (has-compatibility-property-p #xFF21 xdigit posix ver))
           (has-compatibility-property-p #x002B punct posix ver)
           (not (has-compatibility-property-p #x002B punct standard ver))
           (has-compatibility-property-p #x24B6 alpha standard ver)
           (not (has-compatibility-property-p #x24B6 punct posix ver))
           (not (has-compatibility-property-p #x24B6 punct standard ver))
           (has-compatibility-property-p #x0009 space standard ver)
           (has-compatibility-property-p #x0009 blank standard ver)
           (has-compatibility-property-p #x0009 cntrl standard ver)
           (not (has-compatibility-property-p #x0009 print standard ver))
           (has-compatibility-property-p #x0020 space standard ver)
           (has-compatibility-property-p #x0020 blank standard ver)
           (has-compatibility-property-p #x0020 print standard ver)
           (not (has-compatibility-property-p #x0020 graph standard ver))
           (has-compatibility-property-p #x2028 space standard ver)
           (not (has-compatibility-property-p #x2028 blank standard ver))
           (has-compatibility-property-p #x0301 word standard ver)
           (has-compatibility-property-p #x0301 graph standard ver)
           (has-compatibility-property-p #x0301 print standard ver)
           (not (has-compatibility-property-p #x0301 alpha standard ver))
           (has-compatibility-property-p #x005F word standard ver)
           (has-compatibility-property-p #x200D word standard ver)
           (not (has-compatibility-property-p #x0378 graph standard ver))
           (not (has-compatibility-property-p #x0378 print standard ver))
           (not (has-compatibility-property-p #x0378 word standard ver))
           (not (has-compatibility-property-p #x0378 alnum standard ver))
           (not (has-compatibility-property-p #x0378 punct posix ver))
           (not (has-compatibility-property-p #x0378 space standard ver))
           (not (has-compatibility-property-p #x0378 cntrl standard ver))
           (not (has-compatibility-property-p #x0378 xdigit standard ver))))
    :rule-classes nil
    :use compatibility-property-examples-at-version-fix))
