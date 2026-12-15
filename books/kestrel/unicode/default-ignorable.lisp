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
(include-book "ranges")

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")
(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(local (include-book "std/lists/append" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ default-ignorable
  :parents (unicode)
  :short "The @('Default_Ignorable_Code_Point') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point with this property is one that
     should not be displayed at all,
     by a renderer that does not support it,
     unless the renderer is asked to show hidden characters
     [Unicode, Section 5.21].
     The format controls are here, such as the joiners
     and the bidirectional controls,
     and so are the variation selectors:
     see @(see property-relations).
     Such characters are normally invisible,
     so a lexer may have to reject or report them.")
   (xdoc::p
    "The property is derived from other properties.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version.
     That file says what the property is generated from:
     the format characters, the variation selectors
     and the code points of @('Other_Default_Ignorable_Code_Point'),
     which we take from the file @('PropList.txt'),
     without the white space and without some format characters.
     A theorem checks it: see @(see default-ignorable-derivation).")
   (xdoc::p
    "Most of the code points that have the property are unassigned:
     they are set aside for characters of this kind
     that may be added in the future.
     The stability policies do not say that the property never changes.")
   (xdoc::p
    "The property is the same in all the supported versions:
     see the theorem @('default-ignorable-p-same-in-all-versions').
     So is @('Other_Default_Ignorable_Code_Point'):
     see the theorem @('other-default-ignorable-p-same-in-all-versions').
     The standard does not promise that;
     the theorems are checked again when a version is added,
     and if one fails then, the property has changed."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define default-ignorable-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Default_Ignorable_Code_Point') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *default-ignorable-code-point-v16.0.0*
                :v17.0.0 *default-ignorable-code-point-v17.0.0*
                :v18.0.0 *default-ignorable-code-point-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define default-ignorable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the
          @('Default_Ignorable_Code_Point') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (default-ignorable-ranges ver))
  :hooks (:fix)

  ///

  (defrule default-ignorable-p-same-in-all-versions
    (equal (default-ignorable-p cp ver1)
           (default-ignorable-p cp ver2))
    :rule-classes nil
    :enable default-ignorable-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define other-default-ignorable-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Other_Default_Ignorable_Code_Point') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *other-default-ignorable-code-point-v16.0.0*
                :v17.0.0 *other-default-ignorable-code-point-v17.0.0*
                :v18.0.0 *other-default-ignorable-code-point-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define other-default-ignorable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the
          @('Other_Default_Ignorable_Code_Point') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property is one of those
     from which @('Default_Ignorable_Code_Point') is derived:
     see @(see default-ignorable-derivation).
     It has 3,776 code points.
     U+034F COMBINING GRAPHEME JOINER
     and U+3164 HANGUL FILLER have it;
     U+200B ZERO WIDTH SPACE does not."))
  (code-point-in-ranges-p cp (other-default-ignorable-ranges ver))
  :hooks (:fix)

  ///

  (defrule other-default-ignorable-p-same-in-all-versions
    (equal (other-default-ignorable-p cp ver1)
           (other-default-ignorable-p cp ver2))
    :rule-classes nil
    :enable other-default-ignorable-ranges)

  (defrule other-default-ignorable-p-examples
    (and (other-default-ignorable-p #x034F ver)
         (other-default-ignorable-p #x3164 ver)
         (not (other-default-ignorable-p #x200B ver))
         (equal (range-list-size (other-default-ignorable-ranges ver))
                3776))
    :rule-classes nil
    :enable other-default-ignorable-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define remove-default-ignorable ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "Remove from a list the code points that have the
          @('Default_Ignorable_Code_Point') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a step of the internal skeleton
     (see @(tsee internal-skeleton))
     and of the derivation of the mapping @('NFKC_Casefold')
     (see @(see nfkc-case-folding))."))
  (cond ((endp cps) nil)
        ((default-ignorable-p (car cps) ver)
         (remove-default-ignorable (cdr cps) ver))
        (t (cons (code-point-fix (car cps))
                 (remove-default-ignorable (cdr cps) ver))))
  :hooks (:fix)

  ///

  (defrule scalar-value-listp-of-remove-default-ignorable
    (implies (scalar-value-listp cps)
             (scalar-value-listp (remove-default-ignorable cps ver)))
    :induct t)

  (defrule remove-default-ignorable-of-append
    (equal (remove-default-ignorable (append cps1 cps2) ver)
           (append (remove-default-ignorable cps1 ver)
                   (remove-default-ignorable cps2 ver)))
    :induct (remove-default-ignorable cps1 ver))

  (defrule remove-default-ignorable-of-remove-default-ignorable
    (equal (remove-default-ignorable (remove-default-ignorable cps ver) ver)
           (remove-default-ignorable cps ver))
    :induct t))
