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
(include-book "combining-classes")
(include-book "lowercase")

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ soft-dotted
  :parents (unicode)
  :short "The @('Soft_Dotted') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character has this property when it has a soft dot,
     like the letters i and j:
     an accent placed on it makes the dot disappear
     [UAX #44, Section 5.1, Table 9].
     U+0131 LATIN SMALL LETTER DOTLESS I does not have it.
     We take the property from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.")
   (xdoc::p
    "The property is used by the casing context @('After_Soft_Dotted')
     [Unicode, Section 3.13.1, Table 3-17]
     (see @(tsee after-soft-dotted-p)),
     with which Lithuanian removes a dot above
     when it converts a letter to upper case
     (see @(see tailored-case-conversions)).")
   (xdoc::p
    "In the supported versions,
     a character that has the property
     has the @('Canonical_Combining_Class') 0
     and has the @('Lowercase') property:
     see @(see soft-dotted-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define soft-dotted-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Soft_Dotted') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *soft-dotted-v16.0.0*
                :v17.0.0 *soft-dotted-v17.0.0*
                :v18.0.0 *soft-dotted-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define soft-dotted-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Soft_Dotted') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (soft-dotted-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection soft-dotted-theorems
  :short "A character that has the @('Soft_Dotted') property
          has the @('Canonical_Combining_Class') 0
          and the @('Lowercase') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first fact matters for the casing context @('After_Soft_Dotted'),
     which looks back past the characters
     whose class is neither 0 nor 230:
     a character with the property is not one of those
     (see @(tsee after-soft-dotted-p)).
     We prove both by checking them on every code point, for each version;
     so adding a version checks them for that version."))

  (local
   (define soft-dotted-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (not (soft-dotted-p cp ver))
         (and (equal (canonical-combining-class cp ver) 0)
              (lowercase-p cp ver)))
     :hooks nil))

  (local
   (std::deflist soft-dotted-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (soft-dotted-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel soft-dotted-ok-listp-of-all-code-points
    (soft-dotted-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable soft-dotted-ok-listp-of-cons)

  (defrulel soft-dotted-ok-holds
    (soft-dotted-ok cp ver)
    :rule-classes nil
    :use (:instance
          soft-dotted-ok-when-member-equal-of-soft-dotted-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable soft-dotted-ok)

  (defrule canonical-combining-class-when-soft-dotted-p
    (implies (soft-dotted-p cp ver)
             (equal (canonical-combining-class cp ver)
                    0))
    :enable soft-dotted-ok
    :use soft-dotted-ok-holds)

  (defrule lowercase-p-when-soft-dotted-p
    (implies (soft-dotted-p cp ver)
             (lowercase-p cp ver))
    :enable soft-dotted-ok
    :use soft-dotted-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection soft-dotted-examples
  :short "Examples of the @('Soft_Dotted') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     U+0069 LATIN SMALL LETTER I,
     U+006A LATIN SMALL LETTER J,
     U+012F LATIN SMALL LETTER I WITH OGONEK
     and U+0456 CYRILLIC SMALL LETTER BYELORUSSIAN-UKRAINIAN I
     have the property.
     U+0131 LATIN SMALL LETTER DOTLESS I,
     U+0049 LATIN CAPITAL LETTER I
     and U+0307 COMBINING DOT ABOVE do not."))

  (defrule soft-dotted-p-examples
    (and (soft-dotted-p #x0069 ver)
         (soft-dotted-p #x006A ver)
         (soft-dotted-p #x012F ver)
         (soft-dotted-p #x0456 ver)
         (not (soft-dotted-p #x0131 ver))
         (not (soft-dotted-p #x0049 ver))
         (not (soft-dotted-p #x0307 ver)))
    :rule-classes nil
    :enable (soft-dotted-p
             soft-dotted-ranges)))
