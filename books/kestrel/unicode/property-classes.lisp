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
(include-book "alphabetic")
(include-book "white-space")
(include-book "noncharacters")
(include-book "default-ignorable")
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
    "The properties here are the ones that [UTS #18, RL1.2]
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
     which [UTS #18, Section 1.2.5] defines.
     The other properties of the library do not have names here yet.")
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

(define binary-property-ranges ((name stringp) (ver versionp))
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
     The first result is @('nil')
     if the name is not one of the nine of this function."))
  (b* ((name (acl2::str-fix name)))
    (cond ((equal name "Alpha")
           (mv t (ranges-normalize (alphabetic-ranges ver))))
          ((equal name "Upper")
           (mv t (ranges-normalize (uppercase-ranges ver))))
          ((equal name "Lower")
           (mv t (ranges-normalize (lowercase-ranges ver))))
          ((equal name "WSpace")
           (mv t (ranges-normalize (white-space-ranges ver))))
          ((equal name "NChar")
           (mv t (ranges-normalize (noncharacter-ranges ver))))
          ((equal name "DI")
           (mv t (ranges-normalize (default-ignorable-ranges ver))))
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
    :hints (("Goal" :in-theory (enable (:e ranges-normalized-p))))))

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
     see @(see property-classes) for the properties."))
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
