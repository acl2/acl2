; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "property-string-classes")
(include-book "simple-loose-matches")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ character-classes
  :parents (regular-expressions)
  :short "The character classes of regular expressions
          [UTS #18, Sections 0.1.1, 1.2.4 and 1.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character class is a set of code points
     that a regular expression gives by listing code points
     and ranges of code points, as in @('[a-z_]');
     by a property, as in @('\\p{Script=Greek}')
     (see @(see property-classes)
     and, for the properties whose values are strings,
     @(see property-string-classes));
     or by operations on such sets.
     The operations are the complement, as in @('[^a-z]'),
     which is the complement in the set of all the code points
     [UTS #18, Section 0.1.1];
     the union; the intersection, @('[A&&B]');
     the difference, @('[A--B]');
     and the symmetric difference, @('[A~~B]')
     [UTS #18, Section 1.3].
     [UTS #18, RL1.3] asks for the union,
     the intersection and the difference.
     There is also the closure of a class under case,
     which matching without regard to case uses
     [UTS #18, Section 1.5]:
     see @(see case-insensitive-matching).
     And a class can be a compatibility property
     [UTS #18, Annex C],
     which is how the classes such as @('\\w'), @('\\d') and @('\\s')
     of the regular expression engines are defined
     when they are defined by Unicode properties.")
   (xdoc::p
    "Here @(tsee character-class) is the abstract syntax
     of the character classes:
     [UTS #18] gives a syntax for them and says that it is not normative.
     @(tsee character-class-ranges) gives the set of a class
     in a version of Unicode, as a list of ranges in normal form,
     and @(tsee character-class-contains-p) says
     whether a code point is in the set.
     The character classes with strings
     [UTS #18, Section 2.2.1] are in @(see string-classes)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the type need induction.
  (local (set-induction-depth-limit 1))

  (fty::deftypes character-class-types
    (fty::deftagsum character-class
      :short "Fixtype of the character classes of regular expressions."
      :long
      (xdoc::topstring
       (xdoc::p
        "A class is a list of ranges of code points (@(':range-list')),
         for the code points and the ranges that an expression lists;
         a property given by name (@(':property')),
         which is @('\\p{name}');
         a property and a value given by name (@(':property-value')),
         which is @('\\p{name=value}');
         a property given by name and a value that is a string,
         that is, a list of code points (@(':property-string')),
         which is also @('\\p{name=value}'),
         for a property such as @('Simple_Lowercase_Mapping');
         a compatibility property in one of its two variants
         (@(':compatibility'): see @(see compatibility-properties));
         the complement, the union, the intersection, the difference
         or the symmetric difference of classes;
         or the closure of a class under case (@(':case-closure')),
         which has the code points that match a code point of the class
         without regard to case (see @(tsee ranges-simple-case-closure)).
         See @(tsee character-class-ranges) for the set of a class."))
      (:range-list ((ranges range-list)))
      (:property ((name string)))
      (:property-value ((name string) (value string)))
      (:property-string ((name string) (value code-point-list)))
      (:compatibility ((property compatibility-property)
                       (variant compatibility-variant)))
      (:complement ((class character-class)))
      (:union ((left character-class) (right character-class)))
      (:intersection ((left character-class) (right character-class)))
      (:difference ((left character-class) (right character-class)))
      (:symmetric-difference ((left character-class)
                              (right character-class)))
      (:case-closure ((class character-class)))
      :pred character-class-p)))

;;;;;;;;;;;;;;;;;;;;

(define character-class-valid-p ((class character-class-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that the names of the properties and of the values
          of a character class are known, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee property-name-ranges), @(tsee property-value-ranges)
     and @(tsee property-string-ranges).
     A regular expression with a name that is not known is in error
     [UTS #18, Section 1.2.4]."))
  (character-class-case
   class
   :range-list t
   :property (b* (((mv ok &) (property-name-ranges class.name ver)))
               ok)
   :property-value (b* (((mv ok &)
                         (property-value-ranges class.name class.value ver)))
                     ok)
   :property-string (b* (((mv ok &) (property-string-ranges class.name
                                                            class.value
                                                            ver)))
                      ok)
   :compatibility t
   :complement (character-class-valid-p class.class ver)
   :union (and (character-class-valid-p class.left ver)
               (character-class-valid-p class.right ver))
   :intersection (and (character-class-valid-p class.left ver)
                      (character-class-valid-p class.right ver))
   :difference (and (character-class-valid-p class.left ver)
                    (character-class-valid-p class.right ver))
   :symmetric-difference (and (character-class-valid-p class.left ver)
                              (character-class-valid-p class.right ver))
   :case-closure (character-class-valid-p class.class ver))
  :measure (character-class-count class)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define character-class-ranges ((class character-class-p) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points of a character class,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is in normal form (see @(tsee ranges-normalized-p)),
     so two classes have the same code points
     exactly when they have the same result.
     A property or a value whose name is not known
     gives the empty set (see @(tsee character-class-valid-p))."))
  (character-class-case
   class
   :range-list (ranges-normalize class.ranges)
   :property (b* (((mv & ranges) (property-name-ranges class.name ver)))
               ranges)
   :property-value (b* (((mv & ranges)
                         (property-value-ranges class.name class.value ver)))
                     ranges)
   :property-string (b* (((mv & ranges)
                          (property-string-ranges class.name
                                                  class.value
                                                  ver)))
                      ranges)
   :compatibility (ranges-normalize
                   (compatibility-property-ranges class.property
                                                  class.variant
                                                  ver))
   :complement (ranges-complement (character-class-ranges class.class ver))
   :union (ranges-union (character-class-ranges class.left ver)
                        (character-class-ranges class.right ver))
   :intersection (ranges-intersection
                  (character-class-ranges class.left ver)
                  (character-class-ranges class.right ver))
   :difference (ranges-difference (character-class-ranges class.left ver)
                                  (character-class-ranges class.right ver))
   :symmetric-difference
   (b* ((left (character-class-ranges class.left ver))
        (right (character-class-ranges class.right ver)))
     (ranges-union (ranges-difference left right)
                   (ranges-difference right left)))
   :case-closure (ranges-simple-case-closure
                  (character-class-ranges class.class ver)
                  ver))
  :measure (character-class-count class)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-character-class-ranges
    (ranges-normalized-p ranges)
    :hints (("Goal"
             :induct (character-class-ranges class ver)
             :in-theory (enable character-class-ranges)))))

;;;;;;;;;;;;;;;;;;;;

(defsection character-class-ranges-of-classes
  :short "The ranges of each kind of character class."

  (defrule character-class-ranges-of-character-class-range-list
    (equal (character-class-ranges (character-class-range-list ranges) ver)
           (ranges-normalize ranges))
    :expand ((character-class-ranges (character-class-range-list ranges)
                                     ver)))

  (defrule character-class-ranges-of-character-class-compatibility
    (equal (character-class-ranges
            (character-class-compatibility property variant)
            ver)
           (ranges-normalize
            (compatibility-property-ranges property variant ver)))
    :expand ((character-class-ranges
              (character-class-compatibility property variant)
              ver)))

  (defrule character-class-ranges-of-character-class-complement
    (equal (character-class-ranges (character-class-complement class) ver)
           (ranges-complement (character-class-ranges class ver)))
    :expand ((character-class-ranges (character-class-complement class)
                                     ver)))

  (defrule character-class-ranges-of-character-class-union
    (equal (character-class-ranges (character-class-union left right) ver)
           (ranges-union (character-class-ranges left ver)
                         (character-class-ranges right ver)))
    :expand ((character-class-ranges (character-class-union left right)
                                     ver)))

  (defrule character-class-ranges-of-character-class-intersection
    (equal (character-class-ranges (character-class-intersection left right)
                                   ver)
           (ranges-intersection (character-class-ranges left ver)
                                (character-class-ranges right ver)))
    :expand ((character-class-ranges
              (character-class-intersection left right)
              ver)))

  (defrule character-class-ranges-of-character-class-difference
    (equal (character-class-ranges (character-class-difference left right)
                                   ver)
           (ranges-difference (character-class-ranges left ver)
                              (character-class-ranges right ver)))
    :expand ((character-class-ranges (character-class-difference left right)
                                     ver)))

  (defrule character-class-ranges-of-character-class-symmetric-difference
    (equal (character-class-ranges
            (character-class-symmetric-difference left right)
            ver)
           (ranges-union (ranges-difference (character-class-ranges left ver)
                                            (character-class-ranges right ver))
                         (ranges-difference (character-class-ranges right ver)
                                            (character-class-ranges left
                                                                    ver))))
    :expand ((character-class-ranges
              (character-class-symmetric-difference left right)
              ver)))

  (defrule character-class-ranges-of-character-class-case-closure
    (equal (character-class-ranges (character-class-case-closure class) ver)
           (ranges-simple-case-closure (character-class-ranges class ver)
                                       ver))
    :expand ((character-class-ranges (character-class-case-closure class)
                                     ver))))

;;;;;;;;;;;;;;;;;;;;

(define character-class-contains-p ((class character-class-p)
                                    (cp code-point-p)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is in a character class,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems say what this is for each kind of class:
     a code point is in a compatibility property if it has the property,
     in the complement of a class
     if it is not in the class, in a union if it is in one of the two,
     in an intersection if it is in both,
     in a difference if it is in the first and not in the second,
     in a symmetric difference if it is in one and not in the other,
     and in a closure under case if one of its simple case equivalents
     is in the class."))
  (code-point-in-ranges-p cp (character-class-ranges class ver))
  :hooks (:fix)

  ///

  (defrule character-class-contains-p-of-character-class-range-list
    (equal (character-class-contains-p (character-class-range-list ranges)
                                       cp
                                       ver)
           (code-point-in-ranges-p cp ranges)))

  (defrule character-class-contains-p-of-character-class-compatibility
    (equal (character-class-contains-p
            (character-class-compatibility property variant)
            cp
            ver)
           (has-compatibility-property-p cp property variant ver)))

  (defrule character-class-contains-p-of-character-class-complement
    (equal (character-class-contains-p (character-class-complement class)
                                       cp
                                       ver)
           (not (character-class-contains-p class cp ver))))

  (defrule character-class-contains-p-of-character-class-union
    (equal (character-class-contains-p (character-class-union left right)
                                       cp
                                       ver)
           (or (character-class-contains-p left cp ver)
               (character-class-contains-p right cp ver))))

  (defrule character-class-contains-p-of-character-class-intersection
    (equal (character-class-contains-p
            (character-class-intersection left right)
            cp
            ver)
           (and (character-class-contains-p left cp ver)
                (character-class-contains-p right cp ver))))

  (defrule character-class-contains-p-of-character-class-difference
    (equal (character-class-contains-p
            (character-class-difference left right)
            cp
            ver)
           (and (character-class-contains-p left cp ver)
                (not (character-class-contains-p right cp ver)))))

  (defrule character-class-contains-p-of-character-class-symmetric-difference
    (equal (character-class-contains-p
            (character-class-symmetric-difference left right)
            cp
            ver)
           (not (equal (character-class-contains-p left cp ver)
                       (character-class-contains-p right cp ver)))))

  (defrule character-class-contains-p-of-character-class-case-closure
    (equal (character-class-contains-p (character-class-case-closure class)
                                       cp
                                       ver)
           (simple-case-match-in-ranges-p cp
                                          (character-class-ranges class ver)
                                          ver))))

;;;;;;;;;;;;;;;;;;;;

(define character-class-of-code-point ((cp code-point-p))
  :returns (class character-class-p)
  :short "The character class that has one code point."
  (character-class-range-list (list (range cp cp)))
  :hooks (:fix)

  ///

  (defrule character-class-contains-p-of-character-class-of-code-point
    (equal (character-class-contains-p (character-class-of-code-point cp1)
                                       cp
                                       ver)
           (equal (code-point-fix cp) (code-point-fix cp1)))
    :enable (code-point-in-ranges-p code-point-in-range-p)))
