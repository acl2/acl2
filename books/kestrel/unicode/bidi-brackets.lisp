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
(include-book "maps")
(include-book "map-value-ranges")
(include-book "data/v16.0.0/bidi-brackets")
(include-book "data/v17.0.0/bidi-brackets")
(include-book "data/v18.0.0/bidi-brackets")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-paired-brackets
  :parents (unicode)
  :short "The paired brackets:
          the properties @('Bidi_Paired_Bracket_Type')
          and @('Bidi_Paired_Bracket')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Bidirectional Algorithm treats some brackets in pairs,
     so that an opening bracket and the bracket that closes it
     are displayed in the same direction
     [UAX #9, Section 3.1.3 and rule N0].
     It finds them with two properties.
     @('Bidi_Paired_Bracket_Type') is @('Open') for an opening bracket,
     @('Close') for a closing bracket,
     and @('None') for every other code point.
     @('Bidi_Paired_Bracket') is, for a bracket,
     the other bracket of its pair, which we call its partner:
     the partner of U+0028 LEFT PARENTHESIS is U+0029 RIGHT PARENTHESIS,
     and the partner of U+0029 is U+0028.")
   (xdoc::p
    "Not every bracket of Unicode is a paired bracket in this sense,
     and the quotation marks are not:
     the two properties list the pairs
     that are used as brackets in mathematics and in ordinary text
     and whose two members are mirror images of each other.")
   (xdoc::p
    "We take the two properties from the file @('BidiBrackets.txt')
     of the Unicode Character Database, for each supported version.
     There are 64 pairs in Unicode 16.0.0 and 17.0.0, and 65 in 18.0.0."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-brackets ((ver versionp))
  :returns (map bidi-bracket-mapp)
  :short "The map from the paired brackets to their type and partner,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *bidi-bracket-v16.0.0*
                :v17.0.0 *bidi-bracket-v17.0.0*
                :v18.0.0 *bidi-bracket-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-bidi-bracket ((cp code-point-p) (ver versionp))
  :returns (bracket? bidi-bracket-option-p)
  :short "The @('Bidi_Paired_Bracket_Type') and @('Bidi_Paired_Bracket')
          of a code point, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil') for a code point that is not a paired bracket,
     that is, whose @('Bidi_Paired_Bracket_Type') is @('None').
     For an opening bracket it is a value of the kind @(':open'),
     and for a closing bracket a value of the kind @(':close'),
     each with the partner of the bracket:
     see @(tsee bidi-bracket)."))
  (bidi-bracket-map-lookup cp (bidi-brackets ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-bracket-partners
  :short "Each paired bracket is the partner of its partner,
          and the two are of different types."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is: the partner of an opening bracket is a closing bracket
     whose partner is that opening bracket,
     and the partner of a closing bracket is an opening bracket
     whose partner is that closing bracket.
     So the paired brackets come in pairs of one opening
     and one closing bracket, and no bracket is in two pairs.
     We prove this by checking it on every code point, for each version;
     so adding a version checks it for that version."))

  (local
   (define bracket-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((bracket? (code-point-bidi-bracket cp ver))
          ((unless bracket?) t))
       (bidi-bracket-case
        bracket?
        :open (equal (code-point-bidi-bracket bracket?.partner ver)
                     (bidi-bracket-close (code-point-fix cp)))
        :close (equal (code-point-bidi-bracket bracket?.partner ver)
                      (bidi-bracket-open (code-point-fix cp)))))
     :hooks nil))

  (local
   (std::deflist bracket-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (bracket-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel bracket-ok-listp-of-all-code-points
    (bracket-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable bracket-ok-listp-of-cons)

  (defrulel bracket-ok-holds
    (bracket-ok cp ver)
    :rule-classes nil
    :use (:instance bracket-ok-when-member-equal-of-bracket-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable bracket-ok)

  (defrule code-point-bidi-bracket-of-partner-when-open
    (b* ((bracket? (code-point-bidi-bracket cp ver)))
      (implies (and bracket?
                    (equal (bidi-bracket-kind bracket?) :open))
               (equal (code-point-bidi-bracket
                       (bidi-bracket-open->partner bracket?) ver)
                      (bidi-bracket-close (code-point-fix cp)))))
    :enable bracket-ok
    :use bracket-ok-holds)

  (defrule code-point-bidi-bracket-of-partner-when-close
    (b* ((bracket? (code-point-bidi-bracket cp ver)))
      (implies (and bracket?
                    (equal (bidi-bracket-kind bracket?) :close))
               (equal (code-point-bidi-bracket
                       (bidi-bracket-close->partner bracket?) ver)
                      (bidi-bracket-open (code-point-fix cp)))))
    :enable bracket-ok
    :use bracket-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum bidi-paired-bracket-type
  :short "Fixtype of the values
          of the @('Bidi_Paired_Bracket_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The three values are @('None'), @('Open') and @('Close')
     [UAX #9, Section 3.1.3]:
     see @(see bidi-paired-brackets).
     The type @(tsee bidi-bracket) has the value of this property
     together with that of @('Bidi_Paired_Bracket') for a bracket;
     this type has the value of this property alone,
     for every code point."))
  (:none ())
  (:open ())
  (:close ())
  :pred bidi-paired-bracket-type-p)

;;;;;;;;;;;;;;;;;;;;

(define bidi-paired-bracket-type-name ((type bidi-paired-bracket-type-p))
  :returns (name stringp)
  :short "The name of a value
          of the @('Bidi_Paired_Bracket_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the long name of the value
     in the file @('PropertyValueAliases.txt')
     of the Unicode Character Database."))
  (bidi-paired-bracket-type-case type
                                 :none "None"
                                 :open "Open"
                                 :close "Close")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-point-bidi-paired-bracket-type ((cp code-point-p)
                                             (ver versionp))
  :returns (type bidi-paired-bracket-type-p)
  :short "The @('Bidi_Paired_Bracket_Type') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee code-point-bidi-bracket),
     which also gives the other bracket of the pair."))
  (b* ((bracket? (code-point-bidi-bracket cp ver))
       ((unless bracket?) (bidi-paired-bracket-type-none)))
    (bidi-bracket-case bracket?
                       :open (bidi-paired-bracket-type-open)
                       :close (bidi-paired-bracket-type-close)))
  :hooks (:fix)

  ///

  (defrule code-point-bidi-paired-bracket-type-possibilities
    (or (equal (code-point-bidi-paired-bracket-type cp ver)
               (bidi-paired-bracket-type-none))
        (equal (code-point-bidi-paired-bracket-type cp ver)
               (bidi-paired-bracket-type-open))
        (equal (code-point-bidi-paired-bracket-type cp ver)
               (bidi-paired-bracket-type-close)))
    :rule-classes nil)

  (defruled code-point-bidi-paired-bracket-type-when-not-in-map
    (implies (not (tset::in (code-point-fix cp)
                            (tmap::keys (bidi-brackets ver))))
             (equal (code-point-bidi-paired-bracket-type cp ver)
                    (bidi-paired-bracket-type-none)))
    :enable (code-point-bidi-bracket
             bidi-bracket-map-lookup)))

;;;;;;;;;;;;;;;;;;;;

(define code-point-bidi-paired-bracket ((cp code-point-p) (ver versionp))
  :returns (partner? code-point-option-p)
  :short "The @('Bidi_Paired_Bracket') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the other bracket of the pair of a paired bracket,
     and @('nil') for a code point that is not a paired bracket,
     for which the property has no value [UAX #44, Section 4.2.10].
     See @(tsee code-point-bidi-bracket),
     which also gives the type of the bracket."))
  (b* ((bracket? (code-point-bidi-bracket cp ver))
       ((unless bracket?) nil))
    (bidi-bracket-case bracket?
                       :open bracket?.partner
                       :close bracket?.partner))
  :hooks (:fix)

  ///

  (defruled code-point-bidi-paired-bracket-when-not-in-map
    (implies (not (tset::in (code-point-fix cp)
                            (tmap::keys (bidi-brackets ver))))
             (equal (code-point-bidi-paired-bracket cp ver)
                    nil))
    :enable (code-point-bidi-bracket
             bidi-bracket-map-lookup)))

;;;;;;;;;;;;;;;;;;;;

(define code-points-with-bidi-paired-bracket-type
  ((cps true-listp)
   (type bidi-paired-bracket-type-p)
   (ver versionp))
  :returns (new-cps true-listp :rule-classes :type-prescription)
  :short "The code points of a list
          that have a given @('Bidi_Paired_Bracket_Type'),
          in a version of Unicode."
  (cond ((endp cps) nil)
        ((and (code-point-p (car cps))
              (equal (code-point-bidi-paired-bracket-type (car cps) ver)
                     (bidi-paired-bracket-type-fix type)))
         (cons (car cps)
               (code-points-with-bidi-paired-bracket-type (cdr cps)
                                                          type ver)))
        (t (code-points-with-bidi-paired-bracket-type (cdr cps) type ver)))
  :hooks ((:fix :omit (cps)))

  ///

  (defrule member-equal-of-code-points-with-bidi-paired-bracket-type
    (iff (member-equal cp (code-points-with-bidi-paired-bracket-type
                           cps type ver))
         (and (member-equal cp cps)
              (code-point-p cp)
              (equal (code-point-bidi-paired-bracket-type cp ver)
                     (bidi-paired-bracket-type-fix type))))
    :induct (len cps)
    :enable (len member-equal)))

;;;;;;;;;;;;;;;;;;;;

(define bidi-paired-bracket-type-ranges ((type bidi-paired-bracket-type-p)
                                         (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Bidi_Paired_Bracket_Type'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in normal form.
     Those for @('Open') and for @('Close') are computed
     from the paired brackets of the map at each call,
     and those for @('None') are the other code points."))
  (b* ((brackets (map-key-list (bidi-brackets ver)))
       (open (code-points-to-ranges
              (code-points-with-bidi-paired-bracket-type
               brackets (bidi-paired-bracket-type-open) ver)))
       (close (code-points-to-ranges
               (code-points-with-bidi-paired-bracket-type
                brackets (bidi-paired-bracket-type-close) ver))))
    (bidi-paired-bracket-type-case
     type
     :none (ranges-complement (ranges-union open close))
     :open (ranges-normalize open)
     :close (ranges-normalize close)))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-bidi-paired-bracket-type-ranges
    (ranges-normalized-p ranges))

  (defruled code-point-in-bidi-paired-bracket-type-ranges
    (equal (code-point-in-ranges-p
            cp (bidi-paired-bracket-type-ranges type ver))
           (equal (code-point-bidi-paired-bracket-type cp ver)
                  (bidi-paired-bracket-type-fix type)))
    :enable (bidi-paired-bracket-type-fix-when-none
             bidi-paired-bracket-type-fix-when-open
             bidi-paired-bracket-type-fix-when-close)
    :use (code-point-bidi-paired-bracket-type-possibilities
          code-point-bidi-paired-bracket-type-when-not-in-map)))
