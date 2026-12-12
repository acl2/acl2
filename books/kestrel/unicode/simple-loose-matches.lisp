; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "case-folding")
(include-book "range-operations")
(include-book "compatibility-properties")
(include-book "blocks")

(include-book "std/util/defconsts" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ simple-loose-matches
  :parents (unicode)
  :short "Matching without regard to case, with the simple case folding
          [UTS #18, Section 1.5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A regular expression that is matched without regard to case
     takes @('A') and @('a') as the same.
     [UTS #18, RL1.5] asks that such matching be at least
     the simple, default case-insensitive matching of Unicode:
     two strings are equivalent when they have
     the same simple case folding (see @(tsee to-simple-casefold)).
     The simple case folding maps each code point to one code point,
     so the two strings have the same length,
     and their code points are equivalent one by one.")
   (xdoc::p
    "[UTS #18, Section 1.5] describes the matching in two parts.
     A literal string of the expression is taken
     as if each of its characters were replaced by a choice
     among all the characters that have
     the same simple case folding as it has:
     see @(tsee simple-case-equivalents) for those characters
     and @(tsee simple-loose-match-p) for the strings.
     A class of characters can be closed under case,
     by adding the simple case equivalents of each of its code points:
     see @(tsee ranges-simple-case-closure).
     This second part is optional,
     and an implementation says which properties are closed
     and which are not:
     see @(tsee simple-case-closed-p),
     and @(see simple-case-closed-properties)
     for some properties of each kind.")
   (xdoc::p
    "The matching with the full case folding,
     in which a code point can fold to several,
     is the caseless match of [Unicode, D144]
     (see @(tsee caseless-match-p)).
     [UTS #18, RL2.4] asks only for the full case folding itself,
     which is @(tsee to-casefold)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-case-equivalent-p ((cp1 code-point-p)
                                  (cp2 code-point-p)
                                  (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two code points match without regard to case,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They do if they have the same @('Simple_Case_Folding')
     [UTS #18, Section 1.5].
     This is an equivalence relation.
     A code point is equivalent to its simple case folding."))
  (equal (simple-case-folding cp1 ver)
         (simple-case-folding cp2 ver))
  :hooks (:fix)

  ///

  (defrule simple-case-equivalent-p-reflexive
    (simple-case-equivalent-p cp cp ver))

  (defrule simple-case-equivalent-p-symmetric
    (equal (simple-case-equivalent-p cp1 cp2 ver)
           (simple-case-equivalent-p cp2 cp1 ver)))

  (defruled simple-case-equivalent-p-transitive
    (implies (and (simple-case-equivalent-p cp1 cp2 ver)
                  (simple-case-equivalent-p cp2 cp3 ver))
             (simple-case-equivalent-p cp1 cp3 ver)))

  (defrule simple-case-equivalent-p-of-simple-case-folding
    (simple-case-equivalent-p (simple-case-folding cp ver) cp ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel true-listp-of-case-folding-map-lookup
  (code-point-listp (case-folding-map-lookup cp map))
  :rule-classes ((:type-prescription
                  :corollary (true-listp (case-folding-map-lookup cp map)))))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-folding-sources-table ((cps code-point-listp)
                                           (foldings simple-case-mapping-mapp)
                                           (table case-folding-mapp))
  :returns (new-table case-folding-mapp :hints (("Goal" :induct t)))
  :short "Add to a map, for each code point of a list
          whose simple case folding is another code point,
          the code point to the list of that other code point."
  :long
  (xdoc::topstring
   (xdoc::p
    "This builds a table of the simple case folding the other way round:
     with the list of all the code points,
     the resulting map has, for each code point
     that is the simple case folding of other code points,
     the list of those code points.
     The first map has the simple case foldings
     (see @(tsee simple-case-foldings))."))
  (b* ((table (case-folding-map-fix table))
       ((when (endp cps)) table)
       (cp (code-point-fix (car cps)))
       (folding? (simple-case-mapping-map-lookup cp foldings))
       (table (if (and folding?
                       (not (equal folding? cp)))
                  (tmap::update folding?
                                (append (case-folding-map-lookup folding?
                                                                 table)
                                        (list cp))
                                table)
                table)))
    (simple-case-folding-sources-table (cdr cps) foldings table))
  :hooks nil
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defsection simple-case-folding-sources-tables
  :short "The tables of the code points that fold to each code point
          under the simple case folding, for each version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, Section 1.5] defines the code points
     that match a code point without regard to case
     by the simple case folding, and gives no table of them.
     These tables are this library's own representation:
     the simple case folding the other way round.")
   (xdoc::p
    "The tables are computed from the tables of the simple case foldings
     with @(tsee simple-case-folding-sources-table).
     They are defined with @(tsee defconsts), not @(tsee defconst):
     they are computed when this book is certified
     and kept in its certificate,
     so they are not computed again each time the book is included.")
   (xdoc::p
    "Theorems, not these tables, say what the tables hold:
     see @(see simple-case-equivalents-theorems)."))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defconsts *simple-case-folding-sources-v16.0.0*
    (simple-case-folding-sources-table (all-code-points)
                                       *simple-case-folding-v16.0.0*
                                       (tmap::empty)))

  (defconsts *simple-case-folding-sources-v17.0.0*
    (simple-case-folding-sources-table (all-code-points)
                                       *simple-case-folding-v17.0.0*
                                       (tmap::empty)))

  (defconsts *simple-case-folding-sources-v18.0.0*
    (simple-case-folding-sources-table (all-code-points)
                                       *simple-case-folding-v18.0.0*
                                       (tmap::empty)))

  (assert-event
   (and (case-folding-mapp *simple-case-folding-sources-v16.0.0*)
        (case-folding-mapp *simple-case-folding-sources-v17.0.0*)
        (case-folding-mapp *simple-case-folding-sources-v18.0.0*))))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-folding-sources ((ver versionp))
  :returns (table case-folding-mapp)
  :short "The map from each code point
          that is the @('Simple_Case_Folding') of other code points
          to the list of those code points, in a version of Unicode."
  (version-case ver
                :v16.0.0 *simple-case-folding-sources-v16.0.0*
                :v17.0.0 *simple-case-folding-sources-v17.0.0*
                :v18.0.0 *simple-case-folding-sources-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-case-equivalents ((cp code-point-p) (ver versionp))
  :returns (cps code-point-listp)
  :short "The code points that match a code point without regard to case,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that have
     the same @('Simple_Case_Folding') as the code point
     [UTS #18, Section 1.5]:
     see the theorem @('member-equal-of-simple-case-equivalents').
     The code point is one of them.
     The list has that simple case folding first.
     It has no duplicates, and at most four code points:
     see @(see simple-case-equivalents-theorems).")
   (xdoc::p
    "For example, the list for the letter k, small or capital,
     has U+006B LATIN SMALL LETTER K, U+004B LATIN CAPITAL LETTER K
     and U+212A KELVIN SIGN."))
  (b* ((folding (simple-case-folding cp ver)))
    (cons folding
          (case-folding-map-lookup folding
                                   (simple-case-folding-sources ver))))
  :hooks (:fix)

  ///

  (defrule car-of-simple-case-equivalents
    (equal (car (simple-case-equivalents cp ver))
           (simple-case-folding cp ver)))

  (defrule consp-of-simple-case-equivalents
    (consp (simple-case-equivalents cp ver))
    :rule-classes :type-prescription)

  (defruled simple-case-equivalents-when-simple-case-equivalent-p
    (implies (simple-case-equivalent-p cp1 cp2 ver)
             (equal (simple-case-equivalents cp1 ver)
                    (simple-case-equivalents cp2 ver)))
    :enable simple-case-equivalent-p))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-variants-list ((cps code-point-listp)
                                   (ver versionp)
                                   (variants code-point-listp))
  :returns (new-variants code-point-listp :hints (("Goal" :induct t)))
  :short "Add to a list, in reverse order, the code points of a list
          that match another code point without regard to case,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point is added if @(tsee simple-case-equivalents)
     gives more than one code point for it."))
  (b* ((variants (code-point-list-fix variants))
       ((when (endp cps)) variants)
       (cp (code-point-fix (car cps)))
       (variants (if (consp (cdr (simple-case-equivalents cp ver)))
                     (cons cp variants)
                   variants)))
    (simple-case-variants-list (cdr cps) ver variants))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(defsection simple-case-variants-tables
  :short "The lists of the code points that match another code point
          without regard to case, for each version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These lists are this library's own:
     [UTS #18, Section 1.5] has no name for these code points.
     The closure of a set of code points under case
     goes through them and no others
     (see @(tsee ranges-simple-case-closure)).")
   (xdoc::p
    "The lists are computed with @(tsee simple-case-variants-list)
     from the list of all the code points,
     when this book is certified, and kept in its certificate
     (see @(see simple-case-folding-sources-tables))."))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defconsts *simple-case-variants-v16.0.0*
    (rev (simple-case-variants-list (all-code-points)
                                    (version-v16.0.0)
                                    nil)))

  (defconsts *simple-case-variants-v17.0.0*
    (rev (simple-case-variants-list (all-code-points)
                                    (version-v17.0.0)
                                    nil)))

  (defconsts *simple-case-variants-v18.0.0*
    (rev (simple-case-variants-list (all-code-points)
                                    (version-v18.0.0)
                                    nil)))

  (assert-event
   (and (code-point-listp *simple-case-variants-v16.0.0*)
        (code-point-listp *simple-case-variants-v17.0.0*)
        (code-point-listp *simple-case-variants-v18.0.0*))))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-variants ((ver versionp))
  :returns (cps code-point-listp)
  :short "The code points that match another code point
          without regard to case, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points for which
     @(tsee simple-case-equivalents) gives more than one code point:
     see the theorem @('member-equal-of-simple-case-variants').
     There are 2,938 in Unicode 16.0.0,
     2,994 in Unicode 17.0.0 and 3,035 in Unicode 18.0.0.
     Every other code point matches only itself."))
  (version-case ver
                :v16.0.0 *simple-case-variants-v16.0.0*
                :v17.0.0 *simple-case-variants-v17.0.0*
                :v18.0.0 *simple-case-variants-v18.0.0*)
  :hooks (:fix)

  ///

  (defrule len-of-simple-case-variants
    (equal (len (simple-case-variants ver))
           (version-case ver
                         :v16.0.0 2938
                         :v17.0.0 2994
                         :v18.0.0 3035))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection simple-case-equivalents-theorems
  :short "Theorems about the code points
          that match a code point without regard to case."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list that @(tsee simple-case-equivalents) gives for a code point
     has exactly the code points with the same simple case folding;
     it has no duplicates, and at most four code points.
     The list @(tsee simple-case-variants) has exactly the code points
     for which that list has more than one code point.")
   (xdoc::p
    "These say that the tables computed in this book are right.
     They are checked on every code point, for each version."))

  (local
   (define all-fold-to ((cps code-point-listp)
                        (folding code-point-p)
                        (ver versionp))
     :returns (yes/no booleanp)
     (or (endp cps)
         (and (equal (simple-case-folding (car cps) ver)
                     (code-point-fix folding))
              (all-fold-to (cdr cps) folding ver)))
     :hooks nil

     ///

     (defrule all-fold-to-of-version-fix
       (equal (all-fold-to cps folding (version-fix ver))
              (all-fold-to cps folding ver))
       :induct t)

     (defrule simple-case-folding-when-member-equal-and-all-fold-to
       (implies (and (all-fold-to cps folding ver)
                     (member-equal cp cps))
                (equal (simple-case-folding cp ver)
                       (code-point-fix folding)))
       :induct t
       :enable member-equal)))

  (local
   (define equivalents-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (equivalents (simple-case-equivalents cp ver)))
       (and (member-equal cp equivalents)
            (all-fold-to equivalents (simple-case-folding cp ver) ver)
            (no-duplicatesp-equal equivalents)
            (<= (len equivalents) 4)
            (or (endp (cdr equivalents))
                (member-equal cp (simple-case-variants ver)))
            t))
     :hooks nil))

  (local
   (std::deflist equivalents-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (equivalents-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel equivalents-ok-listp-of-all-code-points
    (equivalents-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable equivalents-ok-listp-of-cons)

  (local
   (define variant-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (consp (cdr (simple-case-equivalents cp ver)))
     :hooks nil))

  (local
   (std::deflist variant-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (variant-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full list.

  (defrulel variant-ok-listp-of-simple-case-variants-at-version-fix
    (b* ((ver (version-fix ver)))
      (variant-ok-listp (simple-case-variants ver) ver))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case
    :disable variant-ok-listp-of-cons)

  (defrulel variant-ok-listp-of-simple-case-variants
    (variant-ok-listp (simple-case-variants ver)
                      (version-fix ver))
    :use variant-ok-listp-of-simple-case-variants-at-version-fix)

  (defrulel variant-ok-when-member-equal-of-simple-case-variants
    (implies (member-equal cp (simple-case-variants ver))
             (variant-ok cp ver))
    :rule-classes nil
    :use (:instance variant-ok-when-member-equal-of-variant-ok-listp
                    (acl2::a cp)
                    (x (simple-case-variants ver))
                    (ver (version-fix ver)))
    :enable variant-ok)

  (defrulel equivalents-ok-holds
    (implies (code-point-p cp)
             (equivalents-ok cp ver))
    :rule-classes nil
    :use (:instance equivalents-ok-when-member-equal-of-equivalents-ok-listp
                    (acl2::a cp)
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable equivalents-ok)

  (defrulel member-equal-of-simple-case-equivalents-when-code-point-p
    (implies (and (code-point-p cp1)
                  (code-point-p cp2))
             (iff (member-equal cp1 (simple-case-equivalents cp2 ver))
                  (simple-case-equivalent-p cp1 cp2 ver)))
    :rule-classes nil
    :enable (equivalents-ok
             simple-case-equivalent-p)
    :disable simple-case-folding-when-member-equal-and-all-fold-to
    :use ((:instance equivalents-ok-holds (cp cp1))
          (:instance equivalents-ok-holds (cp cp2))
          (:instance simple-case-equivalents-when-simple-case-equivalent-p)
          (:instance simple-case-folding-when-member-equal-and-all-fold-to
                     (cp cp1)
                     (cps (simple-case-equivalents cp2 ver))
                     (folding (simple-case-folding cp2 ver)))))

  (defrule member-equal-of-simple-case-equivalents
    (iff (member-equal cp1 (simple-case-equivalents cp2 ver))
         (and (code-point-p cp1)
              (simple-case-equivalent-p cp1 cp2 ver)))
    :use (:instance member-equal-of-simple-case-equivalents-when-code-point-p
                    (cp2 (code-point-fix cp2))))

  (defrule no-duplicatesp-equal-of-simple-case-equivalents
    (no-duplicatesp-equal (simple-case-equivalents cp ver))
    :enable equivalents-ok
    :use (:instance equivalents-ok-holds (cp (code-point-fix cp))))

  (defrule len-of-simple-case-equivalents-upper-bound
    (<= (len (simple-case-equivalents cp ver)) 4)
    :rule-classes :linear
    :enable equivalents-ok
    :use (:instance equivalents-ok-holds (cp (code-point-fix cp))))

  (defrule member-equal-of-simple-case-variants
    (iff (member-equal cp (simple-case-variants ver))
         (and (code-point-p cp)
              (consp (cdr (simple-case-equivalents cp ver)))))
    :enable (equivalents-ok
             variant-ok)
    :use (equivalents-ok-holds
          variant-ok-when-member-equal-of-simple-case-variants))

  (defrulel equal-of-list-when-member-equal-and-no-cdr
    (implies (and (true-listp x)
                  (member-equal a x)
                  (not (consp (cdr x))))
             (equal x (list a)))
    :rule-classes nil
    :enable member-equal)

  (defruled simple-case-equivalents-when-not-member-equal-of-variants
    (implies (not (member-equal (code-point-fix cp)
                                (simple-case-variants ver)))
             (equal (simple-case-equivalents cp ver)
                    (list (code-point-fix cp))))
    :use (:instance equal-of-list-when-member-equal-and-no-cdr
                    (x (simple-case-equivalents cp ver))
                    (a (code-point-fix cp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define some-code-point-in-ranges-p ((cps code-point-listp)
                                     (ranges range-listp))
  :returns (yes/no booleanp)
  :short "Check if some code point of a list
          is in one of the ranges of a list."
  (cond ((endp cps) nil)
        (t (or (code-point-in-ranges-p (car cps) ranges)
               (some-code-point-in-ranges-p (cdr cps) ranges))))
  :hooks nil

  ///

  (fty::deffixequiv some-code-point-in-ranges-p
    :hints (("Goal"
             :induct (some-code-point-in-ranges-p cps ranges)
             :expand ((some-code-point-in-ranges-p cps ranges)
                      (some-code-point-in-ranges-p (code-point-list-fix cps)
                                                   ranges)))))

  (defrule some-code-point-in-ranges-p-when-member-equal
    (implies (and (member-equal cp cps)
                  (code-point-in-ranges-p cp ranges))
             (some-code-point-in-ranges-p cps ranges))
    :induct t
    :enable member-equal)

  (defrule some-code-point-in-ranges-p-of-one
    (equal (some-code-point-in-ranges-p (list cp) ranges)
           (code-point-in-ranges-p cp ranges))))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-match-in-ranges-p ((cp code-point-p)
                                       (ranges range-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point matches, without regard to case,
          a code point of a set, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The set is given as a list of ranges.
     The code point matches one of the set
     if one of its simple case equivalents is in the set
     (see @(tsee simple-case-equivalents)).
     This is how a class of characters that is closed under case
     is matched [UTS #18, Section 1.5]:
     the code points for which this holds
     are those of the closure of the set
     (see @(tsee ranges-simple-case-closure))."))
  (some-code-point-in-ranges-p (simple-case-equivalents cp ver) ranges)
  :hooks (:fix)

  ///

  (defrule simple-case-match-in-ranges-p-when-code-point-in-ranges-p
    (implies (code-point-in-ranges-p cp ranges)
             (simple-case-match-in-ranges-p cp ranges ver))
    :disable some-code-point-in-ranges-p-when-member-equal
    :use (:instance some-code-point-in-ranges-p-when-member-equal
                    (cp (code-point-fix cp))
                    (cps (simple-case-equivalents cp ver))))

  (defruled simple-case-match-in-ranges-p-when-simple-case-equivalent-p
    (implies (and (simple-case-equivalent-p cp1 cp2 ver)
                  (code-point-in-ranges-p cp1 ranges))
             (simple-case-match-in-ranges-p cp2 ranges ver))
    :disable some-code-point-in-ranges-p-when-member-equal
    :use (:instance some-code-point-in-ranges-p-when-member-equal
                    (cp (code-point-fix cp1))
                    (cps (simple-case-equivalents cp2 ver)))))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-closure-additions ((cps code-point-listp)
                                       (ranges range-listp)
                                       (ver versionp))
  :returns (new-ranges range-listp)
  :short "The code points of a list that are not in a set
          and that match, without regard to case, a code point of the set,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The set is given as a list of ranges.
     The result is a list of ranges of one code point each,
     in the order of the list of code points."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       (rest (simple-case-closure-additions (cdr cps) ranges ver)))
    (if (and (not (code-point-in-ranges-p cp ranges))
             (simple-case-match-in-ranges-p cp ranges ver))
        (cons (range cp cp) rest)
      rest))
  :hooks nil

  ///

  (fty::deffixequiv simple-case-closure-additions
    :hints (("Goal"
             :induct (simple-case-closure-additions cps ranges ver)
             :expand ((simple-case-closure-additions cps ranges ver)
                      (simple-case-closure-additions
                       (code-point-list-fix cps) ranges ver)))))

  (defrulel code-point-in-range-p-of-range-of-one-code-point
    (equal (code-point-in-range-p cp1 (range cp2 cp2))
           (equal (code-point-fix cp1)
                  (code-point-fix cp2)))
    :enable code-point-in-range-p)

  (defrulel not-in-simple-case-closure-additions-when-in-ranges
    (implies (and (code-point-p cp)
                  (code-point-in-ranges-p cp ranges))
             (not (code-point-in-ranges-p
                   cp (simple-case-closure-additions cps ranges ver))))
    :induct (simple-case-closure-additions cps ranges ver))

  (defrulel code-point-in-ranges-p-of-simple-case-closure-additions-lemma
    (implies (and (code-point-p cp)
                  (code-point-listp cps))
             (equal (code-point-in-ranges-p
                     cp (simple-case-closure-additions cps ranges ver))
                    (and (member-equal cp cps)
                         (not (code-point-in-ranges-p cp ranges))
                         (simple-case-match-in-ranges-p cp ranges ver))))
    :rule-classes nil
    :induct (simple-case-closure-additions cps ranges ver)
    :enable member-equal)

  (defrule code-point-in-ranges-p-of-simple-case-closure-additions
    (equal (code-point-in-ranges-p
            cp (simple-case-closure-additions cps ranges ver))
           (and (member-equal (code-point-fix cp)
                              (code-point-list-fix cps))
                (not (code-point-in-ranges-p cp ranges))
                (simple-case-match-in-ranges-p cp ranges ver)))
    :use (:instance
          code-point-in-ranges-p-of-simple-case-closure-additions-lemma
          (cp (code-point-fix cp))
          (cps (code-point-list-fix cps)))))

;;;;;;;;;;;;;;;;;;;;

(define ranges-simple-case-closure ((ranges range-listp) (ver versionp))
  :returns (new-ranges range-listp)
  :short "The closure of a set of code points under case,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The set is given as a list of ranges.
     Its closure has the code points of the set
     and all their simple case equivalents
     [UTS #18, Section 1.5]:
     see the theorem
     @('code-point-in-ranges-p-of-ranges-simple-case-closure').
     The result is a list of ranges in normal form.")
   (xdoc::p
    "Only the code points of @(tsee simple-case-variants)
     can be added to a set,
     so the closure is computed by looking at each of those."))
  (ranges-union ranges
                (simple-case-closure-additions (simple-case-variants ver)
                                               ranges
                                               ver))
  :hooks (:fix)

  ///

  (defrule code-point-in-ranges-p-of-ranges-simple-case-closure
    (equal (code-point-in-ranges-p cp (ranges-simple-case-closure ranges ver))
           (simple-case-match-in-ranges-p cp ranges ver))
    :cases ((code-point-in-ranges-p cp ranges))
    :enable simple-case-match-in-ranges-p
    :disable simple-case-match-in-ranges-p-when-code-point-in-ranges-p
    :use (simple-case-equivalents-when-not-member-equal-of-variants
          simple-case-match-in-ranges-p-when-code-point-in-ranges-p))

  (defrule ranges-normalized-p-of-ranges-simple-case-closure
    (ranges-normalized-p (ranges-simple-case-closure ranges ver))))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-closed-p ((ranges range-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a set of code points is closed under case,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The set is given as a list of ranges.
     It is closed if its closure adds no code point to it
     (see @(tsee ranges-simple-case-closure)).
     Then two code points that match without regard to case
     are both in the set, or neither is:
     see the theorem
     @('code-point-in-ranges-p-when-simple-case-closed-p')."))
  (not (simple-case-closure-additions (simple-case-variants ver)
                                      ranges
                                      ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-ranges-p-when-simple-case-closed-p
    (implies (and (simple-case-closed-p ranges ver)
                  (simple-case-equivalent-p cp1 cp2 ver)
                  (code-point-in-ranges-p cp1 ranges))
             (code-point-in-ranges-p cp2 ranges))
    :disable (code-point-in-ranges-p-of-ranges-simple-case-closure
              simple-case-equivalent-p-symmetric)
    :use ((:instance code-point-in-ranges-p-of-ranges-simple-case-closure
                     (cp cp2))
          simple-case-match-in-ranges-p-when-simple-case-equivalent-p)
    :enable ranges-simple-case-closure))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-loose-match-p ((x code-point-listp)
                              (y code-point-listp)
                              (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two strings match without regard to case,
          with the simple case folding, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They do if they have the same simple case folding
     [UTS #18, Section 1.5].
     Then they have the same length,
     and their code points match one by one
     (see @(tsee simple-case-equivalent-p)):
     see the theorems @('simple-loose-match-p-of-cons-and-cons')
     and @('simple-loose-match-p-of-nil').
     So a string matches a literal string of a regular expression
     when each of its code points is one of
     the simple case equivalents of the code point of the literal
     at the same place.
     This is an equivalence relation."))
  (equal (to-simple-casefold x ver)
         (to-simple-casefold y ver))
  :hooks (:fix)

  ///

  (defrule simple-loose-match-p-reflexive
    (simple-loose-match-p x x ver))

  (defrule simple-loose-match-p-symmetric
    (equal (simple-loose-match-p x y ver)
           (simple-loose-match-p y x ver)))

  (defruled simple-loose-match-p-transitive
    (implies (and (simple-loose-match-p x y ver)
                  (simple-loose-match-p y z ver))
             (simple-loose-match-p x z ver)))

  (defrule simple-loose-match-p-of-cons-and-cons
    (equal (simple-loose-match-p (cons cp1 x) (cons cp2 y) ver)
           (and (simple-case-equivalent-p cp1 cp2 ver)
                (simple-loose-match-p x y ver)))
    :enable (to-simple-casefold
             simple-case-equivalent-p))

  (defrule simple-loose-match-p-of-nil
    (equal (simple-loose-match-p nil y ver)
           (not (consp y)))
    :expand ((to-simple-casefold y ver)
             (to-simple-casefold nil ver)))

  (defruled len-when-simple-loose-match-p
    (implies (simple-loose-match-p x y ver)
             (equal (len x) (len y)))
    :disable len-of-to-simple-casefold
    :use ((:instance len-of-to-simple-casefold (cps x))
          (:instance len-of-to-simple-casefold (cps y)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection simple-case-closed-properties
  :short "Properties that are closed under case, and some that are not."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, RL1.5] asks an implementation to say
     which properties are closed under case-insensitive matching.
     Of the thirteen compatibility properties
     (see @(see compatibility-properties)),
     eleven are closed, in both variants
     and in every supported version of Unicode:
     all but @('lower') and @('upper').
     So for each of the eleven,
     two code points that match without regard to case
     both have the property, or neither has it.
     See the theorems
     @('simple-case-closed-p-of-compatibility-property-ranges')
     and @('has-compatibility-property-p-when-simple-case-equivalent-p').")
   (xdoc::p
    "The closure of @('lower') adds 1,459 code points to it
     in Unicode 16.0.0, 1,487 in Unicode 17.0.0 and 1,507 in Unicode 18.0.0;
     the closure of @('upper') adds 1,450, 1,478 and 1,499.
     See the theorem @('simple-case-closure-of-lower-and-upper').")
   (xdoc::p
    "The set of the ASCII characters is not closed:
     its closure adds U+017F LATIN SMALL LETTER LONG S,
     which matches the letter s,
     and U+212A KELVIN SIGN, which matches the letter k.
     The set of the combining marks,
     which are the code points whose @('General_Category')
     is one of the three of @('Mark'), is not closed either:
     U+0345 COMBINING GREEK YPOGEGRAMMENI is a mark,
     and it matches three letters, which the closure adds.
     See the theorem @('simple-case-closure-of-ascii-and-marks').")
   (xdoc::p
    "[UTS #18, Section 1.5] gives an example:
     the set of the block Phonetic Extensions with the letters A to E
     has 133 code points, and its closure adds seven,
     the letters a to e and two capital letters.
     It says so for Unicode 6.0;
     it is the same in the supported versions.
     See the theorem
     @('simple-case-closure-of-phonetic-extensions-example').")
   (xdoc::p
    "These are proved by evaluation on the ranges, for each version."))

  (local (comp t)) ; GCL needs compiled recursion for the full list.

  (defrulel closed-compatibility-properties-at-fixes
    (b* ((property (compatibility-property-fix property))
         (variant (compatibility-variant-fix variant))
         (ver (version-fix ver)))
      (implies (not (member-equal (compatibility-property-kind property)
                                  '(:lower :upper)))
               (simple-case-closed-p
                (compatibility-property-ranges property variant ver)
                ver)))
    :rule-classes nil
    :enable (compatibility-property-fix-in-terms-of-case
             compatibility-variant-fix-in-terms-of-case
             version-fix-in-terms-of-version-case))

  (defrule simple-case-closed-p-of-compatibility-property-ranges
    (implies (not (member-equal (compatibility-property-kind property)
                                '(:lower :upper)))
             (simple-case-closed-p
              (compatibility-property-ranges property variant ver)
              ver))
    :use closed-compatibility-properties-at-fixes)

  (defruled has-compatibility-property-p-when-simple-case-equivalent-p
    (implies (and (not (member-equal (compatibility-property-kind property)
                                     '(:lower :upper)))
                  (simple-case-equivalent-p cp1 cp2 ver)
                  (has-compatibility-property-p cp1 property variant ver))
             (has-compatibility-property-p cp2 property variant ver))
    :disable simple-case-equivalent-p-symmetric
    :use (:instance code-point-in-ranges-p-when-simple-case-closed-p
                    (ranges (compatibility-property-ranges property
                                                           variant
                                                           ver))))

  (defrulel simple-case-closure-of-lower-and-upper-at-version-fix
    (b* ((ver (version-fix ver))
         (lower (lowercase-ranges ver))
         (upper (uppercase-ranges ver)))
      (and (not (simple-case-closed-p lower ver))
           (not (simple-case-closed-p upper ver))
           (equal (range-list-size
                   (ranges-difference (ranges-simple-case-closure lower ver)
                                      lower))
                  (version-case ver
                                :v16.0.0 1459
                                :v17.0.0 1487
                                :v18.0.0 1507))
           (equal (range-list-size
                   (ranges-difference (ranges-simple-case-closure upper ver)
                                      upper))
                  (version-case ver
                                :v16.0.0 1450
                                :v17.0.0 1478
                                :v18.0.0 1499))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule simple-case-closure-of-lower-and-upper
    (b* ((lower (lowercase-ranges ver))
         (upper (uppercase-ranges ver)))
      (and (not (simple-case-closed-p lower ver))
           (not (simple-case-closed-p upper ver))
           (equal (range-list-size
                   (ranges-difference (ranges-simple-case-closure lower ver)
                                      lower))
                  (version-case ver
                                :v16.0.0 1459
                                :v17.0.0 1487
                                :v18.0.0 1507))
           (equal (range-list-size
                   (ranges-difference (ranges-simple-case-closure upper ver)
                                      upper))
                  (version-case ver
                                :v16.0.0 1450
                                :v17.0.0 1478
                                :v18.0.0 1499))))
    :rule-classes nil
    :use simple-case-closure-of-lower-and-upper-at-version-fix)

  (defrulel simple-case-closure-of-ascii-and-marks-at-version-fix
    (b* ((ver (version-fix ver))
         (ascii (list (range #x0000 #x007F)))
         (marks (general-category-mark-ranges ver)))
      (and (equal (ranges-difference (ranges-simple-case-closure ascii ver)
                                     ascii)
                  (list (range #x017F #x017F)
                        (range #x212A #x212A)))
           (equal (ranges-difference (ranges-simple-case-closure marks ver)
                                     marks)
                  (list (range #x0399 #x0399)
                        (range #x03B9 #x03B9)
                        (range #x1FBE #x1FBE)))
           (general-category-mark-p
            (code-point-general-category #x0345 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule simple-case-closure-of-ascii-and-marks
    (b* ((ascii (list (range #x0000 #x007F)))
         (marks (general-category-mark-ranges ver)))
      (and (equal (ranges-difference (ranges-simple-case-closure ascii ver)
                                     ascii)
                  (list (range #x017F #x017F)     ; LATIN SMALL LETTER LONG S
                        (range #x212A #x212A)))   ; KELVIN SIGN
           (equal (ranges-difference (ranges-simple-case-closure marks ver)
                                     marks)
                  (list (range #x0399 #x0399)     ; GREEK CAPITAL LETTER IOTA
                        (range #x03B9 #x03B9)     ; GREEK SMALL LETTER IOTA
                        (range #x1FBE #x1FBE)))   ; GREEK PROSGEGRAMMENI
           (general-category-mark-p
            (code-point-general-category #x0345 ver))))
    :rule-classes nil
    :use simple-case-closure-of-ascii-and-marks-at-version-fix)

  (defrulel simple-case-closure-of-phonetic-extensions-example-at-version-fix
    (b* ((ver (version-fix ver))
         (set (ranges-union (block-ranges "Phonetic Extensions" ver)
                            (list (range #x0041 #x0045))))
         (closure (ranges-simple-case-closure set ver)))
      (and (equal (range-list-size set) 133)
           (equal (range-list-size closure) 140)
           (equal (ranges-difference closure set)
                  (list (range #x0061 #x0065)
                        (range #x2C63 #x2C63)
                        (range #xA77D #xA77D)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule simple-case-closure-of-phonetic-extensions-example
    (b* ((set (ranges-union (block-ranges "Phonetic Extensions" ver)
                            (list (range #x0041 #x0045))))
         (closure (ranges-simple-case-closure set ver)))
      (and (equal (range-list-size set) 133)
           (equal (range-list-size closure) 140)
           (equal (ranges-difference closure set)
                  (list (range #x0061 #x0065)
                        ;; LATIN CAPITAL LETTER P WITH STROKE:
                        (range #x2C63 #x2C63)
                        ;; LATIN CAPITAL LETTER INSULAR G:
                        (range #xA77D #xA77D)))))
    :rule-classes nil
    :use simple-case-closure-of-phonetic-extensions-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection simple-loose-match-examples
  :short "Examples of matching without regard to case."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     The first four are those of [UTS #18, Section 1.5].")
   (xdoc::ul
    (xdoc::li
     "U+03C3 GREEK SMALL LETTER SIGMA,
      U+03C2 GREEK SMALL LETTER FINAL SIGMA
      and U+03A3 GREEK CAPITAL LETTER SIGMA all match.")
    (xdoc::li
     "The literal @('D&aring;b') is matched as a choice of d or D,
      a choice of U+00E5 LATIN SMALL LETTER A WITH RING ABOVE,
      U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE
      or U+212B ANGSTROM SIGN, and a choice of b or B.
      So it matches the string of d, U+212B and B.")
    (xdoc::li
     "@('ABC') and @('Abc') match.")
    (xdoc::li
     "@('cli') followed by U+FB00 LATIN SMALL LIGATURE FF
      does not match @('CLIFF'):
      the two do not have the same length.
      They have the same full case folding.")
    (xdoc::li
     "U+0345 COMBINING GREEK YPOGEGRAMMENI matches three code points:
      U+03B9 GREEK SMALL LETTER IOTA, U+0399 GREEK CAPITAL LETTER IOTA
      and U+1FBE GREEK PROSGEGRAMMENI.
      No code point matches more than three others.")
    (xdoc::li
     "U+AB70 CHEROKEE SMALL LETTER A matches
      U+13A0 CHEROKEE LETTER A, which is its simple case folding:
      for the letters of this script the folding is the capital letter.")
    (xdoc::li
     "U+0030 DIGIT ZERO matches only itself.")
    (xdoc::li
     "U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE
      and U+0131 LATIN SMALL LETTER DOTLESS I match only themselves:
      each is its own simple case folding.
      The file @('CaseFolding.txt') relates them
      to the letters I and i in two mappings of status T,
      for the Turkic languages,
      which the simple case folding does not have.")
    (xdoc::li
     "U+00DF LATIN SMALL LETTER SHARP S
      and U+1E9E LATIN CAPITAL LETTER SHARP S match each other,
      in both orders.")))

  (defrulel simple-loose-match-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (simple-case-equivalents #x03C3 ver)
                  '(#x03C3 #x03A3 #x03C2))
           (simple-case-equivalent-p #x03C2 #x03A3 ver)
           (equal (simple-case-equivalents #x0044 ver)
                  '(#x0064 #x0044))
           (equal (simple-case-equivalents #x00E5 ver)
                  '(#x00E5 #x00C5 #x212B))
           (equal (simple-case-equivalents #x0062 ver)
                  '(#x0062 #x0042))
           (simple-loose-match-p '(#x0064 #x212B #x0042)
                                 '(#x0044 #x00E5 #x0062)
                                 ver)
           (simple-loose-match-p '(#x0041 #x0042 #x0043)
                                 '(#x0041 #x0062 #x0063)
                                 ver)
           (not (simple-loose-match-p '(#x0063 #x006C #x0069 #xFB00)
                                      '(#x0043 #x004C #x0049 #x0046 #x0046)
                                      ver))
           (equal (to-casefold '(#x0063 #x006C #x0069 #xFB00) ver)
                  (to-casefold '(#x0043 #x004C #x0049 #x0046 #x0046) ver))
           (equal (simple-case-equivalents #x0345 ver)
                  '(#x03B9 #x0345 #x0399 #x1FBE))
           (equal (simple-case-equivalents #xAB70 ver)
                  '(#x13A0 #xAB70))
           (equal (simple-case-equivalents #x0030 ver)
                  '(#x0030))
           (equal (simple-case-equivalents #x0130 ver)
                  '(#x0130))
           (equal (simple-case-equivalents #x0131 ver)
                  '(#x0131))
           (simple-case-equivalent-p #x00DF #x1E9E ver)
           (simple-case-equivalent-p #x1E9E #x00DF ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule simple-loose-match-examples
    (and (equal (simple-case-equivalents #x03C3 ver)
                '(#x03C3 #x03A3 #x03C2))
         (simple-case-equivalent-p #x03C2 #x03A3 ver)
         (equal (simple-case-equivalents #x0044 ver)
                '(#x0064 #x0044))
         (equal (simple-case-equivalents #x00E5 ver)
                '(#x00E5 #x00C5 #x212B))
         (equal (simple-case-equivalents #x0062 ver)
                '(#x0062 #x0042))
         (simple-loose-match-p '(#x0064 #x212B #x0042)
                               '(#x0044 #x00E5 #x0062)
                               ver)
         (simple-loose-match-p '(#x0041 #x0042 #x0043)
                               '(#x0041 #x0062 #x0063)
                               ver)
         (not (simple-loose-match-p '(#x0063 #x006C #x0069 #xFB00)
                                    '(#x0043 #x004C #x0049 #x0046 #x0046)
                                    ver))
         (equal (to-casefold '(#x0063 #x006C #x0069 #xFB00) ver)
                (to-casefold '(#x0043 #x004C #x0049 #x0046 #x0046) ver))
         (equal (simple-case-equivalents #x0345 ver)
                '(#x03B9 #x0345 #x0399 #x1FBE))
         (equal (simple-case-equivalents #xAB70 ver)
                '(#x13A0 #xAB70))
         (equal (simple-case-equivalents #x0030 ver)
                '(#x0030))
         (equal (simple-case-equivalents #x0130 ver)
                '(#x0130))
         (equal (simple-case-equivalents #x0131 ver)
                '(#x0131))
         (simple-case-equivalent-p #x00DF #x1E9E ver)
         (simple-case-equivalent-p #x1E9E #x00DF ver))
    :rule-classes nil
    :disable (simple-loose-match-p-of-cons-and-cons
              simple-case-equivalent-p-symmetric)
    :use simple-loose-match-examples-at-version-fix))
