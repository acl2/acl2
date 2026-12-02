; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "decompositions")
(include-book "ranges")
(include-book "range-trees")

(include-book "data/v16.0.0/derived-normalization-props")
(include-book "data/v17.0.0/derived-normalization-props")
(include-book "data/v18.0.0/derived-normalization-props")

(include-book "std/util/defconsts" :dir :system)

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ compositions
  :parents (normalization)
  :short "Primary composites, and the pairs that compose to them."
  :long
  (xdoc::topstring
   (xdoc::p
    "Normalization Forms C and KC
     (NFC and NFKC: see @(see normalization)) replace
     certain pairs of code points by single code points.
     A pair is replaced by a code point
     if that code point is a primary composite [Unicode, D114]
     whose canonical decomposition mapping is the pair;
     also, the pairs of jamo that make up a Hangul syllable
     are replaced as described in @(see hangul).")
   (xdoc::p
    "A primary composite is a code point
     that has a canonical decomposition mapping
     and that does not have
     the @('Full_Composition_Exclusion') property [Unicode, D113].
     That property is derived:
     it holds for the code points listed in
     the file @('CompositionExclusions.txt'),
     for those whose canonical mapping is a single code point,
     and for those whose canonical mapping starts with a non-starter.
     We take it from the file @('DerivedNormalizationProps.txt')
     of the Unicode Character Database, for each supported version;
     we do not recompute it.
     (The generator of the tables does recompute it,
     to check the three files involved against each other.)")
   (xdoc::p
    "The Unicode Character Database
     does not have the map from pairs to primary composites.
     We compute it from the canonical decomposition mappings
     and from the exclusions,
     once for each supported version, when this book is certified:
     see @(tsee primary-composites).
     The map is a tree map whose keys are pairs of code points:
     see @(tsee composition-map)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define full-composition-exclusion-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Full_Composition_Exclusion') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *full-composition-exclusion-v16.0.0*
                :v17.0.0 *full-composition-exclusion-v17.0.0*
                :v18.0.0 *full-composition-exclusion-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree full-composition-exclusion-tree
  :ranges (full-composition-exclusion-ranges ver)
  :enable (full-composition-exclusion-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Full_Composition_Exclusion') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define full-composition-exclusion-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has
          the @('Full_Composition_Exclusion') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p
               cp (full-composition-exclusion-ranges ver))
       :exec (code-point-in-range-tree-p
              cp (full-composition-exclusion-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod code-point-pair
  :short "Fixtype of pairs of code points."
  ((first code-point)
   (second code-point))
  :pred code-point-pair-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deftmap composition-map
  :short "Fixtype of maps from pairs of code points to scalar values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the type of the map
     from the pairs of code points that compose
     to the primary composites that they compose to."))
  :key-type code-point-pair
  :val-type scalar-value
  :pred composition-mapp)

;;;;;;;;;;;;;;;;;;;;

(define composition-map-lookup ((first code-point-p)
                                (second code-point-p)
                                (map composition-mapp))
  :returns (composite? scalar-value-option-p)
  :short "Look up a pair of code points in a map of compositions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil') if the pair is not in the map."))
  (b* (((mv in? composite)
        (tmap::lookup? (code-point-pair first second)
                          (composition-map-fix map))))
    (if in? composite nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define primary-composites ((cps code-point-listp)
                            (mappings decomposition-mapp)
                            (exclusions range-listp)
                            (map composition-mapp))
  :returns (new-map composition-mapp :hints (("Goal" :induct t)))
  :short "Add to a map of compositions
          the primary composites among the code points of a list,
          given a map of canonical decomposition mappings
          and the ranges of the excluded code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each code point of the list
     that is not excluded
     and whose mapping consists of two code points
     is associated, in the resulting map,
     with the pair of those two code points.")
   (xdoc::p
    "If two code points had the same mapping,
     only one of them would end up in the result.
     That never happens;
     we check it by comparing the size of the result
     with the number of code points that qualify:
     see @(tsee primary-composite-count).")
   (xdoc::p
    "Surrogates have no mappings,
     so the test that the code point is a scalar value
     never fails on the tables;
     it is there so that the type of the result
     does not depend on that."))
  (b* ((map (composition-map-fix map))
       ((when (endp cps)) map)
       (cp (code-point-fix (car cps)))
       (mapping (decomposition-map-lookup cp mappings))
       (map (if (and (equal (len mapping) 2)
                     (scalar-value-p cp)
                     (not (code-point-in-ranges-p cp exclusions)))
                (tmap::update (code-point-pair (first mapping)
                                                  (second mapping))
                                 cp
                                 map)
              map)))
    (primary-composites (cdr cps) mappings exclusions map))
  :hooks nil
  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable len))))

;;;;;;;;;;;;;;;;;;;;

(define primary-composite-count ((cps code-point-listp)
                                 (mappings decomposition-mapp)
                                 (exclusions range-listp)
                                 (count natp))
  :returns (new-count natp
                      :rule-classes (:rewrite :type-prescription)
                      :hints (("Goal" :induct t :in-theory (enable nfix))))
  :short "Add to a number the number of primary composites,
          among the code points of a list,
          whose mappings consist of two code points."
  (b* ((count (lnfix count))
       ((when (endp cps)) count)
       (cp (code-point-fix (car cps)))
       (mapping (decomposition-map-lookup cp mappings))
       (count (if (and (equal (len mapping) 2)
                       (scalar-value-p cp)
                       (not (code-point-in-ranges-p cp exclusions)))
                  (+ 1 count)
                count)))
    (primary-composite-count (cdr cps) mappings exclusions count))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection composition-tables
  :short "The tables of the pairs that compose, for each version."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each table we check that it has the type of the composition maps,
     and that no two primary composites have the same mapping.")
   (xdoc::p
    "The tables are defined with @(tsee defconsts), not @(tsee defconst):
     they are computed when this book is certified
     and kept in its certificate,
     so they are not computed again each time the book is included."))

  ;; Unicode 16.0.0:

  (local (comp t))

  (defconsts *composition-v16.0.0*
    (primary-composites (all-code-points)
                        *canonical-decomposition-mapping-v16.0.0*
                        *full-composition-exclusion-v16.0.0*
                        (tmap::empty)))

  (assert-event
   (and (composition-mapp *composition-v16.0.0*)
        (equal (tmap::size *composition-v16.0.0*)
               (primary-composite-count
                (all-code-points)
                *canonical-decomposition-mapping-v16.0.0*
                *full-composition-exclusion-v16.0.0*
                0))))

  ;; Unicode 17.0.0:

  (defconsts *composition-v17.0.0*
    (primary-composites (all-code-points)
                        *canonical-decomposition-mapping-v17.0.0*
                        *full-composition-exclusion-v17.0.0*
                        (tmap::empty)))

  (assert-event
   (and (composition-mapp *composition-v17.0.0*)
        (equal (tmap::size *composition-v17.0.0*)
               (primary-composite-count
                (all-code-points)
                *canonical-decomposition-mapping-v17.0.0*
                *full-composition-exclusion-v17.0.0*
                0))))

  ;; Unicode 18.0.0:

  (defconsts *composition-v18.0.0*
    (primary-composites (all-code-points)
                        *canonical-decomposition-mapping-v18.0.0*
                        *full-composition-exclusion-v18.0.0*
                        (tmap::empty)))

  (assert-event
   (and (composition-mapp *composition-v18.0.0*)
        (equal (tmap::size *composition-v18.0.0*)
               (primary-composite-count
                (all-code-points)
                *canonical-decomposition-mapping-v18.0.0*
                *full-composition-exclusion-v18.0.0*
                0)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define canonical-compositions ((ver versionp))
  :returns (map composition-mapp)
  :short "The map from pairs of code points
          to the primary composites they compose to,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The map does not have the pairs
     that compose to precomposed Hangul syllables."))
  (version-case ver
                :v16.0.0 *composition-v16.0.0*
                :v17.0.0 *composition-v17.0.0*
                :v18.0.0 *composition-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define composition ((first code-point-p)
                     (second code-point-p)
                     (ver versionp))
  :returns (composite? scalar-value-option-p)
  :short "The code point, if any, that two code points compose to,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the precomposed Hangul syllable
     or the primary composite
     that is canonically equivalent to the two code points in this order;
     it is @('nil') if there is none."))
  (or (hangul-composition first second)
      (composition-map-lookup first second (canonical-compositions ver)))
  :hooks (:fix)

  ///

  (defrule scalar-value-p-of-composition
    (implies (composition first second ver)
             (scalar-value-p (composition first second ver)))
    :disable composition)

  (defrule code-point-p-of-composition
    (implies (composition first second ver)
             (code-point-p (composition first second ver)))
    :disable composition))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection composition-of-decomposition-mapping
  :short "Composing the canonical decomposition mapping
          of a primary composite, or of a precomposed Hangul syllable,
          gives that code point back."
  :long
  (xdoc::topstring
   (xdoc::p
    "This holds for the code points
     whose canonical decomposition mappings consist of two code points
     and that do not have the @('Full_Composition_Exclusion') property.
     For the precomposed Hangul syllables it is a theorem about arithmetic:
     see @(see hangul-theorems).
     For the other code points
     we prove it by checking it on every code point, for each version."))

  (local
   (define pair-ok ((cp code-point-p)
                    (mappings decomposition-mapp)
                    (exclusions range-listp)
                    (map composition-mapp))
     :returns (yes/no booleanp)
     (b* ((mapping (decomposition-map-lookup cp mappings)))
       (or (not (equal (len mapping) 2))
           (code-point-in-ranges-p cp exclusions)
           (and (not (hangul-composition (first mapping) (second mapping)))
                (equal (composition-map-lookup (first mapping)
                                               (second mapping)
                                               map)
                       (code-point-fix cp)))))
     :guard-hints (("Goal" :in-theory (enable len)))))

  (local
   (std::deflist pair-ok-listp (x mappings exclusions map)
     :guard (and (code-point-listp x)
                 (decomposition-mapp mappings)
                 (range-listp exclusions)
                 (composition-mapp map))
     (pair-ok x mappings exclusions map)))

  (local (comp t))

  (defrulel pair-ok-listp-of-all-code-points
    (pair-ok-listp (all-code-points)
                   (canonical-mappings ver)
                   (full-composition-exclusion-ranges ver)
                   (canonical-compositions ver))
    :enable (canonical-mappings
             full-composition-exclusion-ranges
             canonical-compositions
             (:e all-code-points))
    :disable pair-ok-listp-of-cons)

  (defruled composition-of-canonical-mapping
    (b* ((mapping (decomposition-map-lookup cp (canonical-mappings ver))))
      (implies (and (equal (len mapping) 2)
                    (not (full-composition-exclusion-p cp ver)))
               (equal (composition (first mapping) (second mapping) ver)
                      (code-point-fix cp))))
    :enable (composition
             full-composition-exclusion-p
             pair-ok)
    :use (:instance pair-ok-when-member-equal-of-pair-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (mappings (canonical-mappings ver))
                    (exclusions (full-composition-exclusion-ranges ver))
                    (map (canonical-compositions ver))))

  (defrule composition-of-decomposition-mapping
    (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
      (implies (and canonical
                    (equal (len mapping) 2)
                    (not (full-composition-exclusion-p cp ver)))
               (equal (composition (first mapping) (second mapping) ver)
                      (code-point-fix cp))))
    :enable (decomposition-mapping
             composition
             composition-of-canonical-mapping
             hangul-composition-of-hangul-syllable-decomposition-mapping)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-mapping-of-composition
  :short "If two code points compose,
          they are the canonical decomposition mapping
          of the code point they compose to."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the converse of
     @(see composition-of-decomposition-mapping).
     Together they say that composing two code points
     and taking the canonical decomposition mapping of a code point
     are inverses of each other,
     on the pairs that compose
     and on the primary composites and precomposed Hangul syllables.")
   (xdoc::p
    "For the pairs in the table,
     this is a property of the way the table is built:
     @(tsee primary-composites) only adds a pair
     that is the mapping of the code point that it adds it with.
     We prove that by induction,
     and we check, by evaluation, for each version,
     that the table is the result of @(tsee primary-composites)."))

  ;; A pair that is in a map of compositions
  ;; is the mapping of the code point it is associated with there,
  ;; and that code point is not excluded:

  (local
   (define entry-ok ((pair code-point-pair-p)
                     (map composition-mapp)
                     (mappings decomposition-mapp)
                     (exclusions range-listp))
     :returns (yes/no booleanp)
     (b* (((mv in? cp) (tmap::lookup? (code-point-pair-fix pair)
                                         (composition-map-fix map))))
       (or (not in?)
           (and (equal (decomposition-map-lookup cp mappings)
                       (list (code-point-pair->first pair)
                             (code-point-pair->second pair)))
                (not (code-point-in-ranges-p cp exclusions)))))
     :hooks nil))

  (defrulel equal-of-list-of-two-when-len-2
    (implies (and (scalar-value-listp x)
                  (equal (len x) 2))
             (equal (equal x (list a b))
                    (and (equal (first x) a)
                         (equal (second x) b))))
    :expand ((len x)
             (len (cdr x))
             (len (cddr x))))

  (defrulel entry-ok-of-primary-composites
    (implies (entry-ok pair map mappings exclusions)
             (entry-ok pair
                       (primary-composites cps mappings exclusions map)
                       mappings
                       exclusions))
    :induct (primary-composites cps mappings exclusions map)
    :enable (entry-ok primary-composites))

  (defruledl canonical-compositions-is-primary-composites
    (equal (canonical-compositions ver)
           (primary-composites (all-code-points)
                               (canonical-mappings ver)
                               (full-composition-exclusion-ranges ver)
                               (tmap::empty)))
    :enable (canonical-compositions
             canonical-mappings
             full-composition-exclusion-ranges
             (:e all-code-points)
             (:e tmap::empty))
    :disable primary-composites)

  ;; No precomposed Hangul syllable is in the table of the canonical mappings,
  ;; or has the Full_Composition_Exclusion property.
  ;; We check both on every code point, for each version.

  (local
   (define syllable-ok ((cp code-point-p)
                        (mappings decomposition-mapp)
                        (exclusions range-listp))
     :returns (yes/no booleanp)
     (or (not (hangul-syllable-p cp))
         (and (not (decomposition-map-lookup cp mappings))
              (not (code-point-in-ranges-p cp exclusions))))
     :hooks nil))

  (local
   (std::deflist syllable-ok-listp (x mappings exclusions)
     :guard (and (code-point-listp x)
                 (decomposition-mapp mappings)
                 (range-listp exclusions))
     (syllable-ok x mappings exclusions)))

  (local (comp t))

  (defrulel syllable-ok-listp-of-all-code-points
    (syllable-ok-listp (all-code-points)
                       (canonical-mappings ver)
                       (full-composition-exclusion-ranges ver))
    :enable (canonical-mappings
             full-composition-exclusion-ranges
             (:e all-code-points))
    :disable syllable-ok-listp-of-cons)

  (defrulel no-canonical-mapping-or-exclusion-when-hangul-syllable-p
    (implies (hangul-syllable-p cp)
             (and (equal (decomposition-map-lookup cp (canonical-mappings ver))
                         nil)
                  (not (full-composition-exclusion-p cp ver))))
    :enable (syllable-ok
             full-composition-exclusion-p)
    :use (:instance syllable-ok-when-member-equal-of-syllable-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (mappings (canonical-mappings ver))
                    (exclusions (full-composition-exclusion-ranges ver))))

  ;; So a pair in the table of the canonical compositions
  ;; is the canonical mapping of the code point it is associated with,
  ;; which is neither excluded nor a precomposed Hangul syllable:

  (defrulel entry-ok-of-empty
    (entry-ok pair (tmap::empty) mappings exclusions)
    :enable entry-ok)

  (defruledl entry-ok-of-canonical-compositions
    (entry-ok pair
              (canonical-compositions ver)
              (canonical-mappings ver)
              (full-composition-exclusion-ranges ver))
    :enable canonical-compositions-is-primary-composites)

  (defruled canonical-mapping-of-composition-map-lookup
    (b* ((cp (composition-map-lookup first
                                     second
                                     (canonical-compositions ver))))
      (implies cp
               (and (equal (decomposition-map-lookup cp
                                                     (canonical-mappings ver))
                           (list (code-point-fix first)
                                 (code-point-fix second)))
                    (not (full-composition-exclusion-p cp ver))
                    (not (hangul-syllable-p cp)))))
    :enable (composition-map-lookup
             entry-ok
             full-composition-exclusion-p)
    :use (:instance entry-ok-of-canonical-compositions
                    (pair (code-point-pair first second))))

  (defrule decomposition-mapping-of-composition
    (b* ((cp (composition first second ver))
         ((mv canonical mapping) (decomposition-mapping cp ver)))
      (implies cp
               (and canonical
                    (equal mapping
                           (list (code-point-fix first)
                                 (code-point-fix second)))
                    (not (full-composition-exclusion-p cp ver)))))
    :enable (composition
             decomposition-mapping
             canonical-mapping-of-composition-map-lookup))

  ;; A consequence, used for the code points below #xA0:
  ;; two code points do not compose if the second one is below #x300.
  ;; We check, on every code point, for each version,
  ;; that the second code point of a canonical mapping of two code points
  ;; is not below #x300;
  ;; the vowels and the trailing consonants of Hangul are not either.

  (defrulel rationalp-when-code-point-p
    (implies (code-point-p x)
             (rationalp x))
    :enable code-point-p)

  (local
   (define second-ok ((cp code-point-p) (mappings decomposition-mapp))
     :returns (yes/no booleanp)
     (b* ((mapping (decomposition-map-lookup cp mappings)))
       (or (not (equal (len mapping) 2))
           (<= #x300 (code-point-fix (second mapping)))))
     :hooks nil
     :guard-hints (("Goal" :in-theory (enable len)))))

  (local
   (std::deflist second-ok-listp (x mappings)
     :guard (and (code-point-listp x)
                 (decomposition-mapp mappings))
     (second-ok x mappings)))

  (local (comp t))

  (defrulel second-ok-listp-of-all-code-points
    (second-ok-listp (all-code-points) (canonical-mappings ver))
    :enable (canonical-mappings
             (:e all-code-points))
    :disable second-ok-listp-of-cons)

  (defruled composition-when-second-below-300
    (implies (< (code-point-fix second) #x300)
             (equal (composition first second ver)
                    nil))
    :enable (composition
             hangul-composition-when-not-hangul-v-p-and-not-hangul-t-p
             hangul-v-p
             hangul-t-p
             code-point-fix
             second-ok
             canonical-mapping-of-composition-map-lookup)
    :use (:instance second-ok-when-member-equal-of-second-ok-listp
                    (acl2::a (composition-map-lookup
                              first
                              second
                              (canonical-compositions ver)))
                    (x (all-code-points))
                    (mappings (canonical-mappings ver))))

  ;; Another consequence, used for the identifiers
  ;; that start with a dollar sign (U+0024) or an underscore (U+005F):
  ;; neither of these two code points
  ;; composes with any code point after it.
  ;; We check, on every code point, for each version,
  ;; that the first code point of a canonical mapping of two code points
  ;; is neither of them;
  ;; the leading consonants and the LV syllables of Hangul are not either.

  (local
   (define first-ok ((cp code-point-p) (mappings decomposition-mapp))
     :returns (yes/no booleanp)
     (b* ((mapping (decomposition-map-lookup cp mappings)))
       (or (not (equal (len mapping) 2))
           (not (member (code-point-fix (first mapping))
                        '(#x24 #x5F)))))
     :hooks nil
     :guard-hints (("Goal" :in-theory (enable len)))))

  (local
   (std::deflist first-ok-listp (x mappings)
     :guard (and (code-point-listp x)
                 (decomposition-mapp mappings))
     (first-ok x mappings)))

  (local (comp t))

  (defrulel first-ok-listp-of-all-code-points
    (first-ok-listp (all-code-points) (canonical-mappings ver))
    :enable (canonical-mappings
             (:e all-code-points))
    :disable first-ok-listp-of-cons)

  (defruled composition-of-dollar-sign
    (equal (composition #x24 second ver)
           nil)
    :enable (composition
             hangul-composition
             first-ok
             canonical-mapping-of-composition-map-lookup)
    :use (:instance first-ok-when-member-equal-of-first-ok-listp
                    (acl2::a (composition-map-lookup
                              #x24
                              second
                              (canonical-compositions ver)))
                    (x (all-code-points))
                    (mappings (canonical-mappings ver))))

  (defruled composition-of-underscore
    (equal (composition #x5F second ver)
           nil)
    :enable (composition
             hangul-composition
             first-ok
             canonical-mapping-of-composition-map-lookup)
    :use (:instance first-ok-when-member-equal-of-first-ok-listp
                    (acl2::a (composition-map-lookup
                              #x5F
                              second
                              (canonical-compositions ver)))
                    (x (all-code-points))
                    (mappings (canonical-mappings ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-of-composition
  :short "The decomposition of the code point that two code points compose to
          is the decomposition of the first one
          followed by the decomposition of the second one."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two code points are
     the canonical decomposition mapping of their composite
     (see @(see decomposition-mapping-of-composition)),
     and the decomposition of a code point
     is the decomposition of its mapping
     (see @(see decomposition-of-decomposition-mapping)).
     This holds for the canonical decompositions
     and for the compatibility decompositions."))

  (defrule decomposition-of-composition
    (implies (composition first second ver)
             (equal (decomposition (composition first second ver) compat ver)
                    (append (decomposition first compat ver)
                            (decomposition second compat ver))))
    :enable (decomposition-when-decomposition-mapping
             decompose)))
