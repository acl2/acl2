; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "grapheme-clusters")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

; These rules replace a value of Grapheme_Cluster_Break whose kind is known
; with a constant, where the proofs below need the value itself.
(local (in-theory (disable grapheme-cluster-break-fix-when-cr
                           grapheme-cluster-break-fix-when-lf
                           grapheme-cluster-break-fix-when-control
                           grapheme-cluster-break-fix-when-extend
                           grapheme-cluster-break-fix-when-zwj
                           grapheme-cluster-break-fix-when-regional-indicator
                           grapheme-cluster-break-fix-when-prepend
                           grapheme-cluster-break-fix-when-spacing-mark
                           grapheme-cluster-break-fix-when-l
                           grapheme-cluster-break-fix-when-v
                           grapheme-cluster-break-fix-when-t
                           grapheme-cluster-break-fix-when-lv
                           grapheme-cluster-break-fix-when-lvt
                           grapheme-cluster-break-fix-when-other)))

; With the constructors of these two values not evaluated,
; an equality with one of them is rewritten to a condition on the kind.
(local (in-theory (disable (:e grapheme-cluster-break-extend)
                           (:e grapheme-cluster-break-regional-indicator))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-cluster-states
  :parents (grapheme-cluster-boundaries)
  :short "The rules for the boundaries of grapheme clusters
          as a state machine."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules of [UAX #29, Section 3.1.1] decide a position in a text
     from the code point after it and the code points before it
     (see @(tsee grapheme-boundary-rule-at)).
     Three of them look back over any number of code points:
     rule GB9c over a conjunct,
     rule GB11 over the @('Extend') characters
     that follow an @('Extended_Pictographic') character,
     and rules GB12 and GB13 over the regional indicators.
     But what the rules use of the code points before a position
     is one of finitely many states:
     see @(tsee grapheme-break-state).
     The state at a position is computed from the state
     at the position before it and the code point between the two
     (see @(tsee grapheme-break-state-next)),
     and the state at a position and the code point after it
     decide whether there is a boundary there
     (see @(tsee grapheme-break-state-breaks-p)).
     So the boundaries of a text are found in one pass over it,
     without looking back:
     see @(tsee grapheme-clusters-from-state).
     [UAX #29, Section 6.3] says that the rules
     can be turned into such a state machine.")
   (xdoc::p
    "The rules, and so the states, use three properties of a code point:
     see @(tsee grapheme-break-class).")
   (xdoc::p
    "The theorems in @(see grapheme-cluster-states-theorems)
     say that the state machine decides the boundaries
     and gives the clusters of the rules,
     for the extended and the legacy grapheme clusters.
     The proof that the regular expressions of [UAX #29, Table 1b]
     determine the clusters of the rules
     goes through the state machine:
     see @(see grapheme-cluster-regex-equivalence)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod grapheme-break-class
  :short "Fixtype of what the rules for the boundaries of grapheme clusters
          use of a code point."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules of [UAX #29, Section 3.1.1],
     and the regular expressions of [UAX #29, Tables 1b and 1c],
     use three properties of a code point:
     its @('Grapheme_Cluster_Break')
     (see @(see grapheme-cluster-break-property)),
     its @('Indic_Conjunct_Break')
     (see @(see indic-conjunct-break-property)),
     and whether it has the @('Extended_Pictographic') property
     (see @(tsee extended-pictographic-p)).
     A value of this type has the three;
     we call it the class of the code point.
     Two code points of the same class
     are the same for the rules and for the regular expressions.
     See @(tsee grapheme-break-classes)
     for the classes that code points have."))
  ((cluster-break grapheme-cluster-break)
   (conjunct-break indic-conjunct-break)
   (pictographic bool))
  :pred grapheme-break-class-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist grapheme-break-class-list
  :short "Fixtype of lists of classes of code points
          for the boundaries of grapheme clusters."
  :elt-type grapheme-break-class
  :true-listp t
  :elementp-of-nil nil
  :pred grapheme-break-class-listp)

;;;;;;;;;;;;;;;;;;;;

(define code-point-grapheme-break-class ((cp code-point-p) (ver versionp))
  :returns (class grapheme-break-class-p)
  :short "The class of a code point
          for the boundaries of grapheme clusters,
          in a version of Unicode."
  (make-grapheme-break-class
   :cluster-break (code-point-grapheme-cluster-break cp ver)
   :conjunct-break (code-point-indic-conjunct-break cp ver)
   :pictographic (extended-pictographic-p cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-break-classes ((ver versionp))
  :returns (classes grapheme-break-class-listp)
  :short "The classes that code points have
          for the boundaries of grapheme clusters,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The three properties of a class have 14, 4 and 2 values,
     so there are 112 combinations of them.
     In Unicode 16.0.0 and 17.0.0, code points have 18 of them:")
   (xdoc::ul
    (xdoc::li
     "Each value of @('Grapheme_Cluster_Break') other than @('ZWJ'),
      with @('Indic_Conjunct_Break') @('None')
      and without @('Extended_Pictographic'): 13 classes.")
    (xdoc::li
     "@('ZWJ') with @('Indic_Conjunct_Break') @('Extend'):
      U+200D ZERO WIDTH JOINER.")
    (xdoc::li
     "@('Other') with @('Extended_Pictographic'):
      the pictographs, such as U+00A9 COPYRIGHT SIGN.")
    (xdoc::li
     "@('Other') with @('Indic_Conjunct_Break') @('Consonant'):
      the consonants of the conjuncts,
      such as U+0915 DEVANAGARI LETTER KA.")
    (xdoc::li
     "@('Extend') with @('Indic_Conjunct_Break') @('Extend'),
      such as U+0300 COMBINING GRAVE ACCENT.")
    (xdoc::li
     "@('Extend') with @('Indic_Conjunct_Break') @('Linker'):
      the viramas of the conjuncts,
      such as U+094D DEVANAGARI SIGN VIRAMA."))
   (xdoc::p
    "Unicode 18.0.0 adds a class:
     @('Other') with @('Indic_Conjunct_Break') @('Linker'),
     which three code points have:
     U+1CF5 VEDIC SIGN JIHVAMULIYA,
     U+1CF6 VEDIC SIGN UPADHMANIYA
     and U+11A3A ZANABAZAR SQUARE CLUSTER-INITIAL LETTER RA.")
   (xdoc::p
    "The theorem @('grapheme-break-class-is-one-of-grapheme-break-classes')
     says that the class of every code point is in the list;
     it is proved by checking every code point, for each version.
     So, for example, a code point with @('Extended_Pictographic')
     has the @('Grapheme_Cluster_Break') @('Other'),
     and a code point whose @('Indic_Conjunct_Break') is @('Extend')
     has the @('Grapheme_Cluster_Break') @('Extend') or @('ZWJ').
     The tests in @('tests/grapheme-cluster-states.lisp') check
     that some code point has each class of the list."))
  (b* ((none (indic-conjunct-break-none))
       (classes
        (list
         (grapheme-break-class (grapheme-cluster-break-cr) none nil)
         (grapheme-break-class (grapheme-cluster-break-lf) none nil)
         (grapheme-break-class (grapheme-cluster-break-control) none nil)
         (grapheme-break-class (grapheme-cluster-break-extend) none nil)
         (grapheme-break-class (grapheme-cluster-break-regional-indicator)
                               none
                               nil)
         (grapheme-break-class (grapheme-cluster-break-prepend) none nil)
         (grapheme-break-class (grapheme-cluster-break-spacing-mark) none nil)
         (grapheme-break-class (grapheme-cluster-break-l) none nil)
         (grapheme-break-class (grapheme-cluster-break-v) none nil)
         (grapheme-break-class (grapheme-cluster-break-t) none nil)
         (grapheme-break-class (grapheme-cluster-break-lv) none nil)
         (grapheme-break-class (grapheme-cluster-break-lvt) none nil)
         (grapheme-break-class (grapheme-cluster-break-other) none nil)
         (grapheme-break-class (grapheme-cluster-break-zwj)
                               (indic-conjunct-break-extend)
                               nil)
         (grapheme-break-class (grapheme-cluster-break-other) none t)
         (grapheme-break-class (grapheme-cluster-break-other)
                               (indic-conjunct-break-consonant)
                               nil)
         (grapheme-break-class (grapheme-cluster-break-extend)
                               (indic-conjunct-break-extend)
                               nil)
         (grapheme-break-class (grapheme-cluster-break-extend)
                               (indic-conjunct-break-linker)
                               nil))))
    (version-case
     ver
     :v16.0.0 classes
     :v17.0.0 classes
     :v18.0.0 (cons (grapheme-break-class (grapheme-cluster-break-other)
                                          (indic-conjunct-break-linker)
                                          nil)
                    classes)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(local
 (define class-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (and (member-equal (code-point-grapheme-break-class cp ver)
                      (grapheme-break-classes ver))
        t)))

(local
 (std::deflist class-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (class-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel class-ok-listp-of-all-code-points
  (class-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable class-ok-listp-of-cons)

(defrule grapheme-break-class-is-one-of-grapheme-break-classes
  (member-equal (code-point-grapheme-break-class cp ver)
                (grapheme-break-classes ver))
  :enable class-ok
  :use (:instance class-ok-when-member-equal-of-class-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod grapheme-break-state
  :short "Fixtype of what the rules for the boundaries of grapheme clusters
          use of the code points before a position."
  :long
  (xdoc::topstring
   (xdoc::p
    "A state has six components:")
   (xdoc::ul
    (xdoc::li
     "@('last') is the @('Grapheme_Cluster_Break')
      of the code point just before the position.
      Rules GB3 to GB9b use it.")
    (xdoc::li
     "@('consonant') says whether the code points before the position
      end with a code point whose @('Indic_Conjunct_Break')
      is @('Consonant') followed by any number of code points
      for which it is @('Extend') or @('Linker').
      This is the start of the left side of rule GB9c
      of Unicode 16.0.0 and 17.0.0;
      it is @('nil') in Unicode 18.0.0, whose rule GB9c does not use it.")
    (xdoc::li
     "@('linked') says whether the code points before the position
      match the left side of rule GB9c
      (see @(tsee gb9c-left-context-p)).")
    (xdoc::li
     "@('pictographic') says whether the code points before the position
      end with an @('Extended_Pictographic') code point
      followed by any number of code points
      whose @('Grapheme_Cluster_Break') is @('Extend')
      (see @(tsee gb11-pictographic-before-p)).")
    (xdoc::li
     "@('joiner') says whether the code points before the position
      match the left side of rule GB11:
      the code point just before it is @('ZWJ'),
      and @('pictographic') holds before that code point.")
    (xdoc::li
     "@('indicators-odd') says whether the number of regional indicators
      just before the position is odd
      (see @(tsee regional-indicators-before)).
      Rules GB12 and GB13 use it."))
   (xdoc::p
    "See @(tsee grapheme-break-state-at)
     for the state at a position of a text."))
  ((last grapheme-cluster-break)
   (consonant bool)
   (linked bool)
   (pictographic bool)
   (joiner bool)
   (indicators-odd bool))
  :pred grapheme-break-state-p)

;;;;;;;;;;;;;;;;;;;;

(define grapheme-break-state-start ()
  :returns (st grapheme-break-state-p)
  :short "The state at the start of a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is no code point before the start,
     so the five flags are @('nil').
     The component @('last') is @('Control'):
     a text that is not empty has a boundary at its start (rule GB1),
     as it has one after a @('Control') (rule GB4)."))
  (make-grapheme-break-state :last (grapheme-cluster-break-control)
                             :consonant nil
                             :linked nil
                             :pictographic nil
                             :joiner nil
                             :indicators-odd nil))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-break-state-next ((st grapheme-break-state-p)
                                   (class grapheme-break-class-p)
                                   (ver versionp))
  :returns (new-st grapheme-break-state-p)
  :short "The state after a code point,
          from the state before it and the class of the code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each component of the new state follows the function
     that looks back for it:
     @(tsee gb9c-conjunct-before-p) with and without a linker
     for @('consonant') and @('linked')
     in Unicode 16.0.0 and 17.0.0,
     @(tsee gb9c-linker-before-p) for @('linked') in Unicode 18.0.0,
     @(tsee gb11-pictographic-before-p) for @('pictographic')
     and @('joiner'),
     and @(tsee regional-indicators-before) for @('indicators-odd')."))
  (b* (((grapheme-break-state st))
       ((grapheme-break-class class))
       (gcb (grapheme-cluster-break-kind class.cluster-break))
       (incb (indic-conjunct-break-kind class.conjunct-break))
       (consonant-16 (case incb
                       (:extend st.consonant)
                       (:linker st.consonant)
                       (:consonant t)
                       (otherwise nil)))
       (linked-16 (case incb
                    (:extend st.linked)
                    (:linker st.consonant)
                    (otherwise nil)))
       (linked-18 (case incb
                    (:extend st.linked)
                    (:linker t)
                    (otherwise nil))))
    (make-grapheme-break-state
     :last class.cluster-break
     :consonant (version-case ver
                              :v16.0.0 consonant-16
                              :v17.0.0 consonant-16
                              :v18.0.0 nil)
     :linked (version-case ver
                           :v16.0.0 linked-16
                           :v17.0.0 linked-16
                           :v18.0.0 linked-18)
     :pictographic (if (eq gcb :extend)
                       st.pictographic
                     class.pictographic)
     :joiner (and (eq gcb :zwj)
                  st.pictographic)
     :indicators-odd (and (eq gcb :regional-indicator)
                          (not st.indicators-odd))))
  :hooks (:fix)

  ///

  (defrule grapheme-break-state->last-of-grapheme-break-state-next
    (equal (grapheme-break-state->last
            (grapheme-break-state-next st class ver))
           (grapheme-break-class->cluster-break class))))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-break-state-at ((before code-point-listp) (ver versionp))
  :returns (st grapheme-break-state-p)
  :short "The state at a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is given by the code points before it,
     in reverse order, so that the nearest one is first,
     as in @(tsee grapheme-boundary-rule-at).
     The state is the state at the start of the text
     if there is no code point before the position,
     and otherwise the state after the nearest code point,
     from the state before that code point."))
  (if (endp before)
      (grapheme-break-state-start)
    (grapheme-break-state-next
     (grapheme-break-state-at (cdr before) ver)
     (code-point-grapheme-break-class (car before) ver)
     ver))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-break-state-breaks-p ((st grapheme-break-state-p)
                                       (class grapheme-break-class-p)
                                       (legacy booleanp))
  :returns (yes/no booleanp)
  :short "Check if there is a boundary of grapheme clusters at a position,
          from the state at the position
          and the class of the code point after it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conditions are those of the rules GB3 to GB13,
     in the order of @(tsee grapheme-boundary-rule-at),
     with the components of the state
     in place of the functions that look back.
     If @('legacy') is @('nil'),
     the boundary is one of the extended grapheme clusters;
     otherwise it is one of the legacy grapheme clusters,
     whose rules do not have GB9a, GB9b and GB9c
     (see @(see legacy-grapheme-cluster-boundaries)).
     Below, @('a') is the @('Grapheme_Cluster_Break')
     of the code point just before the position,
     and @('b') that of the code point just after it."))
  (b* (((grapheme-break-state st))
       ((grapheme-break-class class))
       (a (grapheme-cluster-break-kind st.last))
       (b (grapheme-cluster-break-kind class.cluster-break))
       ;; GB3
       ((when (and (eq a :cr) (eq b :lf))) nil)
       ;; GB4
       ((when (member-eq a '(:control :cr :lf))) t)
       ;; GB5
       ((when (member-eq b '(:control :cr :lf))) t)
       ;; GB6
       ((when (and (eq a :l) (member-eq b '(:l :v :lv :lvt)))) nil)
       ;; GB7
       ((when (and (member-eq a '(:lv :v)) (member-eq b '(:v :t)))) nil)
       ;; GB8
       ((when (and (member-eq a '(:lvt :t)) (eq b :t))) nil)
       ;; GB9
       ((when (member-eq b '(:extend :zwj))) nil)
       ;; GB9a
       ((when (and (not legacy) (eq b :spacing-mark))) nil)
       ;; GB9b
       ((when (and (not legacy) (eq a :prepend))) nil)
       ;; GB9c
       ((when (and (not legacy)
                   (equal class.conjunct-break
                          (indic-conjunct-break-consonant))
                   st.linked))
        nil)
       ;; GB11
       ((when (and st.joiner class.pictographic)) nil)
       ;; GB12 and GB13
       ((when (and (eq b :regional-indicator) st.indicators-odd)) nil))
    ;; GB999
    t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-clusters-from-state ((st grapheme-break-state-p)
                                      (after code-point-listp)
                                      (legacy booleanp)
                                      (ver versionp))
  :returns (clusters code-point-list-listp)
  :short "The grapheme clusters of the part of a list of code points
          that is after a position, from the state at the position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first cluster starts at the position,
     whether there is a boundary there or not,
     as in @(tsee grapheme-clusters-from).
     The clusters are the extended ones if @('legacy') is @('nil'),
     and the legacy ones otherwise.
     Each code point is looked at once:
     the state after it is computed from the state before it,
     and decides, with the next code point,
     whether a cluster ends after it.
     With the state at the start of a text
     (see @(tsee grapheme-break-state-start)),
     these are the grapheme clusters of the text:
     see @(see grapheme-cluster-states-theorems)."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       (st (grapheme-break-state-next
            st (code-point-grapheme-break-class cp ver) ver))
       (clusters (grapheme-clusters-from-state st (cdr after) legacy ver))
       ((when (or (endp clusters)
                  (grapheme-break-state-breaks-p
                   st
                   (code-point-grapheme-break-class (cadr after) ver)
                   legacy)))
        (cons (list cp) clusters)))
    (cons (cons cp (car clusters))
          (cdr clusters)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule consp-of-grapheme-clusters-from-state
    (equal (consp (grapheme-clusters-from-state st after legacy ver))
           (consp after))
    :induct t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-cluster-states-theorems
  :short "The state machine decides the boundaries
          and gives the clusters of the rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each component of the state at a position
     is what the rules look back for
     (see @(tsee grapheme-break-state)).
     So the state at a position and the class of the code point after it
     decide whether there is a boundary there,
     as the rules do, for the extended and for the legacy clusters;
     this holds at the start of a text too.
     The clusters that @(tsee grapheme-clusters-from-state) finds
     are those of @(tsee grapheme-clusters-from)
     and of @(tsee legacy-grapheme-clusters-from),
     and the grapheme clusters of a text
     are those found from the state at the start of a text.")
   (xdoc::p
    "The theorems that rewrite the functions of the rules
     to the state machine are disabled by default."))

  (defrule grapheme-break-state->last-of-grapheme-break-state-at
    (equal (grapheme-break-state->last (grapheme-break-state-at before ver))
           (if (consp before)
               (code-point-grapheme-cluster-break (car before) ver)
             (grapheme-cluster-break-control)))
    :expand (grapheme-break-state-at before ver)
    :enable (grapheme-break-state-start
             code-point-grapheme-break-class))

  (defrule grapheme-break-state->consonant-of-grapheme-break-state-at
    (equal (grapheme-break-state->consonant
            (grapheme-break-state-at before ver))
           (and (not (equal (version-kind ver) :v18.0.0))
                (gb9c-conjunct-before-p before t ver)))
    :induct (len before)
    :enable (grapheme-break-state-at
             grapheme-break-state-next
             grapheme-break-state-start
             code-point-grapheme-break-class
             gb9c-conjunct-before-p
             len))

  (defrule grapheme-break-state->linked-of-grapheme-break-state-at
    (equal (grapheme-break-state->linked (grapheme-break-state-at before ver))
           (gb9c-left-context-p before ver))
    :induct (len before)
    :enable (grapheme-break-state-at
             grapheme-break-state-next
             grapheme-break-state-start
             code-point-grapheme-break-class
             gb9c-left-context-p
             gb9c-conjunct-before-p
             gb9c-linker-before-p
             len))

  (defrule grapheme-break-state->pictographic-of-grapheme-break-state-at
    (equal (grapheme-break-state->pictographic
            (grapheme-break-state-at before ver))
           (gb11-pictographic-before-p before ver))
    :induct (len before)
    :enable (grapheme-break-state-at
             grapheme-break-state-next
             grapheme-break-state-start
             code-point-grapheme-break-class
             gb11-pictographic-before-p
             len))

  (defrule grapheme-break-state->joiner-of-grapheme-break-state-at
    (equal (grapheme-break-state->joiner (grapheme-break-state-at before ver))
           (and (consp before)
                (equal (grapheme-cluster-break-kind
                        (code-point-grapheme-cluster-break (car before) ver))
                       :zwj)
                (gb11-pictographic-before-p (cdr before) ver)))
    :expand (grapheme-break-state-at before ver)
    :enable (grapheme-break-state-next
             grapheme-break-state-start
             code-point-grapheme-break-class))

  (defrulel oddp-of-1+
    (implies (natp n)
             (equal (oddp (+ 1 n))
                    (not (oddp n))))
    :enable (oddp natp)
    :use (:instance acl2::evenp-of-+-of--1 (x (+ 1 n)))
    :disable acl2::evenp-of-+-of--1
    :prep-books
    ((include-book "kestrel/arithmetic-light/even-and-odd" :dir :system)))

  (defrule grapheme-break-state->indicators-odd-of-grapheme-break-state-at
    (equal (grapheme-break-state->indicators-odd
            (grapheme-break-state-at before ver))
           (oddp (regional-indicators-before before ver)))
    :induct (len before)
    :enable (grapheme-break-state-at
             grapheme-break-state-next
             grapheme-break-state-start
             code-point-grapheme-break-class
             regional-indicators-before
             len))

  (defruled grapheme-boundary-p-in-terms-of-grapheme-break-state
    (implies (consp after)
             (equal (grapheme-boundary-p before after ver)
                    (grapheme-break-state-breaks-p
                     (grapheme-break-state-at before ver)
                     (code-point-grapheme-break-class (car after) ver)
                     nil)))
    :enable (grapheme-boundary-p
             grapheme-boundary-rule-at
             grapheme-boundary-rule-breaks-p
             grapheme-break-state-breaks-p
             code-point-grapheme-break-class))

  (defruled legacy-grapheme-boundary-p-in-terms-of-grapheme-break-state
    (implies (consp after)
             (equal (legacy-grapheme-boundary-p before after ver)
                    (grapheme-break-state-breaks-p
                     (grapheme-break-state-at before ver)
                     (code-point-grapheme-break-class (car after) ver)
                     t)))
    :enable (legacy-grapheme-boundary-p
             legacy-grapheme-boundary-rule-at
             grapheme-boundary-rule-breaks-p
             grapheme-break-state-breaks-p
             code-point-grapheme-break-class))

  (defruled grapheme-clusters-from-in-terms-of-grapheme-break-state
    (equal (grapheme-clusters-from before after ver)
           (grapheme-clusters-from-state (grapheme-break-state-at before ver)
                                         after
                                         nil
                                         ver))
    :induct (grapheme-clusters-from before after ver)
    :enable (grapheme-clusters-from
             grapheme-clusters-from-state
             grapheme-break-state-at
             grapheme-boundary-p-in-terms-of-grapheme-break-state)
    :disable grapheme-clusters-from-in-terms-of-grapheme-pieces)

  (defruled legacy-grapheme-clusters-from-in-terms-of-grapheme-break-state
    (equal (legacy-grapheme-clusters-from before after ver)
           (grapheme-clusters-from-state (grapheme-break-state-at before ver)
                                         after
                                         t
                                         ver))
    :induct (legacy-grapheme-clusters-from before after ver)
    :enable (legacy-grapheme-clusters-from
             grapheme-clusters-from-state
             grapheme-break-state-at
             legacy-grapheme-boundary-p-in-terms-of-grapheme-break-state))

  (defruled grapheme-clusters-in-terms-of-grapheme-break-state
    (equal (grapheme-clusters cps ver)
           (grapheme-clusters-from-state (grapheme-break-state-start)
                                         cps
                                         nil
                                         ver))
    :enable (grapheme-clusters
             grapheme-clusters-from-in-terms-of-grapheme-break-state
             grapheme-break-state-at)
    :disable (grapheme-clusters-in-terms-of-grapheme-pieces
              grapheme-clusters-from-in-terms-of-grapheme-pieces))

  (defruled legacy-grapheme-clusters-in-terms-of-grapheme-break-state
    (equal (legacy-grapheme-clusters cps ver)
           (grapheme-clusters-from-state (grapheme-break-state-start)
                                         cps
                                         t
                                         ver))
    :enable (legacy-grapheme-clusters
             legacy-grapheme-clusters-from-in-terms-of-grapheme-break-state
             grapheme-break-state-at)))
