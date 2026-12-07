; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "grapheme-cluster-break")
(include-book "indic-conjunct-break")
(include-book "emoji")

(include-book "std/lists/flatten" :dir :system)
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-cluster-boundaries
  :parents (unicode)
  :short "The extended grapheme clusters of a list of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "A grapheme cluster is what a reader takes as one character:
     a letter with its accents,
     a Hangul syllable made of conjoining jamo,
     an emoji with its modifiers,
     a flag made of two regional indicators,
     and so on.
     Unicode Standard Annex #29, Unicode Text Segmentation,
     which we cite as [UAX #29],
     defines the boundaries of grapheme clusters in a text
     by the rules of its Section 3.1.1,
     from the @('Grapheme_Cluster_Break') property of the characters
     (see @(see grapheme-cluster-break-property))
     and, for some rules,
     from the @('Indic_Conjunct_Break') property
     (see @(see indic-conjunct-break-property))
     and the @('Extended_Pictographic') property
     (see @(tsee extended-pictographic-p)).")
   (xdoc::p
    "The rules decide, for each position between two characters,
     whether there is a boundary there.
     A position is given here by the code points before it,
     in reverse order, so that the nearest one is first,
     and by the code points after it, in order.
     There is a boundary at the start and at the end of a text
     that is not empty (rules GB1 and GB2).
     At a position inside a text,
     the first of the rules GB3 to GB999 that applies decides:
     see @(tsee grapheme-boundary-rule-at),
     and @(tsee grapheme-boundary-rule) for the rules.
     The extended grapheme clusters are the pieces
     into which the boundaries cut the text:
     see @(tsee grapheme-clusters).")
   (xdoc::p
    "[UAX #29] defines two variants of grapheme clusters:
     the extended ones, which it recommends,
     and the legacy ones, which leave out the rules GB9a, GB9b and GB9c.
     The legacy grapheme clusters are in
     @(see legacy-grapheme-cluster-boundaries).")
   (xdoc::p
    "The same clusters are given in two other ways,
     each for the extended and for the legacy grapheme clusters.
     @(see grapheme-cluster-states) turns the rules into a state machine,
     which finds the boundaries in one pass over a text,
     and @(see grapheme-cluster-regular-expressions) has
     the regular expressions of [UAX #29, Table 1b].
     Both are proved to give the clusters of the rules.")
   (xdoc::p
    "The rules are the same in the three supported versions of Unicode,
     except rule GB9c, which Unicode 18.0.0 changes:
     see @(tsee gb9c-left-context-p).
     The data of the properties also differs between the versions.")
   (xdoc::p
    "The tests in @('tests/grapheme-break-test.lisp') check
     every line of the file @('auxiliary/GraphemeBreakTest.txt')
     of each supported version:
     for each position inside the string of a line,
     the rule here is the rule that the comment of the line gives,
     and the clusters here are the pieces between the breaks of the line."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum grapheme-boundary-rule
  :parents (grapheme-cluster-boundaries)
  :short "Fixtype of the rules of [UAX #29, Section 3.1.1]
          that decide the positions inside a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the rules GB3 to GB999, in order.
     Rules GB1 and GB2 are about the start and the end of the text,
     where there is always a boundary,
     so they are not here.
     There is no rule GB10 in the current versions of [UAX #29].
     The rules are written with the values of the properties,
     where @('RI') is @('Regional_Indicator'):")
   (xdoc::ul
    (xdoc::li "GB3: no boundary between @('CR') and @('LF').")
    (xdoc::li "GB4: a boundary after @('Control'), @('CR') or @('LF').")
    (xdoc::li "GB5: a boundary before @('Control'), @('CR') or @('LF').")
    (xdoc::li "GB6: no boundary between @('L')
               and @('L'), @('V'), @('LV') or @('LVT').")
    (xdoc::li "GB7: no boundary between @('LV') or @('V')
               and @('V') or @('T').")
    (xdoc::li "GB8: no boundary between @('LVT') or @('T') and @('T').")
    (xdoc::li "GB9: no boundary before @('Extend') or @('ZWJ').")
    (xdoc::li "GB9a: no boundary before @('SpacingMark').")
    (xdoc::li "GB9b: no boundary after @('Prepend').")
    (xdoc::li "GB9c: no boundary inside a conjunct,
               with @('Indic_Conjunct_Break'):
               see @(tsee gb9c-left-context-p).")
    (xdoc::li "GB11: no boundary between
               @('\\p{Extended_Pictographic} Extend* ZWJ')
               and @('\\p{Extended_Pictographic}').")
    (xdoc::li "GB12: no boundary between @('sot (RI RI)* RI') and @('RI'),
               where @('sot') is the start of the text:
               regional indicators are paired from the start.")
    (xdoc::li "GB13: no boundary between @('[^RI] (RI RI)* RI') and @('RI'),
               where @('[^RI]') is a code point that is not @('RI').")
    (xdoc::li "GB999: a boundary everywhere else."))
   (xdoc::p
    "So GB4, GB5 and GB999 are the rules that make a boundary:
     see @(tsee grapheme-boundary-rule-breaks-p).
     The numbers are those that the comments of
     the file @('GraphemeBreakTest.txt') use,
     where GB9a, GB9b and GB9c are 9.1, 9.2 and 9.3.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum),
     with one constructor without arguments for each rule,
     such as @('(grapheme-boundary-rule-gb9a)'),
     the recognizer @('grapheme-boundary-rule-p'),
     the fixer @('grapheme-boundary-rule-fix'),
     the function @('grapheme-boundary-rule-kind'),
     which returns the keyword of a rule, such as @(':gb9a'),
     and the macro @('grapheme-boundary-rule-case')."))
  (:gb3 ())
  (:gb4 ())
  (:gb5 ())
  (:gb6 ())
  (:gb7 ())
  (:gb8 ())
  (:gb9 ())
  (:gb9a ())
  (:gb9b ())
  (:gb9c ())
  (:gb11 ())
  (:gb12 ())
  (:gb13 ())
  (:gb999 ())
  :pred grapheme-boundary-rule-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist grapheme-boundary-rule-list
  :short "Fixtype of lists of rules for the boundaries of grapheme clusters."
  :elt-type grapheme-boundary-rule
  :true-listp t
  :elementp-of-nil nil
  :pred grapheme-boundary-rule-listp)

;;;;;;;;;;;;;;;;;;;;

(define grapheme-boundary-rule-breaks-p ((rule grapheme-boundary-rule-p))
  :returns (yes/no booleanp)
  :short "Check if a rule for the boundaries of grapheme clusters
          makes a boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are GB4, GB5 and GB999;
     the other rules say that there is no boundary."))
  (grapheme-boundary-rule-case rule
                               :gb4 t
                               :gb5 t
                               :gb999 t
                               :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define gb9c-conjunct-before-p ((before code-point-listp)
                                (linker booleanp)
                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the code points before a position match
          the left side of rule GB9c of Unicode 16.0.0 and 17.0.0,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The left side of the rule is
     @('\\p{InCB=Consonant} [ \\p{InCB=Extend} \\p{InCB=Linker} ]*
     \\p{InCB=Linker} [ \\p{InCB=Extend} \\p{InCB=Linker} ]*'):
     a consonant followed by code points
     whose @('Indic_Conjunct_Break') is @('Extend') or @('Linker'),
     at least one of them @('Linker').
     The code points before the position are in reverse order,
     so we go back over the @('Extend') and @('Linker') code points
     to the consonant.
     The flag @('linker') says whether one of the code points
     gone over is a linker; it is @('nil') at the start."))
  (b* (((when (endp before)) nil)
       (incb (indic-conjunct-break-kind
              (code-point-indic-conjunct-break (car before) ver))))
    (case incb
      (:extend (gb9c-conjunct-before-p (cdr before) linker ver))
      (:linker (gb9c-conjunct-before-p (cdr before) t ver))
      (:consonant (acl2::bool-fix linker))
      (otherwise nil)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define gb9c-linker-before-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the code points before a position match
          the left side of rule GB9c of Unicode 18.0.0,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The left side of the rule is
     @('\\p{InCB=Linker} \\p{InCB=Extend}*'):
     a linker followed by code points
     whose @('Indic_Conjunct_Break') is @('Extend').
     The code points before the position are in reverse order,
     so we go back over the @('Extend') code points to the linker."))
  (b* (((when (endp before)) nil)
       (incb (indic-conjunct-break-kind
              (code-point-indic-conjunct-break (car before) ver))))
    (case incb
      (:extend (gb9c-linker-before-p (cdr before) ver))
      (:linker t)
      (otherwise nil)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define gb9c-left-context-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the code points before a position match
          the left side of rule GB9c, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The right side of rule GB9c is @('\\p{InCB=Consonant}'),
     and its left side depends on the version of Unicode.
     In Unicode 16.0.0 and 17.0.0 [UAX #29, revisions 45 and 47],
     it is a whole conjunct up to the position:
     see @(tsee gb9c-conjunct-before-p).
     Unicode 18.0.0 [UAX #29, revision 49]
     changes it to a linker followed by any number of @('Extend'):
     see @(tsee gb9c-linker-before-p).
     So in Unicode 18.0.0 there is no boundary
     between a linker and a consonant even if no consonant
     comes before the linker."))
  (version-case ver
                :v16.0.0 (gb9c-conjunct-before-p before nil ver)
                :v17.0.0 (gb9c-conjunct-before-p before nil ver)
                :v18.0.0 (gb9c-linker-before-p before ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define gb11-pictographic-before-p ((before code-point-listp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the code points before a zero width joiner
          match the start of the left side of rule GB11,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The left side of the rule is
     @('\\p{Extended_Pictographic} Extend* ZWJ').
     The argument is the list of the code points before the joiner,
     in reverse order,
     so we go back over the code points
     whose @('Grapheme_Cluster_Break') is @('Extend')
     and check that the code point before them
     has the @('Extended_Pictographic') property."))
  (b* (((when (endp before)) nil)
       (cp (car before)))
    (if (equal (code-point-grapheme-cluster-break cp ver)
               (grapheme-cluster-break-extend))
        (gb11-pictographic-before-p (cdr before) ver)
      (extended-pictographic-p cp ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regional-indicators-before ((before code-point-listp) (ver versionp))
  :returns (n natp)
  :short "The number of regional indicators just before a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the number of code points at the start of
     the list of the code points before the position,
     which is in reverse order,
     whose @('Grapheme_Cluster_Break') is @('Regional_Indicator').
     Rules GB12 and GB13 keep two regional indicators together
     when the number of those before the second one is odd."))
  (if (and (consp before)
           (equal (code-point-grapheme-cluster-break (car before) ver)
                  (grapheme-cluster-break-regional-indicator)))
      (1+ (regional-indicators-before (cdr before) ver))
    0)
  :hooks (:fix)
  ///
  (defret regional-indicators-before-upper-bound
    (<= n (len before))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable len)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel consp-of-nthcdr-of-code-point-list-fix
  (equal (consp (nthcdr n (code-point-list-fix x)))
         (consp (nthcdr n x)))
  :induct (nthcdr n x)
  :enable nthcdr)

(define grapheme-boundary-rule-at ((before code-point-listp)
                                   (after code-point-listp)
                                   (ver versionp))
  :guard (and (consp before) (consp after))
  :returns (rule grapheme-boundary-rule-p)
  :short "The rule that decides a position inside a list of code points,
          for the boundaries of extended grapheme clusters,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is given by the code points before it,
     in reverse order, and by the code points after it, in order;
     there is at least one of each.
     The result is the first of the rules GB3 to GB999
     of [UAX #29, Section 3.1.1] that applies:
     see @(tsee grapheme-boundary-rule) for the rules.
     Below, @('a') is the code point just before the position,
     and @('b') the one just after it."))
  (b* ((a (car before))
       (b (car after))
       (gcb-a (grapheme-cluster-break-kind
               (code-point-grapheme-cluster-break a ver)))
       (gcb-b (grapheme-cluster-break-kind
               (code-point-grapheme-cluster-break b ver)))
       ((when (and (eq gcb-a :cr) (eq gcb-b :lf)))
        (grapheme-boundary-rule-gb3))
       ((when (member-eq gcb-a '(:control :cr :lf)))
        (grapheme-boundary-rule-gb4))
       ((when (member-eq gcb-b '(:control :cr :lf)))
        (grapheme-boundary-rule-gb5))
       ((when (and (eq gcb-a :l) (member-eq gcb-b '(:l :v :lv :lvt))))
        (grapheme-boundary-rule-gb6))
       ((when (and (member-eq gcb-a '(:lv :v)) (member-eq gcb-b '(:v :t))))
        (grapheme-boundary-rule-gb7))
       ((when (and (member-eq gcb-a '(:lvt :t)) (eq gcb-b :t)))
        (grapheme-boundary-rule-gb8))
       ((when (member-eq gcb-b '(:extend :zwj)))
        (grapheme-boundary-rule-gb9))
       ((when (eq gcb-b :spacing-mark))
        (grapheme-boundary-rule-gb9a))
       ((when (eq gcb-a :prepend))
        (grapheme-boundary-rule-gb9b))
       ((when (and (equal (code-point-indic-conjunct-break b ver)
                          (indic-conjunct-break-consonant))
                   (gb9c-left-context-p before ver)))
        (grapheme-boundary-rule-gb9c))
       ((when (and (eq gcb-a :zwj)
                   (extended-pictographic-p b ver)
                   (gb11-pictographic-before-p (cdr before) ver)))
        (grapheme-boundary-rule-gb11))
       (ris (regional-indicators-before before ver))
       ((when (and (eq gcb-b :regional-indicator)
                   (oddp ris)))
        ;; GB12 if the regional indicators go back to the start of the text
        (if (consp (nthcdr ris before))
            (grapheme-boundary-rule-gb13)
          (grapheme-boundary-rule-gb12))))
    (grapheme-boundary-rule-gb999))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-boundary-p ((before code-point-listp)
                             (after code-point-listp)
                             (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if there is a boundary of extended grapheme clusters
          at a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee grapheme-boundary-rule-at),
     but either list can be empty:
     the position is then the start or the end of the text.
     There is a boundary at the start of a text that is not empty
     (rule GB1) and at its end (rule GB2),
     and none in the empty text.
     At a position inside the text,
     the rule that applies decides."))
  (cond ((endp before) (consp after))
        ((endp after) t)
        (t (grapheme-boundary-rule-breaks-p
            (grapheme-boundary-rule-at before after ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define grapheme-clusters-from ((before code-point-listp)
                                (after code-point-listp)
                                (ver versionp))
  :returns (clusters code-point-list-listp)
  :short "The extended grapheme clusters of the part of a list of code points
          that is after a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee grapheme-boundary-p).
     The first cluster starts at the position,
     whether there is a boundary there or not.
     The code points before the position matter
     because some rules look back over several code points."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       (before (cons cp (code-point-list-fix before)))
       (clusters (grapheme-clusters-from before (cdr after) ver))
       ((when (or (endp clusters)
                  (grapheme-boundary-p before (cdr after) ver)))
        (cons (list cp) clusters)))
    (cons (cons cp (car clusters))
          (cdr clusters)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule consp-of-grapheme-clusters-from
    (equal (consp (grapheme-clusters-from before after ver))
           (consp after))
    :induct t)

  (defrule flatten-of-grapheme-clusters-from
    (equal (acl2::flatten (grapheme-clusters-from before after ver))
           (code-point-list-fix after))
    :induct t
    :enable acl2::flatten)

  (defrule not-member-equal-of-nil-and-grapheme-clusters-from
    (not (member-equal nil (grapheme-clusters-from before after ver)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-clusters ((cps code-point-listp) (ver versionp))
  :returns (clusters code-point-list-listp)
  :short "The extended grapheme clusters of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the pieces into which the boundaries
     of [UAX #29, Section 3.1.1] cut the list:
     see @(tsee grapheme-boundary-p).
     No cluster is empty,
     and the clusters put together are the list."))
  (grapheme-clusters-from nil cps ver)
  :hooks (:fix)

  ///

  (defrule consp-of-grapheme-clusters
    (equal (consp (grapheme-clusters cps ver))
           (consp cps)))

  (defrule flatten-of-grapheme-clusters
    (equal (acl2::flatten (grapheme-clusters cps ver))
           (code-point-list-fix cps)))

  (defrule not-member-equal-of-nil-and-grapheme-clusters
    (not (member-equal nil (grapheme-clusters cps ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define grapheme-boundary-rules-from ((before code-point-listp)
                                      (after code-point-listp)
                                      (ver versionp))
  :returns (rules grapheme-boundary-rule-listp)
  :short "The rules that decide the positions inside a list of code points
          that are after the first code point after a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee grapheme-boundary-p).
     There is one rule for each position
     between two code points of @('after'), from left to right."))
  (b* (((when (or (endp after) (endp (cdr after)))) nil)
       (before (cons (code-point-fix (car after))
                     (code-point-list-fix before))))
    (cons (grapheme-boundary-rule-at before (cdr after) ver)
          (grapheme-boundary-rules-from before (cdr after) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-boundary-rules ((cps code-point-listp) (ver versionp))
  :returns (rules grapheme-boundary-rule-listp)
  :short "The rules that decide the positions inside a list of code points,
          for the boundaries of extended grapheme clusters,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is one rule for each position between two code points,
     from left to right:
     see @(tsee grapheme-boundary-rule-at).
     These are the rules that the comments of
     the file @('GraphemeBreakTest.txt') give."))
  (grapheme-boundary-rules-from nil cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define grapheme-pieces ((cps code-point-listp)
                         (rules grapheme-boundary-rule-listp))
  :returns (pieces code-point-list-listp)
  :short "The pieces of a list of code points
          between the positions whose rules make a boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list of rules has the rule of each position
     between two code points, from left to right,
     as @(tsee grapheme-boundary-rules) returns it.
     The list of code points is cut at each position
     whose rule makes a boundary
     (see @(tsee grapheme-boundary-rule-breaks-p));
     the positions that have no rule in the list are not cut.
     The theorem @('grapheme-clusters-in-terms-of-grapheme-pieces')
     says that the extended grapheme clusters of a list
     are the pieces between the positions
     whose rules make a boundary."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       ((when (endp (cdr cps))) (list (list cp)))
       (pieces (grapheme-pieces (cdr cps) (cdr rules))))
    (if (and (consp rules)
             (grapheme-boundary-rule-breaks-p (car rules)))
        (cons (list cp) pieces)
      (cons (cons cp (car pieces)) (cdr pieces))))
  :verify-guards :after-returns
  :hooks ((:fix :omit (rules)))

  ///

  (defrule grapheme-pieces-of-grapheme-boundary-rule-list-fix-rules
    (equal (grapheme-pieces cps (grapheme-boundary-rule-list-fix rules))
           (grapheme-pieces cps rules))
    :induct (grapheme-pieces cps rules)
    :enable (grapheme-pieces default-cdr))

  (defrule consp-of-grapheme-pieces
    (equal (consp (grapheme-pieces cps rules))
           (consp cps))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-clusters-in-terms-of-grapheme-pieces
  :short "The extended grapheme clusters of a list
          are the pieces between the positions
          whose rules make a boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the clusters are determined by the rules
     that @(tsee grapheme-boundary-rules) gives
     for the positions inside the list."))

  (defrule grapheme-clusters-from-in-terms-of-grapheme-pieces
    (equal (grapheme-clusters-from before after ver)
           (grapheme-pieces after
                            (grapheme-boundary-rules-from before after ver)))
    :induct (grapheme-clusters-from before after ver)
    :enable (grapheme-clusters-from
             grapheme-pieces
             grapheme-boundary-rules-from
             grapheme-boundary-p))

  (defrule grapheme-clusters-in-terms-of-grapheme-pieces
    (equal (grapheme-clusters cps ver)
           (grapheme-pieces cps (grapheme-boundary-rules cps ver)))
    :enable (grapheme-clusters
             grapheme-boundary-rules)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ legacy-grapheme-cluster-boundaries
  :parents (grapheme-cluster-boundaries)
  :short "The legacy grapheme clusters of a list of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 3.1.1] uses the same rules
     for the two variants of grapheme clusters,
     except the rules GB9a, GB9b and GB9c,
     which only apply to the extended grapheme clusters.
     So the legacy grapheme clusters are the pieces
     into which the rules GB3 to GB999 without those three
     cut a text:
     a @('SpacingMark') starts a cluster of its own,
     a @('Prepend') does not join the code point after it,
     and the consonants of a conjunct are not kept together.
     [UAX #29, Section 3] recommends the extended grapheme clusters,
     and keeps the legacy ones for backwards compatibility.")
   (xdoc::p
    "The theorem @('legacy-grapheme-boundary-rule-at-alt-def')
     says that at each position inside a text,
     the rule for the legacy clusters is
     the rule for the extended clusters,
     except where that rule is GB9a, GB9b or GB9c:
     the rule for the legacy clusters is then GB999,
     which makes a boundary.
     So every boundary of the extended clusters
     is a boundary of the legacy clusters,
     and the legacy clusters cut the extended clusters further."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(define legacy-grapheme-boundary-rule-at ((before code-point-listp)
                                          (after code-point-listp)
                                          (ver versionp))
  :guard (and (consp before) (consp after))
  :returns (rule grapheme-boundary-rule-p)
  :short "The rule that decides a position inside a list of code points,
          for the boundaries of legacy grapheme clusters,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is as @(tsee grapheme-boundary-rule-at),
     without the rules GB9a, GB9b and GB9c."))
  (b* ((a (car before))
       (b (car after))
       (gcb-a (grapheme-cluster-break-kind
               (code-point-grapheme-cluster-break a ver)))
       (gcb-b (grapheme-cluster-break-kind
               (code-point-grapheme-cluster-break b ver)))
       ((when (and (eq gcb-a :cr) (eq gcb-b :lf)))
        (grapheme-boundary-rule-gb3))
       ((when (member-eq gcb-a '(:control :cr :lf)))
        (grapheme-boundary-rule-gb4))
       ((when (member-eq gcb-b '(:control :cr :lf)))
        (grapheme-boundary-rule-gb5))
       ((when (and (eq gcb-a :l) (member-eq gcb-b '(:l :v :lv :lvt))))
        (grapheme-boundary-rule-gb6))
       ((when (and (member-eq gcb-a '(:lv :v)) (member-eq gcb-b '(:v :t))))
        (grapheme-boundary-rule-gb7))
       ((when (and (member-eq gcb-a '(:lvt :t)) (eq gcb-b :t)))
        (grapheme-boundary-rule-gb8))
       ((when (member-eq gcb-b '(:extend :zwj)))
        (grapheme-boundary-rule-gb9))
       ((when (and (eq gcb-a :zwj)
                   (extended-pictographic-p b ver)
                   (gb11-pictographic-before-p (cdr before) ver)))
        (grapheme-boundary-rule-gb11))
       (ris (regional-indicators-before before ver))
       ((when (and (eq gcb-b :regional-indicator)
                   (oddp ris)))
        (if (consp (nthcdr ris before))
            (grapheme-boundary-rule-gb13)
          (grapheme-boundary-rule-gb12))))
    (grapheme-boundary-rule-gb999))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define legacy-grapheme-boundary-p ((before code-point-listp)
                                    (after code-point-listp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if there is a boundary of legacy grapheme clusters
          at a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is as @(tsee grapheme-boundary-p),
     with @(tsee legacy-grapheme-boundary-rule-at)."))
  (cond ((endp before) (consp after))
        ((endp after) t)
        (t (grapheme-boundary-rule-breaks-p
            (legacy-grapheme-boundary-rule-at before after ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define legacy-grapheme-clusters-from ((before code-point-listp)
                                       (after code-point-listp)
                                       (ver versionp))
  :returns (clusters code-point-list-listp)
  :short "The legacy grapheme clusters of the part of a list of code points
          that is after a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is as @(tsee grapheme-clusters-from),
     with @(tsee legacy-grapheme-boundary-p)."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       (before (cons cp (code-point-list-fix before)))
       (clusters (legacy-grapheme-clusters-from before (cdr after) ver))
       ((when (or (endp clusters)
                  (legacy-grapheme-boundary-p before (cdr after) ver)))
        (cons (list cp) clusters)))
    (cons (cons cp (car clusters))
          (cdr clusters)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule consp-of-legacy-grapheme-clusters-from
    (equal (consp (legacy-grapheme-clusters-from before after ver))
           (consp after))
    :induct t)

  (defrule flatten-of-legacy-grapheme-clusters-from
    (equal (acl2::flatten (legacy-grapheme-clusters-from before after ver))
           (code-point-list-fix after))
    :induct t
    :enable acl2::flatten)

  (defrule not-member-equal-of-nil-and-legacy-grapheme-clusters-from
    (not (member-equal nil (legacy-grapheme-clusters-from before after ver)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define legacy-grapheme-clusters ((cps code-point-listp) (ver versionp))
  :returns (clusters code-point-list-listp)
  :short "The legacy grapheme clusters of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the pieces into which the boundaries
     of @(tsee legacy-grapheme-boundary-p) cut the list.
     No cluster is empty,
     and the clusters put together are the list."))
  (legacy-grapheme-clusters-from nil cps ver)
  :hooks (:fix)

  ///

  (defrule consp-of-legacy-grapheme-clusters
    (equal (consp (legacy-grapheme-clusters cps ver))
           (consp cps)))

  (defrule flatten-of-legacy-grapheme-clusters
    (equal (acl2::flatten (legacy-grapheme-clusters cps ver))
           (code-point-list-fix cps)))

  (defrule not-member-equal-of-nil-and-legacy-grapheme-clusters
    (not (member-equal nil (legacy-grapheme-clusters cps ver)))))


;;;;;;;;;;;;;;;;;;;;

; The facts about the data that relate the two variants,
; checked on every code point:
; a SpacingMark is not Extended_Pictographic,
; and a consonant of Indic_Conjunct_Break
; is neither Extended_Pictographic nor Regional_Indicator.

(local
 (define legacy-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((gcb (grapheme-cluster-break-kind
              (code-point-grapheme-cluster-break cp ver))))
     (and (implies (eq gcb :spacing-mark)
                   (not (extended-pictographic-p cp ver)))
          (implies (equal (code-point-indic-conjunct-break cp ver)
                          (indic-conjunct-break-consonant))
                   (and (not (extended-pictographic-p cp ver))
                        (not (eq gcb :regional-indicator))))))
   :hooks nil))

(local
 (std::deflist legacy-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (legacy-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel legacy-ok-listp-of-all-code-points
  (legacy-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable legacy-ok-listp-of-cons)

(defrulel legacy-facts
  (b* ((gcb (grapheme-cluster-break-kind
             (code-point-grapheme-cluster-break cp ver))))
    (and (implies (eq gcb :spacing-mark)
                  (not (extended-pictographic-p cp ver)))
         (implies (equal (code-point-indic-conjunct-break cp ver)
                         (indic-conjunct-break-consonant))
                  (and (not (extended-pictographic-p cp ver))
                       (not (eq gcb :regional-indicator))))))
  :enable legacy-ok
  :use (:instance legacy-ok-when-member-equal-of-legacy-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver))))

;;;;;;;;;;;;;;;;;;;;

(defsection legacy-grapheme-cluster-theorems
  :short "How the legacy grapheme clusters relate to the extended ones."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the rule for the extended clusters is GB9a, GB9b or GB9c,
     none of the rules GB11, GB12 and GB13 applies,
     so the rule for the legacy clusters is GB999:
     a @('SpacingMark') is not @('Extended_Pictographic'),
     a consonant of @('Indic_Conjunct_Break') is neither
     @('Extended_Pictographic') nor @('Regional_Indicator'),
     in each supported version (checked on every code point),
     and a @('Prepend') is neither @('ZWJ') nor @('Regional_Indicator').
     Everywhere else the rules are the same."))

  (defruled legacy-grapheme-boundary-rule-at-alt-def
    (equal (legacy-grapheme-boundary-rule-at before after ver)
           (b* ((rule (grapheme-boundary-rule-at before after ver)))
             (if (member-eq (grapheme-boundary-rule-kind rule)
                            '(:gb9a :gb9b :gb9c))
                 (grapheme-boundary-rule-gb999)
               rule)))
    :enable (legacy-grapheme-boundary-rule-at
             grapheme-boundary-rule-at
             regional-indicators-before)
    :use ((:instance legacy-facts (cp (car after)))))

  (defruled legacy-grapheme-boundary-p-alt-def
    (equal (legacy-grapheme-boundary-p before after ver)
           (or (grapheme-boundary-p before after ver)
               (and (consp before)
                    (consp after)
                    (member-eq (grapheme-boundary-rule-kind
                                (grapheme-boundary-rule-at before after ver))
                               '(:gb9a :gb9b :gb9c))
                    t)))
    :enable (legacy-grapheme-boundary-p
             grapheme-boundary-p
             legacy-grapheme-boundary-rule-at-alt-def
             grapheme-boundary-rule-breaks-p))

  (defrule legacy-grapheme-boundary-p-when-grapheme-boundary-p
    (implies (grapheme-boundary-p before after ver)
             (legacy-grapheme-boundary-p before after ver))
    :enable legacy-grapheme-boundary-p-alt-def))
