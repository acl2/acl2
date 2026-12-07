; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "grapheme-cluster-regexes")
(include-book "grapheme-cluster-states")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

; The proofs below add and compare the lengths of matches.
(local (in-theory (enable nfix fix natp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-cluster-regex-equivalence
  :parents (grapheme-cluster-regular-expressions)
  :short "The regular expressions of the grapheme clusters
          determine the clusters of the rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 6.3] says that the regular expressions
     of [UAX #29, Table 1b] recognize the same boundaries as the rules.
     Here this is proved, in each supported version,
     for every list of code points:
     the clusters that the regular expression
     of the extended grapheme clusters determines
     (see @(tsee regex-clusters))
     are the extended grapheme clusters of the rules
     (see @(tsee grapheme-clusters)),
     and the same holds for the legacy grapheme clusters.
     The theorems are in
     @(see grapheme-cluster-regex-equivalence-theorems).")
   (xdoc::p
    "The proof has three parts.
     The first part is on the side of the rules:
     @(see grapheme-cluster-states) gives the clusters of the rules
     from a state that is updated at each code point.")
   (xdoc::p
    "The second part is on the side of the regular expressions.
     The derivatives of a regular expression by a code point
     (see @(tsee regex-derivatives))
     are what is left to match after the code point,
     in the order in which the matcher tries the matches.
     The matches at the start of a list of code points that is not empty
     are given by the derivatives by its first code point
     and by the rest of the list:
     this is the theorem @('regex-match-lengths-of-cons').
     Like the next state,
     the derivatives depend on the code point only through its class
     (see @(tsee grapheme-break-class)).")
   (xdoc::p
    "The third part puts the two sides together,
     a code point at a time.
     After the first code point of a cluster,
     the state of the rules goes with a list of regular expressions:
     the derivatives of the regular expression of the clusters
     by the code points of the cluster so far,
     without the ones that come after
     the first one that has the empty match
     (see @(tsee regex-nullable-p)),
     which the first match does not depend on,
     and without the repetitions of a derivative.
     A table has the pairs of a state and such a list
     that are reached from the first code point of a cluster,
     a class at a time.
     A check of the table is evaluated.
     For each pair of the table and each class
     (see @(tsee grapheme-break-classes)),
     if the rules have a boundary before a code point of the class,
     then the only derivative of the list by the class
     is the end of the match,
     and the state after the code point
     is the state after the same code point at the start of a text;
     otherwise, every derivative is a regular expression,
     one of them has the empty match,
     and the next state and the derivatives are a pair of the table.
     Given the check, by induction on the list of code points,
     the first match of the regular expression at a boundary
     ends at the next boundary of the rules.
     So the clusters are the same.")
   (xdoc::p
    "The check is evaluated for the two regular expressions
     in each supported version.
     When a version is added, the check is evaluated for it,
     and the theorems hold for it if the check passes.
     The definitions of the third part
     are local to the file @('grapheme-cluster-regex-equivalence.lisp'),
     where comments describe them."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel nat-listp-of-append
  (implies (and (nat-listp x)
                (nat-listp y))
           (nat-listp (append x y)))
  :induct (len x)
  :enable (append nat-listp len))

;;;;;;;;;;;;;;;;;;;;

(define regex-set-contains-class-p ((set regex-set-p)
                                    (class grapheme-break-class-p))
  :returns (yes/no booleanp)
  :short "Check if a set of code points of a regular expression
          contains the code points of a class."
  :long
  (xdoc::topstring
   (xdoc::p
    "A set of code points of a regular expression
     (see @(tsee regex-set))
     is made from the three properties of a class
     (see @(tsee grapheme-break-class)),
     so the code points of a class are all in the set, or all outside it:
     the theorem @('regex-set-contains-p-in-terms-of-class') says
     that a set contains a code point
     exactly when it contains the code points of its class."))
  (regex-set-case
   set
   :grapheme-cluster-break (equal (grapheme-break-class->cluster-break class)
                                  set.value)
   :indic-conjunct-break (equal (grapheme-break-class->conjunct-break class)
                                set.value)
   :extended-pictographic (grapheme-break-class->pictographic class)
   :union (or (regex-set-contains-class-p set.left class)
              (regex-set-contains-class-p set.right class))
   :intersection (and (regex-set-contains-class-p set.left class)
                      (regex-set-contains-class-p set.right class))
   :difference (and (regex-set-contains-class-p set.left class)
                    (not (regex-set-contains-class-p set.right class)))
   :complement (not (regex-set-contains-class-p set.set class)))
  :measure (regex-set-count set)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defruled regex-set-contains-p-in-terms-of-class
    (equal (regex-set-contains-p set cp ver)
           (regex-set-contains-class-p
            set (code-point-grapheme-break-class cp ver)))
    :induct (regex-set-contains-p set cp ver)
    :enable (regex-set-contains-p
             code-point-grapheme-break-class)))

;;;;;;;;;;;;;;;;;;;;

(define regex-nullable-p ((r regex-p))
  :returns (yes/no booleanp)
  :short "Check if a regular expression has the empty match."
  :long
  (xdoc::topstring
   (xdoc::p
    "The regular expression @(':empty') and an iteration have it,
     a set does not,
     a concatenation has it when both parts have it,
     and a choice when one of the alternatives has it.
     A regular expression that has the empty match
     has a match at the start of every list of code points:
     this is the theorem
     @('consp-of-regex-match-lengths-when-regex-nullable-p')."))
  (regex-case r
              :empty t
              :set nil
              :concat (and (regex-nullable-p r.left)
                           (regex-nullable-p r.right))
              :alt (or (regex-nullable-p r.left)
                       (regex-nullable-p r.right))
              :star t)
  :measure (regex-count r)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

; A match of a regular expression at the start of a list
; is not longer than the list.

(defrulel natp-of-car-when-nat-listp
  (implies (and (nat-listp ns)
                (consp ns))
           (natp (car ns)))
  :rule-classes (:rewrite :type-prescription)
  :enable nat-listp)

(local
 (define lengths-max ((ns nat-listp))
   :returns (max natp :rule-classes (:rewrite :type-prescription))
   (if (endp ns)
       0
     (max (lnfix (car ns))
          (lengths-max (cdr ns))))
   :hooks nil

   ///

   (defrule lengths-max-of-append
     (equal (lengths-max (append x y))
            (max (lengths-max x)
                 (lengths-max y)))
     :induct (len x)
     :enable (append len max))

   (defrule lengths-max-of-add-to-each
     (equal (lengths-max (add-to-each n ns))
            (if (consp ns)
                (+ (nfix n) (lengths-max ns))
              0))
     :induct (len ns)
     :enable (add-to-each len max))

   (defrule car-not-above-lengths-max
     (implies (and (consp ns)
                   (nat-listp ns))
              (<= (car ns) (lengths-max ns)))
     :rule-classes ((:linear :trigger-terms ((car ns))))
     :enable (max nat-listp))

   (defruled car-when-lengths-max-not-positive
     (implies (and (<= (lengths-max ns) 0)
                   (consp ns)
                   (nat-listp ns))
              (equal (car ns) 0))
     :enable (max nat-listp))))

(local
 (defthm-regex-match-lengths-flag
   (defthm lengths-max-of-regex-match-lengths
     (<= (lengths-max (regex-match-lengths r cps ver))
         (len cps))
     :rule-classes :linear
     :flag regex-match-lengths)
   (defthm lengths-max-of-regex-match-lengths-after
     (implies (<= (lengths-max ns) (len cps))
              (<= (lengths-max (regex-match-lengths-after ns r cps ver))
                  (len cps)))
     :rule-classes :linear
     :flag regex-match-lengths-after)
   (defthm lengths-max-of-regex-star-match-lengths-after
     (<= (lengths-max (regex-star-match-lengths-after ns r cps ver))
         (len cps))
     :rule-classes :linear
     :flag regex-star-match-lengths-after)
   :hints (("Goal" :in-theory (enable regex-match-lengths
                                      regex-match-lengths-after
                                      regex-star-match-lengths-after
                                      lengths-max
                                      max
                                      len)))))

;;;;;;;;;;;;;;;;;;;;

(defrulel consp-of-add-to-each
  (equal (consp (add-to-each n ns))
         (consp ns))
  :expand (add-to-each n ns))

(defsection regex-nullable-theorems
  :parents (regex-nullable-p)
  :short "A regular expression that has the empty match
          has a match at the start of every list of code points."

  (local
   (defthm-regex-match-lengths-flag
     (defthm consp-of-regex-match-lengths-when-regex-nullable-p-lemma
       (implies (regex-nullable-p r)
                (consp (regex-match-lengths r cps ver)))
       :flag regex-match-lengths)
     (defthm consp-of-regex-match-lengths-after-when-regex-nullable-p
       (implies (and (regex-nullable-p r)
                     (consp ns))
                (consp (regex-match-lengths-after ns r cps ver)))
       :flag regex-match-lengths-after)
     :skip-others t
     :hints (("Goal"
              :in-theory (e/d (regex-match-lengths
                               regex-match-lengths-after
                               regex-nullable-p)
                              (acl2::consp-under-iff-when-true-listp))))))

  (defrule consp-of-regex-match-lengths-when-regex-nullable-p
    (implies (regex-nullable-p r)
             (consp (regex-match-lengths r cps ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defoption regex-option
  regex
  :short "Fixtype of optional regular expressions of the grapheme clusters."
  :pred regex-option-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist regex-option-list
  :short "Fixtype of lists of optional regular expressions
          of the grapheme clusters."
  :elt-type regex-option
  :true-listp t
  :elementp-of-nil t
  :pred regex-option-listp)

;;;;;;;;;;;;;;;;;;;;

; The proofs below keep (CONSP X) as the way to say that a list has an element.
(local (in-theory (disable acl2::consp-under-iff-when-true-listp)))

;;;;;;;;;;;;;;;;;;;;

(define regex-derivatives-then ((ds regex-option-listp)
                                (r regex-p)
                                (others regex-option-listp))
  :returns (new-ds regex-option-listp)
  :short "The derivatives of a concatenation,
          from those of its first part."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regex-derivatives).
     Each derivative of the first part
     that is a regular expression is followed by @('r'),
     and each one that is @('nil') is replaced with @('others'),
     in order."))
  (b* (((when (endp ds)) nil)
       (d (regex-option-fix (car ds)))
       (rest (regex-derivatives-then (cdr ds) r others)))
    (if d
        (cons (regex-concat d r) rest)
      (append (regex-option-list-fix others) rest)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-derivatives ((r regex-p) (class grapheme-break-class-p))
  :returns (ds regex-option-listp)
  :short "The derivatives of a regular expression
          by the code points of a class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The derivatives say what the regular expression matches
     at the start of a list whose first code point is of the class.
     They are a list, in the order in which
     the matcher tries the matches (see @(tsee regex-match-lengths)).
     A derivative that is a regular expression
     stands for the matches that have the first code point
     and then a match of the derivative at the start of the rest of the list.
     A derivative that is @('nil') stands for the empty match,
     which ends before the first code point.
     @(tsee regex-derivatives-match-lengths) gives the lengths of the matches
     from the derivatives and the rest of the list,
     and they are the lengths that @(tsee regex-match-lengths) gives:
     see @(see regex-derivatives-theorem).")
   (xdoc::p
    "The derivatives are by a class and not by a code point,
     because a set of code points of a regular expression
     has all the code points of a class or none of them
     (see @(tsee regex-set-contains-class-p)).")
   (xdoc::p
    "The regular expression @(':empty') has only the empty match.
     A set has the match of one code point if the class is in the set,
     after which @(':empty') is left to match,
     and it has no match otherwise.
     A choice has the matches of the first alternative
     and then those of the second one.
     A concatenation has the matches of its first part,
     each one followed by its second part
     (see @(tsee regex-derivatives-then)):
     where the first part has the empty match,
     these are the matches of the second part.
     An iteration has the matches of the iterated regular expression
     that are not empty, each one followed by the iteration,
     and then the empty match."))
  (regex-case
   r
   :empty (list nil)
   :set (if (regex-set-contains-class-p r.set class)
            (list (regex-empty))
          nil)
   :concat (regex-derivatives-then (regex-derivatives r.left class)
                                   r.right
                                   (regex-derivatives r.right class))
   :alt (append (regex-derivatives r.left class)
                (regex-derivatives r.right class))
   :star (append (regex-derivatives-then (regex-derivatives r.sub class)
                                         (regex-star r.sub)
                                         nil)
                 (list nil)))
  :measure (regex-count r)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-derivatives-match-lengths ((ds regex-option-listp)
                                         (cps code-point-listp)
                                         (ver versionp))
  :returns (lengths nat-listp)
  :short "The lengths of the matches of a regular expression
          at the start of a list of code points,
          from its derivatives by the first code point of the list
          and the rest of the list, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regex-derivatives).
     A derivative that is a regular expression
     gives its matches at the start of the rest of the list,
     each one a code point longer.
     A derivative that is @('nil') gives the match of length 0.
     The lengths are in the order of the derivatives."))
  (b* (((when (endp ds)) nil)
       (d (regex-option-fix (car ds))))
    (append (if d
                (add-to-each 1 (regex-match-lengths d cps ver))
              (list 0))
            (regex-derivatives-match-lengths (cdr ds) cps ver)))
  :hooks (:fix)

  ///

  (defrule regex-derivatives-match-lengths-of-append
    (equal (regex-derivatives-match-lengths (append ds1 ds2) cps ver)
           (append (regex-derivatives-match-lengths ds1 cps ver)
                   (regex-derivatives-match-lengths ds2 cps ver)))
    :induct (len ds1)
    :enable (append len)))

;;;;;;;;;;;;;;;;;;;;

(defrulel add-to-each-of-0
  (equal (add-to-each 0 ns)
         (nat-list-fix ns))
  :induct (len ns)
  :enable (add-to-each nat-list-fix len))

(defrulel add-to-each-of-append
  (equal (add-to-each n (append x y))
         (append (add-to-each n x)
                 (add-to-each n y)))
  :induct (len x)
  :enable (add-to-each append len))

(defrulel add-to-each-of-add-to-each
  (equal (add-to-each m (add-to-each n ns))
         (add-to-each (+ (nfix m) (nfix n)) ns))
  :induct (len ns)
  :enable (add-to-each len))

(defsection regex-derivatives-theorem
  :parents (regex-derivatives)
  :short "The matches of a regular expression at the start of a list
          that is not empty are given by its derivatives
          by the first code point."

  (defrulel nthcdr-of-1+-and-cons
    (implies (natp n)
             (equal (nthcdr (+ 1 n) (cons a x))
                    (nthcdr n x)))
    :enable nthcdr)

  (defrulel regex-match-lengths-after-of-append
    (equal (regex-match-lengths-after (append x y) r cps ver)
           (append (regex-match-lengths-after x r cps ver)
                   (regex-match-lengths-after y r cps ver)))
    :induct (len x)
    :enable (regex-match-lengths-after append len))

  (defrulel regex-star-match-lengths-after-of-append
    (equal (regex-star-match-lengths-after (append x y) r cps ver)
           (append (regex-star-match-lengths-after x r cps ver)
                   (regex-star-match-lengths-after y r cps ver)))
    :induct (len x)
    :expand (regex-star-match-lengths-after x r cps ver)
    :enable (regex-star-match-lengths-after append len))

  (defrulel regex-match-lengths-after-of-add-to-each-1
    (equal (regex-match-lengths-after (add-to-each 1 ns) r (cons cp cps) ver)
           (add-to-each 1 (regex-match-lengths-after ns r cps ver)))
    :induct (len ns)
    :enable (regex-match-lengths-after add-to-each len))

  (defrulel regex-star-match-lengths-after-of-add-to-each-1
    (implies (<= (lengths-max ns) (len cps))
             (equal (regex-star-match-lengths-after (add-to-each 1 ns)
                                                    r
                                                    (cons cp cps)
                                                    ver)
                    (add-to-each 1 (regex-match-lengths-after ns
                                                              (regex-star r)
                                                              cps
                                                              ver))))
    :induct (len ns)
    :enable (regex-star-match-lengths-after
             regex-match-lengths-after
             lengths-max
             max
             add-to-each
             len))

  (defrulel regex-match-lengths-after-of-nil
    (equal (regex-match-lengths-after nil r cps ver)
           nil)
    :enable regex-match-lengths-after)

  (defrulel regex-star-match-lengths-after-of-nil
    (equal (regex-star-match-lengths-after nil r cps ver)
           nil)
    :enable regex-star-match-lengths-after)

  (defrulel regex-match-lengths-after-of-cons-0
    (equal (regex-match-lengths-after (cons 0 ns) r cps ver)
           (append (regex-match-lengths r cps ver)
                   (regex-match-lengths-after ns r cps ver)))
    :expand (regex-match-lengths-after (cons 0 ns) r cps ver)
    :enable nthcdr)

  (defrulel regex-star-match-lengths-after-of-cons-0
    (equal (regex-star-match-lengths-after (cons 0 ns) r cps ver)
           (regex-star-match-lengths-after ns r cps ver))
    :expand (regex-star-match-lengths-after (cons 0 ns) r cps ver))

  (defrulel regex-match-lengths-of-regex-concat
    (equal (regex-match-lengths (regex-concat r1 r2) cps ver)
           (regex-match-lengths-after (regex-match-lengths r1 cps ver)
                                      r2
                                      cps
                                      ver))
    :expand (regex-match-lengths (regex-concat r1 r2) cps ver))

  (defrulel regex-match-lengths-after-of-regex-derivatives-match-lengths
    (implies (equal (regex-match-lengths r (cons cp cps) ver)
                    (regex-derivatives-match-lengths
                     (regex-derivatives
                      r (code-point-grapheme-break-class cp ver))
                     cps
                     ver))
             (equal (regex-match-lengths-after
                     (regex-derivatives-match-lengths ds cps ver)
                     r
                     (cons cp cps)
                     ver)
                    (regex-derivatives-match-lengths
                     (regex-derivatives-then
                      ds
                      r
                      (regex-derivatives
                       r (code-point-grapheme-break-class cp ver)))
                     cps
                     ver)))
    :induct (len ds)
    :enable (regex-derivatives-match-lengths
             regex-derivatives-then
             len))

  (defrulel regex-star-match-lengths-after-of-regex-derivatives-match-lengths
    (equal (regex-star-match-lengths-after
            (regex-derivatives-match-lengths ds cps ver)
            r
            (cons cp cps)
            ver)
           (regex-derivatives-match-lengths
            (regex-derivatives-then ds (regex-star r) nil)
            cps
            ver))
    :induct (len ds)
    :enable (regex-derivatives-match-lengths
             regex-derivatives-then
             len))

  (defruled regex-match-lengths-of-cons
    (equal (regex-match-lengths r (cons cp cps) ver)
           (regex-derivatives-match-lengths
            (regex-derivatives r (code-point-grapheme-break-class cp ver))
            cps
            ver))
    :induct (regex-derivatives r (code-point-grapheme-break-class cp ver))
    :expand ((regex-match-lengths r (cons cp cps) ver)
             (regex-match-lengths '(:empty) cps ver))
    :enable (regex-derivatives
             regex-derivatives-match-lengths
             regex-set-contains-p-in-terms-of-class)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rest of this file proves the theorems of
; GRAPHEME-CLUSTER-REGEX-EQUIVALENCE-THEOREMS, at the end.
; The proof follows a list of code points
; with the state of the rules (see GRAPHEME-CLUSTER-STATES)
; and with a list of regular expressions, called alternatives:
; what is left to match of the regular expression of the clusters,
; in the order in which the matcher tries it.
; A table has the pairs of a state and a list of alternatives
; that are reached together;
; a check of the table, by evaluation,
; shows that the two sides agree at every step.

;;;;;;;;;;;;;;;;;;;;

; The consequences of REGEX-MATCH-LENGTHS-OF-CONS
; for a list of code points that is known to be CONSP.

(defruledl regex-match-lengths-when-consp
  (implies (consp cps)
           (equal (regex-match-lengths r cps ver)
                  (regex-derivatives-match-lengths
                   (regex-derivatives
                    r (code-point-grapheme-break-class (car cps) ver))
                   (cdr cps)
                   ver)))
  :enable regex-match-lengths-of-cons)

;;;;;;;;;;;;;;;;;;;;

; The derivatives one at a time.

(local
 (define derivative-match-lengths (d cps ver)
   (if d
       (add-to-each 1 (regex-match-lengths d cps ver))
     (list 0))
   :verify-guards nil
   :hooks nil))

(defruledl regex-derivatives-match-lengths-when-consp
  (implies (consp ds)
           (equal (regex-derivatives-match-lengths ds cps ver)
                  (append (derivative-match-lengths (car ds) cps ver)
                          (regex-derivatives-match-lengths (cdr ds) cps ver))))
  :enable (regex-derivatives-match-lengths
           derivative-match-lengths))

(defruledl regex-derivatives-match-lengths-when-not-consp
  (implies (not (consp ds))
           (equal (regex-derivatives-match-lengths ds cps ver)
                  nil))
  :enable regex-derivatives-match-lengths)

(defrulel regex-derivatives-match-lengths-of-list-nil
  (equal (regex-derivatives-match-lengths '(nil) cps ver)
         '(0))
  :enable regex-derivatives-match-lengths)

;;;;;;;;;;;;;;;;;;;;

; Alternatives: a list of regular expressions that are tried in order.

(local
 (fty::deflist regex-list
   :elt-type regex
   :true-listp t
   :elementp-of-nil nil
   :pred regex-listp))

(local
 (define regex-list-match-lengths ((rs regex-listp)
                                   (cps code-point-listp)
                                   (ver versionp))
   :returns (lengths nat-listp)
   (if (endp rs)
       nil
     (append (regex-match-lengths (car rs) cps ver)
             (regex-list-match-lengths (cdr rs) cps ver)))
   :hooks nil

   ///

   (defrule lengths-max-of-regex-list-match-lengths
     (<= (lengths-max (regex-list-match-lengths rs cps ver))
         (len cps))
     :rule-classes :linear
     :induct t
     :enable max)))

(local
 (define regex-list-nullable-p ((rs regex-listp))
   :returns (yes/no booleanp)
   (and (consp rs)
        (or (regex-nullable-p (car rs))
            (regex-list-nullable-p (cdr rs))))
   :hooks nil

   ///

   (defrule consp-of-regex-list-match-lengths-when-regex-list-nullable-p
     (implies (regex-list-nullable-p rs)
              (consp (regex-list-match-lengths rs cps ver)))
     :induct t
     :enable regex-list-match-lengths)

   (defrule car-of-regex-list-match-lengths-when-not-consp
     (implies (and (regex-list-nullable-p rs)
                   (not (consp cps)))
              (equal (car (regex-list-match-lengths rs cps ver))
                     0))
     :disable regex-list-nullable-p
     :enable (car-when-lengths-max-not-positive len))))

(local
 (define regex-list-derivatives ((rs regex-listp)
                                 (class grapheme-break-class-p))
   :returns (ds regex-option-listp)
   (if (endp rs)
       nil
     (append (regex-derivatives (car rs) class)
             (regex-list-derivatives (cdr rs) class)))
   :hooks nil

   ///

   (defruled regex-list-match-lengths-when-consp
     (implies (consp cps)
              (equal (regex-list-match-lengths rs cps ver)
                     (regex-derivatives-match-lengths
                      (regex-list-derivatives
                       rs (code-point-grapheme-break-class (car cps) ver))
                      (cdr cps)
                      ver)))
     :induct t
     :enable (regex-list-match-lengths
              regex-derivatives-match-lengths-when-not-consp
              regex-match-lengths-when-consp))))

(defruledl regex-derivatives-match-lengths-when-regex-listp
  (implies (regex-listp ds)
           (equal (regex-derivatives-match-lengths ds cps ver)
                  (add-to-each 1 (regex-list-match-lengths ds cps ver))))
  :induct (len ds)
  :enable (regex-derivatives-match-lengths
           regex-list-match-lengths
           add-to-each
           len))

(defrulel car-of-add-to-each
  (implies (and (consp ns)
                (nat-listp ns))
           (equal (car (add-to-each n ns))
                  (+ (nfix n) (car ns))))
  :enable (add-to-each nat-listp))

;;;;;;;;;;;;;;;;;;;;

; The first match of a list of derivatives is not changed
; by removing the derivatives after the first one that surely has a match,
; nor by removing a derivative that is the same as an earlier one.

(local
 (define derivative-sure-p (d)
   :returns (yes/no booleanp)
   (or (not d)
       (regex-nullable-p d))
   :verify-guards nil
   :hooks nil

   ///

   (defrule consp-of-derivative-match-lengths-when-derivative-sure-p
     (implies (derivative-sure-p d)
              (consp (derivative-match-lengths d cps ver)))
     :enable derivative-match-lengths)))

(local
 (define derivatives-prune (ds)
   :returns (new-ds true-listp)
   (cond ((atom ds) nil)
         ((derivative-sure-p (car ds)) (list (car ds)))
         (t (cons (car ds)
                  (derivatives-prune (cdr ds)))))
   :verify-guards nil
   :hooks nil

   ///

   (defrule first-match-of-derivatives-prune
     (and (equal (consp (regex-derivatives-match-lengths
                         (derivatives-prune ds) cps ver))
                 (consp (regex-derivatives-match-lengths ds cps ver)))
          (equal (car (regex-derivatives-match-lengths
                       (derivatives-prune ds) cps ver))
                 (car (regex-derivatives-match-lengths ds cps ver))))
     :induct t
     :enable (regex-derivatives-match-lengths-when-consp
              regex-derivatives-match-lengths-when-not-consp))))

(defrulel regex-derivatives-match-lengths-of-remove-equal
  (implies (not (consp (derivative-match-lengths d cps ver)))
           (equal (regex-derivatives-match-lengths
                   (remove-equal d ds) cps ver)
                  (regex-derivatives-match-lengths ds cps ver)))
  :induct (len ds)
  :enable (regex-derivatives-match-lengths-when-consp
           regex-derivatives-match-lengths-when-not-consp
           remove-equal
           len))

(local
 (define derivatives-dedup (ds)
   :returns (new-ds true-listp)
   (if (atom ds)
       nil
     (cons (car ds)
           (derivatives-dedup (remove-equal (car ds) (cdr ds)))))
   :measure (len ds)
   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
   :verify-guards nil
   :hooks nil

   ///

   (defrule first-match-of-derivatives-dedup
     (and (equal (consp (regex-derivatives-match-lengths
                         (derivatives-dedup ds) cps ver))
                 (consp (regex-derivatives-match-lengths ds cps ver)))
          (equal (car (regex-derivatives-match-lengths
                       (derivatives-dedup ds) cps ver))
                 (car (regex-derivatives-match-lengths ds cps ver))))
     :induct t
     :enable (regex-derivatives-match-lengths-when-consp
              regex-derivatives-match-lengths-when-not-consp))))

(local
 (define derivatives-normalize (ds)
   :returns (new-ds true-listp)
   (derivatives-dedup (derivatives-prune ds))
   :verify-guards nil
   :hooks nil

   ///

   (defrule first-match-of-derivatives-normalize
     (and (equal (consp (regex-derivatives-match-lengths
                         (derivatives-normalize ds) cps ver))
                 (consp (regex-derivatives-match-lengths ds cps ver)))
          (equal (car (regex-derivatives-match-lengths
                       (derivatives-normalize ds) cps ver))
                 (car (regex-derivatives-match-lengths ds cps ver)))))))

; The same, in the direction that introduces the normalization.

(defruledl first-match-of-regex-derivatives
  (and (equal (consp (regex-derivatives-match-lengths
                      (regex-derivatives r class) cps ver))
              (consp (regex-derivatives-match-lengths
                      (derivatives-normalize (regex-derivatives r class))
                      cps
                      ver)))
       (equal (car (regex-derivatives-match-lengths
                    (regex-derivatives r class) cps ver))
              (car (regex-derivatives-match-lengths
                    (derivatives-normalize (regex-derivatives r class))
                    cps
                    ver)))))

(defruledl first-match-of-regex-list-derivatives
  (equal (car (regex-derivatives-match-lengths
               (regex-list-derivatives rs class) cps ver))
         (car (regex-derivatives-match-lengths
               (derivatives-normalize (regex-list-derivatives rs class))
               cps
               ver))))

;;;;;;;;;;;;;;;;;;;;

; The rules side: from the state after a code point,
; the number of code points before the next boundary,
; and the condition that, at that boundary,
; the state after the next code point
; is the one that the start of a text gives.

(local (in-theory (disable (:e grapheme-break-state-start))))

(local
 (define state-reset-p (st class ver)
   :returns (yes/no booleanp)
   (equal (grapheme-break-state-next st class ver)
          (grapheme-break-state-next (grapheme-break-state-start) class ver))
   :verify-guards nil
   :hooks nil

   ///

   (defruled grapheme-break-state-next-when-state-reset-p
     (implies (and (syntaxp (not (equal st '(grapheme-break-state-start))))
                   (state-reset-p st class ver))
              (equal (grapheme-break-state-next st class ver)
                     (grapheme-break-state-next (grapheme-break-state-start)
                                                class
                                                ver))))))

(local
 (define state-run (st cps legacy ver)
   :returns (n natp :rule-classes (:rewrite :type-prescription))
   (b* (((when (atom cps)) 0)
        (class (code-point-grapheme-break-class (car cps) ver))
        ((when (grapheme-break-state-breaks-p st class legacy)) 0))
     (+ 1 (state-run (grapheme-break-state-next st class ver)
                     (cdr cps)
                     legacy
                     ver)))
   :measure (acl2-count cps)
   :verify-guards nil
   :hooks nil))

(local
 (define state-run-resets-p (st cps legacy ver)
   :returns (yes/no booleanp)
   (b* (((when (atom cps)) t)
        (class (code-point-grapheme-break-class (car cps) ver))
        ((when (grapheme-break-state-breaks-p st class legacy))
         (state-reset-p st class ver)))
     (state-run-resets-p (grapheme-break-state-next st class ver)
                         (cdr cps)
                         legacy
                         ver))
   :measure (acl2-count cps)
   :verify-guards nil
   :hooks nil))

;;;;;;;;;;;;;;;;;;;;

; The table and its check.

(local
 (define pair-in-table-p (st rs table)
   :returns (yes/no booleanp)
   (and (consp table)
        (or (and (equal st (car (car table)))
                 (equal rs (cdr (car table))))
            (pair-in-table-p st rs (cdr table))))
   :measure (acl2-count table)
   :verify-guards nil
   :hooks nil))

; One step from a pair: if the rules have a boundary before a code point
; of the class, the alternatives end there and the state is reset;
; otherwise the alternatives go on,
; and the next state and the next alternatives are a pair of the table.

(local
 (define simulation-step-ok-p (st rs class table legacy ver)
   :returns (yes/no booleanp)
   (b* ((ds (derivatives-normalize (regex-list-derivatives rs class))))
     (if (grapheme-break-state-breaks-p st class legacy)
         (and (equal ds '(nil))
              (state-reset-p st class ver))
       (and (regex-listp ds)
            (regex-list-nullable-p ds)
            (pair-in-table-p (grapheme-break-state-next st class ver)
                             ds
                             table))))
   :verify-guards nil
   :hooks nil))

(local
 (define simulation-classes-ok-p (st rs classes table legacy ver)
   :returns (yes/no booleanp)
   (or (atom classes)
       (and (simulation-step-ok-p st rs (car classes) table legacy ver)
            (simulation-classes-ok-p st rs (cdr classes) table legacy ver)))
   :measure (acl2-count classes)
   :verify-guards nil
   :hooks nil

   ///

   (defrule simulation-step-when-simulation-classes-ok-p
     (implies (and (simulation-classes-ok-p st rs classes table legacy ver)
                   (member-equal class classes))
              (and (implies (grapheme-break-state-breaks-p st class legacy)
                            (and (equal (derivatives-normalize
                                         (regex-list-derivatives rs class))
                                        '(nil))
                                 (state-reset-p st class ver)))
                   (implies (not (grapheme-break-state-breaks-p
                                  st class legacy))
                            (and (regex-listp
                                  (derivatives-normalize
                                   (regex-list-derivatives rs class)))
                                 (regex-list-nullable-p
                                  (derivatives-normalize
                                   (regex-list-derivatives rs class)))
                                 (pair-in-table-p
                                  (grapheme-break-state-next st class ver)
                                  (derivatives-normalize
                                   (regex-list-derivatives rs class))
                                  table)))))
     :induct t
     :enable (simulation-step-ok-p member-equal))))

(local
 (define simulation-pairs-ok-p (pairs table legacy ver)
   :returns (yes/no booleanp)
   (or (atom pairs)
       (and (regex-list-nullable-p (cdr (car pairs)))
            (simulation-classes-ok-p (car (car pairs))
                                     (cdr (car pairs))
                                     (grapheme-break-classes ver)
                                     table
                                     legacy
                                     ver)
            (simulation-pairs-ok-p (cdr pairs) table legacy ver)))
   :verify-guards nil
   :hooks nil

   ///

   (defrule simulation-pair-when-simulation-pairs-ok-p
     (implies (and (pair-in-table-p st rs pairs)
                   (simulation-pairs-ok-p pairs table legacy ver))
              (and (regex-list-nullable-p rs)
                   (simulation-classes-ok-p st
                                            rs
                                            (grapheme-break-classes ver)
                                            table
                                            legacy
                                            ver)))
     :rule-classes ((:forward-chaining
                     :trigger-terms ((pair-in-table-p st rs pairs))))
     :induct t
     :enable pair-in-table-p)))

; The first code point of a cluster:
; the alternatives go on, and the state after the code point
; and the alternatives are a pair of the table.

(local
 (define simulation-initial-ok-p (r classes table ver)
   :returns (yes/no booleanp)
   (or (atom classes)
       (b* ((class (car classes))
            (ds (derivatives-normalize (regex-derivatives r class))))
         (and (regex-listp ds)
              (regex-list-nullable-p ds)
              (pair-in-table-p (grapheme-break-state-next
                                (grapheme-break-state-start) class ver)
                               ds
                               table)
              (simulation-initial-ok-p r (cdr classes) table ver))))
   :measure (acl2-count classes)
   :verify-guards nil
   :hooks nil

   ///

   (defrule simulation-initial-when-simulation-initial-ok-p
     (implies (and (simulation-initial-ok-p r classes table ver)
                   (member-equal class classes))
              (and (regex-listp
                    (derivatives-normalize (regex-derivatives r class)))
                   (regex-list-nullable-p
                    (derivatives-normalize (regex-derivatives r class)))
                   (pair-in-table-p
                    (grapheme-break-state-next
                     (grapheme-break-state-start) class ver)
                    (derivatives-normalize (regex-derivatives r class))
                    table)))
     :induct t
     :enable member-equal)))

;;;;;;;;;;;;;;;;;;;;

; For a pair of a table that passes the check,
; the first match of the alternatives ends at the next boundary of the rules.

(local
 (define simulation-induct (st rs cps ver)
   (if (atom cps)
       (list st rs)
     (b* ((class (code-point-grapheme-break-class (car cps) ver)))
       (simulation-induct (grapheme-break-state-next st class ver)
                          (derivatives-normalize
                           (regex-list-derivatives rs class))
                          (cdr cps)
                          ver)))
   :measure (acl2-count cps)
   :verify-guards nil
   :hooks nil))

(defruledl simulation-sound
  (implies (and (pair-in-table-p st rs table)
                (simulation-pairs-ok-p table table legacy ver))
           (and (equal (car (regex-list-match-lengths rs cps ver))
                       (state-run st cps legacy ver))
                (state-run-resets-p st cps legacy ver)))
  :induct (simulation-induct st rs cps ver)
  :expand ((state-run st cps legacy ver)
           (state-run-resets-p st cps legacy ver))
  :enable (simulation-induct
           regex-list-match-lengths-when-consp
           first-match-of-regex-list-derivatives
           regex-derivatives-match-lengths-when-regex-listp)
  :disable first-match-of-derivatives-normalize)

;;;;;;;;;;;;;;;;;;;;

; The table of a regular expression, built from the first code points
; by adding the pairs that the pairs reach.
; The proof does not depend on how the table is built,
; only on the check of the table.

(local
 (define simulation-initial-pairs (r classes ver)
   :returns (pairs true-listp)
   (if (atom classes)
       nil
     (cons (cons (grapheme-break-state-next
                  (grapheme-break-state-start) (car classes) ver)
                 (derivatives-normalize (regex-derivatives r (car classes))))
           (simulation-initial-pairs r (cdr classes) ver)))
   :measure (acl2-count classes)
   :verify-guards nil
   :hooks nil))

(local
 (define simulation-successors (st rs classes legacy ver)
   :returns (pairs true-listp)
   (b* (((when (atom classes)) nil)
        (class (car classes))
        (pairs (simulation-successors st rs (cdr classes) legacy ver))
        ((when (grapheme-break-state-breaks-p st class legacy)) pairs))
     (cons (cons (grapheme-break-state-next st class ver)
                 (derivatives-normalize (regex-list-derivatives rs class)))
           pairs))
   :measure (acl2-count classes)
   :verify-guards nil
   :hooks nil))

(local
 (define simulation-explore (todo table (fuel natp) legacy ver)
   (b* (((when (or (zp fuel) (atom todo))) table)
        (pair (car todo))
        ((when (pair-in-table-p (car pair) (cdr pair) table))
         (simulation-explore (cdr todo) table (1- fuel) legacy ver)))
     (simulation-explore (append (simulation-successors
                                  (car pair)
                                  (cdr pair)
                                  (grapheme-break-classes ver)
                                  legacy
                                  ver)
                                 (cdr todo))
                         (cons pair table)
                         (1- fuel)
                         legacy
                         ver))
   :measure (nfix fuel)
   :hints (("Goal" :in-theory (enable o-p o-finp o< zp)))
   :verify-guards nil
   :hooks nil))

(local
 (define simulation-ok-p (r legacy ver)
   :returns (yes/no booleanp)
   (b* ((table (simulation-explore
                (simulation-initial-pairs r (grapheme-break-classes ver) ver)
                nil
                1000
                legacy
                ver)))
     (and (simulation-pairs-ok-p table table legacy ver)
          (simulation-initial-ok-p r (grapheme-break-classes ver) table ver)))
   :verify-guards nil
   :hooks nil))

;;;;;;;;;;;;;;;;;;;;

; With a table that passes the check,
; the first cluster of the regular expression is the first cluster of the rules.

(defrulel car-of-regex-list-match-lengths-upper-bound
  (implies (consp (regex-list-match-lengths rs cps ver))
           (<= (car (regex-list-match-lengths rs cps ver))
               (len cps)))
  :rule-classes :linear)

(defruledl regex-first-match-length-when-simulation
  (implies (and (simulation-pairs-ok-p table table legacy ver)
                (simulation-initial-ok-p
                 r (grapheme-break-classes ver) table ver)
                (consp cps))
           (and (equal (regex-first-match-length r cps ver)
                       (+ 1 (state-run (grapheme-break-state-next
                                        (grapheme-break-state-start)
                                        (code-point-grapheme-break-class
                                         (car cps) ver)
                                        ver)
                                       (cdr cps)
                                       legacy
                                       ver)))
                (state-run-resets-p (grapheme-break-state-next
                                     (grapheme-break-state-start)
                                     (code-point-grapheme-break-class
                                      (car cps) ver)
                                     ver)
                                    (cdr cps)
                                    legacy
                                    ver)))
  :enable (regex-first-match-length
           regex-match-lengths-when-consp
           first-match-of-regex-derivatives
           regex-derivatives-match-lengths-when-regex-listp
           len)
  :disable first-match-of-derivatives-normalize
  :use (:instance simulation-sound
                  (st (grapheme-break-state-next
                       (grapheme-break-state-start)
                       (code-point-grapheme-break-class (car cps) ver)
                       ver))
                  (rs (derivatives-normalize
                       (regex-derivatives
                        r (code-point-grapheme-break-class (car cps) ver))))
                  (cps (cdr cps))))

;;;;;;;;;;;;;;;;;;;;

; The clusters of the rules, a cluster at a time.

(local
 (define clusters-after-first (st cp cps legacy ver)
   (b* ((cp (code-point-fix cp))
        (clusters (grapheme-clusters-from-state st cps legacy ver)))
     (if (or (atom clusters)
             (grapheme-break-state-breaks-p
              st (code-point-grapheme-break-class (car cps) ver) legacy))
         (cons (list cp) clusters)
       (cons (cons cp (car clusters))
             (cdr clusters))))
   :verify-guards nil
   :hooks nil))

(defruledl grapheme-clusters-from-state-when-consp
  (implies (consp cps)
           (equal (grapheme-clusters-from-state st cps legacy ver)
                  (clusters-after-first
                   (grapheme-break-state-next
                    st (code-point-grapheme-break-class (car cps) ver) ver)
                   (car cps)
                   (cdr cps)
                   legacy
                   ver)))
  :enable (grapheme-clusters-from-state
           clusters-after-first))

(defruledl grapheme-clusters-from-state-when-not-consp
  (implies (not (consp cps))
           (equal (grapheme-clusters-from-state st cps legacy ver)
                  nil))
  :enable grapheme-clusters-from-state)

(defruledl grapheme-clusters-from-state-when-state-reset-p
  (implies (and (syntaxp (not (equal st '(grapheme-break-state-start))))
                (consp cps)
                (state-reset-p
                 st (code-point-grapheme-break-class (car cps) ver) ver))
           (equal (grapheme-clusters-from-state st cps legacy ver)
                  (grapheme-clusters-from-state
                   (grapheme-break-state-start) cps legacy ver)))
  :enable (grapheme-clusters-from-state-when-consp
           grapheme-break-state-next-when-state-reset-p))

(defrulel take-of-1+
  (implies (natp n)
           (equal (take (+ 1 n) x)
                  (cons (car x) (take n (cdr x)))))
  :enable take)

(defrulel nthcdr-of-1+
  (implies (natp n)
           (equal (nthcdr (+ 1 n) x)
                  (nthcdr n (cdr x))))
  :enable nthcdr)

(local
 (define clusters-induct (st cp cps ver)
   (if (atom cps)
       (list st cp)
     (clusters-induct (grapheme-break-state-next
                       st (code-point-grapheme-break-class (car cps) ver) ver)
                      (car cps)
                      (cdr cps)
                      ver))
   :measure (acl2-count cps)
   :verify-guards nil
   :hooks nil))

(defruledl clusters-after-first-when-state-run-resets-p
  (implies (state-run-resets-p st cps legacy ver)
           (equal (clusters-after-first st cp cps legacy ver)
                  (cons (cons (code-point-fix cp)
                              (code-point-list-fix
                               (take (state-run st cps legacy ver) cps)))
                        (grapheme-clusters-from-state
                         (grapheme-break-state-start)
                         (nthcdr (state-run st cps legacy ver) cps)
                         legacy
                         ver))))
  :induct (clusters-induct st cp cps ver)
  :expand ((clusters-after-first st cp cps legacy ver)
           (state-run st cps legacy ver)
           (state-run-resets-p st cps legacy ver))
  :enable (clusters-induct
           grapheme-clusters-from-state-when-consp
           grapheme-clusters-from-state-when-not-consp
           grapheme-clusters-from-state-when-state-reset-p))

;;;;;;;;;;;;;;;;;;;;

; With a table that passes the check,
; the clusters of the regular expression are the clusters of the rules.

(defruledl regex-clusters-when-simulation
  (implies (and (simulation-pairs-ok-p table table legacy ver)
                (simulation-initial-ok-p
                 r (grapheme-break-classes ver) table ver))
           (equal (regex-clusters r cps ver)
                  (grapheme-clusters-from-state
                   (grapheme-break-state-start) cps legacy ver)))
  :induct (regex-clusters r cps ver)
  :enable (regex-clusters
           regex-first-match-length-when-simulation
           grapheme-clusters-from-state-when-consp
           grapheme-clusters-from-state-when-not-consp
           clusters-after-first-when-state-run-resets-p))

(defruledl regex-clusters-when-simulation-ok-p
  (implies (simulation-ok-p r legacy ver)
           (equal (regex-clusters r cps ver)
                  (grapheme-clusters-from-state
                   (grapheme-break-state-start) cps legacy ver)))
  :enable (simulation-ok-p
           regex-clusters-when-simulation))

;;;;;;;;;;;;;;;;;;;;

; The check of the tables of the regular expressions of the clusters,
; in each version.

(defrulel simulation-ok-p-of-extended-grapheme-cluster-regex
  (simulation-ok-p (extended-grapheme-cluster-regex ver)
                   nil
                   (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           extended-grapheme-cluster-regex
           core-regex
           postcore-regex))

(defrulel simulation-ok-p-of-legacy-grapheme-cluster-regex
  (simulation-ok-p (legacy-grapheme-cluster-regex ver)
                   t
                   (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           legacy-grapheme-cluster-regex
           legacy-core-regex))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-cluster-regex-equivalence-theorems
  :short "The regular expressions of [UAX #29, Table 1b]
          determine the grapheme clusters of the rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "In each supported version, for every list of code points,
     the clusters that @(tsee extended-grapheme-cluster-regex) determines
     are the extended grapheme clusters,
     and the clusters that @(tsee legacy-grapheme-cluster-regex) determines
     are the legacy grapheme clusters.
     See @(see grapheme-cluster-regex-equivalence) for the proof."))

  (defrule regex-clusters-of-extended-grapheme-cluster-regex
    (equal (regex-clusters (extended-grapheme-cluster-regex ver) cps ver)
           (grapheme-clusters cps ver))
    :enable grapheme-clusters-in-terms-of-grapheme-break-state
    :disable grapheme-clusters-in-terms-of-grapheme-pieces
    :use (:instance regex-clusters-when-simulation-ok-p
                    (r (extended-grapheme-cluster-regex ver))
                    (legacy nil)
                    (ver (version-fix ver))))

  (defrule regex-clusters-of-legacy-grapheme-cluster-regex
    (equal (regex-clusters (legacy-grapheme-cluster-regex ver) cps ver)
           (legacy-grapheme-clusters cps ver))
    :enable legacy-grapheme-clusters-in-terms-of-grapheme-break-state
    :use (:instance regex-clusters-when-simulation-ok-p
                    (r (legacy-grapheme-cluster-regex ver))
                    (legacy t)
                    (ver (version-fix ver)))))
