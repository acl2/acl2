; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "code-point-types")
(include-book "grapheme-clusters")
(include-book "normalization")

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-clusters-of-canonical-equivalents
  :parents (grapheme-cluster-boundaries)
  :short "The grapheme clusters of canonically equivalent texts."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 3] says that grapheme clusters
     remain unchanged across all canonically equivalent forms of a text,
     so that the boundaries are the same
     whether the text is in Normalization Form C (NFC)
     or in Normalization Form D (NFD):
     see @(see normalization) for the forms,
     and @(tsee canonical-equivalent-p) for canonical equivalence.
     This holds for every text without the character
     U+21AE LEFT RIGHT ARROW WITH STROKE,
     in each supported version of Unicode,
     for the extended grapheme clusters
     and for the legacy ones
     (see @(see legacy-grapheme-cluster-boundaries)):
     the grapheme clusters of the NFD form of the text
     are the NFD forms of the grapheme clusters of the text, in order.
     So two canonically equivalent texts
     without that character
     have the same number of clusters,
     and their clusters are canonical equivalents one by one.
     See @(see grapheme-clusters-of-canonical-equivalents-theorems).")
   (xdoc::p
    "U+21AE is the exception.
     Its canonical decomposition is U+2194 LEFT RIGHT ARROW
     followed by U+0338 COMBINING LONG SOLIDUS OVERLAY,
     and U+2194 has the @('Extended_Pictographic') property,
     which U+21AE does not have.
     Rule GB11 keeps a zero width joiner
     with a pictographic character after it,
     so U+1F468 MAN, U+200D ZERO WIDTH JOINER, U+21AE
     is two grapheme clusters, in each variant,
     and its NFD form,
     U+1F468, U+200D, U+2194, U+0338, is one.
     The same text with U+21AE first and U+1F468 last
     is two clusters too, and its NFD form one.")
   (xdoc::p
    "[UAX #29, Section 2] gives a reason for the boundaries
     of a text to be found from those of its NFD form:
     boundaries never occur within a combining character sequence
     [Unicode, D56] or a conjoining sequence.
     That reason does not hold for the extended grapheme clusters.
     U+1000 MYANMAR LETTER KA
     followed by U+102B MYANMAR VOWEL SIGN TALL AA,
     whose general category is @('Spacing_Mark') (Mc),
     is a combining character sequence of two extended grapheme clusters:
     [UAX #29, Table 2] leaves U+102B out of the @('SpacingMark') value
     of @('Grapheme_Cluster_Break'), with a few other spacing marks.
     U+102B is a starter, which canonical ordering does not move,
     so the boundaries can still be found from the NFD form,
     except with U+21AE.")
   (xdoc::p
    "[UAX #29, Section 6.1] names features of the rules
     that make the boundaries the same for canonically equivalent texts:
     there is never a boundary within a sequence of nonspacing marks,
     and never a boundary between a base character
     and the nonspacing marks after it.
     See @(see grapheme-cluster-boundaries-at-nonspacing-marks).")
   (xdoc::p
    "The proof is the same for the two variants,
     and it follows the two steps of NFD.
     Canonical ordering only exchanges adjacent non-starters,
     that is, code points whose @('Canonical_Combining_Class') is not 0.
     In each supported version,
     every non-starter has the @('Grapheme_Cluster_Break') @('Extend'),
     the @('Indic_Conjunct_Break') @('Extend') or @('Linker'),
     and not the @('Extended_Pictographic') property;
     so the rules see the same thing
     whatever the order of adjacent non-starters.
     Canonical decomposition replaces a code point
     by its full canonical decomposition.
     In each supported version,
     for every code point except U+21AE,
     the rules see the decomposition as they see the code point:
     there is no boundary inside the decomposition, in either variant,
     its first code point is seen as the code point
     by the rules that look at the code point after a position,
     and the decomposition, read backward,
     is seen as the code point
     by the rules that look at the code points before a position.
     These facts about the data are checked on every code point,
     and the rest is proved from the definitions."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules of grapheme-boundary-rule-at look at a code point
; just before a position, at a code point just after it,
; and at three summaries of the code points before it.
; We say how a boundary depends on these,
; through the classes of the Grapheme_Cluster_Break values
; that the rules do not tell apart.

(local
 (define before-class ((cp code-point-p) (ver versionp))
   :returns (class symbolp)
   (case (grapheme-cluster-break-kind
          (code-point-grapheme-cluster-break cp ver))
     (:cr :cr)
     ((:control :lf) :control-lf)
     (:l :l)
     ((:lv :v) :lv-v)
     ((:lvt :t) :lvt-t)
     (:prepend :prepend)
     (:zwj :zwj)
     (:regional-indicator :ri)
     (otherwise :other))))

(local
 (define after-class ((cp code-point-p) (ver versionp))
   :returns (class symbolp)
   (case (grapheme-cluster-break-kind
          (code-point-grapheme-cluster-break cp ver))
     (:lf :lf)
     ((:control :cr) :control-cr)
     ((:l :lv :lvt) :l-lv-lvt)
     (:v :v)
     (:t :t)
     ((:extend :zwj) :extend-zwj)
     (:spacing-mark :spacing-mark)
     (:regional-indicator :ri)
     (otherwise :other))))

(local
 (define consonant-p ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (equal (code-point-indic-conjunct-break cp ver)
          (indic-conjunct-break-consonant))))

(local
 (define zwj-pictographic-before-p ((before code-point-listp) (ver versionp))
   :guard (consp before)
   :returns (yes/no booleanp)
   (and (eq (before-class (car before) ver) :zwj)
        (gb11-pictographic-before-p (cdr before) ver))
   :hooks nil))

(local
 (define boundary-of-classes ((legacy booleanp)
                              (a symbolp)
                              (b symbolp)
                              (b-consonant booleanp)
                              (b-pictographic booleanp)
                              (conjunct booleanp)
                              (zwj-pictographic booleanp)
                              (ris natp))
   :returns (yes/no booleanp)
   (cond ((and (eq a :cr) (eq b :lf)) nil)
         ((member-eq a '(:cr :control-lf)) t)
         ((member-eq b '(:lf :control-cr)) t)
         ((and (eq a :l) (member-eq b '(:l-lv-lvt :v))) nil)
         ((and (eq a :lv-v) (member-eq b '(:v :t))) nil)
         ((and (eq a :lvt-t) (eq b :t)) nil)
         ((eq b :extend-zwj) nil)
         ((and (not legacy) (eq b :spacing-mark)) nil)
         ((and (not legacy) (eq a :prepend)) nil)
         ((and (not legacy) b-consonant conjunct) nil)
         ((and zwj-pictographic b-pictographic) nil)
         ((and (eq b :ri) (oddp (nfix ris))) nil)
         (t t))
   :hooks nil))

(local
 (in-theory (disable grapheme-clusters-from-in-terms-of-grapheme-pieces
                     grapheme-clusters-in-terms-of-grapheme-pieces)))

(defruledl grapheme-boundary-p-in-terms-of-classes
  (implies (and (consp before)
                (consp after))
           (equal (grapheme-boundary-p before after ver)
                  (boundary-of-classes
                   nil
                   (before-class (car before) ver)
                   (after-class (car after) ver)
                   (consonant-p (car after) ver)
                   (extended-pictographic-p (car after) ver)
                   (gb9c-left-context-p before ver)
                   (zwj-pictographic-before-p before ver)
                   (regional-indicators-before before ver))))
  :enable (grapheme-boundary-p
           grapheme-boundary-rule-at
           grapheme-boundary-rule-breaks-p
           boundary-of-classes
           before-class
           after-class
           consonant-p
           zwj-pictographic-before-p
           member-equal
           nfix))

(defruledl legacy-grapheme-boundary-p-in-terms-of-classes
  (implies (and (consp before)
                (consp after))
           (equal (legacy-grapheme-boundary-p before after ver)
                  (boundary-of-classes
                   t
                   (before-class (car before) ver)
                   (after-class (car after) ver)
                   (consonant-p (car after) ver)
                   (extended-pictographic-p (car after) ver)
                   (gb9c-left-context-p before ver)
                   (zwj-pictographic-before-p before ver)
                   (regional-indicators-before before ver))))
  :enable (legacy-grapheme-boundary-p
           legacy-grapheme-boundary-rule-at
           grapheme-boundary-rule-breaks-p
           boundary-of-classes
           before-class
           after-class
           zwj-pictographic-before-p
           member-equal
           nfix))

; The proof is for both variants of grapheme clusters at once:
; LEGACY is t for the legacy variant and nil for the extended one.

(local
 (define gc-boundary-p ((legacy booleanp)
                        (before code-point-listp)
                        (after code-point-listp)
                        (ver versionp))
   :returns (yes/no booleanp)
   (if legacy
       (legacy-grapheme-boundary-p before after ver)
     (grapheme-boundary-p before after ver))))

(defruledl gc-boundary-p-in-terms-of-classes
  (implies (and (consp before)
                (consp after))
           (equal (gc-boundary-p legacy before after ver)
                  (boundary-of-classes
                   legacy
                   (before-class (car before) ver)
                   (after-class (car after) ver)
                   (consonant-p (car after) ver)
                   (extended-pictographic-p (car after) ver)
                   (gb9c-left-context-p before ver)
                   (zwj-pictographic-before-p before ver)
                   (regional-indicators-before before ver))))
  :enable (gc-boundary-p
           grapheme-boundary-p-in-terms-of-classes
           legacy-grapheme-boundary-p-in-terms-of-classes
           boundary-of-classes))

(local
 (define gc-clusters-from ((legacy booleanp)
                           (before code-point-listp)
                           (after code-point-listp)
                           (ver versionp))
   :returns (clusters code-point-list-listp)
   (b* (((when (endp after)) nil)
        (cp (code-point-fix (car after)))
        (before (cons cp (code-point-list-fix before)))
        (clusters (gc-clusters-from legacy before (cdr after) ver))
        ((when (or (endp clusters)
                   (gc-boundary-p legacy before (cdr after) ver)))
         (cons (list cp) clusters)))
     (cons (cons cp (car clusters))
           (cdr clusters)))
   :verify-guards nil
   ///
   (defrule consp-of-gc-clusters-from
     (equal (consp (gc-clusters-from legacy before after ver))
            (consp after))
     :induct t)))

(defruledl grapheme-clusters-from-in-terms-of-gc-clusters-from
  (equal (grapheme-clusters-from before after ver)
         (gc-clusters-from nil before after ver))
  :induct (grapheme-clusters-from before after ver)
  :enable (gc-clusters-from grapheme-clusters-from gc-boundary-p))

(defruledl legacy-grapheme-clusters-from-in-terms-of-gc-clusters-from
  (equal (legacy-grapheme-clusters-from before after ver)
         (gc-clusters-from t before after ver))
  :induct (legacy-grapheme-clusters-from before after ver)
  :enable (gc-clusters-from legacy-grapheme-clusters-from gc-boundary-p))

(defrulel gc-boundary-p-when-not-consp
  (and (implies (not (consp before))
                (equal (gc-boundary-p legacy before after ver)
                       (consp after)))
       (implies (not (consp after))
                (equal (gc-boundary-p legacy before after ver)
                       (consp before))))
  :enable (gc-boundary-p grapheme-boundary-p legacy-grapheme-boundary-p))

(defrulel gc-clusters-from-when-not-consp
  (implies (not (consp after))
           (equal (gc-clusters-from legacy before after ver)
                  nil))
  :expand (gc-clusters-from legacy before after ver))

(defrulel gc-clusters-from-of-list
  (equal (gc-clusters-from legacy before (list cp) ver)
         (list (list (code-point-fix cp))))
  :expand ((gc-clusters-from legacy before (list cp) ver)
           (gc-clusters-from legacy
                             (cons (code-point-fix cp)
                                   (code-point-list-fix before))
                             nil
                             ver)))

(defrulel car-of-car-of-gc-clusters-from
  (implies (consp after)
           (equal (car (car (gc-clusters-from legacy before after ver)))
                  (code-point-fix (car after))))
  :expand (gc-clusters-from legacy before after ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Canonical ordering.

; Facts about the non-starters, checked on every code point.

(local
 (define non-starter-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (or (starter-p cp ver)
       (and (equal (code-point-grapheme-cluster-break cp ver)
                   (grapheme-cluster-break-extend))
            (member-eq (indic-conjunct-break-kind
                        (code-point-indic-conjunct-break cp ver))
                       '(:extend :linker))
            (not (consonant-p cp ver))
            (not (extended-pictographic-p cp ver))
            t))
   :hooks nil))

(local
 (std::deflist non-starter-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (non-starter-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel non-starter-ok-listp-of-all-code-points
  (non-starter-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable non-starter-ok-listp-of-cons)

(defruledl non-starter-ok-of-any
  (non-starter-ok (code-point-fix cp) (version-fix ver))
  :use (:instance non-starter-ok-when-member-equal-of-non-starter-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver))))

(local
 (define linker-p ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (equal (indic-conjunct-break-kind (code-point-indic-conjunct-break cp ver))
          :linker)))

(defrulel non-starter-facts
  (implies (not (starter-p cp ver))
           (and (equal (code-point-grapheme-cluster-break cp ver)
                       (grapheme-cluster-break-extend))
                (equal (indic-conjunct-break-kind
                        (code-point-indic-conjunct-break cp ver))
                       (if (linker-p cp ver) :linker :extend))
                (not (consonant-p cp ver))
                (not (extended-pictographic-p cp ver))))
  :enable (non-starter-ok linker-p)
  :use non-starter-ok-of-any)

(defrulel classes-when-not-starter-p
  (implies (not (starter-p cp ver))
           (and (equal (before-class cp ver) :other)
                (equal (after-class cp ver) :extend-zwj)))
  :enable (before-class after-class))

; Two adjacent non-starters can be exchanged
; anywhere in the code points before a position.

(defrulel gb9c-conjunct-before-p-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (gb9c-conjunct-before-p (append v (list* p q b)) linker ver)
                  (gb9c-conjunct-before-p (append v (list* q p b)) linker ver)))
  :induct (gb9c-conjunct-before-p v linker ver)
  :enable gb9c-conjunct-before-p)

(defrulel gb9c-linker-before-p-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (gb9c-linker-before-p (append v (list* p q b)) ver)
                  (gb9c-linker-before-p (append v (list* q p b)) ver)))
  :induct (gb9c-linker-before-p v ver)
  :enable gb9c-linker-before-p)

(defrulel gb9c-left-context-p-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (gb9c-left-context-p (append v (list* p q b)) ver)
                  (gb9c-left-context-p (append v (list* q p b)) ver)))
  :enable gb9c-left-context-p)

(defrulel gb11-pictographic-before-p-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (gb11-pictographic-before-p (append v (list* p q b)) ver)
                  (gb11-pictographic-before-p (append v (list* q p b)) ver)))
  :induct (gb11-pictographic-before-p v ver)
  :enable gb11-pictographic-before-p)

(defrulel regional-indicators-before-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (regional-indicators-before (append v (list* p q b)) ver)
                  (regional-indicators-before (append v (list* q p b)) ver)))
  :induct (regional-indicators-before v ver)
  :enable regional-indicators-before)

(defrulel zwj-pictographic-before-p-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (zwj-pictographic-before-p (append v (list* p q b)) ver)
                  (zwj-pictographic-before-p (append v (list* q p b)) ver)))
  :enable zwj-pictographic-before-p
  :cases ((consp v)))

(defrulel before-class-of-car-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (before-class (car (append v (list* p q b))) ver)
                  (before-class (car (append v (list* q p b))) ver)))
  :cases ((consp v)))

(defrulel gc-boundary-p-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (gc-boundary-p legacy (append v (list* p q b)) after ver)
                  (gc-boundary-p legacy (append v (list* q p b)) after ver)))
  :cases ((consp after))
  :enable gc-boundary-p-in-terms-of-classes)

(defrulel gc-boundary-p-of-swap-at-start
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (gc-boundary-p legacy (list* p q b) after ver)
                  (gc-boundary-p legacy (list* q p b) after ver)))
  :cases ((consp after))
  :enable (gc-boundary-p-in-terms-of-classes
           gb9c-left-context-p
           gb9c-conjunct-before-p
           gb9c-linker-before-p
           zwj-pictographic-before-p
           regional-indicators-before))

(defrulel gc-boundary-p-of-swap-after-one
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver)))
           (equal (gc-boundary-p legacy (cons a (append v (list* p q b)))
                                       after
                                       ver)
                  (gc-boundary-p legacy (cons a (append v (list* q p b)))
                                       after
                                       ver)))
  :cases ((consp after))
  :enable (gc-boundary-p-in-terms-of-classes
           gb9c-left-context-p
           gb9c-conjunct-before-p
           gb9c-linker-before-p
           zwj-pictographic-before-p
           regional-indicators-before))

(local
 (defun swap-induct (v after)
   (if (atom after)
       v
     (swap-induct (cons (code-point-fix (car after)) v) (cdr after)))))

(defrulel gc-clusters-from-of-swap
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver))
                (code-point-listp v)
                (code-point-p p)
                (code-point-p q)
                (code-point-listp b))
           (equal (gc-clusters-from legacy (append v (list* p q b)) after ver)
                  (gc-clusters-from legacy (append v (list* q p b)) after ver)))
  :induct (swap-induct v after)
  :expand ((gc-clusters-from legacy (append v (list* p q b)) after ver)
           (gc-clusters-from legacy (append v (list* q p b)) after ver)))

(defrulel gc-clusters-from-of-swap-at-start
  (implies (and (not (starter-p p ver))
                (not (starter-p q ver))
                (code-point-p p)
                (code-point-p q)
                (code-point-listp b))
           (equal (gc-clusters-from legacy (list* p q b) after ver)
                  (gc-clusters-from legacy (list* q p b) after ver)))
  :use (:instance gc-clusters-from-of-swap (v nil)))

; Putting a non-starter in its place in a canonically ordered list
; changes only the first cluster.

(defrulel gc-boundary-p-between-non-starters
  (implies (and (not (starter-p a ver))
                (consp after)
                (not (starter-p (car after) ver)))
           (not (gc-boundary-p legacy (cons a before) after ver)))
  :enable (gc-boundary-p-in-terms-of-classes
           boundary-of-classes))

(defrulel not-starter-p-of-car-of-canonical-order-insert
  (implies (not (starter-p cp ver))
           (not (starter-p (car (canonical-order-insert cp cps ver)) ver)))
  :induct (canonical-order-insert cp cps ver)
  :enable (canonical-order-insert starter-p))

(defrulel consp-of-canonical-order-insert
  (consp (canonical-order-insert cp cps ver))
  :enable canonical-order-insert)

(local
 (defun insert-induct (cp cps before ver)
   (if (atom cps)
       before
     (if (and (not (equal (canonical-combining-class (car cps) ver) 0))
              (< (canonical-combining-class (car cps) ver)
                 (canonical-combining-class cp ver)))
         (insert-induct cp (cdr cps) (cons (car cps) before) ver)
       before))))

(defrulel gc-clusters-from-of-canonical-order-insert
  (implies (and (not (starter-p cp ver))
                (code-point-p cp)
                (code-point-listp cps)
                (code-point-listp before))
           (equal (gc-clusters-from legacy before
                                          (canonical-order-insert cp cps ver)
                                          ver)
                  (b* ((clusters (gc-clusters-from legacy before
                                                         (cons cp cps)
                                                         ver)))
                    (cons (canonical-order-insert cp (cdr (car clusters)) ver)
                          (cdr clusters)))))
  :induct (insert-induct cp cps before ver)
  :enable (canonical-order-insert starter-p)
  :expand ((gc-clusters-from legacy before (cons cp cps) ver)
           (gc-clusters-from legacy before
                                   (cons (car cps)
                                         (canonical-order-insert cp
                                                                 (cdr cps)
                                                                 ver))
                                   ver)
           (gc-clusters-from legacy before (list (car cps) cp) ver)
           (gc-clusters-from legacy (cons (car cps) before)
                                   (cons cp (cdr cps))
                                   ver)
           (gc-clusters-from legacy (cons cp before) cps ver)))

; The clusters of the canonical order of a list
; are the canonical orders of the clusters of the list.

(local
 (define canonical-order-of-each ((cpss code-point-list-listp)
                                  (ver versionp))
   :returns (new-cpss code-point-list-listp)
   (if (endp cpss)
       nil
     (cons (canonical-order (car cpss) ver)
           (canonical-order-of-each (cdr cpss) ver)))
   :hooks nil
   ///
   (defrule canonical-order-of-each-of-cons
     (equal (canonical-order-of-each (cons cps cpss) ver)
            (cons (canonical-order cps ver)
                  (canonical-order-of-each cpss ver)))
     :expand (canonical-order-of-each (cons cps cpss) ver))
   (defrule canonical-order-of-each-when-not-consp
     (implies (not (consp cpss))
              (equal (canonical-order-of-each cpss ver)
                     nil))
     :expand (canonical-order-of-each cpss ver))
   (defrule consp-of-canonical-order-of-each
     (equal (consp (canonical-order-of-each cpss ver))
            (consp cpss))
     :expand (canonical-order-of-each cpss ver))
   (defrule car-of-canonical-order-of-each
     (equal (car (canonical-order-of-each cpss ver))
            (if (consp cpss) (canonical-order (car cpss) ver) nil))
     :expand (canonical-order-of-each cpss ver))
   (defrule cdr-of-canonical-order-of-each
     (equal (cdr (canonical-order-of-each cpss ver))
            (canonical-order-of-each (cdr cpss) ver))
     :expand (canonical-order-of-each cpss ver))))

(defrulel canonical-order-of-list
  (equal (canonical-order (list cp) ver)
         (list (code-point-fix cp)))
  :enable (canonical-order canonical-order-insert))

(defrulel canonical-order-of-cons-when-starter-p
  (implies (starter-p cp ver)
           (equal (canonical-order (cons cp cps) ver)
                  (cons (code-point-fix cp) (canonical-order cps ver))))
  :enable (canonical-order starter-p))

(defrulel canonical-order-of-cons-when-not-starter-p
  (implies (not (starter-p cp ver))
           (equal (canonical-order (cons cp cps) ver)
                  (canonical-order-insert cp (canonical-order cps ver) ver)))
  :enable (canonical-order
           starter-p
           canonical-order-insert-of-code-point-fix-cp)
  :expand (canonical-order (cons cp cps) ver))

(defruledl canonical-order-in-terms-of-starter-p
  (equal (canonical-order cps ver)
         (if (consp cps)
             (if (starter-p (car cps) ver)
                 (cons (code-point-fix (car cps))
                       (canonical-order (cdr cps) ver))
               (canonical-order-insert (car cps)
                                       (canonical-order (cdr cps) ver)
                                       ver))
           nil))
  :rule-classes :definition
  :enable (canonical-order
           starter-p
           canonical-order-insert-of-code-point-fix-cp))

(defrulel consp-of-canonical-order
  (equal (consp (canonical-order cps ver))
         (consp cps))
  :induct (canonical-order cps ver)
  :enable canonical-order)

(defrulel car-of-canonical-order-when-starter-p
  (implies (and (consp cps)
                (starter-p (car cps) ver))
           (equal (car (canonical-order cps ver))
                  (code-point-fix (car cps))))
  :expand ((:with canonical-order-in-terms-of-starter-p
            (canonical-order cps ver))))

(defrulel not-starter-p-of-car-of-canonical-order
  (implies (and (consp cps)
                (not (starter-p (car cps) ver)))
           (not (starter-p (car (canonical-order cps ver)) ver)))
  :expand ((:with canonical-order-in-terms-of-starter-p
            (canonical-order cps ver))))

(defrulel gc-boundary-p-of-canonical-order
  (implies (consp before)
           (equal (gc-boundary-p legacy before (canonical-order cps ver) ver)
                  (gc-boundary-p legacy before cps ver)))
  :cases ((not (consp cps))
          (starter-p (car cps) ver))
  :enable gc-boundary-p-in-terms-of-classes)

(local
 (defun order-induct (cps before)
   (if (atom cps)
       before
     (order-induct (cdr cps) (cons (code-point-fix (car cps)) before)))))

(defrulel gc-clusters-from-of-canonical-order
  (implies (and (code-point-listp before)
                (code-point-listp cps))
           (equal (gc-clusters-from legacy before (canonical-order cps ver) ver)
                  (canonical-order-of-each
                   (gc-clusters-from legacy before cps ver)
                   ver)))
  :induct (order-induct cps before)
  :expand ((:with canonical-order-in-terms-of-starter-p
            (canonical-order cps ver))
           (gc-clusters-from legacy before cps ver)
           (gc-clusters-from legacy before
                                   (cons (car cps)
                                         (canonical-order (cdr cps) ver))
                                   ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Canonical decomposition.

; Two adjacent code points between which no rule makes a boundary,
; in either variant, whatever comes before and after them:
; rules GB3 to GB9 decide the position from the two alone.

(local
 (define pair-no-break-p ((a code-point-p) (b code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((a-class (before-class a ver))
        (b-class (after-class b ver)))
     (and (not (member-eq a-class '(:cr :control-lf)))
          (not (member-eq b-class '(:lf :control-cr)))
          (or (and (eq a-class :l) (member-eq b-class '(:l-lv-lvt :v)))
              (and (eq a-class :lv-v) (member-eq b-class '(:v :t)))
              (and (eq a-class :lvt-t) (eq b-class :t))
              (eq b-class :extend-zwj))
          t))))

(local
 (define pairs-no-break-p ((cps code-point-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (endp (cdr cps))
       (and (pair-no-break-p (car cps) (cadr cps) ver)
            (pairs-no-break-p (cdr cps) ver)))
   :hooks ((:fix :omit (cps)))))

(defrulel gc-boundary-p-when-pair-no-break-p
  (implies (and (consp after)
                (pair-no-break-p a (car after) ver))
           (not (gc-boundary-p legacy (cons a before) after ver)))
  :enable (gc-boundary-p-in-terms-of-classes
           boundary-of-classes
           pair-no-break-p))

; The summaries of the code points before a position
; are computed by going back over them.
; For a list followed by other code points,
; each summary is either found in the list,
; or found in the other code points from a state that the list gives.
; These transitions say which.

(local
 (define conjunct-transition ((cps code-point-listp)
                              (linker booleanp)
                              (ver versionp))
   :returns (mv (done booleanp) (value booleanp) (new-linker booleanp))
   (b* (((when (endp cps)) (mv nil nil (acl2::bool-fix linker)))
        (incb (indic-conjunct-break-kind
               (code-point-indic-conjunct-break (car cps) ver))))
     (case incb
       (:extend (conjunct-transition (cdr cps) linker ver))
       (:linker (conjunct-transition (cdr cps) t ver))
       (:consonant (mv t (acl2::bool-fix linker) nil))
       (otherwise (mv t nil nil))))))

(local
 (define linker-transition ((cps code-point-listp) (ver versionp))
   :returns (mv (done booleanp) (value booleanp))
   (b* (((when (endp cps)) (mv nil nil))
        (incb (indic-conjunct-break-kind
               (code-point-indic-conjunct-break (car cps) ver))))
     (case incb
       (:extend (linker-transition (cdr cps) ver))
       (:linker (mv t t))
       (otherwise (mv t nil))))))

(local
 (define pictographic-transition ((cps code-point-listp) (ver versionp))
   :returns (mv (done booleanp) (value booleanp))
   (b* (((when (endp cps)) (mv nil nil))
        (cp (car cps)))
     (if (equal (code-point-grapheme-cluster-break cp ver)
                (grapheme-cluster-break-extend))
         (pictographic-transition (cdr cps) ver)
       (mv t (extended-pictographic-p cp ver))))))

(local
 (define regional-indicator-transition ((cps code-point-listp)
                                        (ver versionp))
   :returns (mv (done booleanp) (count natp))
   (b* (((when (endp cps)) (mv nil 0))
        ((unless (equal (code-point-grapheme-cluster-break (car cps) ver)
                        (grapheme-cluster-break-regional-indicator)))
         (mv t 0))
        ((mv done count) (regional-indicator-transition (cdr cps) ver)))
     (mv done (1+ (nfix count))))))

(defrulel natp-of-regional-indicator-transition-count
  (natp (mv-nth 1 (regional-indicator-transition cps ver)))
  :rule-classes :type-prescription)

(defrulel gb9c-conjunct-before-p-of-append
  (equal (gb9c-conjunct-before-p (append u r) linker ver)
         (b* (((mv done value new-linker)
               (conjunct-transition u linker ver)))
           (if done value (gb9c-conjunct-before-p r new-linker ver))))
  :induct (conjunct-transition u linker ver)
  :enable (conjunct-transition gb9c-conjunct-before-p))

(defrulel gb9c-linker-before-p-of-append
  (equal (gb9c-linker-before-p (append u r) ver)
         (b* (((mv done value) (linker-transition u ver)))
           (if done value (gb9c-linker-before-p r ver))))
  :induct (linker-transition u ver)
  :enable (linker-transition gb9c-linker-before-p))

(defrulel gb11-pictographic-before-p-of-append
  (equal (gb11-pictographic-before-p (append u r) ver)
         (b* (((mv done value) (pictographic-transition u ver)))
           (if done value (gb11-pictographic-before-p r ver))))
  :induct (pictographic-transition u ver)
  :enable (pictographic-transition gb11-pictographic-before-p))

(defrulel regional-indicators-before-of-append
  (equal (regional-indicators-before (append u r) ver)
         (b* (((mv done count) (regional-indicator-transition u ver)))
           (if done count (+ count (regional-indicators-before r ver)))))
  :induct (regional-indicator-transition u ver)
  :enable (regional-indicator-transition regional-indicators-before nfix fix))

; Facts about the canonical decompositions, checked on every code point:
; for each code point but U+21AE,
; no rule makes a boundary inside its decomposition,
; the rules that look after a position
; see the first code point of the decomposition as the code point,
; and those that look before a position
; see the decomposition, read backward, as the code point.
; The decomposition of a zero width joiner or a regional indicator
; is the code point itself.

(local
 (define decomposition-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (or (equal (code-point-fix cp) #x21ae)
       (b* ((cp (code-point-fix cp))
            (d (decomposition cp nil ver))
            (rd (rev d)))
         (and (pairs-no-break-p d ver)
              (equal (after-class (car d) ver) (after-class cp ver))
              (equal (consonant-p (car d) ver) (consonant-p cp ver))
              (equal (extended-pictographic-p (car d) ver)
                     (extended-pictographic-p cp ver))
              (equal (before-class (car rd) ver) (before-class cp ver))
              (equal (mv-list 3 (conjunct-transition rd nil ver))
                     (mv-list 3 (conjunct-transition (list cp) nil ver)))
              (equal (mv-list 3 (conjunct-transition rd t ver))
                     (mv-list 3 (conjunct-transition (list cp) t ver)))
              (equal (mv-list 2 (linker-transition rd ver))
                     (mv-list 2 (linker-transition (list cp) ver)))
              (equal (mv-list 2 (pictographic-transition rd ver))
                     (mv-list 2 (pictographic-transition (list cp) ver)))
              (equal (mv-list 2 (regional-indicator-transition rd ver))
                     (mv-list 2 (regional-indicator-transition (list cp)
                                                               ver)))
              (or (not (member-eq (before-class cp ver) '(:zwj :ri)))
                  (equal d (list cp))))))
   :hooks nil))

(local
 (std::deflist decomposition-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (decomposition-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel decomposition-ok-listp-of-all-code-points
  (decomposition-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable decomposition-ok-listp-of-cons)

(defruledl decomposition-ok-of-any
  (decomposition-ok (code-point-fix cp) (version-fix ver))
  :use (:instance decomposition-ok-when-member-equal-of-decomposition-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver))))

(defrulel decomposition-facts
  (implies (not (equal (code-point-fix cp) #x21ae))
           (b* ((d (decomposition cp nil ver)))
             (and (pairs-no-break-p d ver)
                  (equal (after-class (car d) ver) (after-class cp ver))
                  (equal (consonant-p (car d) ver) (consonant-p cp ver))
                  (equal (extended-pictographic-p (car d) ver)
                         (extended-pictographic-p cp ver))
                  (equal (before-class (car (rev d)) ver)
                         (before-class cp ver))
                  (implies (booleanp linker)
                           (equal (conjunct-transition (rev d) linker ver)
                                  (conjunct-transition (list cp) linker ver)))
                  (equal (linker-transition (rev d) ver)
                         (linker-transition (list cp) ver))
                  (equal (pictographic-transition (rev d) ver)
                         (pictographic-transition (list cp) ver))
                  (equal (regional-indicator-transition (rev d) ver)
                         (regional-indicator-transition (list cp) ver))
                  (implies (member-eq (before-class cp ver) '(:zwj :ri))
                           (equal d (list (code-point-fix cp)))))))
  :cases (linker)
  :enable (decomposition-ok booleanp)
  :use decomposition-ok-of-any)

; The code points before a position, after decomposition,
; in reverse order as they are in the rules.

(local
 (define decompose-before ((before code-point-listp) (ver versionp))
   :returns (new-before code-point-listp)
   (if (endp before)
       nil
     (append (rev (decomposition (car before) nil ver))
             (decompose-before (cdr before) ver)))
   ///
   (defrule decompose-before-of-cons
     (equal (decompose-before (cons cp before) ver)
            (append (rev (decomposition cp nil ver))
                    (decompose-before before ver)))
     :expand (decompose-before (cons cp before) ver))
   (defrule decompose-before-when-not-consp
     (implies (not (consp before))
              (equal (decompose-before before ver)
                     nil))
     :expand (decompose-before before ver))
   (defrule consp-of-decompose-before
     (equal (consp (decompose-before before ver))
            (consp before))
     :expand (decompose-before before ver))))

(defrulel not-equal-of-car-when-not-member-equal
  (implies (and (not (member-equal x l))
                (consp l))
           (not (equal (car l) x))))

(defrulel gb9c-conjunct-before-p-of-decompose-before
  (implies (and (code-point-listp before)
                (not (member-equal #x21ae before))
                (booleanp linker))
           (equal (gb9c-conjunct-before-p (decompose-before before ver)
                                          linker
                                          ver)
                  (gb9c-conjunct-before-p before linker ver)))
  :induct (gb9c-conjunct-before-p before linker ver)
  :enable (gb9c-conjunct-before-p conjunct-transition))

(defrulel gb9c-linker-before-p-of-decompose-before
  (implies (and (code-point-listp before)
                (not (member-equal #x21ae before)))
           (equal (gb9c-linker-before-p (decompose-before before ver) ver)
                  (gb9c-linker-before-p before ver)))
  :induct (gb9c-linker-before-p before ver)
  :enable (gb9c-linker-before-p linker-transition))

(defrulel gb11-pictographic-before-p-of-decompose-before
  (implies (and (code-point-listp before)
                (not (member-equal #x21ae before)))
           (equal (gb11-pictographic-before-p (decompose-before before ver)
                                              ver)
                  (gb11-pictographic-before-p before ver)))
  :induct (gb11-pictographic-before-p before ver)
  :enable (gb11-pictographic-before-p pictographic-transition))

(defrulel regional-indicators-before-of-decompose-before
  (implies (and (code-point-listp before)
                (not (member-equal #x21ae before)))
           (equal (regional-indicators-before (decompose-before before ver)
                                              ver)
                  (regional-indicators-before before ver)))
  :induct (regional-indicators-before before ver)
  :enable (regional-indicators-before regional-indicator-transition))

(defrulel gb9c-left-context-p-of-decompose-before
  (implies (and (code-point-listp before)
                (not (member-equal #x21ae before)))
           (equal (gb9c-left-context-p (decompose-before before ver) ver)
                  (gb9c-left-context-p before ver)))
  :enable gb9c-left-context-p)

(defrulel before-class-of-car-of-decompose-before
  (implies (and (consp before)
                (not (equal (code-point-fix (car before)) #x21ae)))
           (equal (before-class (car (decompose-before before ver)) ver)
                  (before-class (car before) ver)))
  :expand (decompose-before before ver))

(defrulel zwj-pictographic-before-p-of-decompose-before
  (implies (and (code-point-listp before)
                (not (member-equal #x21ae before)))
           (equal (zwj-pictographic-before-p (decompose-before before ver) ver)
                  (zwj-pictographic-before-p before ver)))
  :enable zwj-pictographic-before-p
  :expand (decompose-before before ver))

(local (in-theory (disable decompose-before-of-cons)))

(defrulel decompose-before-of-cons-backward
  (equal (append (rev (decomposition cp nil ver))
                 (decompose-before before ver))
         (decompose-before (cons cp before) ver))
  :enable decompose-before-of-cons)

(defrulel car-of-decompose
  (implies (consp cps)
           (equal (car (decompose cps nil ver))
                  (car (decomposition (car cps) nil ver))))
  :expand (decompose cps nil ver))

(defrulel gc-boundary-p-of-decompose
  (implies (and (code-point-listp before)
                (code-point-listp after)
                (not (member-equal #x21ae before))
                (not (member-equal #x21ae after)))
           (equal (gc-boundary-p legacy (decompose-before before ver)
                                       (decompose after nil ver)
                                       ver)
                  (gc-boundary-p legacy before after ver)))
  :cases ((and (consp before) (consp after)))
  :enable gc-boundary-p-in-terms-of-classes)

; The clusters of a list that starts with a list without boundaries.

(local
 (defun append-induct (u before)
   (if (or (atom u) (atom (cdr u)))
       before
     (append-induct (cdr u) (cons (car u) before)))))

(defrulel gc-clusters-from-when-pairs-no-break-p
  (implies (and (consp u)
                (pairs-no-break-p u ver)
                (code-point-listp u)
                (code-point-listp before))
           (equal (gc-clusters-from legacy before u ver)
                  (list u)))
  :induct (append-induct u before)
  :enable pairs-no-break-p
  :expand ((gc-clusters-from legacy before u ver)))

(defrulel gc-clusters-from-of-append
  (implies (and (consp u)
                (pairs-no-break-p u ver)
                (code-point-listp u)
                (code-point-listp before)
                (code-point-listp w))
           (equal (gc-clusters-from legacy before (append u w) ver)
                  (b* ((before (append (rev u) before))
                       (clusters (gc-clusters-from legacy before w ver)))
                    (if (or (endp clusters)
                            (gc-boundary-p legacy before w ver))
                        (cons u clusters)
                      (cons (append u (car clusters)) (cdr clusters))))))
  :induct (append-induct u before)
  :enable pairs-no-break-p
  :expand ((gc-clusters-from legacy before (append u w) ver)
           (gc-clusters-from legacy before (cons (car u) w) ver)))

; The clusters of the decomposition of a list
; are the decompositions of the clusters of the list.

(local
 (define decompose-each ((cpss code-point-list-listp) (ver versionp))
   :returns (new-cpss code-point-list-listp)
   (if (endp cpss)
       nil
     (cons (decompose (car cpss) nil ver)
           (decompose-each (cdr cpss) ver)))
   :hooks nil
   ///
   (defrule decompose-each-of-cons
     (equal (decompose-each (cons cps cpss) ver)
            (cons (decompose cps nil ver)
                  (decompose-each cpss ver)))
     :expand (decompose-each (cons cps cpss) ver))
   (defrule decompose-each-when-not-consp
     (implies (not (consp cpss))
              (equal (decompose-each cpss ver)
                     nil))
     :expand (decompose-each cpss ver))
   (defrule consp-of-decompose-each
     (equal (consp (decompose-each cpss ver))
            (consp cpss))
     :expand (decompose-each cpss ver))
   (defrule car-of-decompose-each
     (equal (car (decompose-each cpss ver))
            (if (consp cpss) (decompose (car cpss) nil ver) nil))
     :expand (decompose-each cpss ver))
   (defrule cdr-of-decompose-each
     (equal (cdr (decompose-each cpss ver))
            (decompose-each (cdr cpss) ver))
     :expand (decompose-each cpss ver))))

(defrulel decompose-of-cons
  (equal (decompose (cons cp cps) nil ver)
         (append (decomposition cp nil ver)
                 (decompose cps nil ver)))
  :expand (decompose (cons cp cps) nil ver))

(defrulel gc-clusters-from-of-decompose
  (implies (and (code-point-listp before)
                (code-point-listp after)
                (not (member-equal #x21ae before))
                (not (member-equal #x21ae after)))
           (equal (gc-clusters-from legacy (decompose-before before ver)
                                          (decompose after nil ver)
                                          ver)
                  (decompose-each (gc-clusters-from legacy before after ver)
                                  ver)))
  :induct (order-induct after before)
  :expand ((decompose after nil ver)
           (gc-clusters-from legacy before after ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfd-of-each ((cpss code-point-list-listp) (ver versionp))
  :returns (new-cpss code-point-list-listp)
  :short "The Normalization Form D (NFD) of each list of code points
          of a list, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee nfd)."))
  (if (endp cpss)
      nil
    (cons (nfd (car cpss) ver)
          (nfd-of-each (cdr cpss) ver)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(defrulel canonical-order-of-each-of-decompose-each
  (equal (canonical-order-of-each (decompose-each cpss ver) ver)
         (nfd-of-each cpss ver))
  :induct (len cpss)
  :enable (nfd-of-each nfd len))

(defrulel not-member-equal-of-code-point-list-fix
  (implies (not (member-equal #x21ae cps))
           (not (member-equal #x21ae (code-point-list-fix cps))))
  :induct (len cps)
  :enable (code-point-fix len))

(defrulel gc-clusters-from-of-nfd
  (implies (not (member-equal #x21ae cps))
           (equal (gc-clusters-from legacy nil (nfd cps ver) ver)
                  (nfd-of-each (gc-clusters-from legacy nil cps ver) ver)))
  :enable nfd
  :use (:instance gc-clusters-from-of-decompose
                  (before nil)
                  (after (code-point-list-fix cps))))

(defsection grapheme-clusters-of-canonical-equivalents-theorems
  :short "The grapheme clusters of the NFD form of a text,
          and of canonically equivalent texts."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a text without U+21AE,
     the extended grapheme clusters of its NFD form
     are the NFD forms of its extended grapheme clusters,
     and the same holds for the legacy grapheme clusters.
     For two canonically equivalent texts without U+21AE,
     the NFD forms of their clusters are the same, in each variant.
     U+1F468, U+200D, U+21AE is a text
     whose clusters are not those of its NFD form, in each variant.
     U+1000, U+102B is a combining character sequence
     of two extended grapheme clusters."))

  (defrule grapheme-clusters-of-nfd
    (implies (not (member-equal #x21ae cps))
             (equal (grapheme-clusters (nfd cps ver) ver)
                    (nfd-of-each (grapheme-clusters cps ver) ver)))
    :enable (grapheme-clusters
             grapheme-clusters-from-in-terms-of-gc-clusters-from))

  (defrule legacy-grapheme-clusters-of-nfd
    (implies (not (member-equal #x21ae cps))
             (equal (legacy-grapheme-clusters (nfd cps ver) ver)
                    (nfd-of-each (legacy-grapheme-clusters cps ver) ver)))
    :enable (legacy-grapheme-clusters
             legacy-grapheme-clusters-from-in-terms-of-gc-clusters-from))

  (defruledl nfd-of-each-of-grapheme-clusters
    (implies (not (member-equal #x21ae cps))
             (equal (nfd-of-each (grapheme-clusters cps ver) ver)
                    (grapheme-clusters (nfd cps ver) ver))))

  (defruledl nfd-of-each-of-legacy-grapheme-clusters
    (implies (not (member-equal #x21ae cps))
             (equal (nfd-of-each (legacy-grapheme-clusters cps ver) ver)
                    (legacy-grapheme-clusters (nfd cps ver) ver))))

  (defrule grapheme-clusters-when-canonical-equivalent-p
    (implies (and (canonical-equivalent-p cps1 cps2 ver)
                  (not (member-equal #x21ae cps1))
                  (not (member-equal #x21ae cps2)))
             (equal (nfd-of-each (grapheme-clusters cps1 ver) ver)
                    (nfd-of-each (grapheme-clusters cps2 ver) ver)))
    :rule-classes nil
    :enable (canonical-equivalent-p nfd-of-each-of-grapheme-clusters)
    :disable grapheme-clusters-of-nfd)

  (defrule legacy-grapheme-clusters-when-canonical-equivalent-p
    (implies (and (canonical-equivalent-p cps1 cps2 ver)
                  (not (member-equal #x21ae cps1))
                  (not (member-equal #x21ae cps2)))
             (equal (nfd-of-each (legacy-grapheme-clusters cps1 ver) ver)
                    (nfd-of-each (legacy-grapheme-clusters cps2 ver) ver)))
    :rule-classes nil
    :enable (canonical-equivalent-p nfd-of-each-of-legacy-grapheme-clusters)
    :disable legacy-grapheme-clusters-of-nfd)

  (defrule grapheme-clusters-of-nfd-counterexample
    (b* ((ver (version-fix ver))
         (cps '(#x1F468 #x200D #x21AE)))
      (and (equal (nfd cps ver)
                  '(#x1F468 #x200D #x2194 #x0338))
           (equal (grapheme-clusters cps ver)
                  '((#x1F468 #x200D) (#x21AE)))
           (equal (grapheme-clusters (nfd cps ver) ver)
                  '((#x1F468 #x200D #x2194 #x0338)))
           (equal (legacy-grapheme-clusters cps ver)
                  '((#x1F468 #x200D) (#x21AE)))
           (equal (legacy-grapheme-clusters (nfd cps ver) ver)
                  '((#x1F468 #x200D #x2194 #x0338)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule grapheme-clusters-of-combining-character-sequence-example
    (b* ((ver (version-fix ver)))
      (and (equal (general-category-kind
                   (code-point-general-category #x102B ver))
                  :spacing-mark)
           (equal (grapheme-clusters '(#x1000 #x102B) ver)
                  '((#x1000) (#x102B)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The graphic characters, checked on every code point:
; none has the Grapheme_Cluster_Break value Control, CR or LF.

(local
 (define graphic-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (implies (equal (code-point-basic-type cp ver) (basic-type-graphic))
            (not (member-eq (before-class cp ver) '(:cr :control-lf))))
   :hooks nil))

(local
 (std::deflist graphic-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (graphic-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel graphic-ok-listp-of-all-code-points
  (graphic-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable graphic-ok-listp-of-cons)

(defrulel before-class-when-graphic
  (implies (equal (code-point-basic-type cp ver) (basic-type-graphic))
           (and (not (equal (before-class cp ver) :cr))
                (not (equal (before-class cp ver) :control-lf))))
  :enable graphic-ok
  :use (:instance graphic-ok-when-member-equal-of-graphic-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver))))

(defrulel grapheme-cluster-break-when-nonspacing-mark
  (implies (equal (code-point-general-category cp ver)
                  (general-category-nonspacing-mark))
           (equal (code-point-grapheme-cluster-break cp ver)
                  (grapheme-cluster-break-extend)))
  :enable (grapheme-cluster-break-extend-iff
           grapheme-extend-p-in-terms-of-other-properties)
  :disable ((:e grapheme-cluster-break-extend)
            (:e general-category-nonspacing-mark)))

(defrulel classes-when-nonspacing-mark
  (implies (equal (code-point-general-category cp ver)
                  (general-category-nonspacing-mark))
           (and (equal (before-class cp ver) :other)
                (equal (after-class cp ver) :extend-zwj)))
  :enable (before-class after-class))

(defsection grapheme-cluster-boundaries-at-nonspacing-marks
  :short "There is no grapheme cluster boundary
          before a nonspacing mark
          that comes after a nonspacing mark or a base character."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 6.1] says that
     there is never a break within a sequence of nonspacing marks,
     and never a break between a base character
     and the nonspacing marks after it.
     A nonspacing mark is a code point
     whose general category is @('Mn') (@('Nonspacing_Mark')).
     A base character [Unicode, D51] is a graphic character
     (see @(see code-point-types))
     that is not a combining mark,
     that is, whose general category is not one of
     @('Mn'), @('Mc') (@('Spacing_Mark')) and @('Me') (@('Enclosing_Mark')).
     These hold for the extended and the legacy grapheme clusters,
     in each supported version.")
   (xdoc::p
    "Every nonspacing mark has the @('Grapheme_Cluster_Break') @('Extend'),
     because it has the property @('Grapheme_Extend')
     (see @(see grapheme-extend-derivation)),
     and, in each supported version,
     no graphic character has the @('Grapheme_Cluster_Break')
     @('Control'), @('CR') or @('LF'),
     which is checked on every code point;
     so rule GB9 keeps the two code points together.")
   (xdoc::p
    "[UAX #29, Section 6.1] adds that the @('Grapheme_Cluster_Break')
     of some characters, such as U+09BE BENGALI VOWEL SIGN AA,
     is @('Extend') to deal with particular compositions.
     U+09BE is a spacing mark with the property @('Grapheme_Extend'),
     so its @('Grapheme_Cluster_Break') is @('Extend'),
     not @('SpacingMark').
     The canonical decomposition of U+09CB BENGALI VOWEL SIGN O,
     whose @('Grapheme_Cluster_Break') is @('SpacingMark'),
     is U+09C7 BENGALI VOWEL SIGN E, U+09BE;
     U+0995 BENGALI LETTER KA, U+09CB
     is two legacy grapheme clusters,
     and so is its NFD form,
     because rule GB9 keeps U+09BE with U+09C7.
     The theorems of @(see grapheme-clusters-of-canonical-equivalents-theorems)
     hold for every such composition."))

  (defrule grapheme-boundary-p-between-nonspacing-marks
    (implies (and (consp before)
                  (consp after)
                  (equal (code-point-general-category (car before) ver)
                         (general-category-nonspacing-mark))
                  (equal (code-point-general-category (car after) ver)
                         (general-category-nonspacing-mark)))
             (and (not (grapheme-boundary-p before after ver))
                  (not (legacy-grapheme-boundary-p before after ver))))
    :enable (grapheme-boundary-p-in-terms-of-classes
             legacy-grapheme-boundary-p-in-terms-of-classes
             boundary-of-classes))

  (defrule grapheme-boundary-p-between-base-character-and-nonspacing-mark
    (implies (and (consp before)
                  (consp after)
                  (equal (code-point-basic-type (car before) ver)
                         (basic-type-graphic))
                  (not (general-category-mark-p
                        (code-point-general-category (car before) ver)))
                  (equal (code-point-general-category (car after) ver)
                         (general-category-nonspacing-mark)))
             (and (not (grapheme-boundary-p before after ver))
                  (not (legacy-grapheme-boundary-p before after ver))))
    :enable (grapheme-boundary-p-in-terms-of-classes
             legacy-grapheme-boundary-p-in-terms-of-classes
             boundary-of-classes))

  (defrule grapheme-cluster-break-of-bengali-vowel-sign-aa-example
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-general-category #x09BE ver)
                  (general-category-spacing-mark))
           (equal (code-point-grapheme-cluster-break #x09BE ver)
                  (grapheme-cluster-break-extend))
           (equal (code-point-grapheme-cluster-break #x09C7 ver)
                  (grapheme-cluster-break-spacing-mark))
           (equal (code-point-grapheme-cluster-break #x09CB ver)
                  (grapheme-cluster-break-spacing-mark))
           (equal (nfd '(#x0995 #x09CB) ver)
                  '(#x0995 #x09C7 #x09BE))
           (equal (legacy-grapheme-clusters '(#x0995 #x09CB) ver)
                  '((#x0995) (#x09CB)))
           (equal (legacy-grapheme-clusters '(#x0995 #x09C7 #x09BE) ver)
                  '((#x0995) (#x09C7 #x09BE)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case))
