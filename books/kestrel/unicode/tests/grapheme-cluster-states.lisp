; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The state machine of the rules for the boundaries of grapheme clusters,
; in each supported version of Unicode:
; the list of the classes of code points,
; the states at some positions,
; and the clusters of some texts, found in one pass.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../grapheme-cluster-states")

(acl2::controlled-configuration)

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The list of the classes has no class twice,
; and some code point has each class of the list.
; That every code point has a class of the list is a theorem.

(define classes-of-code-points ((cps code-point-listp)
                                (ver versionp)
                                (classes true-listp))
  :returns (new-classes true-listp)
  (b* (((when (endp cps)) (acl2::true-list-fix classes))
       (class (code-point-grapheme-break-class (car cps) ver))
       ((when (member-equal class classes))
        (classes-of-code-points (cdr cps) ver classes)))
    (classes-of-code-points (cdr cps) ver (cons class classes)))
  :hooks nil)

(define classes-ok-p ((ver versionp))
  :returns (yes/no booleanp)
  (b* ((classes (grapheme-break-classes ver)))
    (and (no-duplicatesp-equal classes)
         (subsetp-equal classes
                        (classes-of-code-points (all-code-points) ver nil))))
  :hooks nil)

(assert-event (classes-ok-p (version-v16.0.0)))
(assert-event (classes-ok-p (version-v17.0.0)))
(assert-event (classes-ok-p (version-v18.0.0)))

; Unicode 18.0.0 adds one class:
; a linker whose Grapheme_Cluster_Break is not Extend.

(assert-event (equal (len (grapheme-break-classes (version-v16.0.0))) 18))
(assert-event (equal (len (grapheme-break-classes (version-v17.0.0))) 18))
(assert-event (equal (len (grapheme-break-classes (version-v18.0.0))) 19))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; States at some positions.
; A position is given by the code points before it, the nearest one first.

; At the start of a text.
(assert-event
 (equal (grapheme-break-state-at nil (version-v18.0.0))
        (grapheme-break-state-start)))

; After three regional indicators: an odd number of them.
(assert-event
 (equal (grapheme-break-state-at '(#x1F1E8 #x1F1E7 #x1F1E6) (version-v18.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-regional-indicator)
         :indicators-odd t)))

; After MAN, VARIATION SELECTOR-16, ZERO WIDTH JOINER:
; the joiner of a possible emoji zwj sequence.
(assert-event
 (equal (grapheme-break-state-at '(#x200D #xFE0F #x1F468) (version-v18.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-zwj)
         :joiner t)))

; After DEVANAGARI LETTER KA, DEVANAGARI SIGN VIRAMA:
; a consonant and a linker, in each version.
(assert-event
 (equal (grapheme-break-state-at '(#x094D #x0915) (version-v16.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-extend)
         :consonant t
         :linked t)))
(assert-event
 (equal (grapheme-break-state-at '(#x094D #x0915) (version-v17.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-extend)
         :consonant t
         :linked t)))
(assert-event
 (equal (grapheme-break-state-at '(#x094D #x0915) (version-v18.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-extend)
         :linked t)))

; After LATIN SMALL LETTER A, DEVANAGARI SIGN VIRAMA:
; a linker with no consonant before it,
; which links only in Unicode 18.0.0.
(assert-event
 (equal (grapheme-break-state-at '(#x094D #x0061) (version-v16.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-extend))))
(assert-event
 (equal (grapheme-break-state-at '(#x094D #x0061) (version-v17.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-extend))))
(assert-event
 (equal (grapheme-break-state-at '(#x094D #x0061) (version-v18.0.0))
        (make-grapheme-break-state
         :last (grapheme-cluster-break-extend)
         :linked t)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The clusters of some texts, found in one pass from the start state:
; the extended and the legacy clusters, in each version.

(define clusters-from-start ((cps code-point-listp) (legacy booleanp))
  :returns (clusters true-listp)
  (list (grapheme-clusters-from-state
         (grapheme-break-state-start) cps legacy (version-v16.0.0))
        (grapheme-clusters-from-state
         (grapheme-break-state-start) cps legacy (version-v17.0.0))
        (grapheme-clusters-from-state
         (grapheme-break-state-start) cps legacy (version-v18.0.0)))
  :hooks nil)

(defmacro test (cps &key extended legacy)
  `(assert-event (and (equal (clusters-from-start ',cps nil) ',extended)
                      (equal (clusters-from-start ',cps t) ',legacy))))

; The empty text.
(test ()
      :extended (() () ())
      :legacy (() () ()))

; CARRIAGE RETURN, LINE FEED, LATIN SMALL LETTER A.
(test (#x000D #x000A #x0061)
      :extended (((#x000D #x000A) (#x0061))
                 ((#x000D #x000A) (#x0061))
                 ((#x000D #x000A) (#x0061)))
      :legacy (((#x000D #x000A) (#x0061))
               ((#x000D #x000A) (#x0061))
               ((#x000D #x000A) (#x0061))))

; Five regional indicators: two pairs and one left over.
(test (#x1F1E6 #x1F1E7 #x1F1E8 #x1F1E9 #x1F1EA)
      :extended (((#x1F1E6 #x1F1E7) (#x1F1E8 #x1F1E9) (#x1F1EA))
                 ((#x1F1E6 #x1F1E7) (#x1F1E8 #x1F1E9) (#x1F1EA))
                 ((#x1F1E6 #x1F1E7) (#x1F1E8 #x1F1E9) (#x1F1EA)))
      :legacy (((#x1F1E6 #x1F1E7) (#x1F1E8 #x1F1E9) (#x1F1EA))
               ((#x1F1E6 #x1F1E7) (#x1F1E8 #x1F1E9) (#x1F1EA))
               ((#x1F1E6 #x1F1E7) (#x1F1E8 #x1F1E9) (#x1F1EA))))

; MAN, ZERO WIDTH JOINER, WOMAN: an emoji zwj sequence.
(test (#x1F468 #x200D #x1F469)
      :extended (((#x1F468 #x200D #x1F469))
                 ((#x1F468 #x200D #x1F469))
                 ((#x1F468 #x200D #x1F469)))
      :legacy (((#x1F468 #x200D #x1F469))
               ((#x1F468 #x200D #x1F469))
               ((#x1F468 #x200D #x1F469))))

; DEVANAGARI LETTER KA, DEVANAGARI SIGN VIRAMA, DEVANAGARI LETTER SSA:
; a conjunct, which is one extended cluster by rule GB9c.
(test (#x0915 #x094D #x0937)
      :extended (((#x0915 #x094D #x0937))
                 ((#x0915 #x094D #x0937))
                 ((#x0915 #x094D #x0937)))
      :legacy (((#x0915 #x094D) (#x0937))
               ((#x0915 #x094D) (#x0937))
               ((#x0915 #x094D) (#x0937))))

; LATIN SMALL LETTER A, DEVANAGARI SIGN VIRAMA, DEVANAGARI LETTER KA:
; the linker has no consonant before it,
; which rule GB9c requires before Unicode 18.0.0.
(test (#x0061 #x094D #x0915)
      :extended (((#x0061 #x094D) (#x0915))
                 ((#x0061 #x094D) (#x0915))
                 ((#x0061 #x094D #x0915)))
      :legacy (((#x0061 #x094D) (#x0915))
               ((#x0061 #x094D) (#x0915))
               ((#x0061 #x094D) (#x0915))))

; VEDIC SIGN JIHVAMULIYA, DEVANAGARI LETTER KA:
; the first one is a linker in Unicode 18.0.0.
(test (#x1CF5 #x0915)
      :extended (((#x1CF5) (#x0915))
                 ((#x1CF5) (#x0915))
                 ((#x1CF5 #x0915)))
      :legacy (((#x1CF5) (#x0915))
               ((#x1CF5) (#x0915))
               ((#x1CF5) (#x0915))))
