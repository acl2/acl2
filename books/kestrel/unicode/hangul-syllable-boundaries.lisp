; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "hangul-syllable-type")
(include-book "grapheme-clusters")
(include-book "normalization")

(local (include-book "std/lists/top" :dir :system)) ; for DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ hangul-syllable-boundaries
  :parents (grapheme-cluster-boundaries)
  :short "The boundaries of the Hangul syllable blocks
          [UAX #29, Section 8]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A sequence of conjoining jamo of the Hangul script
     is displayed as a series of syllable blocks.
     [UAX #29, Section 8] says where the syllable breaks are,
     in terms of the values @('L'), @('V'), @('T'), @('LV') and @('LVT')
     of @('Hangul_Syllable_Type')
     (see @(see hangul-syllable-type-property)),
     which are those of
     the leading consonants, the vowels and the trailing consonants,
     as conjoining jamo,
     and of the precomposed Hangul syllables
     without and with a trailing consonant,
     and of the combining marks @('M'),
     that is, the code points whose general category is a mark
     [Unicode, D52].
     A precomposed syllable @('LV') behaves as the jamo @('L V'),
     and a precomposed syllable @('LVT') as the jamo @('L V T').")
   (xdoc::p
    "A syllable break never occurs
     between the pairs of code points of [UAX #29, Table 6]:
     @('L') followed by @('L'), @('V'), @('LV') or @('LVT');
     @('V') or @('LV') followed by @('V') or @('T');
     @('T') or @('LVT') followed by @('T');
     and a jamo, @('LV') or @('LVT') followed by a combining mark.
     In all the other cases,
     a syllable break occurs before and after
     every jamo and every precomposed syllable:
     see @(tsee hangul-syllable-break-p)
     and @(tsee hangul-syllables).
     The first three kinds of pairs are those of rules GB6, GB7 and GB8
     of the grapheme clusters,
     so there is a syllable break between two jamo or precomposed syllables
     exactly where there is a grapheme cluster boundary;
     a jamo or a precomposed syllable followed by a combining mark
     is a pair that the rules of the grapheme clusters can break:
     see @(see hangul-syllable-boundaries-and-grapheme-clusters).")
   (xdoc::p
    "A standard Korean syllable block [UAX #29, Section 8.1]
     is a sequence of one or more @('L'),
     followed by one or more @('V') and zero or more @('T'),
     or any sequence that is canonically equivalent to such a sequence:
     see @(tsee standard-korean-syllable-block-p).
     [UAX #29, Section 8.2] transforms the syllables
     of a sequence of jamo
     into standard Korean syllable blocks
     by inserting the fillers
     U+115F HANGUL CHOSEONG FILLER, which is an @('L'),
     and U+1160 HANGUL JUNGSEONG FILLER, which is a @('V'):
     see @(tsee hangul-syllable-with-fillers)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define hangul-character-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is a conjoining jamo
          or a precomposed Hangul syllable, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points
     whose @('Hangul_Syllable_Type') is not @('NA')."))
  (not (equal (code-point-hangul-syllable-type cp ver)
              (hangul-syllable-type-na)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define hangul-syllable-no-break-pair-p ((a code-point-p)
                                         (b code-point-p)
                                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two adjacent code points are a pair
          between which a syllable break never occurs [UAX #29, Table 6],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The pairs are
     @('L') followed by @('L'), @('V'), @('LV') or @('LVT');
     @('V') or @('LV') followed by @('V') or @('T');
     @('T') or @('LVT') followed by @('T');
     and a jamo, @('LV') or @('LVT') followed by a combining mark,
     which is a code point whose general category is
     @('Mn'), @('Mc') or @('Me')."))
  (b* ((a-type (hangul-syllable-type-kind
                (code-point-hangul-syllable-type a ver)))
       (b-type (hangul-syllable-type-kind
                (code-point-hangul-syllable-type b ver))))
    (and (or (and (eq a-type :l)
                  (member-eq b-type '(:l :v :lv :lvt)))
             (and (member-eq a-type '(:v :lv))
                  (member-eq b-type '(:v :t)))
             (and (member-eq a-type '(:t :lvt))
                  (eq b-type :t))
             (and (member-eq a-type '(:l :v :t :lv :lvt))
                  (general-category-mark-p
                   (code-point-general-category b ver))))
         t))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define hangul-syllable-break-p ((a code-point-p)
                                 (b code-point-p)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if there is a syllable break
          between two adjacent code points, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is a syllable break before and after
     every jamo and every precomposed syllable,
     except between the pairs of [UAX #29, Table 6]
     (see @(tsee hangul-syllable-no-break-pair-p)).
     [UAX #29, Section 8] does not speak of the positions
     between two code points that are neither,
     and this predicate is false there."))
  (and (or (hangul-character-p a ver)
           (hangul-character-p b ver))
       (not (hangul-syllable-no-break-pair-p a b ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define hangul-syllables ((cps code-point-listp) (ver versionp))
  :returns (syllables code-point-list-listp)
  :short "The pieces of a list of code points between its syllable breaks,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee hangul-syllable-break-p).
     For a list of jamo and precomposed syllables,
     these are its syllables."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       ((when (endp (cdr cps))) (list (list cp)))
       (syllables (hangul-syllables (cdr cps) ver)))
    (if (hangul-syllable-break-p cp (cadr cps) ver)
        (cons (list cp) syllables)
      (cons (cons cp (car syllables))
            (cdr syllables))))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define skip-hangul-syllable-type ((type hangul-syllable-type-p)
                                   (cps code-point-listp)
                                   (ver versionp))
  :returns (rest code-point-listp)
  :short "Skip the code points at the start of a list
          that have a given @('Hangul_Syllable_Type'),
          in a version of Unicode."
  (if (and (consp cps)
           (equal (code-point-hangul-syllable-type (car cps) ver)
                  (hangul-syllable-type-fix type)))
      (skip-hangul-syllable-type type (cdr cps) ver)
    (code-point-list-fix cps))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define standard-korean-jamo-sequence-p ((cps code-point-listp)
                                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is of the form @('L+ V+ T*'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is one or more leading consonants,
     followed by one or more vowels
     and zero or more trailing consonants,
     as conjoining jamo:
     the form of a canonically decomposed
     standard Korean syllable block [UAX #29, Section 8.1]."))
  (b* ((rest (skip-hangul-syllable-type (hangul-syllable-type-l) cps ver)))
    (and (consp cps)
         (equal (code-point-hangul-syllable-type (car cps) ver)
                (hangul-syllable-type-l))
         (consp rest)
         (equal (code-point-hangul-syllable-type (car rest) ver)
                (hangul-syllable-type-v))
         (endp (skip-hangul-syllable-type
                (hangul-syllable-type-t)
                (skip-hangul-syllable-type (hangul-syllable-type-v) rest ver)
                ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define standard-korean-syllable-block-p ((cps code-point-listp)
                                          (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points
          is a standard Korean syllable block [UAX #29, Section 8.1],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A standard Korean syllable block is
     a sequence of one or more @('L')
     followed by a sequence of one or more @('V')
     and a sequence of zero or more @('T'),
     or any other sequence that is canonically equivalent:
     see @(tsee standard-korean-jamo-sequence-p)
     and @(tsee canonical-equivalent-p).
     A sequence of jamo of the form @('L+ V+ T*') is its own NFD,
     so a list of code points is canonically equivalent
     to such a sequence exactly when its NFD has that form:
     see @(see standard-korean-syllable-blocks-theorems)."))
  (standard-korean-jamo-sequence-p (nfd cps ver) ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define standard-korean-syllable-form-p ((cps code-point-listp)
                                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has the form
          @('(L+ V+ T*) | (L* LV V* T*) | (L* LVT T*)'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the form that [UAX #29, Section 8.1] gives
     for the standard Korean syllable blocks
     that have precomposed Hangul syllables:
     the form @('L+ V+ T*') of jamo
     (see @(tsee standard-korean-jamo-sequence-p)),
     zero or more @('L') followed by an @('LV'),
     zero or more @('V') and zero or more @('T'),
     or zero or more @('L') followed by an @('LVT')
     and zero or more @('T')."))
  (b* ((rest (skip-hangul-syllable-type (hangul-syllable-type-l) cps ver)))
    (or (standard-korean-jamo-sequence-p cps ver)
        (and (consp rest)
             (equal (code-point-hangul-syllable-type (car rest) ver)
                    (hangul-syllable-type-lv))
             (endp (skip-hangul-syllable-type
                    (hangul-syllable-type-t)
                    (skip-hangul-syllable-type (hangul-syllable-type-v)
                                               (cdr rest)
                                               ver)
                    ver)))
        (and (consp rest)
             (equal (code-point-hangul-syllable-type (car rest) ver)
                    (hangul-syllable-type-lvt))
             (endp (skip-hangul-syllable-type (hangul-syllable-type-t)
                                              (cdr rest)
                                              ver)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define hangul-syllable-with-fillers ((syllable code-point-listp)
                                      (ver versionp))
  :returns (new-syllable code-point-listp)
  :short "Insert fillers into a syllable of a sequence of jamo,
          to make it a standard Korean syllable block
          [UAX #29, Section 8.2], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Figure 6] gives three rules,
     where @('Lf') is U+115F HANGUL CHOSEONG FILLER,
     @('Vf') is U+1160 HANGUL JUNGSEONG FILLER,
     and @('[^X]') is a code point that is not @('X'),
     or no code point:")
   (xdoc::ul
    (xdoc::li "@('L [^V]') becomes @('L Vf [^V]').")
    (xdoc::li "@('[^L] V') becomes @('[^L] Lf V').")
    (xdoc::li "@('[^V] T') becomes @('[^V] Lf Vf T')."))
   (xdoc::p
    "Section 8.2 applies them to each syllable,
     after the syllable breaks have been determined,
     and [UAX #29, Table 7] shows that they apply
     at the syllable breaks only:
     its syllable @('LL') becomes @('LLVf'), and not @('LVfLVf'),
     its syllable @('VV') becomes @('LfVV'), and not @('LfVLfV'),
     and its syllable @('TT') becomes @('LfVfTT').
     So @('Vf') goes after a syllable that ends with @('L'),
     @('Lf') before a syllable that starts with @('V'),
     and @('Lf Vf') before a syllable that starts with @('T').
     A syllable of jamo that ends with @('L') has only @('L'),
     so these cases do not overlap."))
  (b* (((when (endp syllable)) nil)
       (syllable (code-point-list-fix syllable))
       (first (hangul-syllable-type-kind
               (code-point-hangul-syllable-type (car syllable) ver)))
       (last (hangul-syllable-type-kind
              (code-point-hangul-syllable-type (car (last syllable)) ver))))
    (cond ((eq first :v) (cons #x115F syllable))
          ((eq first :t) (list* #x115F #x1160 syllable))
          ((eq last :l) (append syllable (list #x1160)))
          (t syllable)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about the jamo and the precomposed syllables,
; checked on every code point:
; they are not combining marks, their Indic_Conjunct_Break is None,
; and they do not have the property Extended_Pictographic.

(local
 (define hangul-facts-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (implies (hangul-character-p cp ver)
            (and (not (general-category-mark-p
                       (code-point-general-category cp ver)))
                 (equal (code-point-indic-conjunct-break cp ver)
                        (indic-conjunct-break-none))
                 (not (extended-pictographic-p cp ver))))
   :hooks nil))

(local
 (std::deflist hangul-facts-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (hangul-facts-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel hangul-facts-ok-listp-of-all-code-points
  (hangul-facts-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable hangul-facts-ok-listp-of-cons)

(defrulel hangul-facts
  (implies (hangul-character-p cp ver)
           (and (not (general-category-mark-p
                      (code-point-general-category cp ver)))
                (equal (code-point-indic-conjunct-break cp ver)
                       (indic-conjunct-break-none))
                (not (extended-pictographic-p cp ver))))
  :enable hangul-facts-ok
  :use (:instance hangul-facts-ok-when-member-equal-of-hangul-facts-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection hangul-syllable-boundaries-and-grapheme-clusters
  :short "The syllable breaks and the boundaries of the grapheme clusters."
  :long
  (xdoc::topstring
   (xdoc::p
    "Between two code points that are jamo or precomposed syllables,
     there is a syllable break
     exactly where there is a boundary
     of the extended grapheme clusters,
     and of the legacy ones:
     rules GB6, GB7 and GB8 keep together the pairs
     that [UAX #29, Table 6] keeps together,
     and rule GB999 breaks the others.")
   (xdoc::p
    "A jamo or a precomposed syllable followed by a combining mark
     is a pair that Table 6 keeps together,
     but the rules of the grapheme clusters do not always:
     they keep a code point with the mark after it
     if the mark has the @('Grapheme_Cluster_Break') @('Extend'),
     and, for the extended grapheme clusters, @('SpacingMark');
     a spacing mark that Table 2 leaves out of @('SpacingMark'),
     such as U+102B MYANMAR VOWEL SIGN TALL AA, is @('Other').
     So U+1100 HANGUL CHOSEONG KIYEOK followed by
     U+0300 COMBINING GRAVE ACCENT is one grapheme cluster,
     followed by U+0903 DEVANAGARI SIGN VISARGA,
     which is @('SpacingMark'),
     it is one extended grapheme cluster but two legacy ones,
     and followed by U+102B it is two grapheme clusters;
     it is one syllable in the three cases.
     Conversely, U+1100 followed by U+200D ZERO WIDTH JOINER,
     which is not a combining mark,
     is two syllables and one grapheme cluster."))

  (defrule grapheme-boundary-p-between-hangul-characters
    (implies (and (consp before)
                  (consp after)
                  (hangul-character-p (car before) ver)
                  (hangul-character-p (car after) ver))
             (and (equal (grapheme-boundary-p before after ver)
                         (hangul-syllable-break-p (car before)
                                                  (car after)
                                                  ver))
                  (equal (legacy-grapheme-boundary-p before after ver)
                         (hangul-syllable-break-p (car before)
                                                  (car after)
                                                  ver))))
    :enable (grapheme-boundary-p
             grapheme-boundary-rule-at
             grapheme-boundary-rule-breaks-p
             legacy-grapheme-boundary-p
             legacy-grapheme-boundary-rule-at
             hangul-syllable-break-p
             hangul-syllable-no-break-pair-p
             code-point-hangul-syllable-type-in-terms-of-break
             member-equal)
    :disable ((:e indic-conjunct-break-none))
    :use ((:instance hangul-facts (cp (car before)))
          (:instance hangul-facts (cp (car after))))
    :expand ((hangul-character-p (car before) ver)
             (hangul-character-p (car after) ver)))

  (defrule hangul-syllables-and-grapheme-clusters-examples
    (b* ((ver (version-fix ver)))
      (and (equal (hangul-syllables '(#x1100 #x0300) ver)
                  '((#x1100 #x0300)))
           (equal (grapheme-clusters '(#x1100 #x0300) ver)
                  '((#x1100 #x0300)))
           (equal (legacy-grapheme-clusters '(#x1100 #x0300) ver)
                  '((#x1100 #x0300)))
           (equal (hangul-syllables '(#x1100 #x0903) ver)
                  '((#x1100 #x0903)))
           (equal (grapheme-clusters '(#x1100 #x0903) ver)
                  '((#x1100 #x0903)))
           (equal (legacy-grapheme-clusters '(#x1100 #x0903) ver)
                  '((#x1100) (#x0903)))
           (equal (hangul-syllables '(#x1100 #x102B) ver)
                  '((#x1100 #x102B)))
           (equal (grapheme-clusters '(#x1100 #x102B) ver)
                  '((#x1100) (#x102B)))
           (equal (legacy-grapheme-clusters '(#x1100 #x102B) ver)
                  '((#x1100) (#x102B)))
           (equal (hangul-syllables '(#x1100 #x200D) ver)
                  '((#x1100) (#x200D)))
           (equal (grapheme-clusters '(#x1100 #x200D) ver)
                  '((#x1100 #x200D)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define hangul-jamo-listp ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every code point of a list is a conjoining jamo,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points
     whose @('Hangul_Syllable_Type') is @('L'), @('V') or @('T')."))
  (or (endp cps)
      (and (member-eq (hangul-syllable-type-kind
                       (code-point-hangul-syllable-type (car cps) ver))
                      '(:l :v :t))
           (hangul-jamo-listp (cdr cps) ver)
           t))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define hangul-syllables-with-fillers-of-each
  ((syllables code-point-list-listp) (ver versionp))
  :returns (new-syllables code-point-list-listp)
  :short "Insert fillers into each syllable of a list,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee hangul-syllable-with-fillers)."))
  (if (endp syllables)
      nil
    (cons (hangul-syllable-with-fillers (car syllables) ver)
          (hangul-syllables-with-fillers-of-each (cdr syllables) ver)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define hangul-standard-syllables ((cps code-point-listp) (ver versionp))
  :returns (syllables code-point-list-listp)
  :short "The syllables of a sequence of jamo,
          made into standard Korean syllable blocks
          by inserting fillers [UAX #29, Section 8.2],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The syllables are those of @(tsee hangul-syllables),
     and the fillers are those of @(tsee hangul-syllable-with-fillers)."))
  (hangul-syllables-with-fillers-of-each (hangul-syllables cps ver) ver)
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(std::deflist standard-korean-jamo-sequence-listp (x ver)
  :guard (and (code-point-list-listp x)
              (versionp ver))
  :short "Check if every list of code points of a list
          is of the form @('L+ V+ T*'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee standard-korean-jamo-sequence-p)."))
  (standard-korean-jamo-sequence-p x ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The form L+ V+ T* is recognized by a machine with five states:
; 0 at the start, 1 after one or more L, 2 after one or more V,
; 3 after one or more T, and 4 when the form cannot be completed.

(local
 (define std-step ((st natp) (type hangul-syllable-type-p))
   :returns (new-state natp)
   (b* ((kind (hangul-syllable-type-kind type)))
     (case (lnfix st)
       (0 (if (eq kind :l) 1 4))
       (1 (case kind (:l 1) (:v 2) (otherwise 4)))
       (2 (case kind (:v 2) (:t 3) (otherwise 4)))
       (3 (if (eq kind :t) 3 4))
       (otherwise 4)))
   :hooks nil))

(local
 (define std-accept-p ((st natp))
   :returns (yes/no booleanp)
   (or (equal st 2) (equal st 3))
   :hooks nil))

(local
 (define std-run ((st natp) (cps code-point-listp) (ver versionp))
   :returns (new-state natp)
   (if (endp cps)
       (lnfix st)
     (std-run (std-step st (code-point-hangul-syllable-type (car cps) ver))
              (cdr cps)
              ver))
   :hooks nil))

; A value of Hangul_Syllable_Type is the constant of its kind.

(defrulel code-point-hangul-syllable-type-when-kind
  (b* ((type (code-point-hangul-syllable-type cp ver))
       (kind (hangul-syllable-type-kind type)))
    (and (implies (equal kind :l) (equal type '(:l)))
         (implies (equal kind :v) (equal type '(:v)))
         (implies (equal kind :t) (equal type '(:t)))
         (implies (equal kind :lv) (equal type '(:lv)))
         (implies (equal kind :lvt) (equal type '(:lvt)))
         (implies (equal kind :na) (equal type '(:na)))))
  :use ((:instance hangul-syllable-type-fix-when-l
                   (x (code-point-hangul-syllable-type cp ver)))
        (:instance hangul-syllable-type-fix-when-v
                   (x (code-point-hangul-syllable-type cp ver)))
        (:instance hangul-syllable-type-fix-when-t
                   (x (code-point-hangul-syllable-type cp ver)))
        (:instance hangul-syllable-type-fix-when-lv
                   (x (code-point-hangul-syllable-type cp ver)))
        (:instance hangul-syllable-type-fix-when-lvt
                   (x (code-point-hangul-syllable-type cp ver)))
        (:instance hangul-syllable-type-fix-when-na
                   (x (code-point-hangul-syllable-type cp ver))))
  :disable (hangul-syllable-type-fix-when-l
            hangul-syllable-type-fix-when-v
            hangul-syllable-type-fix-when-t
            hangul-syllable-type-fix-when-lv
            hangul-syllable-type-fix-when-lvt
            hangul-syllable-type-fix-when-na))

(defrulel std-run-of-4
  (equal (std-run 4 cps ver) 4)
  :induct (len cps)
  :enable (std-run std-step len))

(defrulel std-run-of-code-point-list-fix
  (equal (std-run st (code-point-list-fix cps) ver)
         (std-run st cps ver))
  :induct (std-run st cps ver)
  :enable (std-run len)
  :expand ((code-point-list-fix cps)))

(defrulel std-run-of-nfix
  (equal (std-run (nfix st) y ver)
         (std-run st y ver))
  :expand ((:free (s) (std-run s y ver)))
  :enable (std-step nfix))

(defruledl std-run-of-append
  (equal (std-run st (append x y) ver)
         (std-run (std-run st x ver) y ver))
  :induct (std-run st x ver)
  :enable std-run)

(defruledl std-run-1-of-skip
  (equal (std-run 1 (skip-hangul-syllable-type '(:l) cps ver)
                  ver)
         (std-run 1 cps ver))
  :induct (skip-hangul-syllable-type '(:l) cps ver)
  :enable (skip-hangul-syllable-type std-run std-step))

(defruledl std-run-2-of-skip
  (equal (std-run 2 (skip-hangul-syllable-type '(:v) cps ver)
                  ver)
         (std-run 2 cps ver))
  :induct (skip-hangul-syllable-type '(:v) cps ver)
  :enable (skip-hangul-syllable-type std-run std-step))

(defruledl std-run-3-of-skip
  (equal (std-run 3 (skip-hangul-syllable-type '(:t) cps ver)
                  ver)
         (std-run 3 cps ver))
  :induct (skip-hangul-syllable-type '(:t) cps ver)
  :enable (skip-hangul-syllable-type std-run std-step))

(defrulel car-of-skip-hangul-syllable-type
  (implies (and (consp (skip-hangul-syllable-type type cps ver))
                (hangul-syllable-type-p type))
           (not (equal (code-point-hangul-syllable-type
                        (car (skip-hangul-syllable-type type cps ver))
                        ver)
                       type)))
  :induct (skip-hangul-syllable-type type cps ver)
  :enable skip-hangul-syllable-type)

(defrulel skip-hangul-syllable-type-when-not-first
  (implies (not (and (consp cps)
                     (equal (code-point-hangul-syllable-type (car cps) ver)
                            (hangul-syllable-type-fix type))))
           (equal (skip-hangul-syllable-type type cps ver)
                  (code-point-list-fix cps)))
  :enable skip-hangul-syllable-type)

(defrulel skip-hangul-syllable-type-when-first
  (implies (and (consp cps)
                (equal (code-point-hangul-syllable-type (car cps) ver)
                       (hangul-syllable-type-fix type)))
           (equal (skip-hangul-syllable-type type cps ver)
                  (skip-hangul-syllable-type type (cdr cps) ver)))
  :enable skip-hangul-syllable-type)

; Going back, the machine stays in states 1, 2 and 3
; over the code points of their types.

(defrulel std-run-1-to-skip
  (implies (syntaxp (not (or (quotep x)
                             (and (consp x)
                                  (eq (car x) 'skip-hangul-syllable-type)))))
           (equal (std-run 1 x ver)
                  (std-run 1 (skip-hangul-syllable-type
                              '(:l) x ver)
                           ver)))
  :enable std-run-1-of-skip)

(defrulel std-run-2-to-skip
  (implies (syntaxp (not (or (quotep x)
                             (and (consp x)
                                  (eq (car x) 'skip-hangul-syllable-type)))))
           (equal (std-run 2 x ver)
                  (std-run 2 (skip-hangul-syllable-type
                              '(:v) x ver)
                           ver)))
  :enable std-run-2-of-skip)

(defrulel std-run-3-to-skip
  (implies (syntaxp (not (or (quotep x)
                             (and (consp x)
                                  (eq (car x) 'skip-hangul-syllable-type)))))
           (equal (std-run 3 x ver)
                  (std-run 3 (skip-hangul-syllable-type
                              '(:t) x ver)
                           ver)))
  :enable std-run-3-of-skip)

(defrulel std-run-1-when-not-l
  (implies (implies (consp x)
                    (not (equal (code-point-hangul-syllable-type (car x) ver)
                                '(:l))))
           (equal (std-run 1 x ver)
                  (cond ((endp x) 1)
                        ((equal (code-point-hangul-syllable-type (car x) ver)
                                '(:v))
                         (std-run 2 (cdr x) ver))
                        (t 4))))
  :expand ((std-run 1 x ver))
  :enable std-step
  :disable (std-run-1-to-skip
            std-run-2-to-skip))

(defrulel std-run-2-when-not-v
  (implies (implies (consp x)
                    (not (equal (code-point-hangul-syllable-type (car x) ver)
                                '(:v))))
           (equal (std-run 2 x ver)
                  (cond ((endp x) 2)
                        ((equal (code-point-hangul-syllable-type (car x) ver)
                                '(:t))
                         (std-run 3 (cdr x) ver))
                        (t 4))))
  :expand ((std-run 2 x ver))
  :enable std-step
  :disable (std-run-2-to-skip
            std-run-3-to-skip))

(defrulel std-run-3-when-not-t
  (implies (implies (consp x)
                    (not (equal (code-point-hangul-syllable-type (car x) ver)
                                '(:t))))
           (equal (std-run 3 x ver)
                  (if (endp x) 3 4)))
  :expand ((std-run 3 x ver))
  :enable std-step
  :disable (std-run-3-to-skip))

(defrulel not-consp-of-skip-hangul-syllable-type-of-cdr
  (implies (not (consp (skip-hangul-syllable-type type x ver)))
           (not (consp (skip-hangul-syllable-type type (cdr x) ver))))
  :expand ((skip-hangul-syllable-type type x ver)))

(defrulel std-run-1-of-skip-l
  (b* ((rest (skip-hangul-syllable-type '(:l) x ver)))
    (equal (std-run 1 rest ver)
           (cond ((endp rest) 1)
                 ((equal (code-point-hangul-syllable-type (car rest) ver)
                         '(:v))
                  (std-run 2 (cdr rest) ver))
                 (t 4)))))

(defrulel std-run-2-of-skip-v
  (b* ((rest (skip-hangul-syllable-type '(:v) x ver)))
    (equal (std-run 2 rest ver)
           (cond ((endp rest) 2)
                 ((equal (code-point-hangul-syllable-type (car rest) ver)
                         '(:t))
                  (std-run 3 (cdr rest) ver))
                 (t 4)))))

(defrulel std-run-3-of-skip-t
  (b* ((rest (skip-hangul-syllable-type '(:t) x ver)))
    (equal (std-run 3 rest ver)
           (if (endp rest) 3 4))))

(defruledl standard-korean-jamo-sequence-p-in-terms-of-std-run
  (equal (standard-korean-jamo-sequence-p cps ver)
         (std-accept-p (std-run 0 cps ver)))
  :enable (standard-korean-jamo-sequence-p std-step std-accept-p)
  :expand ((std-run 0 cps ver)))

;;;;;;;;;;;;;;;;;;;;

; A syllable has no syllable break inside.

(local
 (define no-syllable-break-p ((cps code-point-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (endp (cdr cps))
       (and (not (hangul-syllable-break-p (car cps) (cadr cps) ver))
            (no-syllable-break-p (cdr cps) ver)))
   :hooks nil))

(local
 (define syllables-ok-p ((syllables code-point-list-listp)
                         (jamo booleanp)
                         (ver versionp))
   :returns (yes/no booleanp)
   (or (endp syllables)
       (and (consp (car syllables))
            (no-syllable-break-p (car syllables) ver)
            (implies jamo (hangul-jamo-listp (car syllables) ver))
            (syllables-ok-p (cdr syllables) jamo ver)))
   :hooks nil))

(defrulel consp-of-hangul-syllables
  (equal (consp (hangul-syllables cps ver))
         (consp cps))
  :expand (hangul-syllables cps ver))

(defrulel car-of-car-of-hangul-syllables
  (implies (consp cps)
           (equal (car (car (hangul-syllables cps ver)))
                  (code-point-fix (car cps))))
  :expand (hangul-syllables cps ver))

(defrulel syllables-ok-p-of-hangul-syllables
  (syllables-ok-p (hangul-syllables cps ver) nil ver)
  :induct (len cps)
  :enable (len syllables-ok-p no-syllable-break-p)
  :expand ((hangul-syllables cps ver)))

(defrulel syllables-ok-p-of-hangul-syllables-when-hangul-jamo-listp
  (implies (hangul-jamo-listp cps ver)
           (syllables-ok-p (hangul-syllables cps ver) t ver))
  :induct (len cps)
  :enable (len hangul-jamo-listp syllables-ok-p no-syllable-break-p)
  :expand ((hangul-syllables cps ver)))

;;;;;;;;;;;;;;;;;;;;

; In a syllable of jamo,
; an L is followed by an L or a V, a V by a V or a T, and a T by a T.

(defrulel hangul-syllable-break-p-of-jamo
  (implies (and (member-eq (hangul-syllable-type-kind
                            (code-point-hangul-syllable-type a ver))
                           '(:l :v :t))
                (member-eq (hangul-syllable-type-kind
                            (code-point-hangul-syllable-type b ver))
                           '(:l :v :t)))
           (equal (hangul-syllable-break-p a b ver)
                  (b* ((a-kind (hangul-syllable-type-kind
                                (code-point-hangul-syllable-type a ver)))
                       (b-kind (hangul-syllable-type-kind
                                (code-point-hangul-syllable-type b ver))))
                    (not (or (and (eq a-kind :l)
                                  (member-eq b-kind '(:l :v)))
                             (and (eq a-kind :v)
                                  (member-eq b-kind '(:v :t)))
                             (and (eq a-kind :t)
                                  (eq b-kind :t)))))))
  :enable (hangul-syllable-break-p
           hangul-syllable-no-break-pair-p
           hangul-character-p)
  :use (:instance hangul-facts (cp b)))

(defrulel std-run-3-of-t-syllable
  (implies (and (consp s)
                (no-syllable-break-p s ver)
                (hangul-jamo-listp s ver)
                (equal (hangul-syllable-type-kind
                        (code-point-hangul-syllable-type (car s) ver))
                       :t))
           (equal (std-run 3 (cdr s) ver) 3))
  :induct (len s)
  :enable (len no-syllable-break-p hangul-jamo-listp std-step)
  :expand ((std-run 3 (cdr s) ver)))

(defrulel std-run-2-of-v-syllable
  (implies (and (consp s)
                (no-syllable-break-p s ver)
                (hangul-jamo-listp s ver)
                (equal (hangul-syllable-type-kind
                        (code-point-hangul-syllable-type (car s) ver))
                       :v))
           (std-accept-p (std-run 2 (cdr s) ver)))
  :induct (len s)
  :enable (len no-syllable-break-p hangul-jamo-listp std-step)
  :expand ((std-run 2 (cdr s) ver))
  :disable (std-run-3-of-t-syllable
            std-run-1-to-skip std-run-2-to-skip std-run-3-to-skip)
  :prep-lemmas
  ((defrule std-run-3-of-t-syllable-cdr
     (implies (and (consp (cdr s))
                   (no-syllable-break-p (cdr s) ver)
                   (hangul-jamo-listp (cdr s) ver)
                   (equal (hangul-syllable-type-kind
                           (code-point-hangul-syllable-type (cadr s) ver))
                          :t))
              (equal (std-run 3 (cddr s) ver) 3))
     :use (:instance std-run-3-of-t-syllable (s (cdr s))))))

(defrulel last-of-v-or-t-syllable
  (implies (and (consp s)
                (no-syllable-break-p s ver)
                (hangul-jamo-listp s ver)
                (member-eq (hangul-syllable-type-kind
                            (code-point-hangul-syllable-type (car s) ver))
                           '(:v :t)))
           (not (equal (hangul-syllable-type-kind
                        (code-point-hangul-syllable-type (car (last s)) ver))
                       :l)))
  :induct (len s)
  :enable (len no-syllable-break-p hangul-jamo-listp)
  :expand ((last s)))

(defrulel std-run-1-of-l-syllable
  (implies (and (consp s)
                (no-syllable-break-p s ver)
                (hangul-jamo-listp s ver)
                (equal (hangul-syllable-type-kind
                        (code-point-hangul-syllable-type (car s) ver))
                       :l)
                (not (equal (hangul-syllable-type-kind
                             (code-point-hangul-syllable-type (car (last s))
                                                              ver))
                            :l)))
           (std-accept-p (std-run 1 (cdr s) ver)))
  :induct (len s)
  :enable (len no-syllable-break-p hangul-jamo-listp std-step)
  :expand ((std-run 1 (cdr s) ver)
           (last s))
  :disable (std-run-2-of-v-syllable
            last-of-v-or-t-syllable
            std-run-1-to-skip std-run-2-to-skip std-run-3-to-skip)
  :prep-lemmas
  ((defrule last-of-v-or-t-syllable-cdr
     (implies (and (consp (cdr s))
                   (no-syllable-break-p (cdr s) ver)
                   (hangul-jamo-listp (cdr s) ver)
                   (member-eq (hangul-syllable-type-kind
                               (code-point-hangul-syllable-type (cadr s) ver))
                              '(:v :t)))
              (not (equal (hangul-syllable-type-kind
                           (code-point-hangul-syllable-type (car (last (cdr s)))
                                                            ver))
                          :l)))
     :use (:instance last-of-v-or-t-syllable (s (cdr s))))
   (defrule std-run-2-of-v-syllable-cdr
     (implies (and (consp (cdr s))
                   (no-syllable-break-p (cdr s) ver)
                   (hangul-jamo-listp (cdr s) ver)
                   (equal (hangul-syllable-type-kind
                           (code-point-hangul-syllable-type (cadr s) ver))
                          :v))
              (std-accept-p (std-run 2 (cddr s) ver)))
     :use (:instance std-run-2-of-v-syllable (s (cdr s))))))

(defrulel hangul-syllable-type-of-fillers
  (and (equal (code-point-hangul-syllable-type #x115F ver) '(:l))
       (equal (code-point-hangul-syllable-type #x1160 ver) '(:v)))
  :enable version-fix-in-terms-of-version-case
  :use ((:instance code-point-hangul-syllable-type-of-version-fix-ver
                   (cp #x115F))
        (:instance code-point-hangul-syllable-type-of-version-fix-ver
                   (cp #x1160)))
  :disable code-point-hangul-syllable-type-of-version-fix-ver)

(defrulel std-run-1-of-l-syllable-with-filler
  (implies (and (consp s)
                (no-syllable-break-p s ver)
                (hangul-jamo-listp s ver)
                (equal (hangul-syllable-type-kind
                        (code-point-hangul-syllable-type (car s) ver))
                       :l)
                (equal (hangul-syllable-type-kind
                        (code-point-hangul-syllable-type (car (last s)) ver))
                       :l))
           (equal (std-run 1 (append (cdr s) (list #x1160)) ver) 2))
  :induct (len s)
  :enable (len no-syllable-break-p hangul-jamo-listp std-step)
  :expand ((last s)
           (std-run 1 (append (cdr s) (list #x1160)) ver)
           (:free (x) (std-run 2 x ver)))
  :disable (last-of-v-or-t-syllable
            std-run-1-to-skip std-run-2-to-skip std-run-3-to-skip)
  :prep-lemmas
  ((defrule last-of-v-or-t-syllable-cdr-2
     (implies (and (consp (cdr s))
                   (no-syllable-break-p (cdr s) ver)
                   (hangul-jamo-listp (cdr s) ver)
                   (member-eq (hangul-syllable-type-kind
                               (code-point-hangul-syllable-type (cadr s) ver))
                              '(:v :t)))
              (not (equal (hangul-syllable-type-kind
                           (code-point-hangul-syllable-type (car (last (cdr s)))
                                                            ver))
                          :l)))
     :use (:instance last-of-v-or-t-syllable (s (cdr s))))))

(defrulel kind-of-car-when-hangul-jamo-listp-cases
  (implies (and (hangul-jamo-listp s ver)
                (consp s))
           (b* ((kind (hangul-syllable-type-kind
                       (code-point-hangul-syllable-type (car s) ver))))
             (or (equal kind :l)
                 (equal kind :v)
                 (equal kind :t))))
  :rule-classes nil
  :expand ((hangul-jamo-listp s ver)))

(defrulel kind-of-car-when-hangul-jamo-listp
  (implies (and (hangul-jamo-listp s ver)
                (consp s))
           (b* ((kind (hangul-syllable-type-kind
                       (code-point-hangul-syllable-type (car s) ver))))
             (and (not (equal kind :lv))
                  (not (equal kind :lvt))
                  (not (equal kind :na)))))
  :expand ((hangul-jamo-listp s ver)))

(defrulel standard-korean-jamo-sequence-p-of-hangul-syllable-with-fillers
  (implies (and (consp s)
                (code-point-listp s)
                (no-syllable-break-p s ver)
                (hangul-jamo-listp s ver))
           (standard-korean-jamo-sequence-p
            (hangul-syllable-with-fillers s ver)
            ver))
  :enable (standard-korean-jamo-sequence-p-in-terms-of-std-run
           hangul-syllable-with-fillers
           std-step)
  :expand ((:free (x y) (std-run 0 (cons x y) ver))
           (:free (x y) (std-run 1 (cons x y) ver))
           (std-run 0 s ver)
           (std-run 1 s ver)
           (std-run 2 s ver)
           (:free (x) (std-run 0 (append s x) ver)))
  :disable (std-run-1-to-skip std-run-2-to-skip std-run-3-to-skip)
  :use kind-of-car-when-hangul-jamo-listp-cases)

(defrulel standard-korean-jamo-sequence-listp-of-fillers-of-each
  (implies (and (syllables-ok-p syllables t ver)
                (code-point-list-listp syllables))
           (standard-korean-jamo-sequence-listp
            (hangul-syllables-with-fillers-of-each syllables ver)
            ver))
  :induct (len syllables)
  :enable (len syllables-ok-p hangul-syllables-with-fillers-of-each))

(defsection hangul-standard-syllables-theorems
  :short "The syllables of a sequence of jamo, with fillers,
          are standard Korean syllable blocks."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 8.2] says that
     a sequence of jamo that do not all match the form
     of a standard Korean syllable block
     can be transformed into a sequence of standard Korean syllable blocks
     by inserting fillers into its syllables.
     For every list of jamo,
     each syllable with its fillers
     (see @(tsee hangul-standard-syllables))
     has the form @('L+ V+ T*'),
     and so is a standard Korean syllable block
     (see @(see standard-korean-syllable-blocks-theorems)).
     In a syllable of jamo,
     an @('L') is followed by an @('L') or a @('V'),
     a @('V') by a @('V') or a @('T'),
     and a @('T') by a @('T'),
     because the jamo are not combining marks;
     the proof follows these steps
     with a machine of five states that recognizes @('L+ V+ T*').")
   (xdoc::p
    "The examples of [UAX #29, Table 7] are checked here,
     with U+1100 HANGUL CHOSEONG KIYEOK as @('L'),
     U+1161 HANGUL JUNGSEONG A as @('V'),
     U+11A8 HANGUL JONGSEONG KIYEOK as @('T'),
     and the fillers @('Lf') and @('Vf')."))

  (defrule standard-korean-jamo-sequence-listp-of-hangul-standard-syllables
    (implies (hangul-jamo-listp cps ver)
             (standard-korean-jamo-sequence-listp
              (hangul-standard-syllables cps ver)
              ver))
    :enable hangul-standard-syllables)

  (defrule hangul-syllables-of-table-7-examples
    (b* ((ver (version-fix ver))
         ;; LVTLVLVLVfLfVLfVfT
         (row-1 '(#x1100 #x1161 #x11A8 #x1100 #x1161 #x1100 #x1161
                  #x1100 #x1160 #x115F #x1161 #x115F #x1160 #x11A8))
         ;; LLTTVVTTVVLLVV
         (row-2 '(#x1100 #x1100 #x11A8 #x11A8 #x1161 #x1161 #x11A8
                  #x11A8 #x1161 #x1161 #x1100 #x1100 #x1161 #x1161)))
      (and (equal (hangul-syllables row-1 ver)
                  '((#x1100 #x1161 #x11A8)
                    (#x1100 #x1161)
                    (#x1100 #x1161)
                    (#x1100 #x1160)
                    (#x115F #x1161)
                    (#x115F #x1160 #x11A8)))
           (equal (hangul-standard-syllables row-1 ver)
                  (hangul-syllables row-1 ver))
           (equal (hangul-syllables row-2 ver)
                  '((#x1100 #x1100)
                    (#x11A8 #x11A8)
                    (#x1161 #x1161 #x11A8 #x11A8)
                    (#x1161 #x1161)
                    (#x1100 #x1100 #x1161 #x1161)))
           (equal (hangul-standard-syllables row-2 ver)
                  '((#x1100 #x1100 #x1160)
                    (#x115F #x1160 #x11A8 #x11A8)
                    (#x115F #x1161 #x1161 #x11A8 #x11A8)
                    (#x115F #x1161 #x1161)
                    (#x1100 #x1100 #x1161 #x1161)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about the canonical decompositions, checked on every code point:
; a jamo is its own decomposition and is a starter,
; and, from each state, the machine of L+ V+ T* goes over the decomposition
; of a code point as FORM-STEP says:
; the decomposition of an LV is an L and a V,
; that of an LVT an L, a V and a T,
; and that of any other code point that is not a jamo
; has a code point that is not a jamo.

(local
 (define std-step-kind ((st natp) (kind symbolp))
   :returns (new-st natp)
   (case (lnfix st)
     (0 (if (eq kind :l) 1 4))
     (1 (case kind (:l 1) (:v 2) (otherwise 4)))
     (2 (case kind (:v 2) (:t 3) (otherwise 4)))
     (3 (if (eq kind :t) 3 4))
     (otherwise 4))
   :hooks nil))

(local
 (define form-step ((st natp) (kind symbolp))
   :returns (new-st natp)
   (case kind
     ((:l :v :t) (std-step-kind st kind))
     (:lv (std-step-kind (std-step-kind st :l) :v))
     (:lvt (std-step-kind (std-step-kind (std-step-kind st :l) :v) :t))
     (otherwise 4))
   :hooks nil))

(local
 (define decomposition-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((kind (hangul-syllable-type-kind
               (code-point-hangul-syllable-type cp ver)))
        (d (decomposition cp nil ver)))
     (and (implies (member-eq kind '(:l :v :t))
                   (and (equal d (list (code-point-fix cp)))
                        (starter-p cp ver)))
          (equal (std-run 0 d ver) (form-step 0 kind))
          (equal (std-run 1 d ver) (form-step 1 kind))
          (equal (std-run 2 d ver) (form-step 2 kind))
          (equal (std-run 3 d ver) (form-step 3 kind))))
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

(defrulel decomposition-ok-of-any
  (decomposition-ok (code-point-fix cp) (version-fix ver))
  :use (:instance decomposition-ok-when-member-equal-of-decomposition-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver)))
  :disable decomposition-ok-when-member-equal-of-decomposition-ok-listp)

(defrulel std-run-of-version-fix
  (equal (std-run st x (version-fix ver))
         (std-run st x ver))
  :induct (std-run st x ver)
  :enable std-run)

(defrulel decomposition-of-jamo
  (implies (member-eq (hangul-syllable-type-kind
                       (code-point-hangul-syllable-type cp ver))
                      '(:l :v :t))
           (and (equal (decomposition cp nil ver)
                       (list (code-point-fix cp)))
                (starter-p cp ver)))
  :use decomposition-ok-of-any
  :enable decomposition-ok
  :disable decomposition-ok-of-any)

(defrulel std-run-of-decomposition
  (b* ((kind (hangul-syllable-type-kind
              (code-point-hangul-syllable-type cp ver)))
       (d (decomposition cp nil ver)))
    (and (equal (std-run 0 d ver) (form-step 0 kind))
         (equal (std-run 1 d ver) (form-step 1 kind))
         (equal (std-run 2 d ver) (form-step 2 kind))
         (equal (std-run 3 d ver) (form-step 3 kind))))
  :use decomposition-ok-of-any
  :enable decomposition-ok
  :disable decomposition-ok-of-any)

;;;;;;;;;;;;;;;;;;;;

; A list that is not of jamo takes the machine of L+ V+ T* to state 4.

(defrulel std-run-when-not-hangul-jamo-listp
  (implies (not (hangul-jamo-listp x ver))
           (equal (std-run st x ver) 4))
  :induct (std-run st x ver)
  :enable (std-run std-step hangul-jamo-listp))

; Canonical ordering keeps a list of jamo, and only such a list.

(defrulel hangul-jamo-listp-of-code-point-list-fix
  (equal (hangul-jamo-listp (code-point-list-fix cps) ver)
         (hangul-jamo-listp cps ver))
  :induct (len cps)
  :enable (len hangul-jamo-listp)
  :expand ((code-point-list-fix cps)))

(defrulel hangul-jamo-listp-of-canonical-order-insert
  (equal (hangul-jamo-listp (canonical-order-insert cp cps ver) ver)
         (and (member-eq (hangul-syllable-type-kind
                          (code-point-hangul-syllable-type cp ver))
                         '(:l :v :t))
              (hangul-jamo-listp cps ver)
              t))
  :induct (canonical-order-insert cp cps ver)
  :enable (canonical-order-insert hangul-jamo-listp))

(defrulel hangul-jamo-listp-of-canonical-order
  (equal (hangul-jamo-listp (canonical-order cps ver) ver)
         (hangul-jamo-listp cps ver))
  :induct (len cps)
  :enable (len canonical-order hangul-jamo-listp))

(defrulel canonical-order-when-hangul-jamo-listp
  (implies (hangul-jamo-listp cps ver)
           (equal (canonical-order cps ver)
                  (code-point-list-fix cps)))
  :induct (len cps)
  :enable (len canonical-order hangul-jamo-listp starter-p)
  :prep-lemmas
  ((defrule canonical-combining-class-of-jamo
     (implies (member-eq (hangul-syllable-type-kind
                          (code-point-hangul-syllable-type cp ver))
                         '(:l :v :t))
              (equal (canonical-combining-class cp ver) 0))
     :use decomposition-of-jamo
     :enable starter-p
     :disable decomposition-of-jamo)))

(defrulel standard-korean-jamo-sequence-p-of-nfd
  (equal (standard-korean-jamo-sequence-p (nfd cps ver) ver)
         (standard-korean-jamo-sequence-p (decompose cps nil ver) ver))
  :cases ((hangul-jamo-listp (decompose cps nil ver) ver))
  :enable (nfd standard-korean-jamo-sequence-p-in-terms-of-std-run))

;;;;;;;;;;;;;;;;;;;;

(defrulel std-step-in-terms-of-kind
  (equal (std-step st type)
         (std-step-kind st (hangul-syllable-type-kind type)))
  :enable (std-step std-step-kind))


; The machine of L+ V+ T* on the decomposition of a list,
; as a machine on the list.

(local
 (define form-run ((st natp) (cps code-point-listp) (ver versionp))
   :returns (new-st natp)
   (if (endp cps)
       (lnfix st)
     (form-run (form-step st (hangul-syllable-type-kind
                              (code-point-hangul-syllable-type (car cps) ver)))
               (cdr cps)
               ver))
   :hooks nil))

(defrulel form-run-when-not-consp
  (implies (not (consp x))
           (equal (form-run st x ver)
                  (nfix st)))
  :enable form-run)

(defrulel form-run-of-4
  (equal (form-run 4 cps ver) 4)
  :induct (len cps)
  :enable (len form-run form-step std-step-kind))

(defrulel std-run-when-not-consp
  (implies (not (consp x))
           (equal (std-run st x ver)
                  (nfix st)))
  :enable std-run)

(defrulel std-run-of-decompose
  (implies (member-equal st '(0 1 2 3 4))
           (equal (std-run st (decompose cps nil ver) ver)
                  (form-run st cps ver)))
  :induct (form-run st cps ver)
  :enable (form-run std-run-of-append form-step std-step-kind)
  :expand ((decompose cps nil ver))
  :disable (decomposition-of-jamo
            std-run-1-to-skip std-run-2-to-skip std-run-3-to-skip))

(defrulel form-run-of-code-point-list-fix
  (equal (form-run st (code-point-list-fix cps) ver)
         (form-run st cps ver))
  :induct (form-run st cps ver)
  :enable form-run
  :expand ((code-point-list-fix cps)))

(defruledl form-run-1-of-skip
  (equal (form-run 1 (skip-hangul-syllable-type '(:l) cps ver) ver)
         (form-run 1 cps ver))
  :induct (skip-hangul-syllable-type '(:l) cps ver)
  :enable (skip-hangul-syllable-type form-run form-step std-step-kind))

(defruledl form-run-2-of-skip
  (equal (form-run 2 (skip-hangul-syllable-type '(:v) cps ver) ver)
         (form-run 2 cps ver))
  :induct (skip-hangul-syllable-type '(:v) cps ver)
  :enable (skip-hangul-syllable-type form-run form-step std-step-kind))

(defruledl form-run-3-of-skip
  (equal (form-run 3 (skip-hangul-syllable-type '(:t) cps ver) ver)
         (form-run 3 cps ver))
  :induct (skip-hangul-syllable-type '(:t) cps ver)
  :enable (skip-hangul-syllable-type form-run form-step std-step-kind))

(defrulel form-run-1-to-skip
  (implies (syntaxp (not (or (quotep x)
                             (and (consp x)
                                  (eq (car x) 'skip-hangul-syllable-type)))))
           (equal (form-run 1 x ver)
                  (form-run 1 (skip-hangul-syllable-type '(:l) x ver) ver)))
  :enable form-run-1-of-skip)

(defrulel form-run-2-to-skip
  (implies (syntaxp (not (or (quotep x)
                             (and (consp x)
                                  (eq (car x) 'skip-hangul-syllable-type)))))
           (equal (form-run 2 x ver)
                  (form-run 2 (skip-hangul-syllable-type '(:v) x ver) ver)))
  :enable form-run-2-of-skip)

(defrulel form-run-3-to-skip
  (implies (syntaxp (not (or (quotep x)
                             (and (consp x)
                                  (eq (car x) 'skip-hangul-syllable-type)))))
           (equal (form-run 3 x ver)
                  (form-run 3 (skip-hangul-syllable-type '(:t) x ver) ver)))
  :enable form-run-3-of-skip)

(defrulel kind-of-car-of-skip
  (and (implies (consp (skip-hangul-syllable-type '(:l) cps ver))
                (not (equal (hangul-syllable-type-kind
                             (code-point-hangul-syllable-type
                              (car (skip-hangul-syllable-type '(:l) cps ver))
                              ver))
                            :l)))
       (implies (consp (skip-hangul-syllable-type '(:v) cps ver))
                (not (equal (hangul-syllable-type-kind
                             (code-point-hangul-syllable-type
                              (car (skip-hangul-syllable-type '(:v) cps ver))
                              ver))
                            :v)))
       (implies (consp (skip-hangul-syllable-type '(:t) cps ver))
                (not (equal (hangul-syllable-type-kind
                             (code-point-hangul-syllable-type
                              (car (skip-hangul-syllable-type '(:t) cps ver))
                              ver))
                            :t))))
  :use ((:instance car-of-skip-hangul-syllable-type (type '(:l)))
        (:instance car-of-skip-hangul-syllable-type (type '(:v)))
        (:instance car-of-skip-hangul-syllable-type (type '(:t))))
  :disable car-of-skip-hangul-syllable-type)

(defrulel form-run-1-of-skip-l
  (b* ((rest (skip-hangul-syllable-type '(:l) x ver))
       (type (code-point-hangul-syllable-type (car rest) ver)))
    (equal (form-run 1 rest ver)
           (cond ((endp rest) 1)
                 ((equal type '(:v)) (form-run 2 (cdr rest) ver))
                 ((equal type '(:lv)) (form-run 2 (cdr rest) ver))
                 ((equal type '(:lvt)) (form-run 3 (cdr rest) ver))
                 (t 4))))
  :expand ((form-run 1 (skip-hangul-syllable-type '(:l) x ver) ver))
  :enable (form-step std-step-kind)
  :disable (form-run-1-to-skip form-run-2-to-skip form-run-3-to-skip))

(defrulel form-run-0-when-not-l
  (implies (implies (consp x)
                    (not (equal (code-point-hangul-syllable-type (car x) ver)
                                '(:l))))
           (equal (form-run 0 x ver)
                  (b* ((type (code-point-hangul-syllable-type (car x) ver)))
                    (cond ((endp x) 0)
                          ((equal type '(:lv)) (form-run 2 (cdr x) ver))
                          ((equal type '(:lvt)) (form-run 3 (cdr x) ver))
                          (t 4)))))
  :expand ((form-run 0 x ver))
  :enable (form-step std-step-kind)
  :disable (form-run-1-to-skip form-run-2-to-skip form-run-3-to-skip))

(defrulel form-run-2-of-skip-v
  (b* ((rest (skip-hangul-syllable-type '(:v) x ver)))
    (equal (form-run 2 rest ver)
           (cond ((endp rest) 2)
                 ((equal (code-point-hangul-syllable-type (car rest) ver)
                         '(:t))
                  (form-run 3 (cdr rest) ver))
                 (t 4))))
  :expand ((form-run 2 (skip-hangul-syllable-type '(:v) x ver) ver))
  :enable (form-step std-step-kind)
  :disable (form-run-1-to-skip form-run-2-to-skip form-run-3-to-skip))

(defrulel form-run-3-of-skip-t
  (b* ((rest (skip-hangul-syllable-type '(:t) x ver)))
    (equal (form-run 3 rest ver)
           (if (endp rest) 3 4)))
  :expand ((form-run 3 (skip-hangul-syllable-type '(:t) x ver) ver))
  :enable (form-step std-step-kind)
  :disable (form-run-1-to-skip form-run-2-to-skip form-run-3-to-skip))

(defruledl equal-of-code-point-hangul-syllable-type-and-constant
  (b* ((type (code-point-hangul-syllable-type cp ver))
       (kind (hangul-syllable-type-kind type)))
    (and (equal (equal type '(:l)) (equal kind :l))
         (equal (equal type '(:v)) (equal kind :v))
         (equal (equal type '(:t)) (equal kind :t))
         (equal (equal type '(:lv)) (equal kind :lv))
         (equal (equal type '(:lvt)) (equal kind :lvt))))
  :use code-point-hangul-syllable-type-when-kind
  :disable code-point-hangul-syllable-type-when-kind)

(defruledl standard-korean-syllable-form-p-in-terms-of-form-run
  (equal (standard-korean-syllable-form-p cps ver)
         (std-accept-p (form-run 0 cps ver)))
  :enable (standard-korean-syllable-form-p
           standard-korean-jamo-sequence-p
           std-accept-p
           form-step
           std-step-kind
           equal-of-code-point-hangul-syllable-type-and-constant)
  :expand ((form-run 0 cps ver))
  :disable (standard-korean-jamo-sequence-p-in-terms-of-std-run
            form-run-of-code-point-list-fix))



;;;;;;;;;;;;;;;;;;;;

(defrulel hangul-jamo-listp-when-standard-korean-jamo-sequence-p
  (implies (standard-korean-jamo-sequence-p cps ver)
           (hangul-jamo-listp cps ver))
  :enable (standard-korean-jamo-sequence-p-in-terms-of-std-run
           std-accept-p))

(defrulel decompose-when-hangul-jamo-listp
  (implies (hangul-jamo-listp cps ver)
           (equal (decompose cps nil ver)
                  (code-point-list-fix cps)))
  :induct (len cps)
  :enable (len hangul-jamo-listp)
  :expand ((decompose cps nil ver)
           (code-point-list-fix cps)))

(defrulel nfd-when-standard-korean-jamo-sequence-p
  (implies (standard-korean-jamo-sequence-p cps ver)
           (equal (nfd cps ver)
                  (code-point-list-fix cps)))
  :enable nfd)

; The modern jamo, which make the precomposed syllables.

(local
 (define numbers-from ((start natp) (n natp))
   :returns (numbers nat-listp)
   (if (zp n)
       nil
     (cons (lnfix start) (numbers-from (+ 1 (lnfix start)) (1- n))))
   :hooks nil))

(defrulel member-equal-of-numbers-from
  (implies (and (natp x)
                (natp start)
                (natp n)
                (<= start x)
                (< x (+ start n)))
           (member-equal x (numbers-from start n)))
  :induct (numbers-from start n)
  :enable (numbers-from zp nfix fix))

(local
 (define modern-pairs-ok ((ls nat-listp) (vs nat-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp ls)
       (and (modern-pairs-ok-for (car ls) vs ver)
            (modern-pairs-ok (cdr ls) vs ver)))
   :verify-guards nil
   :hooks nil
   :prepwork
   ((define modern-triples-ok-for ((l natp) (v natp) (ts nat-listp)
                                   (ver versionp))
      :returns (yes/no booleanp)
      (or (endp ts)
          (and (code-point-p l) (code-point-p v) (code-point-p (car ts))
               (equal (code-point-hangul-syllable-type (car ts) ver)
                      (hangul-syllable-type-t))
               (equal (nfc (list l v (car ts)) ver)
                      (list (hangul-composition (hangul-composition l v)
                                                (car ts))))
               (modern-triples-ok-for l v (cdr ts) ver)))
      :verify-guards nil
      :hooks nil)
    (define modern-pairs-ok-for ((l natp) (vs nat-listp) (ver versionp))
      :returns (yes/no booleanp)
      (or (endp vs)
          (and (code-point-p l) (code-point-p (car vs))
               (equal (code-point-hangul-syllable-type l ver)
                      (hangul-syllable-type-l))
               (equal (code-point-hangul-syllable-type (car vs) ver)
                      (hangul-syllable-type-v))
               (equal (nfc (list l (car vs)) ver)
                      (list (hangul-composition l (car vs))))
               (modern-triples-ok-for l (car vs)
                                      (numbers-from #x11A8 27) ver)
               (modern-pairs-ok-for l (cdr vs) ver)))
      :verify-guards nil
      :hooks nil))))

(defrulel modern-pairs-ok-of-all
  (modern-pairs-ok (numbers-from #x1100 19)
                   (numbers-from #x1161 21)
                   (version-fix ver))
  :enable version-fix-in-terms-of-version-case)

(defrulel modern-triples-ok-for-when-member
  (implies (and (modern-triples-ok-for l v ts ver)
                (member-equal tt ts))
           (and (equal (code-point-hangul-syllable-type tt ver)
                       (hangul-syllable-type-t))
                (equal (nfc (list l v tt) ver)
                       (list (hangul-composition (hangul-composition l v)
                                                 tt)))))
  :induct (len ts)
  :enable (modern-triples-ok-for len member-equal))

(defrulel modern-pairs-ok-for-when-member
  (implies (and (modern-pairs-ok-for l vs ver)
                (member-equal v vs))
           (and (equal (code-point-hangul-syllable-type l ver)
                       (hangul-syllable-type-l))
                (equal (code-point-hangul-syllable-type v ver)
                       (hangul-syllable-type-v))
                (equal (nfc (list l v) ver)
                       (list (hangul-composition l v)))
                (modern-triples-ok-for l v (numbers-from #x11A8 27) ver)))
  :induct (len vs)
  :enable (modern-pairs-ok-for len member-equal))

(defrulel modern-pairs-ok-when-member
  (implies (and (modern-pairs-ok ls vs ver)
                (member-equal l ls))
           (modern-pairs-ok-for l vs ver))
  :induct (len ls)
  :enable (modern-pairs-ok len member-equal))

(defrulel modern-jamo-facts
  (implies (and (hangul-l-p l)
                (hangul-v-p v))
           (and (equal (code-point-hangul-syllable-type l ver)
                       (hangul-syllable-type-l))
                (equal (code-point-hangul-syllable-type v ver)
                       (hangul-syllable-type-v))
                (equal (nfc (list l v) ver)
                       (list (hangul-composition l v)))
                (implies (hangul-t-p tt)
                         (and (equal (code-point-hangul-syllable-type tt ver)
                                     (hangul-syllable-type-t))
                              (equal (nfc (list l v tt) ver)
                                     (list (hangul-composition
                                            (hangul-composition l v)
                                            tt)))))))
  :use ((:instance modern-pairs-ok-when-member
                   (ls (numbers-from #x1100 19))
                   (vs (numbers-from #x1161 21))
                   (ver (version-fix ver)))
        (:instance modern-pairs-ok-for-when-member
                   (vs (numbers-from #x1161 21))
                   (ver (version-fix ver)))
        (:instance modern-triples-ok-for-when-member
                   (ts (numbers-from #x11A8 27))
                   (ver (version-fix ver)))
        (:instance member-equal-of-numbers-from
                   (x l) (start #x1100) (n 19))
        (:instance member-equal-of-numbers-from
                   (x v) (start #x1161) (n 21))
        (:instance member-equal-of-numbers-from
                   (x tt) (start #x11A8) (n 27)))
  :enable (hangul-l-p hangul-v-p hangul-t-p)
  :disable (modern-pairs-ok-when-member
            modern-pairs-ok-for-when-member
            modern-triples-ok-for-when-member
            member-equal-of-numbers-from
            (:e numbers-from)))

;;;;;;;;;;;;;;;;;;;;

(defsection standard-korean-syllable-blocks-theorems
  :short "Theorems about the standard Korean syllable blocks
          [UAX #29, Section 8.1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A sequence of jamo of the form @('L+ V+ T*') is its own NFD,
     so a list of code points is a standard Korean syllable block
     (see @(tsee standard-korean-syllable-block-p))
     exactly when it is canonically equivalent to such a sequence,
     and a standard Korean syllable block in NFD has that form.")
   (xdoc::p
    "[UAX #29, Section 8.1] says that
     the standard Korean syllable blocks have the form
     @('(L+ V+ T*) | (L* LV V* T*) | (L* LVT T*)')
     (see @(tsee standard-korean-syllable-form-p)),
     and this holds for every list of code points, in each supported version.
     The proof uses facts about the canonical decompositions,
     checked on every code point:
     a jamo is its own decomposition and is a starter,
     the decomposition of an @('LV') is an @('L') and a @('V'),
     that of an @('LVT') an @('L'), a @('V') and a @('T'),
     and that of any other code point has a code point that is not a jamo.
     So a list has an NFD of the form @('L+ V+ T*')
     exactly when it has the form above;
     a machine of five states that recognizes @('L+ V+ T*')
     follows the decomposition of the list, code point by code point.")
   (xdoc::p
    "Section 8.1 also says that
     all precomposed Hangul syllables are standard Korean syllable blocks,
     and that the standard Korean syllable blocks used in modern Korean,
     which are a leading consonant and a vowel,
     with or without a trailing consonant,
     have equivalent precomposed forms of one character:
     their NFC is one precomposed syllable,
     for the 19 leading consonants, 21 vowels and 27 trailing consonants
     of the composition of Hangul syllables
     (see @(tsee hangul-l-p), @(tsee hangul-v-p) and @(tsee hangul-t-p)),
     which is checked on all of them.
     And even in NFC a syllable block can have a precomposed syllable
     in the middle:
     U+1100 HANGUL CHOSEONG KIYEOK,
     U+AC01 HANGUL SYLLABLE GAG,
     U+11A8 HANGUL JONGSEONG KIYEOK
     is in NFC, is one syllable,
     and is a standard Korean syllable block."))

  (defrule standard-korean-syllable-block-p-when-canonical-equivalent-p
    (implies (and (standard-korean-jamo-sequence-p jamo ver)
                  (canonical-equivalent-p cps jamo ver))
             (standard-korean-syllable-block-p cps ver))
    :enable (standard-korean-syllable-block-p canonical-equivalent-p))

  (defrule canonical-equivalent-p-of-nfd-when-standard-korean-syllable-block-p
    (implies (standard-korean-syllable-block-p cps ver)
             (and (standard-korean-jamo-sequence-p (nfd cps ver) ver)
                  (canonical-equivalent-p cps (nfd cps ver) ver)))
    :enable (standard-korean-syllable-block-p canonical-equivalent-p))

  (defrule standard-korean-jamo-sequence-p-when-block-in-nfd
    (implies (and (standard-korean-syllable-block-p cps ver)
                  (equal (nfd cps ver) (code-point-list-fix cps)))
             (standard-korean-jamo-sequence-p cps ver))
    :enable standard-korean-syllable-block-p)

  (defrule standard-korean-syllable-block-p-in-terms-of-form
    (equal (standard-korean-syllable-block-p cps ver)
           (standard-korean-syllable-form-p cps ver))
    :enable (standard-korean-syllable-block-p
             standard-korean-jamo-sequence-p-in-terms-of-std-run
             standard-korean-syllable-form-p-in-terms-of-form-run))

  (defrule standard-korean-syllable-block-p-of-precomposed-syllable
    (implies (member-eq (hangul-syllable-type-kind
                         (code-point-hangul-syllable-type s ver))
                        '(:lv :lvt))
             (standard-korean-syllable-block-p (list s) ver))
    :enable (standard-korean-syllable-form-p
             standard-korean-jamo-sequence-p
             equal-of-code-point-hangul-syllable-type-and-constant))

  (defrule nfc-of-modern-standard-korean-syllable-blocks
    (implies (and (hangul-l-p l)
                  (hangul-v-p v))
             (and (equal (nfc (list l v) ver)
                         (list (hangul-composition l v)))
                  (standard-korean-syllable-block-p (list l v) ver)
                  (implies (hangul-t-p tt)
                           (and (equal (nfc (list l v tt) ver)
                                       (list (hangul-composition
                                              (hangul-composition l v)
                                              tt)))
                                (standard-korean-syllable-block-p
                                 (list l v tt) ver)))))
    :enable (standard-korean-syllable-form-p
             standard-korean-jamo-sequence-p))

  (defrule standard-korean-syllable-block-in-nfc-example
    (b* ((ver (version-fix ver))
         (cps '(#x1100 #xAC01 #x11A8)))
      (and (equal (nfc cps ver) cps)
           (equal (hangul-syllables cps ver) (list cps))
           (standard-korean-syllable-block-p cps ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case))
