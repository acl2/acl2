; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "sentence-boundaries")
(include-book "grapheme-clusters")
(include-book "word-boundaries")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ sentence-boundaries-and-other-segments
  :parents (sentence-boundaries)
  :short "The sentence boundaries inside grapheme clusters and inside words."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 6.1] says that
     &ldquo;The other default boundary specifications
     never break within grapheme clusters&rdquo;:
     the other specifications are those of the words and of the sentences.
     For the sentence boundaries, as for the word boundaries
     (see @(see word-boundaries-and-grapheme-clusters)),
     that statement does not hold,
     in any supported version of Unicode.")
   (xdoc::p
    "A sentence boundary inside a text
     is a boundary of the legacy grapheme clusters
     (see @(see legacy-grapheme-cluster-boundaries)),
     unless the rule of the legacy grapheme clusters there
     is GB9 or GB11.
     It is a boundary of the extended grapheme clusters
     (see @(see grapheme-cluster-boundaries)),
     unless the rule of the clusters there is
     GB9, GB9a, GB9b or GB11,
     or the version is Unicode 18.0.0 and the rule is GB9c.
     Each of these rules keeps together
     code points that a sentence boundary can separate:")
   (xdoc::ul
    (xdoc::li
     "Rule GB9 does not break before a code point
      whose @('Grapheme_Cluster_Break') is @('Extend') or @('ZWJ').
      The @('Sentence_Break') of such a code point is @('Extend'),
      and rule SB5 does not break before it,
      unless the code point has the @('Emoji_Modifier') property:
      the @('Sentence_Break') of the five emoji modifiers is @('Other').
      So U+0021 EXCLAMATION MARK
      and U+1F3FB EMOJI MODIFIER FITZPATRICK TYPE-1-2
      are one grapheme cluster, of each variant, and two sentences.")
    (xdoc::li
     "Rule GB9a does not break before a code point
      whose @('Grapheme_Cluster_Break') is @('SpacingMark').
      The @('Sentence_Break') of such a code point is @('Extend'),
      except for U+0E33 THAI CHARACTER SARA AM
      and U+0EB3 LAO VOWEL SIGN AM, where it is @('OLetter').
      So U+0021 and U+0E33
      are one extended grapheme cluster and two sentences.")
    (xdoc::li
     "Rule GB9b does not break after a code point
      whose @('Grapheme_Cluster_Break') is @('Prepend').
      The @('Sentence_Break') of such a code point
      is @('Numeric') or @('OLetter'),
      and then no sentence boundary is at a position
      where the rule applies,
      except for U+070F SYRIAC ABBREVIATION MARK,
      where it is @('Format'):
      rule SB5 ignores that code point
      after one that is not a paragraph separator.
      So in U+0021, U+070F and U+0061 LATIN SMALL LETTER A
      the last two code points are one extended grapheme cluster,
      and the first two are one sentence.")
    (xdoc::li
     "Rule GB9c of Unicode 18.0.0 does not break
      before a code point whose @('Indic_Conjunct_Break') is @('Consonant')
      that comes after one where it is @('Linker'),
      with any number of code points where it is @('Extend') between them,
      whatever is before the linker.
      So U+0021, U+094D DEVANAGARI SIGN VIRAMA
      and U+0915 DEVANAGARI LETTER KA
      are one extended grapheme cluster in Unicode 18.0.0,
      and two sentences: the @('Sentence_Break') of the virama
      is @('Extend'), so it stays with U+0021.
      In Unicode 16.0.0 and 17.0.0,
      the left side of the rule starts with a consonant,
      and no sentence boundary is at a position
      where the rule applies.")
    (xdoc::li
     "Rule GB11 does not break after a zero width joiner
      between two code points with the @('Extended_Pictographic') property.
      U+203C DOUBLE EXCLAMATION MARK has that property,
      and its @('Sentence_Break') is @('STerm').
      So U+203C, U+200D ZERO WIDTH JOINER and U+1F600 GRINNING FACE
      are one grapheme cluster, of each variant, and two sentences."))
   (xdoc::p
    "A sentence boundary can also be inside a word
     (see @(see word-boundaries)),
     as a note of [UAX #29, Section 5.1.1] says.
     U+05D0 HEBREW LETTER ALEF, U+002E FULL STOP and U+05D0
     are one word, by the rules WB6 and WB7,
     which keep a full stop between two letters;
     and two sentences, by rule SB11:
     rule SB8 keeps a sentence going after a full stop
     only before a code point
     whose @('Sentence_Break') is @('Lower'),
     and that of the Hebrew letters is @('OLetter').")
   (xdoc::p
    "See @(see sentence-boundaries-and-other-segments-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The facts about the data that relate Sentence_Break
; to Grapheme_Cluster_Break and to Indic_Conjunct_Break,
; checked on every code point:
; a code point whose Grapheme_Cluster_Break is CR or LF
; has the same Sentence_Break;
; one where it is L, V, T, LV or LVT has the Sentence_Break OLetter;
; one where it is Regional_Indicator has the Sentence_Break Other;
; one whose Sentence_Break is Sep, CR or LF
; has the Grapheme_Cluster_Break Control, CR or LF;
; one whose Grapheme_Cluster_Break is Extend or ZWJ
; has the Sentence_Break Extend, or is an emoji modifier;
; one where it is SpacingMark has the Sentence_Break Extend,
; or is U+0E33 or U+0EB3;
; one where it is Prepend has the Sentence_Break Numeric or OLetter,
; or is U+070F;
; one whose Indic_Conjunct_Break is Consonant
; has the Sentence_Break OLetter;
; and one where it is Extend or Linker
; has the Sentence_Break Extend, Other or OLetter.

(local
 (define sentence-grapheme-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((gcb (grapheme-cluster-break-kind
              (code-point-grapheme-cluster-break cp ver)))
        (sb (sentence-break-kind (code-point-sentence-break cp ver)))
        (incb (indic-conjunct-break-kind
               (code-point-indic-conjunct-break cp ver))))
     (and (implies (eq gcb :cr) (eq sb :cr))
          (implies (eq gcb :lf) (eq sb :lf))
          (implies (member-eq gcb '(:l :v :t :lv :lvt))
                   (eq sb :oletter))
          (implies (eq gcb :regional-indicator) (eq sb :other))
          (implies (member-eq sb '(:sep :cr :lf))
                   (member-eq gcb '(:control :cr :lf)))
          (implies (member-eq gcb '(:extend :zwj))
                   (or (eq sb :extend)
                       (emoji-modifier-p cp ver)))
          (implies (eq gcb :spacing-mark)
                   (or (eq sb :extend)
                       (eql cp #x0E33)
                       (eql cp #x0EB3)))
          (implies (eq gcb :prepend)
                   (or (member-eq sb '(:numeric :oletter))
                       (eql cp #x070F)))
          (implies (eq incb :consonant) (eq sb :oletter))
          (implies (member-eq incb '(:extend :linker))
                   (member-eq sb '(:extend :other :oletter)))
          t))
   :hooks nil))

(local
 (std::deflist sentence-grapheme-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (sentence-grapheme-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel sentence-grapheme-ok-listp-of-all-code-points
  (sentence-grapheme-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable sentence-grapheme-ok-listp-of-cons)

(defrulel sentence-grapheme-facts
  (b* ((gcb (grapheme-cluster-break-kind
             (code-point-grapheme-cluster-break cp ver)))
       (sb (sentence-break-kind (code-point-sentence-break cp ver)))
       (incb (indic-conjunct-break-kind
              (code-point-indic-conjunct-break cp ver))))
    (and (implies (eq gcb :cr) (eq sb :cr))
         (implies (eq gcb :lf) (eq sb :lf))
         (implies (member-eq gcb '(:l :v :t :lv :lvt))
                  (eq sb :oletter))
         (implies (eq gcb :regional-indicator) (eq sb :other))
         (implies (member-eq sb '(:sep :cr :lf))
                  (member-eq gcb '(:control :cr :lf)))
         (implies (member-eq gcb '(:extend :zwj))
                  (or (eq sb :extend)
                      (emoji-modifier-p cp ver)))
         (implies (eq gcb :spacing-mark)
                  (or (eq sb :extend)
                      (equal (code-point-fix cp) #x0E33)
                      (equal (code-point-fix cp) #x0EB3)))
         (implies (eq gcb :prepend)
                  (or (member-eq sb '(:numeric :oletter))
                      (equal (code-point-fix cp) #x070F)))
         (implies (eq incb :consonant) (eq sb :oletter))
         (implies (member-eq incb '(:extend :linker))
                  (member-eq sb '(:extend :other :oletter)))))
  :rule-classes nil
  :enable sentence-grapheme-ok
  :use (:instance
        sentence-grapheme-ok-when-member-equal-of-sentence-grapheme-ok-listp
        (acl2::a (code-point-fix cp))
        (acl2::x (all-code-points))
        (ver (version-fix ver))))

;;;;;;;;;;;;;;;;;;;;

; One more fact, checked on every code point:
; an emoji modifier has the Sentence_Break Other.

(local
 (define sb-emoji-modifier-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (implies (emoji-modifier-p cp ver)
            (eq (sentence-break-kind (code-point-sentence-break cp ver))
                :other))
   :hooks nil))

(local
 (std::deflist sb-emoji-modifier-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (sb-emoji-modifier-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel sb-emoji-modifier-ok-listp-of-all-code-points
  (sb-emoji-modifier-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable sb-emoji-modifier-ok-listp-of-cons)

(defrulel sentence-emoji-modifier-fact
  (implies (emoji-modifier-p cp ver)
           (equal (sentence-break-kind (code-point-sentence-break cp ver))
                  :other))
  :rule-classes nil
  :enable sb-emoji-modifier-ok
  :use (:instance
        sb-emoji-modifier-ok-when-member-equal-of-sb-emoji-modifier-ok-listp
        (acl2::a (code-point-fix cp))
        (acl2::x (all-code-points))
        (ver (version-fix ver))))

;;;;;;;;;;;;;;;;;;;;

; The left side of rule GB9c of Unicode 16.0.0 and 17.0.0
; goes back to a consonant over code points
; whose Indic_Conjunct_Break is Extend or Linker.
; Going back over the code points that rule SB5 ignores,
; one finds a code point whose Sentence_Break is OLetter or Other.

(local
 (define sb-letter-or-other-p ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((sb (sentence-break-kind (code-point-sentence-break cp ver))))
     (or (eq sb :oletter)
         (eq sb :other)))
   :hooks nil))

(defrulel sb-letter-or-other-p-when-indic-conjunct-break
  (implies (and (not (equal (indic-conjunct-break-kind
                             (code-point-indic-conjunct-break cp ver))
                            :none))
                (not (sb5-ignorable-p cp ver)))
           (sb-letter-or-other-p cp ver))
  :enable (sb-letter-or-other-p
           sb5-ignorable-p)
  :use sentence-grapheme-facts)

(defrulel not-sb5-ignorable-p-when-indic-conjunct-break-consonant
  (implies (equal (indic-conjunct-break-kind
                   (code-point-indic-conjunct-break cp ver))
                  :consonant)
           (not (sb5-ignorable-p cp ver)))
  :enable sb5-ignorable-p
  :use sentence-grapheme-facts)

(defrulel not-sentence-break-parasep-p-when-indic-conjunct-break
  (implies (not (equal (indic-conjunct-break-kind
                        (code-point-indic-conjunct-break cp ver))
                       :none))
           (not (sentence-break-parasep-p
                 (code-point-sentence-break cp ver))))
  :enable sentence-break-parasep-p
  :use sentence-grapheme-facts)

(defrulel sb5-skip-before-when-gb9c-conjunct-before-p
  (implies (gb9c-conjunct-before-p before linker ver)
           (and (consp (sb5-skip-before before ver))
                (sb-letter-or-other-p (car (sb5-skip-before before ver))
                                      ver)))
  :rule-classes nil
  :induct (gb9c-conjunct-before-p before linker ver)
  :enable (gb9c-conjunct-before-p
           sb5-skip-before)
  :expand ((gb9c-conjunct-before-p (cdr before) linker ver)
           (gb9c-conjunct-before-p (cdr before) t ver)))

;;;;;;;;;;;;;;;;;;;;

; There is no sentence boundary at a position
; where one of the rules GB3, GB6, GB7, GB8, GB12 and GB13 applies,
; nor where one of the rules GB9, GB9a, GB9b and GB9c applies,
; with the exceptions that the theorem below gives.
; Each lemma has the hypotheses that the rule of the grapheme clusters
; gives about the code points before and after the position.

(defrulel not-sentence-boundary-p-when-gb3
  (implies (and (consp before)
                (consp after)
                (equal (grapheme-cluster-break-kind
                        (code-point-grapheme-cluster-break (car before) ver))
                       :cr)
                (equal (grapheme-cluster-break-kind
                        (code-point-grapheme-cluster-break (car after) ver))
                       :lf))
           (not (sentence-boundary-p before after ver)))
  :enable not-sentence-boundary-p-when-cr-before-lf
  :use ((:instance sentence-grapheme-facts (cp (car before)))
        (:instance sentence-grapheme-facts (cp (car after)))))

(defrulel not-sentence-boundary-p-after-hangul-or-regional-indicator
  (implies (and (consp before)
                (consp after)
                (member-equal
                 (grapheme-cluster-break-kind
                  (code-point-grapheme-cluster-break (car before) ver))
                 '(:l :v :t :lv :lvt :regional-indicator)))
           (not (sentence-boundary-p before after ver)))
  :enable (not-sentence-boundary-p-when-not-after-ender-close-or-sp
           sb5-skip-before-when-not-sb5-ignorable-p
           sb5-ignorable-p
           member-equal)
  :use (:instance sentence-grapheme-facts (cp (car before))))

(defrulel not-sentence-boundary-p-before-extend-or-zwj
  (implies (and (consp before)
                (consp after)
                (member-equal
                 (grapheme-cluster-break-kind
                  (code-point-grapheme-cluster-break (car after) ver))
                 '(:extend :zwj))
                (not (emoji-modifier-p (car after) ver))
                (not (member-equal
                      (grapheme-cluster-break-kind
                       (code-point-grapheme-cluster-break (car before) ver))
                      '(:control :cr :lf))))
           (not (sentence-boundary-p before after ver)))
  :enable (not-sentence-boundary-p-when-sb5-ignorable-p
           sb5-ignorable-p
           sentence-break-parasep-p
           member-equal)
  :use ((:instance sentence-grapheme-facts (cp (car before)))
        (:instance sentence-grapheme-facts (cp (car after)))))

(defrulel not-sentence-boundary-p-before-spacing-mark
  (implies (and (consp before)
                (consp after)
                (equal (grapheme-cluster-break-kind
                        (code-point-grapheme-cluster-break (car after) ver))
                       :spacing-mark)
                (not (equal (code-point-fix (car after)) #x0E33))
                (not (equal (code-point-fix (car after)) #x0EB3))
                (not (member-equal
                      (grapheme-cluster-break-kind
                       (code-point-grapheme-cluster-break (car before) ver))
                      '(:control :cr :lf))))
           (not (sentence-boundary-p before after ver)))
  :enable (not-sentence-boundary-p-when-sb5-ignorable-p
           sb5-ignorable-p
           sentence-break-parasep-p
           member-equal)
  :use ((:instance sentence-grapheme-facts (cp (car before)))
        (:instance sentence-grapheme-facts (cp (car after)))))

(defrulel not-sentence-boundary-p-after-prepend
  (implies (and (consp before)
                (consp after)
                (equal (grapheme-cluster-break-kind
                        (code-point-grapheme-cluster-break (car before) ver))
                       :prepend)
                (not (equal (code-point-fix (car before)) #x070F)))
           (not (sentence-boundary-p before after ver)))
  :enable (not-sentence-boundary-p-when-not-after-ender-close-or-sp
           sb5-skip-before-when-not-sb5-ignorable-p
           sb5-ignorable-p
           member-equal)
  :use (:instance sentence-grapheme-facts (cp (car before))))

(defrulel not-sentence-boundary-p-when-gb9c-conjunct-before-p
  (implies (and (consp after)
                (gb9c-conjunct-before-p before nil ver))
           (not (sentence-boundary-p before after ver)))
  :enable (not-sentence-boundary-p-when-not-after-ender-close-or-sp
           sb-letter-or-other-p
           member-equal)
  :expand ((gb9c-conjunct-before-p before nil ver))
  :use (:instance sb5-skip-before-when-gb9c-conjunct-before-p
                  (linker nil)))

;;;;;;;;;;;;;;;;;;;;

(defsection sentence-boundaries-and-other-segments-theorems
  :short "Theorems about the sentence boundaries, the grapheme clusters
          and the words."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where a rule of the extended grapheme clusters does not break
     and the rule of the sentence boundaries does,
     the rule of the clusters is GB9, GB9a, GB9b, GB9c or GB11:
     at a position where rule GB3, GB6, GB7, GB8, GB12 or GB13 applies,
     the rule of the sentence boundaries is SB3 or SB998.
     The proof uses facts about the @('Sentence_Break')
     of the code points that have
     each @('Grapheme_Cluster_Break') and each @('Indic_Conjunct_Break'),
     which are checked on every code point, in each supported version.
     The theorem @('sentence-boundary-p-inside-grapheme-cluster')
     says more about the positions where the rule is
     GB9, GB9a, GB9b or GB9c:
     the code point after a sentence boundary where rule GB9 applies
     is an emoji modifier;
     where rule GB9a applies, it is U+0E33 or U+0EB3;
     the code point before a sentence boundary where rule GB9b applies
     is U+070F;
     and rule GB9c applies at a sentence boundary
     only in Unicode 18.0.0.
     The rules of the legacy grapheme clusters
     are those of the extended ones,
     without GB9a, GB9b and GB9c
     (see @(see legacy-grapheme-cluster-theorems)).")
   (xdoc::p
    "The examples are proved in every supported version.
     They have the texts of @(see sentence-boundaries-and-other-segments)
     and the values of the properties of their code points
     that it gives."))

  (defrule sentence-break-kind-when-emoji-modifier-p
    (implies (emoji-modifier-p cp ver)
             (equal (sentence-break-kind (code-point-sentence-break cp ver))
                    :other))
    :use sentence-emoji-modifier-fact)

  (defrule sentence-boundary-p-inside-grapheme-cluster
    (b* ((kind (grapheme-boundary-rule-kind
                (grapheme-boundary-rule-at before after ver))))
      (implies (and (sentence-boundary-p before after ver)
                    (consp before)
                    (consp after)
                    (not (grapheme-boundary-p before after ver)))
               (or (and (equal kind :gb9)
                        (emoji-modifier-p (car after) ver))
                   (and (equal kind :gb9a)
                        (or (equal (code-point-fix (car after)) #x0E33)
                            (equal (code-point-fix (car after)) #x0EB3)))
                   (and (equal kind :gb9b)
                        (equal (code-point-fix (car before)) #x070F))
                   (and (equal kind :gb9c)
                        (version<= (version-v18.0.0) ver))
                   (equal kind :gb11))))
    :rule-classes nil
    :enable (grapheme-boundary-p
             grapheme-boundary-rule-at
             grapheme-boundary-rule-breaks-p
             gb9c-left-context-p
             version<=
             version-rank
             member-equal)
    :expand ((regional-indicators-before before ver)))

  (defrule grapheme-boundary-p-when-sentence-boundary-p
    (b* ((kind (grapheme-boundary-rule-kind
                (grapheme-boundary-rule-at before after ver))))
      (implies (and (sentence-boundary-p before after ver)
                    (not (member-eq kind '(:gb9 :gb9a :gb9b :gb11)))
                    (not (and (eq kind :gb9c)
                              (version<= (version-v18.0.0) ver))))
               (grapheme-boundary-p before after ver)))
    :enable (sentence-boundary-p
             grapheme-boundary-p)
    :use sentence-boundary-p-inside-grapheme-cluster)

  (defrule legacy-grapheme-boundary-p-when-sentence-boundary-p
    (implies (and (sentence-boundary-p before after ver)
                  (not (member-eq (grapheme-boundary-rule-kind
                                   (legacy-grapheme-boundary-rule-at
                                    before after ver))
                                  '(:gb9 :gb11))))
             (legacy-grapheme-boundary-p before after ver))
    :enable (legacy-grapheme-boundary-p-alt-def
             legacy-grapheme-boundary-rule-at-alt-def
             sentence-boundary-p
             grapheme-boundary-p)
    :use sentence-boundary-p-inside-grapheme-cluster)

  (defrulel sentence-boundaries-and-other-segments-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (modifier (list #x0021 #x1F3FB))
         (sara-am (list #x0021 #x0E33))
         (prepend (list #x0021 #x070F #x0061))
         (virama (list #x0021 #x094D #x0915))
         (pictographic (list #x203C #x200D #x1F600))
         (hebrew (list #x05D0 #x002E #x05D0)))
      (and (equal (sentences modifier ver)
                  '((#x0021) (#x1F3FB)))
           (equal (grapheme-clusters modifier ver)
                  '((#x0021 #x1F3FB)))
           (equal (legacy-grapheme-clusters modifier ver)
                  '((#x0021 #x1F3FB)))
           (equal (sentences sara-am ver)
                  '((#x0021) (#x0E33)))
           (equal (grapheme-clusters sara-am ver)
                  '((#x0021 #x0E33)))
           (equal (sentences prepend ver)
                  '((#x0021 #x070F) (#x0061)))
           (equal (grapheme-clusters prepend ver)
                  '((#x0021) (#x070F #x0061)))
           (equal (sentences virama ver)
                  '((#x0021 #x094D) (#x0915)))
           (equal (grapheme-clusters virama ver)
                  (if (version<= (version-v18.0.0) ver)
                      '((#x0021 #x094D #x0915))
                    '((#x0021 #x094D) (#x0915))))
           (equal (sentences pictographic ver)
                  '((#x203C #x200D) (#x1F600)))
           (equal (grapheme-clusters pictographic ver)
                  '((#x203C #x200D #x1F600)))
           (equal (legacy-grapheme-clusters pictographic ver)
                  '((#x203C #x200D #x1F600)))
           (equal (sentences hebrew ver)
                  '((#x05D0 #x002E) (#x05D0)))
           (equal (words hebrew ver)
                  '((#x05D0 #x002E #x05D0)))
           (equal (sentence-boundary-rules hebrew ver)
                  (list (sentence-boundary-rule-sb998)
                        (sentence-boundary-rule-sb11)))
           (equal (word-boundary-rules hebrew ver)
                  (list (word-boundary-rule-wb6)
                        (word-boundary-rule-wb7)))
           (equal (code-point-sentence-break #x05D0 ver)
                  (sentence-break-oletter))
           (equal (code-point-grapheme-cluster-break #x0E33 ver)
                  (grapheme-cluster-break-spacing-mark))
           (equal (code-point-sentence-break #x0E33 ver)
                  (sentence-break-oletter))
           (equal (code-point-grapheme-cluster-break #x0EB3 ver)
                  (grapheme-cluster-break-spacing-mark))
           (equal (code-point-sentence-break #x0EB3 ver)
                  (sentence-break-oletter))
           (equal (code-point-grapheme-cluster-break #x070F ver)
                  (grapheme-cluster-break-prepend))
           (equal (code-point-sentence-break #x070F ver)
                  (sentence-break-format))
           (equal (code-point-sentence-break #x094D ver)
                  (sentence-break-extend))
           (extended-pictographic-p #x203C ver)
           (equal (code-point-sentence-break #x203C ver)
                  (sentence-break-sterm))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule sentence-boundaries-and-other-segments-examples
    (b* ((modifier (list #x0021 #x1F3FB))
         (sara-am (list #x0021 #x0E33))
         (prepend (list #x0021 #x070F #x0061))
         (virama (list #x0021 #x094D #x0915))
         (pictographic (list #x203C #x200D #x1F600))
         (hebrew (list #x05D0 #x002E #x05D0)))
      (and (equal (sentences modifier ver)
                  '((#x0021) (#x1F3FB)))
           (equal (grapheme-clusters modifier ver)
                  '((#x0021 #x1F3FB)))
           (equal (legacy-grapheme-clusters modifier ver)
                  '((#x0021 #x1F3FB)))
           (equal (sentences sara-am ver)
                  '((#x0021) (#x0E33)))
           (equal (grapheme-clusters sara-am ver)
                  '((#x0021 #x0E33)))
           (equal (sentences prepend ver)
                  '((#x0021 #x070F) (#x0061)))
           (equal (grapheme-clusters prepend ver)
                  '((#x0021) (#x070F #x0061)))
           (equal (sentences virama ver)
                  '((#x0021 #x094D) (#x0915)))
           (equal (grapheme-clusters virama ver)
                  (if (version<= (version-v18.0.0) ver)
                      '((#x0021 #x094D #x0915))
                    '((#x0021 #x094D) (#x0915))))
           (equal (sentences pictographic ver)
                  '((#x203C #x200D) (#x1F600)))
           (equal (grapheme-clusters pictographic ver)
                  '((#x203C #x200D #x1F600)))
           (equal (legacy-grapheme-clusters pictographic ver)
                  '((#x203C #x200D #x1F600)))
           (equal (sentences hebrew ver)
                  '((#x05D0 #x002E) (#x05D0)))
           (equal (words hebrew ver)
                  '((#x05D0 #x002E #x05D0)))
           (equal (sentence-boundary-rules hebrew ver)
                  (list (sentence-boundary-rule-sb998)
                        (sentence-boundary-rule-sb11)))
           (equal (word-boundary-rules hebrew ver)
                  (list (word-boundary-rule-wb6)
                        (word-boundary-rule-wb7)))
           (equal (code-point-sentence-break #x05D0 ver)
                  (sentence-break-oletter))
           (equal (code-point-grapheme-cluster-break #x0E33 ver)
                  (grapheme-cluster-break-spacing-mark))
           (equal (code-point-sentence-break #x0E33 ver)
                  (sentence-break-oletter))
           (equal (code-point-grapheme-cluster-break #x0EB3 ver)
                  (grapheme-cluster-break-spacing-mark))
           (equal (code-point-sentence-break #x0EB3 ver)
                  (sentence-break-oletter))
           (equal (code-point-grapheme-cluster-break #x070F ver)
                  (grapheme-cluster-break-prepend))
           (equal (code-point-sentence-break #x070F ver)
                  (sentence-break-format))
           (equal (code-point-sentence-break #x094D ver)
                  (sentence-break-extend))
           (extended-pictographic-p #x203C ver)
           (equal (code-point-sentence-break #x203C ver)
                  (sentence-break-sterm))))
    :use sentence-boundaries-and-other-segments-examples-at-version-fix))
