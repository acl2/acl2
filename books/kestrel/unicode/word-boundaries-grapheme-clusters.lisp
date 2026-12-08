; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "word-boundaries")
(include-book "grapheme-clusters")
(include-book "normalization")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ word-boundaries-and-grapheme-clusters
  :parents (word-boundaries)
  :short "The word boundaries inside grapheme clusters,
          and the words of canonically equivalent texts."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 6.1] says how canonically equivalent texts
     are meant to get the same boundaries
     (see @(tsee canonical-equivalent-p) for canonical equivalence):
     the rules of the grapheme clusters
     never put a boundary inside a sequence of nonspacing marks,
     nor between a base character and the nonspacing marks after it;
     and &ldquo;The other default boundary specifications
     never break within grapheme clusters&rdquo;,
     and give each grapheme cluster a single property value.
     For the word boundaries,
     neither that statement nor that aim holds,
     in any supported version of Unicode.")
   (xdoc::p
    "A word boundary inside a text
     is a boundary of the legacy grapheme clusters
     (see @(see legacy-grapheme-cluster-boundaries)),
     unless the rule of the legacy grapheme clusters there
     is GB12 or GB13, which pair the regional indicators.
     Those two rules count the regional indicators
     that are just before a position;
     rules WB15 and WB16 count them
     over the code points that rule WB4 ignores.
     So in U+0061 LATIN SMALL LETTER A,
     U+1F1E6 REGIONAL INDICATOR SYMBOL LETTER A,
     U+200D ZERO WIDTH JOINER,
     U+1F1E7 REGIONAL INDICATOR SYMBOL LETTER B,
     U+1F1E8 REGIONAL INDICATOR SYMBOL LETTER C
     and U+0062 LATIN SMALL LETTER B,
     U+1F1E7 and U+1F1E8 are one grapheme cluster, of each variant,
     and two words:
     the words pair U+1F1E6 with U+1F1E7, over the joiner.
     This string is in the test files of both,
     @('GraphemeBreakTest.txt') and @('WordBreakTest.txt'),
     with these boundaries.")
   (xdoc::p
    "For the extended grapheme clusters
     (see @(see grapheme-cluster-boundaries)),
     a word boundary inside a text is a boundary of the clusters
     unless the rule of the clusters there is
     GB9a, GB9b, GB9c, GB12 or GB13.
     The rules GB9a, GB9b and GB9c keep together
     code points that the word boundaries can separate:")
   (xdoc::ul
    (xdoc::li
     "U+0E01 THAI CHARACTER KO KAI
      and U+0E33 THAI CHARACTER SARA AM,
      a @('SpacingMark') (rule GB9a),
      are one extended grapheme cluster and two words:
      the @('Word_Break') of both is @('Other'),
      because [UAX #29, Table 3] leaves out of @('ALetter')
      the letters whose @('Line_Break') is @('Complex_Context'),
      which are those of scripts such as Thai
      that do not put spaces between words.")
    (xdoc::li
     "U+0600 ARABIC NUMBER SIGN, a @('Prepend') (rule GB9b),
      and U+0020 SPACE are one extended grapheme cluster and two words.")
    (xdoc::li
     "U+1000 MYANMAR LETTER KA, U+1039 MYANMAR SIGN VIRAMA
      and U+1001 MYANMAR LETTER KHA
      are one extended grapheme cluster in Unicode 17.0.0 and 18.0.0,
      where the @('Indic_Conjunct_Break') of the two letters
      is @('Consonant') and that of the virama is @('Linker'),
      so that rule GB9c applies;
      and two words, because the @('Word_Break') of the letters
      is @('Other'), as for Thai.
      In Unicode 16.0.0 they are two clusters."))
   (xdoc::p
    "Canonically equivalent texts can have different words,
     as they can have different grapheme clusters
     (see @(see grapheme-clusters-of-canonical-equivalents)),
     because of U+21AE LEFT RIGHT ARROW WITH STROKE.
     Its canonical decomposition is U+2194 LEFT RIGHT ARROW
     followed by U+0338 COMBINING LONG SOLIDUS OVERLAY,
     and U+2194 has the @('Extended_Pictographic') property,
     which U+21AE does not have.
     Rule WB3c keeps a zero width joiner
     with a pictographic character after it,
     so U+1F468 MAN, U+200D ZERO WIDTH JOINER, U+21AE
     is two words, and its NFD form one.")
   (xdoc::p
    "See @(see word-boundaries-and-grapheme-clusters-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The facts about the data that relate the two properties,
; checked on every code point:
; a code point whose Grapheme_Cluster_Break is Extend or ZWJ
; has the Word_Break Extend, Format or ZWJ,
; and ZWJ if it is ZWJ;
; one whose Grapheme_Cluster_Break is CR, LF, L, V, T, LV or LVT
; has the Word_Break CR, LF or ALetter;
; and one whose Word_Break is Newline, CR or LF
; has the Grapheme_Cluster_Break Control, CR or LF.

(local
 (define word-grapheme-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((gcb (grapheme-cluster-break-kind
              (code-point-grapheme-cluster-break cp ver)))
        (wb (word-break-kind (code-point-word-break cp ver))))
     (and (implies (member-eq gcb '(:extend :zwj))
                   (member-eq wb '(:extend :format :zwj)))
          (implies (eq gcb :zwj) (eq wb :zwj))
          (implies (eq gcb :cr) (eq wb :cr))
          (implies (eq gcb :lf) (eq wb :lf))
          (implies (member-eq gcb '(:l :v :t :lv :lvt))
                   (eq wb :aletter))
          (implies (member-eq wb '(:newline :cr :lf))
                   (member-eq gcb '(:control :cr :lf)))
          t))
   :hooks nil))

(local
 (std::deflist word-grapheme-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (word-grapheme-ok x ver)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel word-grapheme-ok-listp-of-all-code-points
  (word-grapheme-ok-listp (all-code-points) (version-fix ver))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable word-grapheme-ok-listp-of-cons)

(defrulel word-grapheme-facts
  (b* ((gcb (grapheme-cluster-break-kind
             (code-point-grapheme-cluster-break cp ver)))
       (wb (word-break-kind (code-point-word-break cp ver))))
    (and (implies (member-eq gcb '(:extend :zwj))
                  (member-eq wb '(:extend :format :zwj)))
         (implies (eq gcb :zwj) (eq wb :zwj))
         (implies (eq gcb :cr) (eq wb :cr))
         (implies (eq gcb :lf) (eq wb :lf))
         (implies (member-eq gcb '(:l :v :t :lv :lvt))
                  (eq wb :aletter))
         (implies (member-eq wb '(:newline :cr :lf))
                  (member-eq gcb '(:control :cr :lf)))))
  :rule-classes nil
  :enable word-grapheme-ok
  :use (:instance word-grapheme-ok-when-member-equal-of-word-grapheme-ok-listp
                  (acl2::a (code-point-fix cp))
                  (acl2::x (all-code-points))
                  (ver (version-fix ver))))

;;;;;;;;;;;;;;;;;;;;

(defsection word-boundaries-and-grapheme-clusters-theorems
  :short "Theorems about the word boundaries and the grapheme clusters,
          and about the words of canonically equivalent texts."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the rule of the legacy grapheme clusters
     is GB3, GB6, GB7, GB8, GB9 or GB11,
     the rule of the word boundaries is WB3, WB5, WB4, WB3c or WB3d,
     so it does not make a boundary:
     a code point whose @('Grapheme_Cluster_Break') is
     @('CR'), @('LF'), @('Extend'), @('ZWJ'),
     @('L'), @('V'), @('T'), @('LV') or @('LVT')
     has a @('Word_Break') that takes it along,
     and one whose @('Word_Break') is
     @('Newline'), @('CR') or @('LF')
     has the @('Grapheme_Cluster_Break')
     @('Control'), @('CR') or @('LF'),
     in each supported version (checked on every code point).
     The other rules of the legacy grapheme clusters
     that do not make a boundary are GB12 and GB13.
     The rules of the extended grapheme clusters
     are those of the legacy ones,
     with GB9a, GB9b and GB9c added
     (see @(see legacy-grapheme-cluster-theorems)).")
   (xdoc::p
    "The examples are proved in every supported version."))

  (defrulel word-rule-does-not-break-when-legacy-rule
    (b* ((rule (legacy-grapheme-boundary-rule-at before after ver)))
      (implies (and (consp before)
                    (consp after)
                    (not (grapheme-boundary-rule-breaks-p rule))
                    (not (member-eq (grapheme-boundary-rule-kind rule)
                                    '(:gb12 :gb13))))
               (not (word-boundary-rule-breaks-p
                     (word-boundary-rule-at before after ver)))))
    :enable (legacy-grapheme-boundary-rule-at
             grapheme-boundary-rule-breaks-p
             word-boundary-rule-at
             word-boundary-rule-breaks-p
             wb4-skip-before-when-not-wb4-ignorable-p
             wb4-ignorable-p)
    :use ((:instance word-grapheme-facts (cp (car before)))
          (:instance word-grapheme-facts (cp (car after)))))

  (defrule legacy-grapheme-boundary-p-when-word-boundary-p
    (implies (and (word-boundary-p before after ver)
                  (not (member-eq (grapheme-boundary-rule-kind
                                   (legacy-grapheme-boundary-rule-at
                                    before after ver))
                                  '(:gb12 :gb13))))
             (legacy-grapheme-boundary-p before after ver))
    :enable (word-boundary-p
             legacy-grapheme-boundary-p))

  (defrule grapheme-boundary-p-when-word-boundary-p
    (implies (and (word-boundary-p before after ver)
                  (not (member-eq (grapheme-boundary-rule-kind
                                   (grapheme-boundary-rule-at
                                    before after ver))
                                  '(:gb9a :gb9b :gb9c :gb12 :gb13))))
             (grapheme-boundary-p before after ver))
    :enable (legacy-grapheme-boundary-p-alt-def
             legacy-grapheme-boundary-rule-at-alt-def)
    :disable legacy-grapheme-boundary-p-when-word-boundary-p
    :use legacy-grapheme-boundary-p-when-word-boundary-p)

  (defrulel word-boundaries-and-grapheme-clusters-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (flags (list #x0061 #x1F1E6 #x200D #x1F1E7 #x1F1E8 #x0062))
         (thai (list #x0E01 #x0E33))
         (prepend (list #x0600 #x0020))
         (myanmar (list #x1000 #x1039 #x1001))
         (man-arrow (list #x1F468 #x200D #x21AE)))
      (and (equal (words flags ver)
                  '((#x0061) (#x1F1E6 #x200D #x1F1E7) (#x1F1E8) (#x0062)))
           (equal (grapheme-clusters flags ver)
                  '((#x0061) (#x1F1E6 #x200D) (#x1F1E7 #x1F1E8) (#x0062)))
           (equal (legacy-grapheme-clusters flags ver)
                  '((#x0061) (#x1F1E6 #x200D) (#x1F1E7 #x1F1E8) (#x0062)))
           (equal (words thai ver)
                  '((#x0E01) (#x0E33)))
           (equal (grapheme-clusters thai ver)
                  '((#x0E01 #x0E33)))
           (equal (words prepend ver)
                  '((#x0600) (#x0020)))
           (equal (grapheme-clusters prepend ver)
                  '((#x0600 #x0020)))
           (equal (words myanmar ver)
                  '((#x1000 #x1039) (#x1001)))
           (equal (grapheme-clusters myanmar ver)
                  (if (version<= (version-v17.0.0) ver)
                      '((#x1000 #x1039 #x1001))
                    '((#x1000 #x1039) (#x1001))))
           (equal (words man-arrow ver)
                  '((#x1F468 #x200D) (#x21AE)))
           (equal (nfd man-arrow ver)
                  '(#x1F468 #x200D #x2194 #x0338))
           (equal (nfd (list #x1F468 #x200D #x2194 #x0338) ver)
                  '(#x1F468 #x200D #x2194 #x0338))
           (equal (words (nfd man-arrow ver) ver)
                  '((#x1F468 #x200D #x2194 #x0338)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule word-boundaries-and-grapheme-clusters-examples
    (b* ((flags (list #x0061 #x1F1E6 #x200D #x1F1E7 #x1F1E8 #x0062))
         (thai (list #x0E01 #x0E33))
         (prepend (list #x0600 #x0020))
         (myanmar (list #x1000 #x1039 #x1001))
         (man-arrow (list #x1F468 #x200D #x21AE)))
      (and (equal (words flags ver)
                  '((#x0061) (#x1F1E6 #x200D #x1F1E7) (#x1F1E8) (#x0062)))
           (equal (grapheme-clusters flags ver)
                  '((#x0061) (#x1F1E6 #x200D) (#x1F1E7 #x1F1E8) (#x0062)))
           (equal (legacy-grapheme-clusters flags ver)
                  '((#x0061) (#x1F1E6 #x200D) (#x1F1E7 #x1F1E8) (#x0062)))
           (equal (words thai ver)
                  '((#x0E01) (#x0E33)))
           (equal (grapheme-clusters thai ver)
                  '((#x0E01 #x0E33)))
           (equal (words prepend ver)
                  '((#x0600) (#x0020)))
           (equal (grapheme-clusters prepend ver)
                  '((#x0600 #x0020)))
           (equal (words myanmar ver)
                  '((#x1000 #x1039) (#x1001)))
           (equal (grapheme-clusters myanmar ver)
                  (if (version<= (version-v17.0.0) ver)
                      '((#x1000 #x1039 #x1001))
                    '((#x1000 #x1039) (#x1001))))
           (equal (words man-arrow ver)
                  '((#x1F468 #x200D) (#x21AE)))
           (canonical-equivalent-p man-arrow
                                   (list #x1F468 #x200D #x2194 #x0338)
                                   ver)
           (equal (words (list #x1F468 #x200D #x2194 #x0338) ver)
                  '((#x1F468 #x200D #x2194 #x0338)))))
    :enable canonical-equivalent-p
    :use word-boundaries-and-grapheme-clusters-examples-at-version-fix))
